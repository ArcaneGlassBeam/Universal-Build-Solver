// Arcane Odyssey build solver, matched to https://ao-gear.pages.dev
// The native version of ao_bounty_solver.py: same options, same output, same answers.
//
//     make                    (or: g++ -std=c++23 -O3 -march=native -ffp-contract=off -o ao_solver ao_solver.cpp -lz -pthread)
//     ./ao_solver --help
//
// engine.hpp   the site's data file and stat formulas
// search.hpp   the search and its proof (starts with how it works)
// verify.hpp   checks engine.hpp against builds scored by the site
// certificate.hpp   writes a proof of the answer that the checker in proof/ can verify
#include "search.hpp"
#include "verify.hpp"
#include "certificate.hpp"
#include <filesystem>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

extern char** environ;
static const char* SITE = "https://ao-gear.pages.dev";

// =================================================================== site data
static bool fetch(const std::string& url, std::string& out) {
    int fd[2];
    if (pipe(fd)) return false;
    posix_spawn_file_actions_t act; posix_spawn_file_actions_init(&act);
    posix_spawn_file_actions_adddup2(&act, fd[1], 1);
    posix_spawn_file_actions_addclose(&act, fd[0]); posix_spawn_file_actions_addclose(&act, fd[1]);
    const char* argv[] = {"curl", "-fsSL", "--max-time", "30", "-A", "ao-bounty-solver/3.0", url.c_str(), nullptr};
    pid_t pid; int rc = posix_spawnp(&pid, "curl", &act, nullptr, const_cast<char* const*>(argv), environ);
    posix_spawn_file_actions_destroy(&act); close(fd[1]);
    if (!rc) {
        char buf[65536]; ssize_t n;
        out.clear();
        while ((n = read(fd[0], buf, sizeof buf)) > 0) out.append(buf, size_t(n));
        waitpid(pid, &rc, 0);
    }
    close(fd[0]);
    return rc == 0 && !out.empty();
}

/// The first "<before><hex digits><after>" in the text.
static std::string hashed_name(const std::string& text, const std::string& before, const std::string& after) {
    for (size_t at = text.find(before); at != text.npos; at = text.find(before, at + 1)) {
        size_t k = at + before.size();
        while (k < text.size() && std::strchr("0123456789abcdef", text[k]) && text[k]) k++;
        if (k > at + before.size() && text.compare(k, after.size(), after) == 0) return text.substr(at, k + after.size() - at);
    }
    return "";
}

static std::string download(bool refresh) {
    std::error_code ec;
    auto self = std::filesystem::read_symlink("/proc/self/exe", ec);
    auto cache = (ec ? std::filesystem::current_path() : self.parent_path()) / "ao_gear_equipment.bin";
    if (std::filesystem::exists(cache) && !refresh) return read_file(cache);
    std::string page, app, blob;                            // file names change on every site update, so look them up
    if (fetch(std::string(SITE) + "/", page))
        if (auto js = hashed_name(page, "app.", ".js"); !js.empty() && fetch(std::string(SITE) + "/" + js, app))
            if (auto bin = hashed_name(app, "/data/equipment.", ".bin"); !bin.empty()) fetch(SITE + bin, blob);
    if (blob.empty())
        die("Could not download the site's data.\nOpen %s, save the equipment .bin file it loads, then use --data FILE", SITE);
    std::ofstream(cache, std::ios::binary) << blob;
    return blob;
}

// =================================================================== finding items by name
static std::string plain(const std::string& s) {
    std::string out;
    for (char c : s) {
        c = char(std::tolower(uint8_t(c)));
        if (std::isspace(uint8_t(c))) { if (!out.empty() && out.back() != ' ') out += ' '; }
        else if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) out += c;
    }
    if (!out.empty() && out.back() == ' ') out.pop_back();
    return out;
}

/// How alike two texts are, from 0 to 1 (Python's difflib ratio).
static double alike(const std::string& a, const std::string& b) {
    auto match = [&](auto&& self, size_t a0, size_t a1, size_t b0, size_t b1) -> size_t {
        size_t ai = a0, bi = b0, size = 0;
        std::vector<size_t> run(b1 + 1, 0);
        for (size_t i = a0; i < a1; i++) {
            std::vector<size_t> next(b1 + 1, 0);
            for (size_t j = b0; j < b1; j++)
                if (a[i] == b[j]) {
                    next[j + 1] = run[j] + 1;
                    if (next[j + 1] > size) { size = next[j + 1]; ai = i + 1 - size; bi = j + 1 - size; }
                }
            run = next;
        }
        return size ? size + self(self, a0, ai, b0, bi) + self(self, ai + size, a1, bi + size, b1) : 0;
    };
    return a.size() + b.size() ? 2.0 * double(match(match, 0, a.size(), 0, b.size())) / double(a.size() + b.size()) : 1;
}

static std::string joined(const std::vector<std::string>& v, const char* by) {
    std::string out;
    for (size_t k = 0; k < v.size(); k++) out += (k ? by : "") + v[k];
    return out;
}

/// Items matching a name: the exact name if there is one, otherwise every name with all the words.
static std::vector<int> find_items(const Engine& eng, const std::string& text) {
    std::string want = plain(text);
    std::vector<std::string> words;
    for (size_t at = 0; at < want.size();) { size_t k = std::min(want.find(' ', at), want.size()); words.push_back(want.substr(at, k - at)); at = k + 1; }
    std::vector<int> exactly, loosely;
    for (size_t i = 0; i < eng.items.size(); i++) {
        const Item& x = eng.items[i];
        std::string name = plain(x.name);
        if (want == name || want == (x.has_base ? plain(x.base) : "")) exactly.push_back(int(i));
        if (!words.empty() && std::all_of(words.begin(), words.end(), [&](auto& w) { return name.find(w) != name.npos; })) loosely.push_back(int(i));
    }
    if (!exactly.empty()) return exactly;
    if (!loosely.empty()) return loosely;
    std::set<std::string> names;
    for (auto& x : eng.items) names.insert(plain(x.name));
    std::vector<std::pair<double, std::string>> close;
    for (auto& n : names) if (double r = alike(n, want); r >= 0.6) close.emplace_back(r, n);
    std::sort(close.rbegin(), close.rend());
    if (close.size() > 3) close.resize(3);
    std::vector<std::string> near;
    for (auto& [r, n] : close) for (auto& x : eng.items) if (plain(x.name) == n) near.push_back(x.name);
    die("No item called '%s'.%s", text.c_str(), near.empty() ? "" : (" Did you mean " + joined(near, " or ") + "?").c_str());
}

static std::set<int> forced(const Engine& eng, const Ask& ask, const std::string& text) {
    auto found = find_items(eng, text);
    std::set<std::string> names;
    for (int i : found) names.insert(eng.items[i].base);
    if (names.size() > 1) {
        std::vector<std::string> some(names.begin(), names.end());
        if (some.size() > 12) some.resize(12);
        die("'%s' matches %zu items, so say which one: %s%s", text.c_str(), names.size(), joined(some, ", ").c_str(), names.size() > 12 ? "..." : "");
    }
    std::string why;
    for (int i : found) {
        const Item& x = eng.items[i];
        const auto& mine = x.type == ARCANIUM ? ask.magics : ask.styles;
        int own = x.type == ARCANIUM ? x.magic : x.style;
        char b[200] = "";
        if (ask.ban.count(i)) std::snprintf(b, sizeof b, "it is also banned");
        else if (x.min_level > eng.level) std::snprintf(b, sizeof b, "it needs level %g", x.min_level);
        else if (x.kind == SHIELD && !ask.shields) std::snprintf(b, sizeof b, "shields are off (add --shields)");
        else if (x.type != NORMAL && !ask.class_gear) std::snprintf(b, sizeof b, "class gear is off (add --class-gear)");
        else if (eng.item_stats(x, x.min_level).get(DRA) > ask.drawback) std::snprintf(b, sizeof b, "it has more drawback than allowed (add --drawback)");
        else if ((x.type == ARCANIUM || x.type == STRENGTH) && mine && !x.tmpl && std::find(mine->begin(), mine->end(), own) == mine->end())
            std::snprintf(b, sizeof b, "it needs %s", (x.type == ARCANIUM ? eng.magics : eng.styles)[own].id.c_str());
        else return {found.begin(), found.end()};
        if (why.empty()) why = b;
    }
    die("Can't use %s: %s.", names.begin()->c_str(), why.c_str());
}

// =================================================================== command line
struct Args {
    std::map<std::string, std::vector<std::string>> given;
    bool has(const char* k) const { return given.count(k) > 0; }
    std::vector<std::string> all(const char* k) const { auto at = given.find(k); return at == given.end() ? std::vector<std::string>{} : at->second; }
    std::string one(const char* k, const char* otherwise = "") const { auto v = all(k); return v.empty() ? otherwise : v.back(); }
};

static const char* HELP = R"(Arcane Odyssey build solver for ao-gear.pages.dev
Finds the best build for the goal and rules you give it, and proves nothing beats it.

  ./ao_solver                                     the bounty, then what each rule costs you
  ./ao_solver --set EP=1050 Size=220              the bounty with some rules changed

--goal, --min and --level start from a clean sheet (add --bounty to keep the bounty's rules):

  --goal Defense --min Power=100 Haste=100        any stat as the goal, any minimums
  --goal EP                                       EP as the goal
  --goal Power=2 Defense=0.1                      weighted goal
  --level 100                                     a lower player level

These add to whichever rules are in use:

  --max Size=250              maximums (EP, Drawback and Insanity work too)
  --shields --class-gear      allow shields; allow Arcanium, fighting style and Spirit gear
  --magic fire --style boxing your own magics and styles ("none" for none). Left out, it picks the best
  --drawback [N]              allow drawback, up to N if given
  --insanity N                allow up to N insanity
  --warded                    warding cancels insanity before that limit (which is then 0 if not given)
  --force NAME --ban NAME     items that must or must not be used; part of a name is enough
  --tier Grand                best jewel tier you can get
  --time 900                  seconds to spend in all, on the search, the ceilings and the certificate, before
                              settling for the best build found so far (default 600)
  --curve                     ceiling on the goal as the EP rule gets stricter
  --data FILE                 use this equipment .bin instead of downloading it
  --refresh                   re-download the site's data after an update

  --threads N                 processor threads to use (default: all)
  --stats                     show how much work the search did
  --verify FILE               check the stat math against site_test_builds.json
  --certificate FILE          also write a proof of the answer, for the checker in proof/
)";

static Args read_args(int argc, char** argv) {
    // 0: a switch, 1: one value, 2: one or more, 3: maybe a value
    static const std::vector<std::pair<std::string, int>> known = {
        {"data", 1}, {"refresh", 0}, {"level", 1}, {"goal", 2}, {"min", 2}, {"max", 2}, {"set", 2}, {"bounty", 0}, {"shields", 0},
        {"class-gear", 0}, {"magic", 2}, {"style", 2}, {"drawback", 3}, {"insanity", 1}, {"warded", 0}, {"force", 2}, {"ban", 2},
        {"tier", 1}, {"time", 1}, {"curve", 0}, {"threads", 1}, {"stats", 0}, {"verify", 1}, {"certificate", 1}, {"help", 0}};
    Args out;
    auto is_option = [](const char* s) { return s[0] == '-' && s[1] == '-'; };
    for (int i = 1; i < argc; i++) {
        std::string word = argv[i];
        if (word == "-h") word = "--help";
        if (word.rfind("--", 0)) die("Unexpected '%s'. Try --help", word.c_str());
        size_t eq = word.find('=');
        std::string name = word.substr(2, eq == word.npos ? word.npos : eq - 2);
        std::vector<std::pair<std::string, int>> hits;
        for (auto& k : known) {
            if (k.first == name) { hits = {k}; break; }
            if (k.first.rfind(name, 0) == 0) hits.push_back(k);
        }
        if (hits.size() != 1 || name.empty()) die("%s option %s. Try --help", hits.empty() ? "Unknown" : "Unclear", word.c_str());
        auto [key, kind] = hits[0];
        auto& list = out.given[key];
        if (key == "magic" || key == "style") list.clear();
        size_t before = list.size();
        if (eq != word.npos) { if (!kind) die("--%s takes no value", key.c_str()); list.push_back(word.substr(eq + 1)); }
        else if (kind) while (i + 1 < argc && !is_option(argv[i + 1]) && (kind == 2 || list.size() == before)) list.push_back(argv[++i]);
        if ((kind == 1 || kind == 2) && list.size() == before) die("--%s needs a value", key.c_str());
    }
    return out;
}

static bool number(const std::string& s, double& v) {
    char* stop; v = std::strtod(s.c_str(), &stop);
    return !s.empty() && !std::isspace(uint8_t(s[0])) && !*stop;
}
static int whole(const std::string& s, const char* option) {
    char* stop; long v = std::strtol(s.c_str(), &stop, 10);
    if (s.empty() || *stop || std::labs(v) > 1000000) die("--%s: expected a whole number, not '%s'", option, s.c_str());
    return int(v);
}
static std::string stat_list() { std::string s; for (auto x : STATS) s += std::string(x) + ", "; return s + "EP"; }
static int stat_named(const std::string& name) {
    auto low = [](std::string s) { for (char& c : s) c = char(std::tolower(uint8_t(c))); return s; };
    for (int k = 0; k <= NS; k++) if (low(name) == low(k == EP ? "EP" : STATS[k])) return k;
    return -1;
}
static void numbers(const std::vector<std::string>& pairs, const char* option, Limits& out) {
    for (auto& p : pairs) {
        size_t eq = p.find('=');
        int s = stat_named(p.substr(0, eq)); double v;
        if (s < 0 || eq == p.npos || !number(p.substr(eq + 1), v) || !std::isfinite(v))
            die("%s %s: expected STAT=NUMBER, with one of %s", option, p.c_str(), stat_list().c_str());
        out.set(s, v);
    }
}
static std::vector<std::pair<int, Frac>> read_goal(const std::vector<std::string>& words) {
    std::vector<std::pair<int, Frac>> out;
    for (auto& w : words) {
        size_t eq = w.find('=');
        int s = stat_named(w.substr(0, eq)); Frac v{1, 1};
        std::string text = eq == w.npos ? "" : w.substr(eq + 1);
        if (s < 0 || (!text.empty() && !Frac::parse(text, v))) die("--goal %s: expected STAT or STAT=WEIGHT, with one of %s", w.c_str(), stat_list().c_str());
        if (v.d > 1000 || std::fabs(v.value()) > 1000) die("--goal %s: weights can have 3 decimals and go up to 1000", w.c_str());
        if (!v.n) continue;
        auto at = std::find_if(out.begin(), out.end(), [&](auto& x) { return x.first == s; });
        if (at != out.end()) at->second = v; else out.emplace_back(s, v);
    }
    if (out.empty()) die("--goal needs at least one weight that isn't 0");
    return out;
}
static std::optional<std::vector<int>> abilities_named(const Args& a, const char* option, const std::vector<Named>& known) {
    if (!a.has(option)) return std::nullopt;
    auto words = a.all(option);
    std::vector<int> out;
    if (words.size() == 1 && plain(words[0]) == "none") return out;
    std::vector<std::string> names;
    for (auto& k : known) names.push_back(k.id);
    for (auto& w : words) {
        std::string want = w; std::vector<int> hits;
        for (char& c : want) c = c == ' ' ? '-' : char(std::tolower(uint8_t(c)));
        for (size_t k = 0; k < known.size(); k++) if (names[k] == want) hits = {int(k)};
        if (hits.empty()) for (size_t k = 0; k < known.size(); k++) if (names[k].find(want) != want.npos) hits.push_back(int(k));
        if (hits.size() != 1) die("--%s %s: pick from %s, or none", option, w.c_str(), joined(names, ", ").c_str());
        if (std::find(out.begin(), out.end(), hits[0]) == out.end()) out.push_back(hits[0]);
    }
    return out;
}

static Ask read_ask(const Engine& eng, const Args& a) {
    Ask ask;
    if (!a.has("bounty") && (a.has("goal") || a.has("min") || a.has("level"))) ask.low.v.clear();
    ask.warded = a.has("warded"); ask.shields = a.has("shields");
    if (a.has("goal")) ask.goal = read_goal(a.all("goal"));
    numbers(a.all("min"), "--min", ask.low); numbers(a.all("set"), "--set", ask.low);
    std::erase_if(ask.low.v, [](auto& x) { return x.second == 0; });
    numbers(a.all("max"), "--max", ask.high);
    auto take = [&](int s, double otherwise) { auto* p = ask.high.find(s); double v = p ? *p : otherwise; ask.high.erase(s); return v; };
    if (a.has("drawback")) {
        double v = INF;
        if (auto s = a.one("drawback"); !s.empty() && (!number(s, v) || std::isnan(v))) die("--drawback: expected a number, not '%s'", s.c_str());
        ask.drawback = std::min(v, take(DRA, INF));
    } else ask.drawback = take(DRA, 0);
    int insanity = a.has("insanity") ? whole(a.one("insanity"), "insanity") : 0;
    double limit = take(INS, insanity);
    if (limit < 0 || ask.drawback < 0 || insanity < 0) die("Limits can't be negative");
    ask.insanity = int(a.has("insanity") ? std::min(limit, double(insanity)) : limit);
    ask.magics = abilities_named(a, "magic", eng.magics); ask.styles = abilities_named(a, "style", eng.styles);
    if ((ask.magics ? ask.magics->size() : 0) + (ask.styles ? ask.styles->size() : 0) > 2) die("No class has more than two magics and styles together");
    ask.class_gear = a.has("class-gear") || (ask.magics && !ask.magics->empty()) || (ask.styles && !ask.styles->empty());
    std::string tier = plain(a.one("tier", "Perfect")); ask.tier = -1;
    for (size_t k = 0; k < eng.tiers.size(); k++) if (plain(eng.tiers[k]) == tier) ask.tier = int(k);
    if (ask.tier < 0) die("--tier: pick from %s", joined(eng.tiers, ", ").c_str());
    for (auto& t : a.all("ban")) for (int i : find_items(eng, t)) ask.ban.insert(i);
    for (auto& t : a.all("force")) ask.force.push_back(forced(eng, ask, t));
    return ask;
}

// =================================================================== output
static std::string fmt(const char* f, ...) {
    char b[1000]; va_list ap; va_start(ap, f); std::vsnprintf(b, sizeof b, f, ap); va_end(ap);
    return b;
}

static void show(const Engine& eng, const Ask& ask, const Slots& build) {
    Kit kit = kit_for(eng, ask, build);
    int perfect = int(eng.tiers.size()) - 1;
    auto grade = [&](int t) { return t == perfect ? "" : eng.tiers[t] + " "; };
    for (auto& p : build) {
        if (!p) continue;
        std::vector<std::string> mods, gems;
        if (p.modifier >= 0) mods.push_back(eng.mods[p.modifier].name);
        if (p.faction >= 0) mods.push_back(eng.factions[p.faction].name);
        for (auto& j : p.jewels) {
            const std::string& a = eng.gems[j.gem].name;
            if (j.fused < 0) gems.push_back(grade(j.tier) + a);
            else if (j.fused == j.gem && j.tier == j.fused_tier) gems.push_back("Empowered " + grade(j.tier) + a);
            else gems.push_back(grade(j.tier) + a + "-" + grade(j.fused_tier) + eng.gems[j.fused].name);
        }
        std::printf("  %s (L%d) | %s | %s | %s\n", eng.items[p.item].name.c_str(), p.level, p.enchant >= 0 ? eng.enchants[p.enchant].name.c_str() : "no enchant",
                    mods.empty() ? "no modifier" : joined(mods, " + ").c_str(), gems.empty() ? "no jewels" : joined(gems, ", ").c_str());
    }
    const Points& q = kit.points;
    if (q[0] || q[1] || q[2] || q[3]) {
        std::vector<std::string> uses;
        for (int k : kit.magics) uses.push_back(eng.magics[k].id);
        for (int k : kit.styles) uses.push_back(eng.styles[k].id);
        std::printf("  Class: %s, with Magic %d, Strength %d, Weapons %d, Spirit %d%s\n", eng.class_of(q).c_str(), q[0], q[1], q[2], q[3],
                    uses.empty() ? "" : ("; uses " + joined(uses, ", ")).c_str());
    }
    Totals t = eng.total(build, q);
    std::vector<std::string> line;
    for (int s = 0; s < NS; s++) if (t.tenths[s]) line.push_back(fmt("%s %g", STATS[s], t.tenths[s] / 10.0));
    if (t.ep) line.push_back(fmt("EP %g", t.ep));
    std::printf("  %s\n  %s/?build=%s\n", joined(line, ", ").c_str(), SITE, eng.link(build, q, kit.magics, kit.styles).c_str());
}

static std::string describe(const Engine& eng, const Ask& ask) {
    auto name = [](int s) { return std::string(s == EP ? "EP" : STATS[s]); };
    std::vector<std::string> parts, rules;
    for (auto& [s, w] : ask.goal) parts.push_back(w.n == w.d ? name(s) : fmt("%g x %s", w.value(), name(s).c_str()));
    std::string goal = joined(parts, " + ");
    auto called = [&](int i) { const Item& x = eng.items[i]; return x.type != NORMAL ? x.base : x.name; };
    for (auto [s, v] : ask.low.v) rules.push_back(fmt("%s %s %g", name(s).c_str(), s == EP ? ">" : ">=", v));
    for (auto [s, v] : ask.high.v) rules.push_back(fmt("%s <= %g", name(s).c_str(), v));
    if (ask.atlantean()) rules.push_back(fmt("insanity %s<= %d", ask.warded ? "after warding " : "", ask.insanity));
    if (ask.drawback) rules.push_back(std::isinf(ask.drawback) ? "any drawback" : fmt("drawback <= %g", ask.drawback));
    if (ask.shields) rules.push_back("shields allowed");
    if (ask.class_gear) rules.push_back("class gear allowed");
    auto mine = [&](const char* label, const std::optional<std::vector<int>>& v, const std::vector<Named>& known) {
        if (!v) return;
        std::vector<std::string> n; for (int k : *v) n.push_back(known[k].id);
        rules.push_back(std::string(label) + ": " + (n.empty() ? "none" : joined(n, ", ")));
    };
    mine("magic", ask.magics, eng.magics); mine("style", ask.styles, eng.styles);
    if (ask.tier < 5) rules.push_back("jewels up to " + eng.tiers[ask.tier]);
    for (auto& ids : ask.force) rules.push_back("must use " + called(*std::min_element(ids.begin(), ids.end(), [&](int a, int b) { return eng.items[a].share < eng.items[b].share; })));
    std::printf("Goal: most %s, player level %d\nRules: %s\n", goal.c_str(), eng.level, rules.empty() ? "none" : joined(rules, ", ").c_str());
    if (!ask.ban.empty()) {
        std::set<std::string> names; for (int i : ask.ban) names.insert(called(i));
        std::vector<std::string> some(names.begin(), names.end());
        size_t more = some.size() > 8 ? some.size() - 8 : 0;
        if (more) some.resize(8);
        std::printf("Banned: %s%s\n", joined(some, ", ").c_str(), more ? fmt(" and %zu more", more).c_str() : "");
    }
    return goal;
}

/// Writes certificates to a file, one after the other, and says so.
static void save(const std::string& file, const std::vector<Certificate>& all) {
    long cases = 0, prices = 0; std::string text;
    for (auto& c : all) {
        if (c.text.empty()) { std::printf("\nNo certificate: %s\n", c.problem.c_str()); return; }
        text += c.text; cases += c.cases; prices += c.prices;
    }
    if (std::ofstream out(file, std::ios::binary); !(out << text)) die("Can't write %s", file.c_str());
    std::printf("\nCertificate: %s (%ld cases, %ld sets of prices, %.0f KB)\n", file.c_str(), cases, prices, double(text.size()) / 1000);
}

/// The seconds from now to `end`, or 0 if it has passed.
static double left(Clock::time_point end) { return std::max(0.0, std::chrono::duration<double>(end - Clock::now()).count()); }

/// Works out many ceilings at once, one per thread. As text, because one that ran out of time has to say so.
/// All of them have to be done by `end`, so each gets a fair share of the time that is left when it starts.
/// `proofs`: also proves them. Then they are rounded up, because a proof is about the number that is shown.
static std::vector<std::string> ceilings(const Engine& eng, const std::vector<Ask>& asks, int threads, Clock::time_point end, const std::string& before, std::vector<Certificate>* proofs = nullptr) {
    std::vector<std::string> out(asks.size());
    if (proofs) proofs->resize(asks.size());
    std::atomic<size_t> next{0};
    auto work = [&] { for (size_t k; (k = next++) < asks.size();) {
        const auto due = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(left(end) * std::min(1.0, double(threads) / double(asks.size() - k))));
        bool late = false; auto top = ceiling(eng, asks[k], 1, left(due), &late);
        if (proofs) {
            Certifier c(eng, asks[k], left(due), 1);
            if (top) *top = std::ceil(*top * 100 - 1e-6) / 100;
            (*proofs)[k] = top ? c.at_most(Frac::make(std::llround(*top * 100), 100)) : c.impossible();
        }
        out[k] = !top ? "impossible" : fmt(late ? "%s%.2f (or less, the time ran out)" : "%s%.2f", before.c_str(), *top);
    } };
    std::vector<std::thread> pool;
    for (int t = 1; t < std::min(threads, int(asks.size())); t++) pool.emplace_back(work);
    work();
    for (auto& t : pool) t.join();
    return out;
}

int main(int argc, char** argv) {
    auto began = Clock::now();
    Args args = read_args(argc, argv);
    if (args.has("help")) { std::fputs(HELP, stdout); return 0; }
    int level = args.has("level") ? whole(args.one("level"), "level") : 175;
    int threads = args.has("threads") ? std::max(1, whole(args.one("threads"), "threads")) : std::max(1u, std::thread::hardware_concurrency());
    double seconds = 600;
    if (args.has("time") && !number(args.one("time"), seconds)) die("--time: expected a number of seconds");
    std::string blob = args.has("data") ? read_file(args.one("data")) : download(args.has("refresh"));
    if (args.has("verify")) {
        if (!verify(blob, args.one("verify"))) die("The stat math does NOT match the site.");
        return 0;
    }
    Engine eng(blob, level);
    if (level < 1 || level > eng.max_level) die("--level must be from 1 to %d", eng.max_level);
    Ask ask = read_ask(eng, args);
    std::printf("AO Gear data %s, %zu items\n", eng.version.c_str(), eng.items.size());
    std::string goal = describe(eng, ask);
    const auto end = Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(seconds));   // one limit for everything below
    auto finish = [&] {
        if (args.has("stats"))
            std::printf("\n%.1f ms | full scans %ld, linear programs %ld, branches %ld, sets of pieces %ld, jewel steps %ld, unsure %ld, ways to fill %ld, scored %ld, refused %ld, accepted %ld\n",
                        std::chrono::duration<double, std::milli>(Clock::now() - began).count(), stats.scans.load(), stats.lps.load(), stats.nodes.load(), stats.leaves.load(),
                        stats.steps.load(), stats.unsure.load(), stats.fills.load(), stats.tries.load(), stats.refused.load(), stats.accepted.load());
        return 0;
    };

    if (args.has("curve")) {
        const double* ep = ask.low.find(EP);
        if (!ep) die("--curve needs an EP minimum");
        std::vector<Ask> asks; std::vector<int> at;
        for (int v = int(*ep) - 40; v < int(*ep) + 60; v += 5) { asks.push_back(ask); asks.back().low.set(EP, v); at.push_back(v); }
        std::vector<Certificate> proofs;
        auto tops = ceilings(eng, asks, threads, end, goal + " up to ", args.has("certificate") ? &proofs : nullptr);
        for (size_t k = 0; k < at.size(); k++) std::printf("  EP %d: %s\n", at[k], tops[k].c_str());
        if (args.has("certificate")) save(args.one("certificate"), proofs);
        return finish();
    }
    auto certify = [&](const Answer& ans) {
        Certifier c(eng, ask, left(end), threads); Certificate none; none.problem = "the answer is not proven";
        save(args.one("certificate"), {!ans.proven ? none : ans.found ? c.best(ans.build) : c.impossible()});
    };
    std::printf("Searching...\n"); std::fflush(stdout);
    Answer ans = best_build(eng, ask, left(end), threads, [](const std::string& s) { std::puts(s.c_str()); std::fflush(stdout); });
    if (!ans.found) {
        if (ans.proven) std::printf("\nNo build can meet these rules (proven).\n");
        else std::printf("\nRan out of time before finding a build, so there may still be one (goal at most %.2f). Try a higher --time.\n", ans.bound);
        if (args.has("certificate")) certify(ans);
        return finish();
    }
    auto wrong = check(eng, ask, ans.build);
    if (!wrong.empty()) die("Bug: the build breaks its own rules (%s)", joined(wrong, ", ").c_str());
    std::printf("\nBEST BUILD (%s)\n", ans.proven ? "proven, nothing beats it" : fmt("best found, not proven: at most %.2f is possible", ans.bound).c_str());
    show(eng, ask, ans.build);
    if (ask.goal.size() > 1 || (ask.goal[0].first == EP && ask.goal[0].second.n != ask.goal[0].second.d)) std::printf("  Goal: %g\n", ans.goal);
    if (ans.proven && !ans.tie_proven) std::printf("  Note: not every tie was checked, so a build with the same %s could still have more EP.\n", goal.c_str());
    if (ask.class_gear) {
        bool less = false; Units u = goal_units(eng, ask);
        for (int s = 0; s < WAR; s++) less |= u.k[s] < 0 || ask.high.find(s) || ask.high.find(EP);
        if (less) std::printf("  Note: assumes Spirit gear at full strength. Under a maximum, spending fewer points could do better.\n");
    }
    if (args.has("certificate")) { certify(ans); return finish(); }
    if (ask.atlantean()) return finish();

    std::vector<std::string> labels = {"all rules"}; std::vector<Ask> asks = {ask};
    auto test = [&](std::string label, auto change) { labels.push_back(std::move(label)); asks.push_back(ask); change(asks.back()); };
    for (auto& r : ask.low.v) test(fmt("no %s rule", r.first == EP ? "EP" : STATS[r.first]), [&](Ask& a) { a.low.erase(r.first); });
    for (auto& r : ask.high.v) test(fmt("no %s maximum", r.first == EP ? "EP" : STATS[r.first]), [&](Ask& a) { a.high.erase(r.first); });
    if (!ask.shields) test("shields allowed", [](Ask& a) { a.shields = true; });
    if (!ask.class_gear) test("class / Arcanium gear allowed", [](Ask& a) { a.class_gear = true; });
    if (ask.drawback == 0) test("drawback allowed", [](Ask& a) { a.drawback = INF; });
    auto tops = ceilings(eng, asks, threads, end, goal + " ");
    std::printf("\nDROP ONE RULE (ceiling before the site's per-slot rounding)\n");
    for (size_t k = 0; k < asks.size(); k++) std::printf("  %s: %s\n", labels[k].c_str(), tops[k].c_str());
    return finish();
}
