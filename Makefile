# make            build ./ao_solver for this computer
# make proof      build the checker for --certificate, with Lean checking the proof about it. Needs elan, the installer of Lean
# make test       run 19 searches with known answers, then 30 seconds of random problems against brute force and 10 of the swap rule
CXX ?= g++
CXXFLAGS ?= -O3 -march=native -mprefer-vector-width=512 -fno-math-errno -fno-trapping-math
# -ffp-contract=off: the stat math has to round exactly like the site's, so the compiler may not merge steps
override CXXFLAGS += -std=c++23 -ffp-contract=off -Wall -Wextra -Wno-psabi
HEADERS = search.hpp engine.hpp verify.hpp certificate.hpp
# the site's data file. Left out, the solver downloads it to ao_gear_equipment.bin
DATA ?=

ao_solver: ao_solver.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -o $@ $< -lz -pthread

tests/fuzz: tests/fuzz.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -o $@ $< -lz -pthread

tests/swaps: tests/swaps.cpp $(HEADERS)
	$(CXX) $(CXXFLAGS) -o $@ $< -lz -pthread

proof:
	cd proof && lake build

test: ao_solver tests/fuzz tests/swaps
	python3 tests/searches.py $(if $(DATA),--data $(DATA))
	./tests/fuzz $(or $(DATA),ao_gear_equipment.bin) 1 1000000 $$(nproc) 0 30
	./tests/swaps $(or $(DATA),ao_gear_equipment.bin) 1 10

clean:
	rm -f ao_solver tests/fuzz tests/swaps

.PHONY: proof test clean
