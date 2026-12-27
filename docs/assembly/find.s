# What g++ makes of `find`, the function that looks for the last accessory: search.hpp, lines 2059 to 2092.
# 511 instructions, 2542 bytes. Made by docs/assembly/listing.py. Compiler: g++ (GCC) 16.2.1 20260810
# g++ -O3 -march=native -mprefer-vector-width=512 -fno-math-errno -fno-trapping-math -std=c++23 -ffp-contract=off -Wall -Wextra -Wno-psabi -o ao_solver ao_solver.cpp -lz -pthread
# AT&T syntax: the last operand is the destination. zmm: 16 floats, 16 int or 512 bits. k0 to k7: one bit per number.

# 2059: auto find = [&](F16 want, int from) -> int {
    push %rbp
    mov %rdi,%rcx
    vmovaps %zmm0,%zmm2
    mov %rsp,%rbp
    push %r15
    push %r14
    push %r13
    push %r12
    push %rbx
    and $0xffffffffffffffc0,%rsp
    sub $0x280,%rsp
    mov %esi,0x114(%rsp)

# 2060: if ((++wk.beats & 0xfff) == 0 && out_of_time()) return n;
    mov %fs:0x28,%rdx
    mov %rdx,0x278(%rsp)
    mov (%rdi),%rdx
    mov 0xaa8(%rdx),%rax
    inc %rax
    mov %rax,0xaa8(%rdx)
    test $0xfff,%eax
    je .L36
.L1:

# 2061: if (below(sixteen(most_), want)) return n;
    mov 0x18(%rcx),%rax
    vmovaps (%rax),%zmm0
    vcmplt_oqps %zmm2,%zmm0,%k0
    kortestw %k0,%k0
    jne .L37

# 2062: const F16 lo = sixteen(from_), step = sixteen(step_), top = F16{} + float(LEVELS - 1);
    mov 0x20(%rcx),%rax

# 2064: x = x > F16{} ? x : F16{}; x = x < top ? x : top;
    vxorps %xmm1,%xmm1,%xmm1

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    mov 0x38(%rcx),%r12
    vpxor %xmm4,%xmm4,%xmm4
    mov 0x40(%rcx),%r15
    lea 0x1f0(%rsp),%r9
    vmovaps %xmm4,%xmm3

# 2062: const F16 lo = sixteen(from_), step = sixteen(step_), top = F16{} + float(LEVELS - 1);
    vmovaps (%rax),%zmm5
    mov 0x28(%rcx),%rax

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    mov %r12,0x138(%rsp)
    mov %r9,%r11
    mov (%r12),%rbx
    mov %r15,0x80(%rsp)
    mov %r15,%r13

# 2063: F16 x = (want - lo) * sixteen(per_);
    vsubps %zmm5,%zmm2,%zmm0

# 2062: const F16 lo = sixteen(from_), step = sixteen(step_), top = F16{} + float(LEVELS - 1);
    vmovaps (%rax),%zmm6

# 2063: F16 x = (want - lo) * sixteen(per_);
    mov 0x30(%rcx),%rax

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    mov %r9,0x40(%rsp)
    mov 0x80(%rbx),%rsi
    mov %rcx,%r9

# 2063: F16 x = (want - lo) * sixteen(per_);
    vmulps (%rax),%zmm0,%zmm0

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    mov 0x8(%r12),%rax
    mov %rsi,0x18(%rsp)
    mov %rsi,%rcx
    movslq (%rax),%r14
    mov %rax,0x20(%rsp)
    mov %r14d,0xc0(%rsp)
    lea 0x0(,%r14,8),%r10d

# 2064: x = x > F16{} ? x : F16{}; x = x < top ? x : top;
    vmaxps %zmm1,%zmm0,%zmm0

# 2065: I16 level = __builtin_convertvector(x, I16);
    vbroadcastss 0x918cb(%rip),%zmm1
    vminps %zmm1,%zmm0,%zmm0
    vcvttps2dq %zmm0,%zmm0

# 2066: level = lo + __builtin_convertvector(level, F16) * step <= want ? level : level - 1;             // the division can be off by one
    vcvtdq2ps %zmm0,%zmm1
    vmulps %zmm6,%zmm1,%zmm1
    vaddps %zmm5,%zmm1,%zmm1
    vcmpnleps %zmm2,%zmm1,%k1
    vpxor %xmm1,%xmm1,%xmm1
    vpternlogd $0xff,%zmm1,%zmm1,%zmm1
    vpsrld $0x1f,%zmm1,%zmm1
    vpsubd %zmm1,%zmm0,%zmm0{%k1}

# 2067: level = level > 0 && lo + __builtin_convertvector(level, F16) * step <= want ? level : I16{};    // 0: anything goes
    vcvtdq2ps %zmm0,%zmm1
    vmulps %zmm6,%zmm1,%zmm1
    vpcmpnled %zmm4,%zmm0,%k1

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    vmovss 0x9186f(%rip),%xmm4

# 2067: level = level > 0 && lo + __builtin_convertvector(level, F16) * step <= want ? level : I16{};    // 0: anything goes
    vaddps %zmm5,%zmm1,%zmm1
    vcmpleps %zmm2,%zmm1,%k1{%k1}
    vmovdqa32 %zmm0,%zmm1{%k1}{z}
    vmovdqa32 %zmm1,0x140(%rsp)

# 2068: const u64* row[P]; for (int q = 0; q < 8; q++) row[q] = row_of(turn[q], level[turn[q]]);
    nopl 0x0(%rax)
.L2:
    movslq 0x0(%r13),%rdx
    mov 0x140(%rsp,%rdx,4),%esi
    mov %rdx,%rax
    shl $0x6,%eax
    add %esi,%eax
    cltq
    mov %rax,%r15
    imul %r14,%r15
    shl $0x6,%r15
    add %rcx,%r15
    cmpb $0x0,0x98(%rbx,%rax,1)
    jne .L10
    movb $0x1,0x98(%rbx,%rax,1)
    vmovaps %xmm4,%xmm0
    test %esi,%esi
    je .L3
    mov 0x138(%rsp),%rdi
    vcvtsi2ss %esi,%xmm3,%xmm0
    mov 0x18(%rdi),%rax
    vmulss (%rax,%rdx,4),%xmm0,%xmm0
    mov 0x10(%rdi),%rax
    vaddss (%rax,%rdx,4),%xmm0,%xmm0
.L3:
    mov 0xc0(%rsp),%esi
    test %esi,%esi
    jle .L10
    mov 0x138(%rsp),%rsi
    vbroadcastss %xmm0,%zmm0
    mov 0x28(%rsi),%rax
    mov (%rax),%edi
    mov 0x20(%rsi),%rax
    xor %esi,%esi
    imul (%rax),%rdx
    mov 0xae8(%rbx),%rax
    lea (%rax,%rdx,4),%r8
    xor %eax,%eax
    jmp .L6
    nopl 0x0(%rax,%rax,1)
.L4:
    vmovaps 0xc0(%r8),%zmm5
    vcmpnlt_uqps %zmm0,%zmm5,%k0
    kmovq %k0,%r12
    shl $0x30,%r12
    or %r12,%rdx
    mov %rdx,(%r15,%rsi,8)
    inc %rsi
    cmp %esi,%r10d
    jle .L10
.L5:
    add $0x40,%eax
    add $0x100,%r8
.L6:
    xor %edx,%edx
    cmp %eax,%edi
    jle .L7
    vmovaps (%r8),%zmm5
    vcmpnlt_uqps %zmm0,%zmm5,%k0
    kmovw %k0,%edx
.L7:
    lea 0x10(%rax),%r12d
    cmp %r12d,%edi
    jle .L8
    vmovaps 0x40(%r8),%zmm5
    vcmpnlt_uqps %zmm0,%zmm5,%k0
    kmovw %k0,%r12d
    shl $0x10,%r12
    or %r12,%rdx
.L8:
    lea 0x20(%rax),%r12d
    cmp %r12d,%edi
    jle .L9
    vmovaps 0x80(%r8),%zmm6
    vcmpnlt_uqps %zmm0,%zmm6,%k0
    kmovw %k0,%r12d
    shl $0x20,%r12
    or %r12,%rdx
.L9:
    lea 0x30(%rax),%r12d
    cmp %r12d,%edi
    jg .L4
    mov %rdx,(%r15,%rsi,8)
    inc %rsi
    cmp %esi,%r10d
    jg .L5
.L10:
    mov %r15,(%r11)
    lea 0x230(%rsp),%rax
    add $0x8,%r11
    add $0x4,%r13
    cmp %rax,%r11
    jne .L2

# 2071: const int end = (wk.ends[level[0]] + 511) / 512;
    mov %r9,%rcx
    vmovd %xmm1,%eax

# 2072: if (wk.beats % 64 == 0 && from / 512 < end) {   // now and then, look which lanes rule out the most
    mov 0x114(%rsp),%edi

# 2071: const int end = (wk.ends[level[0]] + 511) / 512;
    mov 0x138(%rsp),%r12
    mov (%rcx),%rsi
    cltq
    mov 0x80(%rsp),%r15
    mov 0x40(%rsp),%r9
    mov 0x498(%rsi,%rax,4),%eax
    mov %rsi,0x8(%rsp)
    lea 0x3fe(%rax),%edx
    add $0x1ff,%eax
    cmovs %edx,%eax
    sar $0x9,%eax

# 2072: if (wk.beats % 64 == 0 && from / 512 < end) {   // now and then, look which lanes rule out the most
    test %edi,%edi

# 2071: const int end = (wk.ends[level[0]] + 511) / 512;
    mov %eax,0x11c(%rsp)
    mov %eax,%edx

# 2072: if (wk.beats % 64 == 0 && from / 512 < end) {   // now and then, look which lanes rule out the most
    lea 0x1ff(%rdi),%eax
    cmovns %edi,%eax
    sar $0x9,%eax
    mov %eax,0x118(%rsp)
    testb $0x3f,0xaa8(%rsi)
    je .L14

# 2078: for (int lot = from / 512; lot < end; lot++) {
    cmp %eax,0x11c(%rsp)
    jle .L38
    movslq 0x118(%rsp),%r13
.L11:

# 2079: U8 in = part(0, lot); for (int q = 1; q < 8; q++) in &= part(q, lot);
    mov 0x1f0(%rsp),%rax
    mov 0x1f8(%rsp),%r9

# 2081: for (; rows < P; rows++) row[rows] = row_of(turn[rows], level[turn[rows]]);
    mov %r12,0x138(%rsp)
    mov 0x10(%rcx),%rdi

# 2079: U8 in = part(0, lot); for (int q = 1; q < 8; q++) in &= part(q, lot);
    mov 0x210(%rsp),%r11

# 2081: for (; rows < P; rows++) row[rows] = row_of(turn[rows], level[turn[rows]]);
    mov %rcx,(%rsp)

# 2079: U8 in = part(0, lot); for (int q = 1; q < 8; q++) in &= part(q, lot);
    mov 0x208(%rsp),%r10
    mov 0x218(%rsp),%r8
    mov %rax,0x80(%rsp)
    mov 0x200(%rsp),%rax

# 2081: for (; rows < P; rows++) row[rows] = row_of(turn[rows], level[turn[rows]]);
    mov 0x118(%rsp),%edx
    mov %rdi,0x10(%rsp)
    mov %r11,%rsi
    vmovss 0x9160c(%rip),%xmm5
    mov %r9,%rdi
    mov $0x8,%r9d

# 2079: U8 in = part(0, lot); for (int q = 1; q < 8; q++) in &= part(q, lot);
    mov %rax,0x40(%rsp)
    mov 0x220(%rsp),%rax
    mov %rax,0x120(%rsp)
    mov 0x228(%rsp),%rax
    mov %rax,0x130(%rsp)
    mov %r13,%rax
    shl $0x6,%rax
.L12:
    vmovdqa64 (%rsi,%rax,1),%zmm0
    mov 0x80(%rsp),%rcx
    vmovdqa64 (%rdi,%rax,1),%zmm1
    vmovdqa64 (%r8,%rax,1),%zmm4
    vpternlogq $0x80,(%rcx,%rax,1),%zmm0,%zmm1
    mov 0x40(%rsp),%rcx
    vmovdqa64 (%r10,%rax,1),%zmm0
    vpternlogq $0x80,(%rcx,%rax,1),%zmm4,%zmm0
    mov 0x130(%rsp),%rcx
    vpandq (%rcx,%rax,1),%zmm0,%zmm0
    mov 0x120(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm0,%zmm1

# 2080: if (!any(in)) continue;
    lea 0x1(%rdx),%ecx
    vptestmq %zmm1,%zmm1,%k0
    kortestb %k0,%k0
    jne .L16
.L13:

# 2078: for (int lot = from / 512; lot < end; lot++) {
    mov %ecx,%edx
    add $0x40,%rax
    cmp %ecx,0x11c(%rsp)
    jne .L12
    jmp .L39
.L14:

# 2072: if (wk.beats % 64 == 0 && from / 512 < end) {   // now and then, look which lanes rule out the most
    cmp %eax,%edx
    jle .L38

# 2073: U8 in = part(0, from / 512); int q = 1;
    movslq 0x118(%rsp),%r13
    mov %r12,%rdi
    mov $0x1,%r14d
    mov %rbx,%r12
    mov %r9,%rbx
    mov %r13,%rax
    shl $0x6,%rax
    mov %rax,%rsi
    mov %rax,0x138(%rsp)
    mov 0x1f0(%rsp),%rax
    vmovdqa64 (%rax,%rsi,1),%zmm0
.L15:

# 2074: while (q < P && any(in)) { if (q >= 8) row[q] = row_of(turn[q], level[turn[q]]); in &= part(q++, from / 512); }
    vptestmq %zmm0,%zmm0,%k0
    kortestb %k0,%k0
    je .L42
    cmp $0x7,%r14
    jbe .L40
    movslq (%r15,%r14,4),%rax
    mov %rcx,0x130(%rsp)
    mov %rdi,0xc0(%rsp)
    mov 0x140(%rsp,%rax,4),%edx
    vmovaps %xmm3,0x120(%rsp)
    mov %rax,%rsi
    vmovaps %zmm2,0x40(%rsp)
    vmovdqa64 %zmm0,0x80(%rsp)
    vzeroupper
    call Search::accessories(Search::Node&, Search::Worker&, Bound const&, std::vector<std::pair<double, int>, std::allocator<std::pair<double, int> > > const&)::{lambda(int, int)#3}::operator()(int, int) const
    inc %r14
    mov 0x138(%rsp),%rsi
    vmovdqa64 0x80(%rsp),%zmm0
    cmp $0x10,%r14
    mov 0xc0(%rsp),%rdi
    vmovaps 0x40(%rsp),%zmm2
    mov %rax,0x8(%rbx)
    vpandq (%rax,%rsi,1),%zmm0,%zmm0
    vmovaps 0x120(%rsp),%xmm3
    mov 0x130(%rsp),%rcx
    je .L44
    add $0x8,%rbx
    jmp .L15
.L16:

# 2081: for (; rows < P; rows++) row[rows] = row_of(turn[rows], level[turn[rows]]);
    cmp $0x10,%r9d
    je .L26
    mov 0x20(%rsp),%rcx
    mov %edx,0x108(%rsp)
    mov %rax,%r9
    mov $0x8,%r11d
    mov %rdi,0x100(%rsp)
    mov 0x18(%rsp),%rax
    movslq (%rcx),%r14
    mov %r10,0x38(%rsp)
    mov %rsi,0x30(%rsp)
    mov %r14d,0xc0(%rsp)
    lea 0x0(,%r14,8),%r13d
    mov %r8,0x28(%rsp)
    nopl 0x0(%rax)
.L17:
    movslq (%r15,%r11,4),%rcx
    mov 0x140(%rsp,%rcx,4),%esi
    mov %rcx,%rdx
    shl $0x6,%edx
    add %esi,%edx
    movslq %edx,%rdx
    mov %rdx,%r10
    imul %r14,%r10
    shl $0x6,%r10
    add %rax,%r10
    cmpb $0x0,0x98(%rbx,%rdx,1)
    jne .L25
    movb $0x1,0x98(%rbx,%rdx,1)
    vmovaps %xmm5,%xmm0
    test %esi,%esi
    je .L18
    mov 0x138(%rsp),%rdi
    vcvtsi2ss %esi,%xmm3,%xmm0
    mov 0x18(%rdi),%rdx
    vmulss (%rdx,%rcx,4),%xmm0,%xmm0
    mov 0x10(%rdi),%rdx
    vaddss (%rdx,%rcx,4),%xmm0,%xmm0
.L18:
    mov 0xc0(%rsp),%edx
    test %edx,%edx
    jle .L25
    mov 0x138(%rsp),%rsi
    vbroadcastss %xmm0,%zmm0
    mov 0x28(%rsi),%rdx
    mov (%rdx),%edi
    mov 0x20(%rsi),%rdx
    xor %esi,%esi
    imul (%rdx),%rcx
    mov 0xae8(%rbx),%rdx
    lea (%rdx,%rcx,4),%r8
    xor %edx,%edx
    jmp .L21
    nopl 0x0(%rax)
.L19:
    vmovaps 0xc0(%r8),%zmm7
    vcmpnlt_uqps %zmm0,%zmm7,%k0
    kmovq %k0,%r12
    shl $0x30,%r12
    or %r12,%rcx
    mov %rcx,(%r10,%rsi,8)
    inc %rsi
    cmp %esi,%r13d
    jle .L25
.L20:
    add $0x40,%edx
    add $0x100,%r8
.L21:
    xor %ecx,%ecx
    cmp %edx,%edi
    jle .L22
    vmovaps (%r8),%zmm7
    vcmpnlt_uqps %zmm0,%zmm7,%k0
    kmovw %k0,%ecx
.L22:
    lea 0x10(%rdx),%r12d
    cmp %r12d,%edi
    jle .L23
    vmovaps 0x40(%r8),%zmm6
    vcmpnlt_uqps %zmm0,%zmm6,%k0
    kmovw %k0,%r12d
    shl $0x10,%r12
    or %r12,%rcx
.L23:
    lea 0x20(%rdx),%r12d
    cmp %r12d,%edi
    jle .L24
    vmovaps 0x80(%r8),%zmm4
    vcmpnlt_uqps %zmm0,%zmm4,%k0
    kmovw %k0,%r12d
    shl $0x20,%r12
    or %r12,%rcx
.L24:
    lea 0x30(%rdx),%r12d
    cmp %r12d,%edi
    jg .L19
    mov %rcx,(%r10,%rsi,8)
    inc %rsi
    cmp %esi,%r13d
    jg .L20
.L25:
    mov %r10,0x1f0(%rsp,%r11,8)
    inc %r11
    cmp $0x10,%r11
    jne .L17
    mov 0x108(%rsp),%edx
    mov 0x100(%rsp),%rdi
    mov %r9,%rax
    mov 0x38(%rsp),%r10
    mov 0x30(%rsp),%rsi
    mov 0x28(%rsp),%r8
.L26:

# 2082: for (int q = 8; q < P; q++) in &= part(q, lot);
    mov 0x238(%rsp),%rcx
    vmovdqa64 (%rcx,%rax,1),%zmm4
    mov 0x250(%rsp),%rcx
    vmovdqa64 (%rcx,%rax,1),%zmm0
    mov 0x230(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm0,%zmm4
    mov 0x260(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm1,%zmm4
    mov 0x248(%rsp),%rcx
    vmovdqa64 (%rcx,%rax,1),%zmm0
    mov 0x258(%rsp),%rcx
    vmovdqa64 (%rcx,%rax,1),%zmm1
    mov 0x240(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm1,%zmm0
    mov 0x268(%rsp),%rcx
    vpternlogq $0x80,(%rcx,%rax,1),%zmm4,%zmm0
    lea 0x1(%rdx),%ecx

# 2083: if (!any(in)) continue;
    vptestmq %zmm0,%zmm0,%k0

# 2082: for (int q = 8; q < P; q++) in &= part(q, lot);
    vmovdqa64 %zmm0,0x180(%rsp)

# 2083: if (!any(in)) continue;
    kortestb %k0,%k0
    jne .L28
.L27:

# 2084: for (int w = lot == from / 512 ? from % 512 / 64 : 0; w < 8; w++) {
    mov $0x10,%r9d
    jmp .L13
.L28:
    xor %ecx,%ecx
    cmp 0x118(%rsp),%edx
    je .L41
.L29:

# 2088: if (const int k = at + std::countr_zero(left); k < n && enough(sixteen(&wk.V[size_t(k) * P]), want)) return k;
    mov (%rsp),%r9
    mov 0x48(%r9),%r9
    mov %r9,0xc0(%rsp)
    movslq %ecx,%r9
    lea (%rcx,%rdx,8),%ecx
    shl $0x6,%ecx
    lea 0x180(%rsp,%r9,8),%r11
    mov %ecx,%r14d
.L30:

# 2086: if (at < from) left &= ~u64(0) << (from - at);
    mov 0x114(%rsp),%r13d

# 2085: u64 left = in[w]; const int at = lot * 512 + w * 64;
    mov (%r11),%rcx

# 2086: if (at < from) left &= ~u64(0) << (from - at);
    mov $0xffffffffffffffff,%r12
    mov %r13d,%r9d
    sub %r14d,%r9d
    shlx %r9,%r12,%r9
    and %rcx,%r9
    cmp %r14d,%r13d
    cmovg %r9,%rcx

# 2087: for (; left; left &= left - 1)
    test %rcx,%rcx
    je .L35

# 2088: if (const int k = at + std::countr_zero(left); k < n && enough(sixteen(&wk.V[size_t(k) * P]), want)) return k;
    mov 0x10(%rsp),%r9
    mov %rax,0x108(%rsp)
    mov (%r9),%r13d
.L31:
    tzcnt %rcx,%r9
    add %r14d,%r9d
    cmp %r9d,%r13d
    jle .L34
    mov 0x8(%rsp),%rax
    movslq %r9d,%r12
    shl $0x6,%r12
    add 0xad0(%rax),%r12
    vmovaps (%r12),%zmm7
    vcmplt_oqps %zmm2,%zmm7,%k0
    kortestd %k0,%k0
    jne .L33
    mov %r9d,%esi
.L32:

# 2092: };
    mov 0x278(%rsp),%rax
    sub %fs:0x28,%rax
    jne .L45
    lea -0x28(%rbp),%rsp
    mov %esi,%eax
    pop %rbx
    pop %r12
    pop %r13
    pop %r14
    pop %r15
    pop %rbp
    ret
.L33:

# 2088: if (const int k = at + std::countr_zero(left); k < n && enough(sixteen(&wk.V[size_t(k) * P]), want)) return k;
    mov 0xc0(%rsp),%rax
    mov (%rax),%r12
    kmovd %k0,%eax
    tzcnt %eax,%r9d
    mov 0x2480(%r12),%rax
    mov %rax,0x2400(%r12,%r9,8)
.L34:

# 2087: for (; left; left &= left - 1)
    blsr %rcx,%rcx
    jne .L31
    mov 0x108(%rsp),%rax
.L35:

# 2084: for (int w = lot == from / 512 ? from % 512 / 64 : 0; w < 8; w++) {
    lea 0x1(%rdx),%ecx
    add $0x40,%r14d
    add $0x8,%r11
    mov %ecx,%r9d
    shl $0x9,%r9d
    cmp %r9d,%r14d
    jne .L30
    jmp .L27
    nopw 0x0(%rax,%rax,1)
.L36:

# 2060: if ((++wk.beats & 0xfff) == 0 && out_of_time()) return n;
    mov %rcx,0x138(%rsp)
    mov 0x8(%rdi),%rdi
    vmovaps %zmm0,0xc0(%rsp)
    vzeroupper
    call Search::out_of_time()
    mov 0x138(%rsp),%rcx
    vmovaps 0xc0(%rsp),%zmm2
    test %al,%al
    je .L1
.L37:

# 2061: if (below(sixteen(most_), want)) return n;
    mov 0x10(%rcx),%rax
    mov (%rax),%esi
    jmp .L32
.L38:
    mov 0x10(%rcx),%rax
    mov %rax,0x10(%rsp)
.L39:

# 2091: return n;
    mov 0x10(%rsp),%rax
    mov (%rax),%esi
    jmp .L32
.L40:

# 2074: while (q < P && any(in)) { if (q >= 8) row[q] = row_of(turn[q], level[turn[q]]); in &= part(q++, from / 512); }
    mov 0x8(%rbx),%rax
    mov 0x138(%rsp),%rsi
    inc %r14
    add $0x8,%rbx
    vpandq (%rax,%rsi,1),%zmm0,%zmm0
    jmp .L15
.L41:

# 2084: for (int w = lot == from / 512 ? from % 512 / 64 : 0; w < 8; w++) {
    mov 0x114(%rsp),%ecx
    mov %ecx,%r9d
    sar $0x1f,%r9d
    shr $0x17,%r9d
    add %r9d,%ecx
    and $0x1ff,%ecx
    sub %r9d,%ecx
    lea 0x3f(%rcx),%r9d
    cmovs %r9d,%ecx
    sar $0x6,%ecx
    jmp .L29
.L42:
    mov %r12,%rbx
    mov %rdi,%r12
.L43:

# 2075: if (!any(in)) wk.hits[turn[q - 1]]++;
    lea -0x1(%r14),%eax
    mov 0x8(%rsp),%rsi
    movslq (%r15,%rax,4),%rax
    incl 0x598(%rsi,%rax,4)
    jmp .L11
.L44:
    vptestmq %zmm0,%zmm0,%k0
    mov %r12,%rbx
    mov %rdi,%r12
    kortestb %k0,%k0
    jne .L11
    mov $0x10,%r14d
    jmp .L43
.L45:

# 2092: };
    vzeroupper
    call __stack_chk_fail@plt
