# What g++ makes of `find`, the function that looks for the last accessory: search.hpp, lines 1637 to 1658.
# 405 instructions, 1900 bytes. Made by docs/assembly/listing.py. Compiler: g++ (GCC) 16.2.1 20260810
# g++ -O3 -march=native -mprefer-vector-width=512 -std=c++23 -ffp-contract=off -Wall -Wextra -Wno-psabi -o ao_solver ao_solver.cpp -lz -pthread
# AT&T syntax: the last operand is the destination. zmm: 16 floats or 8 doubles. k0 to k7: one bit per number.

# 1637: auto find = [&](const double* a, int from) -> int {
    push %rbp
    mov %rdi,%r8
    mov %rsp,%rbp
    push %r14
    push %r13
    push %r12
    push %rbx
    and $0xffffffffffffffc0,%rsp
    sub $0xc0,%rsp
    mov %fs:0x28,%r12
    mov %r12,0xb8(%rsp)
    mov %edx,%r12d

# 1638: if ((++wk.beats & 0xfff) == 0 && out_of_time()) return n;
    mov (%rdi),%rdx
    mov 0x310(%rdx),%rax
    inc %rax
    mov %rax,0x310(%rdx)
    test $0xfff,%eax
    jne .L1
    mov 0x8(%rdi),%rdi
    mov %rsi,0x30(%rsp)
    mov %r8,0x38(%rsp)
    call Search::out_of_time()
    mov 0x38(%rsp),%r8
    mov 0x30(%rsp),%rsi
    test %al,%al
    jne .L14
.L1:

# 1639: alignas(64) double lack[P]; alignas(64) float least[P]; const V8 bar = all(bar_now() - 1e-9);
    mov 0x8(%r8),%rax

# 1644: for (int g = from / 16 * 16;; g += 16, in = 0xffffu) {
    test %r12d,%r12d
    lea 0xf(%r12),%edx
    cmovns %r12d,%edx

# 1639: alignas(64) double lack[P]; alignas(64) float least[P]; const V8 bar = all(bar_now() - 1e-9);
    vmovq 0x1db8(%rax),%xmm0

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    mov 0x18(%r8),%r10

# 1644: for (int g = from / 16 * 16;; g += 16, in = 0xffffu) {
    mov %edx,%ecx
    and $0xfffffff0,%edx

# 1639: alignas(64) double lack[P]; alignas(64) float least[P]; const V8 bar = all(bar_now() - 1e-9);
    vsubsd 0x7f952(%rip),%xmm0,%xmm0

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    mov (%r10),%rax

# 1644: for (int g = from / 16 * 16;; g += 16, in = 0xffffu) {
    sar $0x4,%ecx

# 1639: alignas(64) double lack[P]; alignas(64) float least[P]; const V8 bar = all(bar_now() - 1e-9);
    vbroadcastsd %xmm0,%zmm0

# 1640: for (int p = 0; p < P; p += 8) store(lack + p, bar - load(a + p));
    vsubpd 0x40(%rsi),%zmm0,%zmm1
    vsubpd (%rsi),%zmm0,%zmm0

# 1641: floats_below(lack, least);
    vcvtpd2ps {rd-sae},%zmm0,%ymm0
    vmovaps %ymm0,0x40(%rsp)
    vcvtpd2ps {rd-sae},%zmm1,%ymm0
    vmovaps %ymm0,0x60(%rsp)

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    cmp %eax,%edx
    jge .L4

# 1642: const float *V16 = wk.V16.data(), *tops = wk.tops.data();
    mov (%r8),%rdx

# 1643: unsigned in = 0xffffu << from % 16 & 0xffffu;
    and $0xf,%r12d
    movslq %ecx,%rcx

# 1646: if (const unsigned low = below16(tops + g, least); !low) break;
    vmovaps 0x40(%rsp),%zmm2
    shl $0x4,%rcx

# 1642: const float *V16 = wk.V16.data(), *tops = wk.tops.data();
    mov 0xe8(%rdx),%r11
    mov 0x100(%rdx),%rbx

# 1643: unsigned in = 0xffffu << from % 16 & 0xffffu;
    mov $0xffff,%edx
    shlx %r12d,%edx,%r12d
    movzwl %r12w,%r12d
.L2:

# 1646: if (const unsigned low = below16(tops + g, least); !low) break;
    vmovaps (%rbx,%rcx,4),%zmm0
    mov %ecx,%r9d
    vcmplt_oqps %zmm2,%zmm0,%k0
    kortestw %k0,%k0
    je .L6

# 1647: else if (low & 1) return n;             // sorted by lane 0: the rest are no better
    kmovb %k0,%edi
    and $0x1,%edi
    jne .L4

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    lea 0x10(%rcx),%r9d
.L3:
    add $0x10,%rcx
    mov $0xffff,%r12d
    cmp %eax,%r9d
    jl .L2
.L4:

# 1648: if (g >= int(length)) return n;
    mov 0x10(%r8),%rax
    mov (%rax),%edx
    vzeroupper
    nopl 0x0(%rax)
.L5:

# 1658: };
    mov 0xb8(%rsp),%rax
    sub %fs:0x28,%rax
    jne .L36
    lea -0x20(%rbp),%rsp
    mov %edx,%eax
    pop %rbx
    pop %r12
    pop %r13
    pop %r14
    pop %rbp
    ret
    cs nopw 0x0(%rax,%rax,1)
.L6:

# 1650: const int p = order[q];
    mov 0x20(%r8),%rdi
    movslq (%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r13
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r13
    add %rcx,%r13
    vmovaps (%r11,%r13,4),%zmm4
    vcmplt_oqps %zmm0,%zmm4,%k1
    kmovd %k1,%r13d
    andn %r12d,%r13d,%r14d
    andn %r12d,%r13d,%r13d
    je .L12

# 1650: const int p = order[q];
    movslq 0x4(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm5
    vcmplt_oqps %zmm0,%zmm5,%k2
    kmovd %k2,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L20

# 1650: const int p = order[q];
    movslq 0x8(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm6
    vcmplt_oqps %zmm0,%zmm6,%k3
    kmovd %k3,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L9

# 1650: const int p = order[q];
    movslq 0xc(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm7
    vcmplt_oqps %zmm0,%zmm7,%k4
    kmovd %k4,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L15

# 1650: const int p = order[q];
    movslq 0x10(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm7
    vcmplt_oqps %zmm0,%zmm7,%k5
    kmovd %k5,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L16

# 1650: const int p = order[q];
    movslq 0x14(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm6
    vcmplt_oqps %zmm0,%zmm6,%k6
    kmovd %k6,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L17

# 1650: const int p = order[q];
    movslq 0x18(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm5
    vcmplt_oqps %zmm0,%zmm5,%k7
    kmovd %k7,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L22

# 1650: const int p = order[q];
    movslq 0x1c(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm4
    vcmplt_oqps %zmm0,%zmm4,%k7
    kmovd %k7,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L23

# 1650: const int p = order[q];
    movslq 0x20(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm7
    vcmplt_oqps %zmm0,%zmm7,%k6
    kmovd %k6,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L24

# 1650: const int p = order[q];
    movslq 0x24(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm6
    vcmplt_oqps %zmm0,%zmm6,%k5
    kmovd %k5,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L31

# 1650: const int p = order[q];
    movslq 0x28(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm5
    vcmplt_oqps %zmm0,%zmm5,%k4
    kmovd %k4,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L33

# 1650: const int p = order[q];
    movslq 0x2c(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm4
    vcmplt_oqps %zmm0,%zmm4,%k7
    kmovd %k7,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L25

# 1650: const int p = order[q];
    movslq 0x30(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm6
    vcmplt_oqps %zmm0,%zmm6,%k6
    kmovd %k6,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L26

# 1650: const int p = order[q];
    movslq 0x34(%rdi),%r13

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r13,%r12
    vbroadcastss 0x40(%rsp,%r13,4),%zmm0

# 1650: const int p = order[q];
    mov %r13,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm7
    vcmplt_oqps %zmm0,%zmm7,%k3
    kmovd %k3,%r12d
    andn %r14d,%r12d,%r13d
    andn %r14d,%r12d,%r12d
    je .L27

# 1650: const int p = order[q];
    movslq 0x38(%rdi),%r14

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov %r14,%r12
    vbroadcastss 0x40(%rsp,%r14,4),%zmm0

# 1650: const int p = order[q];
    mov %r14,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %rax,%r12
    add %rcx,%r12
    vmovaps (%r11,%r12,4),%zmm5
    vcmplt_oqps %zmm0,%zmm5,%k5
    kmovd %k5,%r12d
    andn %r13d,%r12d,%r14d
    andn %r13d,%r12d,%r12d
    je .L34

# 1650: const int p = order[q];
    movslq 0x3c(%rdi),%r12

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    imul %r12,%rax
    vbroadcastss 0x40(%rsp,%r12,4),%zmm0

# 1650: const int p = order[q];
    mov %r12,%rdx

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    add %rcx,%rax
    vmovaps (%r11,%rax,4),%zmm4
    vcmplt_oqps %zmm0,%zmm4,%k4
    kmovd %k4,%r12d
    andn %r14d,%r12d,%eax
    andn %r14d,%r12d,%r12d
    je .L35
    mov 0x10(%r8),%rdi
    mov %ecx,%r12d

# 1656: if (const int k = g + std::countr_zero(in); k < n && passes(L, a, &wk.V[size_t(k) * P], zero, bar_now())) return k;
    vxorpd %xmm3,%xmm3,%xmm3
    jmp .L8
    nopl (%rax)
.L7:

# 1655: for (; in; in &= in - 1)
    blsr %eax,%eax
    je .L28
.L8:

# 1656: if (const int k = g + std::countr_zero(in); k < n && passes(L, a, &wk.V[size_t(k) * P], zero, bar_now())) return k;
    tzcnt %eax,%edx
    add %r12d,%edx
    cmp %edx,(%rdi)
    jle .L7
    mov 0x8(%r8),%r13
    vmovq 0x1db8(%r13),%xmm1
    mov (%r8),%r13
    mov 0x370(%r13),%r14
    movslq %edx,%r13
    vbroadcastsd %xmm1,%zmm1
    shl $0x7,%r13
    vmovapd (%r14,%r13,1),%zmm0
    vaddpd (%rsi),%zmm0,%zmm0
    vaddpd %zmm3,%zmm0,%zmm0
    vcmplt_oqpd %zmm1,%zmm0,%k0
    kortestd %k0,%k0
    jne .L29
    vmovapd 0x40(%r14,%r13,1),%zmm0
    vaddpd 0x40(%rsi),%zmm0,%zmm0
    vaddpd %zmm3,%zmm0,%zmm0
    vcmplt_oqpd %zmm1,%zmm0,%k0
    kortestd %k0,%k0
    jne .L32
    vzeroupper
    jmp .L5
    xchg %ax,%ax
.L9:

# 1649: for (int q = 0; q < P; q++) {
    mov $0x2,%eax
    nopl (%rax)
.L10:

# 1652: for (int i = q; i > 0; i--) order[i] = order[i - 1];
    mov %eax,%r13d
    dec %eax
    neg %rax
    lea 0x0(,%r13,4),%r10
    shl $0x2,%rax
    lea (%r10,%rax,1),%r12
    lea -0x4(%rax,%r13,4),%rax
    add %rdi,%r12
    add %rdi,%rax
    cmp $0x20,%r10d
    jb .L18
    vmovdqu (%rax),%ymm1
    vmovdqu -0x20(%r10,%rax,1),%ymm0
    vmovdqu %ymm1,(%r12)
    vmovdqu %ymm0,-0x20(%r10,%r12,1)
.L11:

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    mov 0x18(%r8),%r10
    mov (%r10),%rax
.L12:

# 1653: order[0] = p; break;
    mov %edx,(%rdi)
.L13:

# 1644: for (int g = from / 16 * 16;; g += 16, in = 0xffffu) {
    add $0x10,%r9d

# 1657: }
    jmp .L3
    nopl 0x0(%rax,%rax,1)
.L14:

# 1638: if ((++wk.beats & 0xfff) == 0 && out_of_time()) return n;
    mov 0x10(%r8),%rax
    mov (%rax),%edx
    jmp .L5
    nopl 0x0(%rax,%rax,1)
.L15:

# 1649: for (int q = 0; q < P; q++) {
    mov $0x3,%eax
    jmp .L10
    nopw 0x0(%rax,%rax,1)
.L16:
    mov $0x4,%eax
    jmp .L10
    nopw 0x0(%rax,%rax,1)
.L17:
    mov $0x5,%eax
    jmp .L10
    nopw 0x0(%rax,%rax,1)
.L18:

# 1652: for (int i = q; i > 0; i--) order[i] = order[i - 1];
    cmp $0x10,%r10d
    jae .L19
    cmp $0x8,%r10d
    jb .L21
    mov (%rax),%r13
    mov -0x8(%r10,%rax,1),%rax
    mov %r13,(%r12)
    mov %rax,-0x8(%r10,%r12,1)
    jmp .L11
    nop
.L19:
    vmovdqu (%rax),%xmm1
    vmovdqu -0x10(%r10,%rax,1),%xmm0
    vmovdqu %xmm1,(%r12)
    vmovdqu %xmm0,-0x10(%r10,%r12,1)
    jmp .L11
    nopl (%rax)
.L20:

# 1649: for (int q = 0; q < P; q++) {
    mov $0x1,%eax
    jmp .L10
    nopw 0x0(%rax,%rax,1)
.L21:

# 1652: for (int i = q; i > 0; i--) order[i] = order[i - 1];
    mov (%rax),%r13d
    mov -0x4(%r10,%rax,1),%eax
    mov %r13d,(%r12)
    mov %eax,-0x4(%r10,%r12,1)
    jmp .L11
.L22:

# 1649: for (int q = 0; q < P; q++) {
    mov $0x6,%eax
    jmp .L10
.L23:
    mov $0x7,%eax
    jmp .L10
.L24:
    mov $0x8,%eax
    jmp .L10
.L25:
    mov $0xb,%eax
    jmp .L10
.L26:
    mov $0xc,%eax
    jmp .L10
.L27:
    mov $0xd,%eax
    jmp .L10
    nopw 0x0(%rax,%rax,1)
.L28:

# 1645: for (; g < int(length); g += 16, in = 0xffffu)
    mov (%r10),%rax
    jmp .L13
.L29:

# 1656: if (const int k = g + std::countr_zero(in); k < n && passes(L, a, &wk.V[size_t(k) * P], zero, bar_now())) return k;
    xor %edx,%edx
.L30:
    mov 0x28(%r8),%r13
    kmovd %k0,%r14d
    tzcnt %r14d,%r14d
    add %r14d,%edx
    mov 0x2488(%r13),%r14
    mov %edx,%edx
    mov %r14,0x2408(%r13,%rdx,8)
    jmp .L7
.L31:

# 1649: for (int q = 0; q < P; q++) {
    mov $0x9,%eax
    jmp .L10
.L32:

# 1656: if (const int k = g + std::countr_zero(in); k < n && passes(L, a, &wk.V[size_t(k) * P], zero, bar_now())) return k;
    mov $0x8,%edx
    jmp .L30
.L33:

# 1649: for (int q = 0; q < P; q++) {
    mov $0xa,%eax
    jmp .L10
.L34:
    mov $0xe,%eax
    jmp .L10
.L35:

# 1651: if (in &= ~below16(V16 + size_t(p) * length + g, least[p]); in) continue;
    mov $0xf,%eax
    jmp .L10
.L36:

# 1658: };
    call __stack_chk_fail@plt
