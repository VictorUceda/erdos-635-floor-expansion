"""Exact table of M(t,N) for ALL 1 <= t, N <= NMAX (exact solver mis.py), the increments
J_t(b) = M(t,b) - M(t,b-1), and the coefficient table derived from them through P1:

    D(a,b) = J_a(b) - J_{a+1}(b),      c(a,b) = sum_{g | gcd(a,b)} mu(g) * D(a/g, b/g).

Writes ctable_NMAX.txt (the nonzero c(a,b) with b <= NMAX) and checks:

 (1) the identity of Theorem 1 with these coefficients (a consistency check of P1: it would hold
     for the table of ANY function with the same boundary values, so it is not a test of the
     tree description; that test is in verify_all.py);
 (2) support a <= b/2, P2 (|c| <= 2^omega(gcd)), P4 (row sums);
 (3) Conjecture A: J_t(b) = 1 for odd b, and J_t(b) = [2t > b] for even b not divisible by 8;
 (4) the conjectured formula for t = 2 and its equivalent form c(1,b) = -[b = 2^k, k odd];
 (5) the formula M(3,N) = ceil(N/2) + ceil((floor(log2 N) + 1)/2) for 2 <= N <= NMAX;
 (6) agreement with the literal tree coefficients (check_brute.tree_poly) for b <= 32.

Usage:  python3 jbits.py [NMAX=128]        (NMAX = 256 takes about 2 minutes)
"""
import sys
import time
from math import gcd
import mis
import check_brute
from cone import mobius

NM = int(sys.argv[1]) if len(sys.argv) > 1 else 128
t0 = time.perf_counter()

# M[N][t] for 0 <= N <= NM, 1 <= t <= NM+2.  For 2t > N there is no forbidden pair: M = N.
M = [[0] * (NM + 3) for _ in range(NM + 1)]
for N in range(1, NM + 1):
    for t in range(1, NM + 3):
        M[N][t] = mis.M(t, N) if 2 * t <= N else N
    if N % 32 == 0:
        print(f'  ... N={N}, {time.perf_counter() - t0:.0f}s', flush=True)
print(f'exact table M(t,N) for 1 <= t <= {NM + 2}, 0 <= N <= {NM} [{time.perf_counter() - t0:.1f}s]')


def J(t, b):
    return M[b][t] - M[b - 1][t]


pairs = 0
for b in range(1, NM + 1):
    for t in range(1, NM + 2):
        assert J(t, b) in (0, 1)
        pairs += 1

c = {}
for b in range(1, NM + 1):
    for a in range(1, b + 1):
        g0 = gcd(a, b)
        z = sum(mobius(g) * (J(a // g, b // g) - J(a // g + 1, b // g))
                for g in range(1, g0 + 1) if g0 % g == 0)
        if z:
            c[a, b] = z

with open(f'ctable_{NM}.txt', 'w') as f:
    f.write(f'# nonzero c(a,b) for b <= {NM} (all a), from exact increments J_t(b) and\n')
    f.write('# Moebius inversion (PROOF.md, P1).  Columns: a b c(a,b)\n')
    for (a, b), z in sorted(c.items(), key=lambda r: (r[0][1], r[0][0])):
        f.write(f'{a} {b} {z}\n')
print(f'wrote ctable_{NM}.txt: {len(c)} nonzero coefficients, max |c| = '
      f'{max(abs(z) for z in c.values())}')

# (1) identity of Theorem 1
n1 = 0
for N in range(NM + 1):
    for t in range(1, N + 2):
        v = N + sum(z * max(0, N // b - (t - 1) // a) for (a, b), z in c.items() if b <= N)
        assert v == M[N][t], (t, N)
        n1 += 1
print(f'(1) identity of Theorem 1 with this table: {n1} cases (0 <= N <= {NM}, 1 <= t <= N+1)')


# (2) support, P2, P4
def omega(n):
    k, p = 0, 2
    while p * p <= n:
        if n % p == 0:
            k += 1
            while n % p == 0:
                n //= p
        p += 1
    return k + (n > 1)


for (a, b), z in c.items():
    assert b >= 2 and 2 * a <= b and abs(z) <= 2 ** omega(gcd(a, b))
for b in range(2, NM + 1):
    assert sum(z for (a, bb), z in c.items() if bb == b) == (-1 if b == 2 else 0)
print(f'(2) a <= b/2, |c(a,b)| <= 2^omega(gcd(a,b)), sum_a c(a,b) = -[b=2]: hold for b <= {NM}')

# (3) Conjecture A
n3 = 0
for b in range(1, NM + 1):
    for t in range(1, b + 1):
        if b % 2 == 1:
            assert J(t, b) == 1, (t, b)
            n3 += 1
        elif b % 8:
            assert J(t, b) == (1 if 2 * t > b else 0), (t, b)
            n3 += 1
assert all(b % 8 == 0 for (a, b) in c if (a, b) != (1, 2))
print(f'(3) Conjecture A (J_t(b) = 1 for odd b; = [2t > b] for b = 2,4,6 mod 8): no exception '
      f'in {n3} pairs 1 <= t <= b <= {NM}; every nonzero c(a,b) except c(1,2) has 8 | b')

# (4) t = 2
for N in range(1, NM + 1):
    L = N.bit_length() - 1
    assert M[N][2] == (N + 1) // 2 + (L + 1) // 2, N
pw = {2 ** k for k in range(1, NM.bit_length() + 1, 2)}
for b in range(2, NM + 1):
    assert c.get((1, b), 0) == (-1 if b in pw else 0), b
print(f'(4) M(2,N) = ceil(N/2) + ceil(floor(log2 N)/2) for 1 <= N <= {NM}; '
      f'c(1,b) = -[b = 2^k, k odd] for b <= {NM}')

# (5) t = 3
for N in range(2, NM + 1):
    L = N.bit_length() - 1
    assert M[N][3] == (N + 1) // 2 + (L + 2) // 2, N
print(f'(5) M(3,N) = ceil(N/2) + ceil((floor(log2 N) + 1)/2) for 2 <= N <= {NM}')

# (6) literal trees
BT = min(NM, 32)
ctree = {}
for b in range(2, BT + 1):
    poly, _ = check_brute.tree_poly(b)
    for (a, g), z in poly.items():
        if g == 1 and a < check_brute.INF and z:
            ctree[a, b] = z
assert ctree == {k: z for k, z in c.items() if k[1] <= BT}
print(f'(6) equal to the literal tree coefficients for b <= {BT} ({len(ctree)} nonzero)')
print(f'ALL CHECKS PASSED [{time.perf_counter() - t0:.1f}s]')
