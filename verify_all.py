"""Main numerical verification (standard library only).

    python3 verify_all.py            # about 1 minute, about 1.7 GB of memory
    python3 verify_all.py quick      # about 10 seconds

Steps
 1. Brute force over all subsets of [1..NB] (literal condition of Formal Conjectures) against
    the formula of Theorem 1 with the LITERAL tree coefficients of PROOF.md, Section 2.
 2. A Python transcription of the Lean definitions (`sub`, `prim`, `c`, with mu and the
    restriction to multiples of g) against the literal tree coefficients.
 3. Exact solver (mis.py) against the formula with literal tree coefficients, for all
    1 <= t <= N+1, N <= NT; and the canonical array of P1, computed from the solver's values
    alone, against the literal tree coefficients for all 1 <= a <= b <= NT.
 4. Cones: coefficients from literal trees pruned to edges >= b/K, for ALL b in the range,
    against the tree-free coefficients of cone.py (differences of independence numbers and
    Moebius inversion, smooth b only); then the formula against the exact solver for N <= K t.
 5. Properties: sum_a c(a,b) = -[b=2];  |c(a,b)| <= 2^omega(gcd);  a <= b/2;  smooth support.
"""
import sys
import time
from math import gcd
from functools import lru_cache
import check_brute
import mis
import cone

QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'
NB = 20 if QUICK else 24      # brute force
NT = 36 if QUICK else 48      # full literal tree + exact solver
INF = check_brute.INF
t00 = time.perf_counter()


def omega(n):
    k, p = 0, 2
    while p * p <= n:
        if n % p == 0:
            k += 1
            while n % p == 0:
                n //= p
        p += 1
    return k + (n > 1)


def fmt(c):
    return sorted(c.items(), key=lambda r: (r[0][1], r[0][0]))


# ---------------------------------------------------------------- 1. brute force
Mb = check_brute.brute(NB)
ctree = {}
for b in range(2, NT + 1):
    poly, _ = check_brute.tree_poly(b)
    for (a, g), z in poly.items():
        if g == 1 and a < INF and z:
            ctree[a, b] = z


def formula(c, t, N):
    return N + sum(z * max(0, N // b - (t - 1) // a) for (a, b), z in c.items() if b <= N)


n1 = 0
for N in range(NB + 1):
    for t in range(1, N + 2):
        assert formula(ctree, t, N) == Mb[N][t], (t, N)
        n1 += 1
print(f'1. brute force (2^{NB} subsets) == formula with literal tree coefficients: {n1} cases, '
      f'N <= {NB}, 1 <= t <= N+1 [{time.perf_counter() - t00:.1f}s]', flush=True)


# ---------------------------------------------------------------- 2. transcription of the Lean definitions
def lean_c_table(bmax):
    """c(a,b) exactly as in Erdos635.lean: sub g r, prim, c."""
    out = {}
    for b in range(1, bmax + 1):
        full = (1 << b) - 2

        @lru_cache(maxsize=None)
        def kids(v):
            ks = [(abs(v - w), w) for w in range(1, b) if w != v and v % abs(v - w) == 0]
            ks.sort(key=lambda p: (-p[0], p[1]))
            return ks

        @lru_cache(maxsize=None)
        def sub(g, r, v, U):
            if v % g:
                return 0
            for d, w in kids(v):          # `first`: largest distance, then smallest label
                if (U >> w) & 1:
                    if r < d:
                        U2 = U & ~(1 << w)
                        return (1 - sub(g, r, w, U2)) * sub(g, r, v, U2)
                    return 1
            return 1

        def prim(r):
            return sum(cone.mobius(g) * sub(g, r, b, full)
                       for g in range(1, b + 1) if b % g == 0)

        P = [prim(r) for r in range(b + 1)]
        for a in range(1, b + 1):
            z = P[a - 1] - P[a]
            if z:
                out[a, b] = z
        sub.cache_clear()
    return out


BL = 28 if QUICK else 36
clean = lean_c_table(BL)
assert clean == {k: z for k, z in ctree.items() if k[1] <= BL}, 'Lean definition != literal tree'
print(f'2. Lean definitions (sub/prim/c, transcribed) == literal tree for b <= {BL}: '
      f'{len(clean)} nonzero coefficients [{time.perf_counter() - t00:.1f}s]', flush=True)

# ---------------------------------------------------------------- 3. exact solver, all t
n3 = 0
for N in range(NT + 1):
    for t in range(1, N + 2):
        assert formula(ctree, t, N) == mis.M(t, N), (t, N)
        n3 += 1
print(f'3. exact solver == formula with literal tree coefficients: {n3} cases, N <= {NT}, '
      f'1 <= t <= N+1 [{time.perf_counter() - t00:.1f}s]', flush=True)
print(f'   nonzero c(a,b), b <= {NT}, as ((a, b), c): {fmt(ctree)}')

# P1 directly: the Moebius transform of the mixed second difference of M (solver values only)
# against the literal tree coefficients, for every pair 1 <= a <= b <= NT
Ms = {(t, N): mis.M(t, N) for N in range(NT + 1) for t in range(1, N + 3)}


def D(a, b):
    return (Ms[a, b] - Ms[a, b - 1]) - (Ms[a + 1, b] - Ms[a + 1, b - 1])


ccan = {}
npairs = 0
for b in range(1, NT + 1):
    for a in range(1, b + 1):
        npairs += 1
        z = sum(cone.mobius(g) * D(a // g, b // g)
                for g in range(1, gcd(a, b) + 1) if a % g == 0 and b % g == 0)
        if z:
            ccan[a, b] = z
assert ccan == ctree, set(ccan.items()) ^ set(ctree.items())
print(f'   canonical array of P1 (from solver values alone) == literal tree coefficients: '
      f'{npairs} pairs 1 <= a <= b <= {NT}, {len(ccan)} nonzero '
      f'[{time.perf_counter() - t00:.1f}s]', flush=True)


# ---------------------------------------------------------------- 4. cones
def pruned_tree_c(b, low):
    """Coefficients c(a,b), a >= low, from the literal tree pruned to edges of length >= low."""
    @lru_cache(maxsize=None)
    def kids(v):
        ks = []
        k = 1
        while v >= k * low:
            if v % k == 0:
                d = v // k
                for w in (v - d, v + d):
                    if 0 < w < b:
                        ks.append((d, w))
            k += 1
        ks.sort(key=lambda p: (-p[0], p[1]))
        return ks

    @lru_cache(maxsize=None)
    def P(v, dead):
        out = {(INF, v): 1}
        for d, w in kids(v):
            if w in dead:
                continue
            dead = dead | {w}
            sub = P(w, dead)
            add = {}
            for (m1, g1), z1 in out.items():
                for (m2, g2), z2 in sub.items():
                    key = (min(m1, m2, d), gcd(g1, g2))
                    add[key] = add.get(key, 0) - z1 * z2
            for key, z in add.items():
                z += out.get(key, 0)
                if z:
                    out[key] = z
                else:
                    out.pop(key, None)
        return out

    res = P(b, frozenset())
    P.cache_clear()
    return {a: z for (a, g), z in res.items() if g == 1 and a < INF and z}


for (K, B) in ([(6, 300)] if QUICK else [(6, 700), (8, 400), (12, 160)]):
    cc, _ = cone.run(K, 1, B, verbose=False)
    cp = {}
    for b in range(2, B + 1):               # every b, smooth or not
        low = -(-b // K)
        if 2 * low > b:
            continue
        for a, z in pruned_tree_c(b, low).items():
            cp[a, b] = z
    assert cp == cc, (K, B, set(cp.items()) ^ set(cc.items()))
    n4 = 0
    for N in range(1, B + 1):
        for t in range(max(1, -(-N // K)), N // 2 + 2):
            assert formula(cc, t, N) == mis.M(t, N), (t, N)
            n4 += 1
    for (a, b) in cc:
        assert 2 * a <= b <= K * a
        assert cone.is_smooth(a, K) and cone.is_smooth(b, K)
    print(f'4. cone N <= {K}t, N <= {B}: pruned literal trees (all b) == tree-free '
          f'coefficients ({len(cc)} nonzero, all {K}-smooth); formula == exact solver in {n4} '
          f'cases [{time.perf_counter() - t00:.1f}s]', flush=True)

# ---------------------------------------------------------------- 5. properties
for b in range(2, NT + 1):
    s = sum(z for (a, bb), z in ctree.items() if bb == b)
    assert s == (-1 if b == 2 else 0), b
for (a, b), z in ctree.items():
    assert 2 * a <= b and abs(z) <= 2 ** omega(gcd(a, b))
print(f'5. sum_a c(a,b) = -[b=2], a <= b/2, |c(a,b)| <= 2^omega(gcd(a,b)) for b <= {NT}')
print(f'ALL CHECKS PASSED [{time.perf_counter() - t00:.1f}s]')
