"""Exhaustive check of the floor expansion for Erdos 635(i) (standard library only).

Three pieces:

1. `brute(NMAX)`   : exhaustive maximum over ALL subsets of [1..NMAX], straight from the
                     condition of Formal Conjectures (t <= b-a  ->  not (b-a) | b), for every t
                     and every N <= NMAX.
2. `tree_poly(b)`  : the coefficients defined literally as in PROOF.md, Section 2 (signed sum
                     over rooted subtrees with content 1 and shortest edge a), obtained by
                     expanding the generating polynomial of the full tree of b.
3. the formula     : N + sum c(a,b) * max(0, N//b - (t-1)//a).

Usage:  python3 check_brute.py [NMAX=22] [BTREE=NMAX]

The tree is exponentially large: BTREE = 24 takes seconds, BTREE = 48 needs about 2 GB.
"""
import sys
from math import gcd
from functools import lru_cache

INF = 10**9


def brute(nmax):
    """M[N][t] for 0 <= N <= nmax, 1 <= t <= nmax+1, by enumerating the 2^nmax subsets.

    bad[mask] = largest difference b-a between elements of mask with (b-a) | b  (0 if none).
    A set is admissible for t  <=>  bad < t.
    """
    size = 1 << nmax
    bad = bytearray(size)
    pc = bytearray(size)
    # best[N][m] = largest cardinality of a subset with maximum N and bad == m
    best = [[-1] * (nmax + 2) for _ in range(nmax + 1)]
    best[0][0] = 0
    for top in range(1, nmax + 1):          # top = largest element
        lo = 1 << (top - 1)
        # lower neighbours of top: a with (top-a) | top
        nb = [(top - a, 1 << (a - 1)) for a in range(1, top) if top % (top - a) == 0]
        nb.sort(reverse=True)
        row = best[top]
        for rest in range(lo):
            m = bad[rest]
            for d, bit in nb:
                if d <= m:
                    break
                if rest & bit:
                    m = d
                    break
            mask = lo | rest
            bad[mask] = m
            p = pc[rest] + 1
            pc[mask] = p
            if p > row[m]:
                row[m] = p
    M = [[0] * (nmax + 2) for _ in range(nmax + 1)]
    for N in range(nmax + 1):
        for t in range(1, nmax + 2):
            v = 0
            for n in range(N + 1):
                for m in range(t):          # bad < t
                    if best[n][m] > v:
                        v = best[n][m]
            M[N][t] = v
    return M


def tree_poly(b):
    """Generating polynomial of the tree of b: dict {(shortest edge, content): sum of signs}.

    Node (v,U): children = w in U with d = |v-w| > 0, d | v, by decreasing d and then increasing
    w; the i-th child receives U without w_1..w_i.  A rooted subtree keeps the root, any subset
    of its children and, recursively, a rooted subtree at each kept child.  Sign (-1)^edges.
    Returns (polynomial, number of distinct memoised nodes).
    """
    full = (1 << b) - 2  # bits 1..b-1

    @lru_cache(maxsize=None)
    def kids(v):
        ks = [(abs(v - w), w) for w in range(1, b) if w != v and v % abs(v - w) == 0]
        ks.sort(key=lambda p: (-p[0], p[1]))
        return ks

    @lru_cache(maxsize=None)
    def P(v, U):
        out = {(INF, v): 1}
        for d, w in kids(v):
            if not (U >> w) & 1:
                continue
            U &= ~(1 << w)
            sub = P(w, U)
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

    res = P(b, full)
    nstates = P.cache_info().currsize
    P.cache_clear()
    return res, nstates


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    btree = int(sys.argv[2]) if len(sys.argv) > 2 else nmax
    M = brute(nmax)
    print(f'brute force: all 2^{nmax} subsets enumerated', flush=True)
    c = {}
    for b in range(2, btree + 1):
        poly, ns = tree_poly(b)
        for (a, g), z in poly.items():
            if g == 1 and a < INF and z:
                c[a, b] = z
        print(f'  tree of b={b}: {ns} distinct nodes, {len(poly)} monomials', flush=True)

    def formula(t, N):
        return N + sum(z * max(0, N // b - (t - 1) // a) for (a, b), z in c.items() if b <= N)

    top = min(nmax, btree)
    cases = 0
    for N in range(top + 1):
        for t in range(1, N + 2):
            assert formula(t, N) == M[N][t], (t, N, formula(t, N), M[N][t])
            cases += 1
    print(f'OK: formula == exhaustive maximum in {cases} cases (0 <= N <= {top}, 1 <= t <= N+1)')
    print('nonzero coefficients c(a,b) as ((a, b), c):',
          sorted(c.items(), key=lambda r: (r[0][1], r[0][0])))
    for (a, b) in c:
        assert 2 * a <= b
    for N in range(top + 1):                # the known case t = 1
        assert M[N][1] == (N + 1) // 2
    print('table M(t,N): one row per N, columns t = 1..N+1')
    for N in range(top + 1):
        print(N, [M[N][t] for t in range(1, N + 2)])


if __name__ == '__main__':
    main()
