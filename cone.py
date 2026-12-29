"""Coefficients c(a,b) in a cone b <= K*a (or b < K*a), computed WITHOUT trees.

    J_t(b)  = alpha(G_t[1..b]) - alpha(G_t[1..b-1])     (only the component of b matters)
    D(a,b)  = J_a(b) - J_{a+1}(b)
    c(a,b)  = sum_{g | gcd(a,b)} mu(g) * D(a/g, b/g)     (PROOF.md, P1)

Here G_t is the graph of forbidden pairs {kd, (k+1)d}, d >= t, and alpha is computed by the
exact solver mis.alpha.  So this script obtains the coefficients FROM exact independence numbers;
it is a table generator, not a test of Theorem 1 (verify_all.py compares it with literal trees).

Default mode scans only the smooth b allowed by P3 (all prime factors <= floor(K) for the closed
cone, < K for the open one); for other b the coefficient is zero by P3, a paper statement.
Mode `all` scans every b and therefore tests P3 numerically in the range.

Usage:  python3 cone.py KNUM KDEN BMAX [strict] [all] [jobs=J]
        cone b/a <= KNUM/KDEN (b/a < KNUM/KDEN with `strict`), b <= BMAX, J worker processes.
Output: one summary line, then one line `a b c(a,b)` per nonzero coefficient.
"""
import sys
import time
from math import gcd
import mis


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def smooth_upto(B, pmax):
    """All integers <= B whose prime factors are <= pmax, sorted."""
    S = [1]
    for p in primes_upto(pmax):
        new = []
        for x in S:
            y = x
            while y <= B:
                new.append(y)
                y *= p
        S = new
    return sorted(S)


def is_smooth(n, pmax):
    for p in primes_upto(pmax):
        while n % p == 0:
            n //= p
    return n == 1


def component(a, b):
    """Component of b in the graph on [1..b] with edges {kd, (k+1)d}, d >= a.
    Returns (list of vertices with b first, list of edges (i, j, d) on indices)."""
    seen = {b: 0}
    order = [b]
    edges = []
    i = 0
    while i < len(order):
        x = order[i]
        i += 1
        k = 1
        while x >= k * a:
            if x % k == 0:
                d = x // k
                for y in (x + d, x - d):
                    if 0 < y <= b:
                        if y not in seen:
                            seen[y] = len(order)
                            order.append(y)
                        edges.append((seen[x], seen[y], d))
            k += 1
    return order, edges


def jbit_profile(b, lo):
    """Returns ({a: D(a,b)} for the a >= lo with D(a,b) != 0, size of the component of b)."""
    order, edges = component(lo, b)
    n = len(order)
    lengths = sorted({d for _, _, d in edges})
    if not lengths:
        return {}, n
    out = {}
    prev = 1                    # above the largest edge length b is isolated, so J = 1
    for a in reversed(lengths):
        # graph with the edges of length >= a; component of b (index 0)
        adj = [0] * n
        for u, v, d in edges:
            if d >= a:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        comp = 1
        todo = 1
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = adj[bit.bit_length() - 1] & ~comp
            comp |= new
            todo |= new
        memo = {}
        j = mis.alpha(adj, comp, memo) - mis.alpha(adj, comp & ~1, memo)
        if j != prev:
            out[a] = j - prev   # = J_a(b) - J_{a+1}(b): no edge length lies strictly between
        prev = j
    return out, n


def mobius(n):
    m = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            m = -m
        p += 1
    if n > 1:
        m = -m
    return m


def _work(task):
    b, lo = task
    prof, n = jbit_profile(b, lo)
    return b, prof, n


def run(knum, kden, B, strict=False, verbose=True, allb=False, jobs=1):
    """Returns (c, D): the nonzero c(a,b) and D(a,b) with b <= B in the cone."""
    # P3: prime factors <= floor(K) in the closed cone, < K in the open one
    pmax = (-(-knum // kden) - 1) if strict else knum // kden
    S = smooth_upto(B, pmax)
    t0 = time.perf_counter()
    tasks = []
    for b in (range(2, B + 1) if allb else S):
        if b < 2:
            continue
        lo = -(-b * kden // knum)               # a >= b*kden/knum
        if strict and lo * knum == b * kden:    # open cone: a > b*kden/knum
            lo += 1
        lo = max(lo, 1)
        if 2 * lo <= b:
            tasks.append((b, lo))
    tasks.sort(reverse=True)                    # expensive ones first
    D = {}
    maxn = 0
    if jobs > 1:
        from multiprocessing import Pool
        with Pool(jobs) as pool:
            results = pool.imap_unordered(_work, tasks, chunksize=2)
            for b, prof, n in results:
                maxn = max(maxn, n)
                for a, z in prof.items():
                    D[a, b] = z
    else:
        for b, prof, n in map(_work, tasks):
            maxn = max(maxn, n)
            for a, z in prof.items():
                D[a, b] = z
    # c(a,b) can be nonzero only if some D(a/g, b/g) is: candidates are the dilations g*(a0,b0).
    # In smooth mode only smooth g are needed (for other g the pair g*(a0,b0) is not smooth).
    mult = range(1, B + 1) if allb else S
    cand = set()
    for (a0, b0) in D:
        for g in mult:
            if g * b0 > B:
                break
            cand.add((g * a0, g * b0))
    c = {}
    for (a, b) in cand:
        g0 = gcd(a, b)
        z = 0
        for g in range(1, g0 + 1):
            if g0 % g == 0:
                mu = mobius(g)
                if mu:
                    z += mu * D.get((a // g, b // g), 0)
        if z:
            c[a, b] = z
    if verbose:
        rough = sum(1 for (a, b) in c if not (is_smooth(a, pmax) and is_smooth(b, pmax)))
        mode = (f'all b (nonzero c with a prime factor > {pmax}: {rough})' if allb
                else f'only b with all prime factors <= {pmax}')
        print(f'cone b/a {"<" if strict else "<="} {knum}/{kden}, b <= {B}, {mode}: '
              f'{len(tasks)} values of b, largest component {maxn}, nonzero D {len(D)}, '
              f'nonzero c {len(c)}, {time.perf_counter() - t0:.1f}s', flush=True)
    return c, D


if __name__ == '__main__':
    knum, kden, B = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    flags = sys.argv[4:]
    jobs = 1
    for f in flags:
        if f.startswith('jobs='):
            jobs = int(f[5:])
    c, D = run(knum, kden, B, strict='strict' in flags, allb='all' in flags, jobs=jobs)
    for (a, b), z in sorted(c.items(), key=lambda r: (r[0][1], r[0][0])):
        print(a, b, z)
