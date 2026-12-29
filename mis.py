"""Exact independence-number solver (branch and reduce, standard library only).

Vertices are indices 0..n-1; `adj[i]` is the bitmask of the neighbours of i.  `alpha(adj, S)`
returns the independence number of the subgraph induced by the bitmask S.

Exact reductions: vertices of degree 0 and 1 (some maximum independent set contains them),
decomposition into connected components, branching on a vertex of maximum degree, and the closed
form floor(k/2) for a cycle of length k.

Self-test:  python3 mis.py
"""
import sys

sys.setrecursionlimit(1000000)


def alpha(adj, S, memo=None):
    if memo is None:
        memo = {}

    def go(S):
        res = 0
        while True:
            if not S:
                return res
            # degree <= 1 reductions
            changed = False
            T = S
            while T:
                bit = T & -T
                T ^= bit
                if not S & bit:
                    continue
                v = bit.bit_length() - 1
                nb = adj[v] & S
                if nb == 0:
                    S ^= bit
                    res += 1
                    changed = True
                elif nb & (nb - 1) == 0:
                    S &= ~(bit | nb)
                    res += 1
                    changed = True
            if not changed:
                break
        if not S:
            return res
        got = memo.get(S)
        if got is not None:
            return res + got
        # connected component of the lowest bit
        comp = S & -S
        todo = comp
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = adj[bit.bit_length() - 1] & S & ~comp
            comp |= new
            todo |= new
        if comp != S:
            val = go(comp) + go(S ^ comp)
        else:
            # branch on a vertex of maximum degree (every degree is >= 2 here)
            T = S
            best = -1
            bestdeg = -1
            while T:
                bit = T & -T
                T ^= bit
                dg = (adj[bit.bit_length() - 1] & S).bit_count()
                if dg > bestdeg:
                    bestdeg = dg
                    best = bit.bit_length() - 1
            b = 1 << best
            if bestdeg == 2:
                # connected and 2-regular: a cycle of length k has independence number floor(k/2)
                val = S.bit_count() // 2
            else:
                val = max(1 + go(S & ~(b | adj[best])), go(S ^ b))
        memo[S] = val
        return res + val

    return go(S)


def graph(t, N):
    """Graph of forbidden pairs on [1..N]: {kd, (k+1)d} with d >= t.  Vertex x -> index x-1."""
    adj = [0] * N
    for d in range(max(t, 1), N // 2 + 1):
        for x in range(d, N - d + 1, d):
            adj[x - 1] |= 1 << (x + d - 1)
            adj[x + d - 1] |= 1 << (x - 1)
    return adj


def M(t, N):
    """M(t,N): the largest size of an admissible subset of {1..N}."""
    if N == 0:
        return 0
    return alpha(graph(t, N), (1 << N) - 1)


def is_admissible(t, A):
    """The literal condition of Formal Conjectures: t <= b-a  ->  not (b-a) | b."""
    A = sorted(A)
    for i, a in enumerate(A):
        for b in A[i + 1:]:
            if b - a >= t and b % (b - a) == 0:
                return False
    return True


if __name__ == '__main__':
    # self-test 1: the graph is the literal condition
    for N in range(1, 40):
        for t in range(1, N + 2):
            adj = graph(t, N)
            for a in range(1, N + 1):
                for b in range(a + 1, N + 1):
                    lit = (b - a >= t and b % (b - a) == 0)
                    assert bool(adj[a - 1] >> (b - 1) & 1) == lit
    print('graph == literal condition for N < 40')
    # self-test 2: the solver against plain enumeration of all subsets
    cases = 0
    for N in range(0, 15):
        for t in range(1, N + 2):
            best = 0
            for mask in range(1 << N):
                A = [i + 1 for i in range(N) if mask >> i & 1]
                if len(A) > best and is_admissible(t, A):
                    best = len(A)
            assert best == M(t, N), (t, N)
            cases += 1
    print(f'solver == enumeration of all subsets in {cases} cases (N <= 14, 1 <= t <= N+1)')
    print('M(2,N), N = 1..32:', [M(2, N) for N in range(1, 33)])
