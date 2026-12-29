"""Checks and derived numbers for the cone tables written by cone.py (standard library only).

Reads the coefficient lists from the logs
    cone_lt6_2e4.log      (b/a < 6,    smooth b <= 2*10^4)
    cone_lt7p5_4e6.log    (b/a < 15/2, smooth b <= 4*10^6)
    cone_lt8_4e6.log      (b/a < 8,    smooth b <= 4*10^6)
    cone_le8_3e5.log      (b/a <= 8,   smooth b <= 3*10^5)
and prints

 A. growth of the lists with the search bound, largest b, number of distinct ratios a/b;
 B. Soriano's closed form for N < 6t against the 11-term restriction of Theorem 1;
 C. spot values of the formula against the exact solver, and against three values published
    for the range 2N < 15t;
 D. the limiting densities of P5 as exact rationals.  They are exact ONLY IF the list of
    nonzero coefficients in the cone b/a < 1/lambda is complete; the script cannot know that.

Usage:  python3 cone_checks.py          (about 1 minute)
"""
import time
from fractions import Fraction
import mis

t0 = time.perf_counter()


def read(path):
    c = {}
    with open(path) as f:
        for line in f:
            p = line.split()
            if len(p) == 3 and all(x.lstrip('-').isdigit() for x in p):
                c[int(p[0]), int(p[1])] = int(p[2])
    return c


c6 = read('cone_lt6_2e4.log')
c75 = read('cone_lt7p5_4e6.log')
c8 = read('cone_lt8_4e6.log')
c8c = read('cone_le8_3e5.log')
assert len(c6) == 11
assert all(c75[k] == z for k, z in c6.items())
assert all(c8[k] == z for k, z in c75.items())
assert c6 == {k: z for k, z in c75.items() if k[1] < 6 * k[0]}
assert c75 == {k: z for k, z in c8.items() if 2 * k[1] < 15 * k[0]}
assert all(c8c[k] == z for k, z in c8.items() if k[1] <= 300000)


def formula(c, t, N):
    return N + sum(z * max(0, N // b - (t - 1) // a) for (a, b), z in c.items() if b <= N)


# ---------------------------------------------------------------- A. growth
print('A. number of nonzero c(a,b) found with b <= bound (7-smooth b only, search bound 4*10^6)')
bounds = [10**4, 10**5, 3 * 10**5, 10**6, 2 * 10**6, 3 * 10**6, 4 * 10**6]
print('   cone       ' + ' '.join(f'{x:>8}' for x in bounds)
      + '  largest b  ratios  max|c|  primes  8|b except (1,2)')
for name, num, den in (('b/a < 6', 6, 1), ('b/a < 7', 7, 1), ('b/a < 15/2', 15, 2),
                       ('b/a < 8', 8, 1)):
    sel = {k: z for k, z in c8.items() if den * k[1] < num * k[0]}
    counts = [sum(1 for (a, b) in sel if b <= x) for x in bounds]
    ratios = {Fraction(a, b) for (a, b) in sel}
    primes = sorted({p for (a, b) in sel for p in (2, 3, 5, 7, 11, 13) if a * b % p == 0})
    eight = all(b % 8 == 0 for (a, b) in sel if (a, b) != (1, 2))
    print(f'   {name:<10} ' + ' '.join(f'{x:>8}' for x in counts)
          + f'  {max(b for (a, b) in sel):>9}  {len(ratios):>6}  '
          f'{max(abs(z) for z in sel.values()):>6}  {primes}  {eight}')

# ---------------------------------------------------------------- B. Soriano's closed form
def soriano(t, N):
    """ceil(N/2) + min(floor(N/2), t-1) + C(2,8) - C(8,40) - Q(6,32) - Q(90,512), where
    C(a,b) counts the integers q in [t/a, N/b] and Q(a,b) those divisible by neither 4 nor 5."""
    def qs(a, b):
        return range(-(-t // a), N // b + 1)

    def C(a, b):
        return len(qs(a, b))

    def Q(a, b):
        return sum(1 for q in qs(a, b) if q % 4 and q % 5)

    return (N + 1) // 2 + min(N // 2, t - 1) + C(2, 8) - C(8, 40) - Q(6, 32) - Q(90, 512)


nB = 0
ts = list(range(1, 401)) + list(range(1700, 2101, 7))
for t in ts:
    for N in range(0, 6 * t):
        assert soriano(t, N) == formula(c6, t, N), (t, N)
        nB += 1
print(f'B. Soriano\'s closed form == the 11-term restriction of Theorem 1: {nB} cases '
      f'(0 <= N < 6t; all t <= 400 and t = 1700, 1707, ..., 2100) '
      f'[{time.perf_counter() - t0:.1f}s]', flush=True)

# ---------------------------------------------------------------- C. spot values
for t, N, want in ((90, 512, 363), (64, 512, 341), (65, 512, 342), (128, 512, 384),
                   (200, 512, 455)):
    assert N <= 8 * t
    got = formula(c8c, t, N)
    assert got == want == mis.M(t, N), (t, N, got)
print('C. formula (coefficients with b/a <= 8) == exact solver: M(90,512)=363, M(64,512)=341, '
      'M(65,512)=342, M(128,512)=384, M(200,512)=455')
nC = 0
for N in range(1, 301):
    for t in range(1, N + 2):
        if 2 * N < 15 * t:
            assert formula(c75, t, N) == mis.M(t, N), (t, N)
            nC += 1
print(f'   formula (193 coefficients) == exact solver in all {nC} cases with 2N < 15t, N <= 300 '
      f'[{time.perf_counter() - t0:.1f}s]', flush=True)
# values quoted in the public review of the formula for 2N < 15t (see PROOF.md, references)
for t, N, want in ((4096, 27000, 18609), (4096, 26999, 18608), (100000, 749999, 505674)):
    assert 2 * N < 15 * t
    assert formula(c75, t, N) == want, (t, N, formula(c75, t, N))
print('   formula (193 coefficients) == published values M(4096,27000)=18609, '
      'M(4096,26999)=18608, M(100000,749999)=505674')

# ---------------------------------------------------------------- D. densities
print('D. 1 + sum c(a,b) (1/b - lambda/a)_+ over the coefficients found (exact only if the')
print('   list in the cone b/a < 1/lambda is complete):')
for den in (3, 4, 5, 6, 7):
    lam = Fraction(1, den)
    terms = [(a, b, z) for (a, b), z in c8.items() if b < den * a]
    m = 1 + sum(z * (Fraction(1, b) - lam / a) for a, b, z in terms)
    print(f'   lambda = 1/{den}: {m} = {float(m):.9f}   ({len(terms)} terms, largest b '
          f'{max(b for a, b, z in terms)})')
for N in (700, 1400, 2100):
    t = -(-N // 7)
    print(f'   exact solver: M({t},{N})/{N} = {mis.M(t, N) / N:.6f}')
print(f'ALL CHECKS PASSED [{time.perf_counter() - t0:.1f}s]')
