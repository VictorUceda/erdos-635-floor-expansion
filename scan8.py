"""Search for exceptions to the conjectural pattern "8 | b" (PROOF.md, Conjecture A).

For every b in [BMIN, BMAX] that is NOT a multiple of 8 (all such b, smooth or not) and every a
in the cone a >= b*KDEN/KNUM, the script computes D(a,b) = J_a(b) - J_{a+1}(b) exactly
(component of b + exact solver, see cone.py) and reports every case other than the expected one

    D(b/2, b) = -1 for even b,     D(a,b) = 0 otherwise.

Equivalently: for 8 not dividing b and t >= b*KDEN/KNUM,
    M(t,b) - M(t,b-1) = 1 if b is odd,   = [2t > b] if b is even.

Usage:  python3 scan8.py KNUM KDEN BMIN BMAX
"""
import sys
import time
from cone import jbit_profile

knum, kden, bmin, bmax = map(int, sys.argv[1:5])
t0 = time.perf_counter()
exc = []
maxn = 0
tested = 0
for b in range(max(2, bmin), bmax + 1):
    if b % 8 == 0:
        continue
    lo = max(1, -(-b * kden // knum))
    if 2 * lo > b:
        continue
    prof, n = jbit_profile(b, lo)
    tested += 1
    maxn = max(maxn, n)
    for a, z in prof.items():
        if not (b % 2 == 0 and 2 * a == b and z == -1):
            exc.append((a, b, z))
            print('EXCEPTION', a, b, z, flush=True)
    if b % 2 == 0 and prof.get(b // 2) != -1:
        exc.append((b // 2, b, 0))
        print('EXCEPTION: D(b/2,b) is not -1 at', b // 2, b, flush=True)
    if b % 500 == 0:
        print(f'  ... b={b}, exceptions so far {len(exc)}, {time.perf_counter() - t0:.0f}s',
              flush=True)
print(f'cone b/a <= {knum}/{kden}, {max(2, bmin)} <= b <= {bmax}, 8 does not divide b: '
      f'{tested} values of b tested, exceptions {len(exc)}, largest component {maxn}, '
      f'{time.perf_counter() - t0:.1f}s')
