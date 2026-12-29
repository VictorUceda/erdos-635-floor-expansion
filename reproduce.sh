#!/bin/sh
# Regenerates every numerical log of this repository (Python 3.10+, standard library only).
# Run from the repository root:   sh reproduce.sh
# Total: about 15 minutes with JOBS=4, at most about 2 GB of memory (the full trees of
# verify_all.py and check_brute.py).  Override the interpreter with PYTHON=..., the number of
# worker processes of the two long cone tables with JOBS=...
set -e
PYTHON="${PYTHON:-python3}"
JOBS="${JOBS:-4}"

$PYTHON mis.py                                > mis_selftest.log       # solver self-test
$PYTHON verify_all.py                         > verify_all.log         # main verification
$PYTHON check_brute.py 24 24                  > check_brute_24.log     # exhaustive table, N <= 24
$PYTHON jbits.py 256                          > jbits_256.log          # all t, b <= 256; writes ctable_256.txt

# coefficient tables in cones (tree-free, from exact independence numbers)
$PYTHON cone.py 6 1 20000 strict              > cone_lt6_2e4.log
$PYTHON cone.py 15 2 4000000 strict jobs=$JOBS > cone_lt7p5_4e6.log
$PYTHON cone.py 8 1 4000000 strict jobs=$JOBS  > cone_lt8_4e6.log
$PYTHON cone.py 8 1 300000 jobs=$JOBS          > cone_le8_3e5.log
$PYTHON cone.py 12 1 3000                     > cone_le12_3000.log
# the same for ALL b (numerical test of the smooth-support property P3)
$PYTHON cone.py 6 1 20000 strict all          > cone_lt6_all_2e4.log
$PYTHON cone.py 15 2 20000 strict all         > cone_lt7p5_all_2e4.log
$PYTHON cone.py 8 1 8000 all                  > cone_le8_all_8000.log
$PYTHON cone.py 12 1 3000 all                 > cone_le12_all_3000.log

$PYTHON cone_checks.py                        > cone_checks.log        # needs the cone logs above

# search for exceptions to Conjecture A ("8 | b")
$PYTHON scan8.py 12 1 2 6000                  > scan8_le12_6000.log
$PYTHON scan8.py 16 1 2 1600                  > scan8_le16_1600.log

grep -c . ctable_256.txt
tail -n 1 verify_all.log jbits_256.log cone_checks.log scan8_le12_6000.log scan8_le16_1600.log
