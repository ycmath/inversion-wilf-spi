# rungK2A_ghost.py -- AUDIT: "ghost class" check for RUNGK2_crux.md T6.
# rungK2A_e2e.py only evaluates the closed formulas on classes that ARE covered.
# A formula that over-predicts on a class covered by NO sigma would go unseen.
# Here we sweep EVERY value multiset of size L = K+3 over the full value pool
# 0..2K+2 and require:  predA+predB+predOa+predOb0 > 0  ==>  the class really is
# covered (for the base sigma, and hence -- by the census -- for all sigma).
import itertools, sys, time
from collections import Counter
from rungK2A_e2e import run as _unused, predA, predB, predOa, predOb0
from local_verify_L6 import covered

def sweep(K):
    L = K + 3; sizes = [K + 1 + i for i in range(L)]
    combos = list(itertools.combinations(range(L), K + 1))
    pool = range(2 * K + 3)                      # 0 .. cap(L-1) = 2K+2
    seen = set()
    for pi in itertools.permutations(range(K)):
        for w in covered(K, pi, sizes, L, combos):
            seen.add(tuple(sorted(w)))
    t0 = time.time(); ghosts = 0; tested = 0; pos = 0
    for c in itertools.combinations_with_replacement(pool, L):
        tested += 1
        p = predA(c, K) + predB(c, K) + predOa(c, K) + predOb0(c, K)
        if p > 0:
            pos += 1
            if c not in seen:
                ghosts += 1
                if ghosts <= 5:
                    print(f"  GHOST K={K} c={c} pred={p} "
                          f"(A={predA(c,K)} B={predB(c,K)} Oa={predOa(c,K)} "
                          f"Ob0={predOb0(c,K)})", flush=True)
    print(f"GHOST K={K}: multisets={tested} pred>0={pos} covered-classes={len(seen)} "
          f"ghosts={ghosts} ({time.time()-t0:.0f}s)", flush=True)
    return ghosts

if __name__ == "__main__":
    bad = 0
    for K in [int(a) for a in sys.argv[1:]] or [4]:
        bad += sweep(K)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
