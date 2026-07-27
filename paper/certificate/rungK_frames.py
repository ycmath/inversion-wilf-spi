# rungK_frames.py — verify the sigma-free FRAME formula for I_c.
# Frame = (P, v0, T, assignment of leftover pair R to P's slots) with
#   peak = min(slots\P), v0 <= K+peak, T = K distinct values < v0,
#   leftover values within caps of P's slots.  NO tail-cap check:
#   claim (Caps Lemma) = forced pi-arrangement of T always fits caps.
# Prediction: J_c == I_c(sigma) for every class c and EVERY sigma.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered

def Jc(c, K, L):
    cnt = Counter(c); total = 0
    for P in itertools.combinations(range(L), 2):
        peak = min(s for s in range(L) if s not in P)
        a, b = P; capA = K + a; capB = K + b
        for v0 in sorted(set(cnt)):
            if v0 < K or v0 > K + peak: continue
            c2 = cnt.copy(); c2[v0] -= 1
            if not c2[v0]: del c2[v0]
            smalls = sorted(v for v in c2 if v < v0)
            if len(smalls) < K: continue
            for T in itertools.combinations(smalls, K):
                c3 = c2.copy()
                for t in T: c3[t] -= 1
                r1, r2 = sorted(c3.elements())
                if r1 == r2:
                    total += 1 if (r1 <= capA and r1 <= capB) else 0
                else:
                    total += (1 if (r1 <= capA and r2 <= capB) else 0) \
                           + (1 if (r2 <= capA and r1 <= capB) else 0)
    return total

def run(K):
    n = 2*K+3; L = n-K; sizes = [K+1+i for i in range(L)]
    combos = list(itertools.combinations(range(L), K+1))
    t0 = time.time()
    pid = tuple(range(K))
    cov = covered(K, pid, sizes, L, combos)
    I = Counter()
    for w, Ps in cov.items(): I[tuple(sorted(w))] += len(Ps)
    bad = 0
    for c, v in I.items():
        j = Jc(c, K, L)
        if j != v:
            bad += 1
            if bad <= 3: print(f"  MISMATCH c={c}: I={v} J={j}", flush=True)
    print(f"K={K}: classes={len(I)} formula-match={'YES' if bad==0 else f'NO {bad}'} "
          f"({time.time()-t0:.0f}s)", flush=True)

if __name__ == "__main__":
    for a in sys.argv[1:] or ['4']:
        run(int(a))
    print('DONE', flush=True)
