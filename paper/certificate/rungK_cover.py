# rungK_cover.py — rung K crux probe: RAW per-class I_c / C_c census.
# H1: raw I_c (no defect correction) is sigma-invariant per class.
# H2: raw C_c(sigma) = C_c(base FALSE sigma) - [sigma SPI-TRUE]*[c in 3 dw classes].
# (rungK_reduction tested the DEFECT-CORRECTED I_c/C_c; its violation counts
#  14/24, 86/120 equal #SPI-FALSE exactly, suggesting the correction itself
#  broke the comparison. This probe tests the raw quantities.)
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered, spi_true, defect_words

def run(K):
    n = 2*K+3; L = n-K; sizes = [K+1+i for i in range(L)]
    combos = list(itertools.combinations(range(L), K+1))
    perms = list(itertools.permutations(range(K)))
    t0 = time.time(); Iall = {}; Call = {}; dwcls = None
    for pi in perms:
        cov = covered(K, pi, sizes, L, combos)
        I = Counter(); C = Counter()
        for w, Ps in cov.items():
            c = tuple(sorted(w)); I[c] += len(Ps); C[c] += 1
        Iall[pi] = I; Call[pi] = C
        if dwcls is None and spi_true(pi, K):
            dwcls = sorted(tuple(sorted(w)) for w in defect_words(K, pi))
    baseI = None; violI = 0
    for pi in perms:
        if baseI is None: baseI = Iall[pi]
        elif Iall[pi] != baseI: violI += 1
    fbase = next(Call[pi] for pi in perms if not spi_true(pi, K))
    res = Counter(); ex = []
    for pi in perms:
        C = Call[pi]
        diff = {c: C[c] - fbase[c] for c in set(C) | set(fbase) if C[c] != fbase[c]}
        if not spi_true(pi, K):
            res['F-ok' if not diff else 'F-VIOL'] += 1
        else:
            expect = {c: -1 for c in dwcls}
            ok = (diff == expect)
            res['T-ok' if ok else 'T-VIOL'] += 1
            if not ok and len(ex) < 2: ex.append((pi, dict(list(diff.items())[:4])))
    print(f"K={K}: raw-I_c-invariant={'YES' if violI==0 else f'NO {violI}'} "
          f"C-census={dict(res)} ({time.time()-t0:.0f}s)", flush=True)
    print(f"  dw-classes={dwcls}", flush=True)
    for e in ex: print(f"  T-VIOL sample {e}", flush=True)

if __name__ == "__main__":
    for a in sys.argv[1:] or ['4']:
        run(int(a))
    print('DONE', flush=True)
