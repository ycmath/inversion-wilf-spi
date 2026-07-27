# rungK2_parts.py — probe for the K2 four-block partition of covered words.
# Blocks (word level, priority order): A = has O2 occ ({0,1}); B = no O2 but some
# O1 ({0,x}); Oa = neither, some O0a ({1,x}); Ob = only O0b ({x,y}, x,y>=2).
# Hypotheses:
#  HP1: per class, |A_c| sigma-free.       HP2: per class, |B_c| sigma-free.
#  HP3: per class, |Oa_c| sigma-free.
#  HP4: per class, |Ob_c| = sigma-free with -1 exactly on the 3 defect classes
#       iff sigma SPI-TRUE.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered, spi_true, defect_words

def block(Ps):
    has2 = has1 = has0a = has0b = False
    for P in Ps:
        P = tuple(sorted(P))
        if P == (0, 1): has2 = True
        elif P[0] == 0: has1 = True
        elif P[0] == 1: has0a = True
        else: has0b = True
    if has2: return 'A'
    if has1: return 'B'
    if has0a: return 'Oa'
    return 'Ob'

def run(K, sigmas=None):
    L = K + 3; sizes = [K + 1 + i for i in range(L)]
    combos = list(itertools.combinations(range(L), K + 1))
    perms = sigmas or list(itertools.permutations(range(K)))
    t0 = time.time()
    data = {}   # pi -> {block: Counter(class)}
    dwc = {}    # pi (TRUE) -> defect classes
    for pi in perms:
        cov = covered(K, pi, sizes, L, combos)
        bc = {b: Counter() for b in ('A', 'B', 'Oa', 'Ob')}
        for w, Ps in cov.items():
            bc[block(Ps)][tuple(sorted(w))] += 1
        data[pi] = bc
        if spi_true(pi, K):
            dwc[pi] = sorted(tuple(sorted(w)) for w in defect_words(K, pi))
    base = perms[0]  # compare everyone against perms[0]
    viol = Counter()
    dwsets = set(tuple(v) for v in dwc.values())
    for pi in perms:
        for b in ('A', 'B', 'Oa'):
            d = {c: data[pi][b][c] - data[base][b][c]
                 for c in set(data[pi][b]) | set(data[base][b])
                 if data[pi][b][c] != data[base][b][c]}
            if d:
                viol[b] += 1
                if viol[b] <= 2:
                    ex = list(d.items())[:3]
                    print(f"  {b}-VIOL pi={pi} diff={ex}", flush=True)
        # Ob: expected diff = -1 on dw classes iff pi TRUE differs from base
        d = {c: data[pi]['Ob'][c] - data[base]['Ob'][c]
             for c in set(data[pi]['Ob']) | set(data[base]['Ob'])
             if data[pi]['Ob'][c] != data[base]['Ob'][c]}
        tT = spi_true(pi, K); bT = spi_true(base, K)
        if tT == bT: exp = {}
        elif tT: exp = {c: -1 for c in dwc[pi]}
        else: exp = {c: +1 for c in dwc[base]}
        if d != exp:
            viol['Ob'] += 1
            if viol['Ob'] <= 2:
                print(f"  Ob-VIOL pi={pi} diff={dict(list(d.items())[:4])} exp={exp}", flush=True)
    tots = {b: sum(data[base][b].values()) for b in ('A', 'B', 'Oa', 'Ob')}
    print(f"K={K}: sigmas={len(perms)} base={base} SPI(base)={spi_true(base, K)} "
          f"dw-class-sets-distinct={len(dwsets)}", flush=True)
    print(f"K={K}: base-block-totals={tots} "
          f"viol=A:{viol['A']} B:{viol['B']} Oa:{viol['Oa']} Ob:{viol['Ob']} "
          f"({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

if __name__ == "__main__":
    bad = 0
    for K in [int(a) for a in sys.argv[1:]] or [4]:
        bad += run(K)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
