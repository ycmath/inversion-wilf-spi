# rungK2_ob.py — fine structure of the Ob block (O0b-covered U's).
# U = 2-insertion supersequence of pi' = pi[1:] (values pi'set = {0..K-1}-pi[0]),
# extras {a,b} = multiset(U) - pi'set. Verifies:
#  F-c1..c4: N0b per extras-case closed formulas; c5 measured (table).
#  F-Oa: O0b&O0a <=> extras contain pi[0]; count = N_Oa(other extra).
#  F-O2: O0b&O2 = {(v,pi): K<=v<=K+2} + defect U (iff SPI-TRUE, extras=(t,h)).
#  F-only: Obonly (O0b & !O0a & !O2) sigma-free per word class mod defect -1.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import spi_true

def pattern(seq):
    return tuple(sum(1 for t in seq if t < x) for x in seq)

def run(K, dump_c5=False):
    perms = list(itertools.permutations(range(K)))
    t0 = time.time()
    base = perms[0]
    ObonlyAll = {}; dwc = {}
    viol = Counter(); c5tab = {}
    for pi in perms:
        pset = set(range(K)) - {pi[0]}
        pp = [x for x in pi[1:]]           # pi' as list
        pfull = list(pi)
        Us = set()
        for d in range(K + 1):
            for e in range(d + 1, K + 1):
                for zd in range(K + 3 + d):
                    for ze in range(K + 3 + e):
                        rest = iter(pp)
                        U = [zd if p == d else ze if p == e else next(rest)
                             for p in range(K + 1)]
                        Us.add(tuple(U))
        N0b = Counter(); NOa = Counter(); NO2 = Counter(); Nboth = Counter()
        Obonly = Counter(); mhist = Counter()
        for U in Us:
            ext = Counter(U) - Counter(pp)
            a, b = sorted(ext.elements())
            wc = tuple(sorted((K, pi[0]) + U))
            # D2 multiplicity
            m = 0
            for d in range(K + 1):
                for e in range(d + 1, K + 1):
                    if [U[p] for p in range(K + 1) if p not in (d, e)] == pp:
                        m += 1
            o0a = any([U[p] for p in range(K + 1) if p != f] == pfull
                      for f in range(K + 1))
            tl = U[1:]
            o2 = (len(set(tl)) == K and max(tl) < U[0] and pattern(tl) == pi)
            N0b[wc] += 1
            if o0a: NOa[wc] += 1
            if o2: NO2[wc] += 1
            if o0a and o2: Nboth[wc] += 1
            if not o0a and not o2: Obonly[wc] += 1
            # case formulas
            ina, inb = a in pset, b in pset
            case = ('c5' if ina and inb and a != b else 'c4' if ina and a == b
                    else 'c3' if (ina != inb) else 'c2' if a == b else 'c1')
            mhist[(case, m)] += 1
            key = (case, a, b)
            c5tab.setdefault((pi, key), Counter())[wc] = None  # placeholder
            # predicted N0b contribution is per-class; collect per (case,a,b)
            c5tab[(pi, key)][wc] = N0b[wc]  # will be overwritten; final = total
            # verify Oa membership claim
            if o0a and pi[0] not in ext: viol['OaExt'] += 1
        # per-class formula checks (per extras determined by wc)
        for wc, n in N0b.items():
            ext = Counter(wc) - Counter(sorted(pset | {pi[0], K}))
            a, b = sorted(ext.elements())
            ina, inb = a in pset, b in pset
            if ina and inb and a != b: pred = None  # c5 measured
            elif ina and a == b: pred = K * (K - 1) // 2
            elif ina != inb:
                out = b if inb is False else a
                pred = (K - 1) * (K + 1 - max(0, out - K - 2))
            elif a == b: pred = sum(1 for d in range(K + 1) for e in range(d + 1, K + 1)
                                    if a <= K + 2 + d)
            else: pred = sum((1 if a <= K + 2 + d else 0) + (1 if b <= K + 2 + d else 0)
                             for d in range(K + 1) for e in range(d + 1, K + 1)
                             if max(a, b) <= K + 2 + e) if False else \
                 sum((x <= K + 2 + d and y <= K + 2 + e)
                     for d in range(K + 1) for e in range(d + 1, K + 1)
                     for x, y in ((a, b), (b, a)))
            if pred is not None and n != pred:
                viol['N0b'] += 1
                if viol['N0b'] <= 4:
                    print(f"  N0b-VIOL pi={pi} ext=({a},{b}) n={n} pred={pred}", flush=True)
            # Oa prediction
            if pi[0] in (a, b):
                z = b if a == pi[0] else a
                predOa = K if z < K else K + 1 - max(0, z - K - 2)
            else: predOa = 0
            if NOa[wc] != predOa:
                viol['NOa'] += 1
                if viol['NOa'] <= 4:
                    print(f"  NOa-VIOL pi={pi} ext=({a},{b}) n={NOa[wc]} pred={predOa}", flush=True)
            # O2 prediction
            predO2 = (1 if (pi[0] in (a, b) and K <= max(a, b) <= K + 2
                            and min(a, b) == pi[0]) else 0) \
                   + (1 if (spi_true(pi, K) and K <= a < b <= K + 2) else 0)
            if NO2[wc] != predO2:
                viol['NO2'] += 1
                if viol['NO2'] <= 4:
                    print(f"  NO2-VIOL pi={pi} ext=({a},{b}) n={NO2[wc]} pred={predO2} SPI={spi_true(pi,K)}", flush=True)
            predBoth = 1 if (pi[0] in (a, b) and K <= max(a, b) <= K + 2
                             and min(a, b) == pi[0]) else 0
            if Nboth[wc] != predBoth: viol['Nboth'] += 1
        ObonlyAll[pi] = Obonly
        if spi_true(pi, K):
            dwc[pi] = sorted(tuple(sorted(tuple([K]) + tuple(range(K)) + (t, h)))
                             for t, h in ((K, K+1), (K, K+2), (K+1, K+2)))
    # cross-sigma: Obonly sigma-free mod defect
    for pi in perms:
        d = {c: ObonlyAll[pi][c] - ObonlyAll[base][c]
             for c in set(ObonlyAll[pi]) | set(ObonlyAll[base])
             if ObonlyAll[pi][c] != ObonlyAll[base][c]}
        tT, bT = spi_true(pi, K), spi_true(base, K)
        exp = {} if tT == bT else ({c: -1 for c in dwc[pi]} if tT else {c: +1 for c in dwc[base]})
        if d != exp:
            viol['Obonly'] += 1
            if viol['Obonly'] <= 3:
                print(f"  Obonly-VIOL pi={pi} diff={dict(list(d.items())[:4])} exp={exp}", flush=True)
    # c5 table: measured N0b for c5 classes, base sigma
    if dump_c5:
        pi = base; pset = set(range(K)) - {pi[0]}
        seen = set()
        for (p, (case, a, b)), wcs in list(c5tab.items()):
            if p != base or case != 'c5' or (a, b) in seen: continue
            seen.add((a, b))
            for wc, n in list(wcs.items())[:1]:
                print(f"  c5 K={K} ext=({a},{b}) N0b={n}", flush=True)
    print(f"K={K}: sigmas={len(perms)} mult-hist={dict(sorted(mhist.items()))}", flush=True)
    print(f"K={K}: viol={dict(viol)} ({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

if __name__ == "__main__":
    bad = 0
    for K in [int(a) for a in sys.argv[1:]] or [4]:
        bad += run(K, dump_c5=True)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
