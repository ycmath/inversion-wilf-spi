# rungK2A_e2e.py -- AUDIT probe (rung K2 adversarial).
# Independent end-to-end test of RUNGK2_crux.md T6: reconstruct C_c ENTIRELY
# from the paper's closed formulas (T2 A_c, T3 B_c, T4 Oa_c, T5.5 Ob_c^0
# alpha-delta table) using ONLY the class multiset c and K, then compare with
# the measured #distinct covered words of class c from the covered() oracle.
# The crux never assembles the formulas; it only checks blocks separately or
# relative sigma-freeness.  This closes that loop.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered, spi_true

# ---------- T3 ingredients (doc L3.2 / L3.4 / L3.5) ----------
def triples(cls, K, m):
    tot = 0
    for z in set(cls):
        T = list(cls); T.remove(z)
        if len(set(T)) == K and max(T) < m:
            tot += K + 1 - max(0, z - K - 2)
    return tot

def excess(cls, K, m):
    tot = 0
    for z in set(cls):
        T = list(cls); T.remove(z)
        if len(set(T)) == K and max(T) < m and z < m:
            t = sorted(T)
            for r in range(K):
                lo = t[r-1] if r >= 1 else -1
                hi = t[r+1] if r + 1 < K else 10**9
                if lo < z < hi: tot += 1
    return tot

def N12(cls, K, m):
    n = 0
    for v in set(cls):
        S = list(cls); S.remove(v)
        if len(set(S)) == K and max(S) < min(v, m) and v <= K + 2:
            n += 1
    return n

# ---------- T4 ingredients ----------
def NOa(u, K):
    d = Counter(u) - Counter(range(K))
    if sum((Counter(range(K)) - Counter(u)).values()) != 0: return 0
    z = list(d.elements())
    if len(z) != 1: return 0
    z = z[0]
    return K if z < K else K + 1 - max(0, z - K - 2)

def NOaO2(u, K):
    d = Counter(u) - Counter(range(K))
    if sum((Counter(range(K)) - Counter(u)).values()) != 0: return 0
    z = list(d.elements())
    if len(z) != 1: return 0
    return 1 if K <= z[0] <= K + 2 else 0

# ---------- the four block formulas, class-only ----------
def predA(c, K):
    m = Counter(c); n = 0
    for w0 in set(m):
        if w0 > K: continue
        m1 = m - Counter([w0])
        for w1 in set(m1):
            if w1 > K + 1: continue
            m2 = m1 - Counter([w1])
            for v in set(m2):
                T = list((m2 - Counter([v])).elements())
                if len(set(T)) == K and max(T) < v <= K + 2: n += 1
    return n

def predB(c, K):
    m = Counter(c); n = 0
    for w0 in set(m):
        if w0 > K: continue
        m1 = m - Counter([w0])
        for w1 in set(m1):
            if w1 not in (K, K + 1): continue
            u = tuple(sorted((m1 - Counter([w1])).elements()))
            n += triples(u, K, w1) - excess(u, K, w1) - N12(u, K, w1)
    return n

def predOa(c, K):
    m = Counter(c)
    if m[K] < 1: return 0
    m1 = m - Counter([K]); n = 0
    for w1 in set(m1):
        if w1 > K - 1: continue
        u = tuple(sorted((m1 - Counter([w1])).elements()))
        n += NOa(u, K) - NOaO2(u, K)
    return n

def predOb0(c, K):
    """T5.5 alpha-delta table: the sigma-free part of Ob_c."""
    ext = Counter(c) - Counter(range(K + 1))          # {0..K-1, K}
    if sum((Counter(range(K + 1)) - Counter(c)).values()) != 0: return 0
    e = sorted(ext.elements())
    if len(e) != 2: return 0
    a, b = e
    mcap = lambda x: max(0, x - K - 2)
    if b < K:
        if a == b: return K * (K - 1) // 2                      # alpha
        return K * K - K - 1                                    # beta
    if a < K <= b: return (K - 1) * (K + 1 - mcap(b))           # gamma
    # delta: c1 / c2 raw counts
    if a == b:
        return sum(1 for p in range(K + 1) for q in range(p + 1, K + 1)
                   if a <= K + 2 + p)
    return sum(1 for p in range(K + 1) for q in range(K + 1)
               if p != q and a <= K + 2 + p and b <= K + 2 + q)

def defect_classes(K):
    base = tuple(range(K)) + (K,)
    return set(tuple(sorted(base + (t, h)))
               for t, h in ((K, K + 1), (K, K + 2), (K + 1, K + 2)))

def run(K, sigmas=None):
    L = K + 3; sizes = [K + 1 + i for i in range(L)]
    combos = list(itertools.combinations(range(L), K + 1))
    perms = sigmas or list(itertools.permutations(range(K)))
    dcl = defect_classes(K)
    t0 = time.time(); viol = Counter(); shown = 0
    predcache = {}
    for pi in perms:
        cov = covered(K, pi, sizes, L, combos)
        meas = Counter()
        for w in cov: meas[tuple(sorted(w))] += 1
        T = spi_true(pi, K)
        for c in meas:
            if c not in predcache:
                predcache[c] = (predA(c, K), predB(c, K),
                                predOa(c, K), predOb0(c, K))
            A, B, Oa, Ob0 = predcache[c]
            pred = A + B + Oa + Ob0 - (1 if (T and c in dcl) else 0)
            if pred != meas[c]:
                viol['C'] += 1
                if shown < 6:
                    shown += 1
                    print(f"  C-VIOL K={K} pi={pi} c={c} meas={meas[c]} "
                          f"pred={pred} (A={A} B={B} Oa={Oa} Ob0={Ob0} SPI={T})",
                          flush=True)
        # completeness: no class predicted >0 but absent from measured
        for c, (A, B, Oa, Ob0) in predcache.items():
            if c not in meas and A + B + Oa + Ob0 > 0:
                viol['missing'] += 1
    print(f"E2E K={K}: sigmas={len(perms)} classes={len(predcache)} "
          f"viol={dict(viol)} ({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

if __name__ == "__main__":
    bad = 0
    for K in [int(a) for a in sys.argv[1:]] or [4]:
        bad += run(K)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
