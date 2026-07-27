# rungK2_b.py — U-level identities behind blocks B and Oa (exhaustive at K=4).
# For all admissible U (position caps K+2+d) and m in {K, K+1}:
#  U1: D_m(U) := {d: del_d(U) distinct, pattern pi, max < m} is an interval.
#  U2: #{U in class: D_m nonempty} == triples(class,m) - excess(class,m), where
#      triples = sum_z [class-z distinct, max(class-z)<m] * (K+1 - max(0,z-K-2))
#      excess  = sum_z [class-z distinct, max(class-z)<m, z<m]
#                 * #{r in 0..K-1: t_{r-1} < z < t_{r+1}}   (t = sorted(class-z))
#  U3: for O2-form U = (v, pi-arr(S)), max S < v:  D_m(U) nonempty <=> max S < m.
#  U4: N_Oa per class formula; O0a & O2 U's == {(v, pi): K <= v <= K+2}.
# Word-level assembly at K=4,5: |A_c|, |B_c|, |Oa_c| from split sums == measured.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered, spi_true

def pattern(seq):
    return tuple(sum(1 for t in seq if t < x) for x in seq)

def Dm(U, K, pi, m):
    out = []
    for d in range(K + 1):
        t = U[:d] + U[d+1:]
        if len(set(t)) == K and max(t) < m and pattern(t) == pi:
            out.append(d)
    return out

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

def ulevel(K):
    pi_all = list(itertools.permutations(range(K)))
    viol = Counter(); t0 = time.time()
    ranges = [range(K + 3 + d) for d in range(K + 1)]
    for pi in pi_all:
        cnt = {m: Counter() for m in (K, K + 1)}
        oaset = set(); oa2set = set()
        for U in itertools.product(*ranges):
            for m in (K, K + 1):
                D = Dm(U, K, pi, m)
                if D and D != list(range(D[0], D[-1] + 1)): viol['U1'] += 1
                if D: cnt[m][tuple(sorted(U))] += 1
            # U3: O2-form
            tl = U[1:]
            if len(set(tl)) == K and max(tl) < U[0] and pattern(tl) == pi:
                for m in (K, K + 1):
                    if bool(Dm(U, K, pi, m)) != (max(tl) < m): viol['U3'] += 1
            # U4 collect
            if any(len(set(U[:f] + U[f+1:])) == K
                   and list(U[:f] + U[f+1:]) == list(pi) for f in range(K + 1)):
                oaset.add(U)
                if len(set(tl)) == K and max(tl) < U[0] and pattern(tl) == pi:
                    oa2set.add(U)
        for m in (K, K + 1):
            for cls, n in cnt[m].items():
                if n != triples(cls, K, m) - excess(cls, K, m):
                    viol['U2'] += 1
                    if viol['U2'] <= 4:
                        print(f"  U2-VIOL pi={pi} m={m} cls={cls} n={n} "
                              f"pred={triples(cls,K,m)}-{excess(cls,K,m)}", flush=True)
        # U4 check
        oac = Counter(tuple(sorted(U)) for U in oaset)
        for cls, n in oac.items():
            z = (Counter(cls) - Counter(range(K)))
            z = list(z.elements())[0]
            pred = K if z < K else K + 1 - max(0, z - K - 2)
            if n != pred: viol['U4a'] += 1
        exp2 = set(tuple([v] + list(pi)) for v in range(K, K + 3))
        if oa2set != exp2:
            viol['U4b'] += 1
            print(f"  U4b-VIOL pi={pi} extra={sorted(oa2set-exp2)[:2]} missing={sorted(exp2-oa2set)[:2]}", flush=True)
    nU = 1
    for r in ranges: nU *= len(r)
    print(f"U-level K={K}: U-space={nU} sigmas={len(pi_all)} viol={dict(viol)} "
          f"({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

def NOa_cls(cls, K):
    d = Counter(cls) - Counter(range(K))
    if len(list(d.elements())) != 1 or len(set(cls)) + (1 if len(set(cls)) == K else 0) < K:
        pass
    if Counter(cls) - Counter(range(K)) != d: return 0
    if not all(Counter(cls)[x] >= 1 for x in range(K)): return 0
    z = list(d.elements())
    if len(z) != 1: return 0
    z = z[0]
    return K if z < K else K + 1 - max(0, z - K - 2)

def wordlevel(K):
    L = K + 3; sizes = [K + 1 + i for i in range(L)]
    combos = list(itertools.combinations(range(L), K + 1))
    pi_all = list(itertools.permutations(range(K)))
    viol = Counter(); t0 = time.time()
    for pi in pi_all:
        cov = covered(K, pi, sizes, L, combos)
        A = Counter(); B = Counter(); Oa = Counter()
        for w, Ps in cov.items():
            Ps = set(tuple(sorted(P)) for P in Ps)
            wc = tuple(sorted(w))
            if (0, 1) in Ps: A[wc] += 1
            elif any(P[0] == 0 for P in Ps): B[wc] += 1
            elif any(P[0] == 1 for P in Ps): Oa[wc] += 1
        # predicted per class
        for wc in set(A) | set(B) | set(Oa):
            m = Counter(wc)
            # A: splits (w0<=K, w1<=K+1, v, T distinct, max T < v)
            predA = 0
            for w0 in set(m):
                if w0 > K: continue
                m1 = m - Counter([w0])
                for w1 in set(m1):
                    if w1 > K + 1: continue
                    m2 = m1 - Counter([w1])
                    for v in set(m2):
                        T = list((m2 - Counter([v])).elements())
                        if len(set(T)) == K and max(T) < v <= K + 2:
                            predA += 1
            if predA != A[wc]:
                viol['A'] += 1
                if viol['A'] <= 3: print(f"  Aw-VIOL pi={pi} wc={wc} {A[wc]} pred={predA}", flush=True)
            # B: splits w1 in {K,K+1}: N1 - N12
            predB = 0
            for w0 in set(m):
                if w0 > K: continue
                m1 = m - Counter([w0])
                for w1 in set(m1):
                    if w1 not in (K, K + 1): continue
                    ucls = tuple(sorted((m1 - Counter([w1])).elements()))
                    n1 = triples(ucls, K, w1) - excess(ucls, K, w1)
                    # N12 = #{(v,S): S+v=ucls, S distinct, max S < min(v, m)}
                    n12 = 0
                    for v in set(ucls):
                        S = list(ucls); S.remove(v)
                        if len(set(S)) == K and max(S) < min(v, w1) and v <= K + 2:
                            n12 += 1
                    predB += n1 - n12
            if predB != B[wc]:
                viol['B'] += 1
                if viol['B'] <= 3: print(f"  Bw-VIOL pi={pi} wc={wc} {B[wc]} pred={predB}", flush=True)
            # Oa: splits w0=K, w1<=K-1: N_Oa - [ucls == {0..K-1}+v, K<=v<=K+2]
            predOa = 0
            if m[K] >= 1:
                m1 = m - Counter([K])
                for w1 in set(m1):
                    if w1 > K - 1: continue
                    ucls = tuple(sorted((m1 - Counter([w1])).elements()))
                    n = NOa_cls(ucls, K)
                    d = Counter(ucls) - Counter(range(K))
                    zz = list(d.elements())
                    if n and len(zz) == 1 and K <= zz[0] <= K + 2 \
                       and Counter(ucls) - Counter([zz[0]]) == Counter(range(K)):
                        n -= 1
                    predOa += n
            if predOa != Oa[wc]:
                viol['Oa'] += 1
                if viol['Oa'] <= 3: print(f"  Oaw-VIOL pi={pi} wc={wc} {Oa[wc]} pred={predOa}", flush=True)
    print(f"word-level K={K}: viol={dict(viol)} ({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

if __name__ == "__main__":
    bad = ulevel(4)
    for K in (4, 5):
        bad += wordlevel(K)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
