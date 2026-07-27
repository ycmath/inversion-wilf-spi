# rungK2A_lemmas.py -- AUDIT: direct tests of the three load-bearing HAND lemmas
# of RUNGK2_crux.md, at K well beyond the crux's K<=6 evidence.
#   LM1 (L3.3, the duplicate-U habitat of the prior rung's BROKEN run lemma):
#        for U = insert(pi-arr(T), d, z),  {d,d+1} subset of D_m(U)
#        <=>  t_{r-1} < z < t_{r+1}  with r = pi[d]   (z = t_r allowed).
#        Every U with d,d+1 in D_m arises this way, so this is two-sided.
#   LM2 (T5.2 c5): a != b both in pi'set  =>  #distinct 2-insertions = K^2-K-1,
#        independent of pi and of whether a,b are adjacent in pi'.
#   LM3 (L5.2): O2-form U that are also O0b are exactly
#        {(v,pi): K<=v<=K+2}  plus, iff SPI-TRUE, {(h, pi-arr(pi'set+{t}))}.
import itertools, sys, io, time
from collections import Counter
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import spi_true

def pattern(seq):
    return tuple(sum(1 for t in seq if t < x) for x in seq)

def arr(pi, S):
    t = sorted(S)
    return tuple(t[r] for r in pi)

def Dm(U, K, pi, m):
    out = []
    for d in range(K + 1):
        t = U[:d] + U[d+1:]
        if len(set(t)) == K and max(t) < m and pattern(t) == pi:
            out.append(d)
    return out

def LM1(K, pi, viol):
    for m in (K, K + 1):
        for T in itertools.combinations(range(m), K):
            base = arr(pi, T); t = sorted(T)
            for d in range(K):                      # need d+1 <= K
                r = pi[d]
                for z in range(m):
                    U = base[:d] + (z,) + base[d:]
                    if z > K + 2 + d: continue      # slot cap
                    D = Dm(U, K, pi, m)
                    got = (d in D) and (d + 1 in D)
                    lo = t[r-1] if r >= 1 else -1
                    hi = t[r+1] if r + 1 < K else 10**9
                    if got != (lo < z < hi): viol['LM1'] += 1
                    if D and D != list(range(D[0], D[-1] + 1)): viol['LM1-int'] += 1

def LM2(K, pi, viol):
    pp = tuple(pi[1:]); pset = set(range(K)) - {pi[0]}
    for a, b in itertools.combinations(sorted(pset), 2):
        Us = set()
        for d in range(K + 1):
            for e in range(K + 1):
                if d == e: continue
                rest = iter(pp)
                Us.add(tuple(a if p == d else b if p == e else next(rest)
                             for p in range(K + 1)))
        if len(Us) != K * K - K - 1:
            viol['LM2'] += 1
            if viol['LM2'] <= 3:
                print(f"  LM2-VIOL K={K} pi={pi} ext=({a},{b}) n={len(Us)} "
                      f"pred={K*K-K-1}", flush=True)

def LM3(K, pi, viol):
    pset = set(range(K)) - {pi[0]}
    pp = list(pi[1:])
    got = set()
    for v in range(K, K + 3):
        for S in itertools.combinations(range(v), K):
            U = (v,) + arr(pi, S)
            o0b = any([U[p] for p in range(K + 1) if p not in (d, e)] == pp
                      for d in range(K + 1) for e in range(d + 1, K + 1))
            if o0b: got.add(U)
    exp = set((v,) + tuple(pi) for v in range(K, K + 3))
    if spi_true(pi, K):
        for t, h in ((K, K+1), (K, K+2), (K+1, K+2)):
            exp.add((h,) + arr(pi, sorted(pset | {t})))
    if got != exp:
        viol['LM3'] += 1
        if viol['LM3'] <= 3:
            print(f"  LM3-VIOL K={K} pi={pi} SPI={spi_true(pi,K)} "
                  f"extra={sorted(got-exp)[:2]} missing={sorted(exp-got)[:2]}", flush=True)

def run(K, nsig=None, do_lm1=True):
    allp = list(itertools.permutations(range(K)))
    if nsig and len(allp) > nsig:
        T = [p for p in allp if spi_true(p, K)]
        F = [p for p in allp if not spi_true(p, K)]
        perms = T[::max(1, len(T)//(nsig//2))][:nsig//2] + \
                F[::max(1, len(F)//(nsig//2))][:nsig//2]
    else:
        perms = allp
    viol = Counter(); t0 = time.time()
    for pi in perms:
        if do_lm1: LM1(K, pi, viol)
        LM2(K, pi, viol)
        LM3(K, pi, viol)
    print(f"LEMMAS K={K}: sigmas={len(perms)}/{len(allp)} viol={dict(viol)} "
          f"({time.time()-t0:.0f}s)", flush=True)
    return sum(viol.values())

if __name__ == "__main__":
    bad = 0
    for spec in (sys.argv[1:] or ['4']):
        K, _, n = spec.partition(':')
        bad += run(int(K), int(n) if n else None)
    print(f"TOTAL-VIOL={bad}", flush=True)
    print('DONE', flush=True)
