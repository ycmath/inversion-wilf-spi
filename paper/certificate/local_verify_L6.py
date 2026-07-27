# family-09: Lemma 6 verification at LARGE K via local (event-driven) census.
# Covered words enumerated by embedding events (Method-B); multiplicity = #occurrence
# complements; components built by window-local BFS (S1: all Psi-moves inside W_p).
# Checks (per sigma, p): every unbalanced component is a Lemma-5 defect:
#   shape (1,2)/(2,1), doubled word = W(t,h) with occurrence set exactly {A,B},
#   count per side = 3 * [side-pattern SPI-TRUE and p <= pos].
import itertools, sys, time
from collections import defaultdict

def spi_true(pi, K):
    pos = pi.index(K - 1)
    head = pi[:pos]
    k = (K - 1) - pos
    return head == tuple(range(k, K - 1)) and sorted(pi[pos+1:]) == list(range(k))

def covered(K, pi, sizes, L, combos):
    """dict word -> set of occurrence complements (2-subsets)."""
    seen = defaultdict(set)
    for cb in combos:
        comp = tuple(s for s in range(L) if s not in cb)
        j = cb[0]; rest = cb[1:]
        for v in range(K, sizes[j]):
            for valset in itertools.combinations(range(v), K):
                w0 = [None]*L; w0[j] = v; ok = True
                for k2, pos in enumerate(rest):
                    val = valset[pi[k2]]
                    if val >= sizes[pos]: ok = False; break
                    w0[pos] = val
                if not ok: continue
                for f1 in range(sizes[comp[0]]):
                    w0[comp[0]] = f1
                    for f2 in range(sizes[comp[1]]):
                        w0[comp[1]] = f2
                        seen[tuple(w0)].add(comp)
                w0[comp[0]] = None; w0[comp[1]] = None
    return seen

def occs_of_word(w, K, pi, sizes, L, combos):
    out = set()
    for cb in combos:
        vals = [w[s] for s in cb]
        v0, tail = vals[0], vals[1:]
        if any(t >= v0 for t in tail) or len(set(tail)) != K: continue
        rank = tuple(sum(1 for t in tail if t < x) for x in tail)
        if rank == pi: out.add(tuple(s for s in range(L) if s not in cb))
    return out

def swap_pair(P, p, L):
    S = [s for s in range(L) if s not in P]
    return (S[p+1], S[p+2])

def psi(w, pr):
    l = list(w); l[pr[0]], l[pr[1]] = l[pr[1]], l[pr[0]]
    return tuple(l)

def defect_words(K, pi):
    """the 3 Lemma-5 words W(t,h) for SPI-TRUE pi (else [])."""
    if not spi_true(pi, K): return []
    pos = pi.index(K - 1); k = (K - 1) - pos
    rho = pi[pos+1:]
    out = []
    for t, h in ((K, K+1), (K, K+2), (K+1, K+2)):
        w = [K, k, h] + [k+1+i for i in range(pos)] + [t] + list(rho)
        out.append(tuple(w))
    return out

def verify(K, sigmas=None, ps=None, verbose=True):
    n = 2*K+3; L = n - K
    sizes = [K+1+i for i in range(L)]
    combos = list(itertools.combinations(range(L), K+1))
    perms = sigmas or list(itertools.permutations(range(K)))
    fails = 0; checked = 0
    t0 = time.time()
    for pi in perms:
        cov_s = covered(K, pi, sizes, L, combos)
        multi_s = {w: Ps for w, Ps in cov_s.items() if len(Ps) >= 2}
        for p in (ps or range(K-1)):
            tau = list(pi); tau[p], tau[p+1] = tau[p+1], tau[p]; tau = tuple(tau)
            if pi > tau: continue          # each unordered pair once
            checked += 1
            cov_t = covered(K, tau, sizes, L, combos)
            multi_t = {w: Ps for w, Ps in cov_t.items() if len(Ps) >= 2}
            # components containing any multi word (others are trivially balanced (1,1)...
            # NOT quite: a component can be unbalanced only if some vertex has deg>=2
            # (a (1,2) needs the sigma word deg 2). All-deg-1 components are (1,1) balanced
            # since the single edge pairs one word each side. So BFS from multi words only.
            seen = set(); bad = []
            def bfs(side0, w0):
                comp = {'s': set(), 't': set()}
                stack = [(side0, w0)]
                while stack:
                    side, w = stack.pop()
                    if (side, w) in seen: continue
                    seen.add((side, w)); comp[side].add(w)
                    F = (cov_s if side=='s' else cov_t).get(w) or occs_of_word(w, K, pi if side=='s' else tau, sizes, L, combos)
                    for P in F:
                        stack.append(('t' if side=='s' else 's', psi(w, swap_pair(P, p, L))))
                return comp
            for w in multi_s:
                if ('s', w) in seen: continue
                comp = bfs('s', w)
                if len(comp['s']) != len(comp['t']): bad.append(('s', w, len(comp['s']), len(comp['t'])))
            for w in multi_t:
                if ('t', w) in seen: continue
                comp = bfs('t', w)
                if len(comp['s']) != len(comp['t']): bad.append(('t', w, len(comp['s']), len(comp['t'])))
            # expected defects
            exp_s = defect_words(K, pi) if (spi_true(pi, K) and p <= pi.index(K-1)) else []
            exp_t = defect_words(K, tau) if (spi_true(tau, K) and p <= tau.index(K-1)) else []
            bad_s = sorted(w for sd, w, a, b in bad if sd=='s' and (a,b)==(1,2))
            bad_t = sorted(w for sd, w, a, b in bad if sd=='t' and (a,b)==(2,1))
            other = [x for x in bad if (x[2],x[3]) not in ((1,2),(2,1))]
            ok = (not other) and bad_s == sorted(exp_s) and bad_t == sorted(exp_t)
            if not ok:
                fails += 1
                print(f"FAIL K={K} pi={pi} p={p}: other={other[:3]} bad_s={len(bad_s)}/{len(exp_s)} bad_t={len(bad_t)}/{len(exp_t)}", flush=True)
        if verbose and perms.index(pi) % 60 == 0:
            print(f"  {perms.index(pi)}/{len(perms)} sigma done, {time.time()-t0:.0f}s", flush=True)
    print(f"K={K}: pairs checked={checked} FAILS={fails}  ({time.time()-t0:.0f}s)", flush=True)
    return fails

if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    verify(K)
