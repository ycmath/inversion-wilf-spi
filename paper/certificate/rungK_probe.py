# rungK_probe.py — O4-크럭스 리드 프로브 (조타: 후-조타 기록 3)
# Q1: SPI-TRUE sigma의 Lemma-5 defect word 3개는 각각 m=2 (excess 1)인가?
# Q2: X_sigma의 value-multiset 클래스 분해 X_class(sigma)는 sigma-불변인가
#     (defect 기여 제외 시)? — 성립 시 크럭스가 클래스별 국소 문제로 분해된다.
# Q3: 불변 실패 시, 클래스 간 이동(transfer)의 구조는? (최소 반례 기록)
import itertools, sys, io, time
from collections import Counter, defaultdict
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
from local_verify_L6 import covered, spi_true, defect_words

def run(K):
    n = 2*K+3; L = n-K
    sizes = [K+1+i for i in range(L)]
    combos = list(itertools.combinations(range(L), K+1))
    perms = list(itertools.permutations(range(K)))
    t0 = time.time()
    Xcls = {}; dwm = Counter(); dw_not_multi = 0; res = Counter()
    for pi in perms:
        cov = covered(K, pi, sizes, L, combos)
        dws = set(defect_words(K, pi))
        # Q1: defect word m 실측
        for w in dws:
            m = len(cov.get(w, ()))
            dwm[m] += 1
            if m < 2: dw_not_multi += 1
        # Q2: 클래스 = 값 multiset (sigma-독립 라벨), defect 기여 분리
        cls = Counter()
        for w, Ps in cov.items():
            if len(Ps) < 2: continue
            c = tuple(sorted(w))
            cls[c] += len(Ps) - 1
            if w in dws:
                cls[('DW', c)] += len(Ps) - 1  # 진단용 병기
        Xcls[pi] = cls
        res['X-total-' + ('T' if spi_true(pi, K) else 'F')] = \
            max(res['X-total-' + ('T' if spi_true(pi, K) else 'F')],
                sum(v for k, v in cls.items() if k[0] != 'DW'))
    # 클래스별 상수성 검사: defect-제외 X_class가 전 sigma 동일한가
    base = None; viol = []
    for pi in perms:
        eff = Counter()
        for k, v in Xcls[pi].items():
            if k[0] == 'DW': continue
            eff[k] += v
        # defect 기여를 빼서 비교 (SPI-TRUE만 보정)
        if spi_true(pi, K):
            for k, v in Xcls[pi].items():
                if k[0] == 'DW':
                    eff[k[1]] -= v
        eff = Counter({k: v for k, v in eff.items() if v})
        if base is None:
            base = eff; base_pi = pi
        elif eff != base:
            viol.append(pi)
            if len(viol) <= 2:
                d1 = {k: v for k, v in base.items() if eff.get(k, 0) != v}
                d2 = {k: v for k, v in eff.items() if base.get(k, 0) != v}
                print(f"  CLASS-VIOL pi={pi} vs {base_pi}: base-only={dict(list(d1.items())[:5])} pi-only={dict(list(d2.items())[:5])}", flush=True)
    print(f"K={K}: perms={len(perms)} defect-m-hist={dict(dwm)} dw-not-multi={dw_not_multi} "
          f"class-invariant={'YES' if not viol else f'NO ({len(viol)}/{len(perms)} viol)'} "
          f"classes={len(base) if base else 0} ({time.time()-t0:.0f}s)", flush=True)
    print(f"  {dict(res)}", flush=True)

if __name__ == "__main__":
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
    print('DONE', flush=True)
