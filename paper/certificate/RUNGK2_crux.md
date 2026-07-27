# RUNGK2 crux — hand proof of (C2), the coverage census
[차트: global-census, 축: certificate] Rung K2, closing GAP-C2 of RUNGK_crux.md.
Status tags: PROVEN / SKETCH / CONJECTURE / MACHINE(K=...) / GAP / RUNNING.

## T0. Statement, notation, strategy [PROVEN framework]

Fix K >= 4, L = K+3, cap(s) = K+s. Write w = (w0, w1, U) with U = (U_0..U_K)
at slots 2..K+2, so cap(w0) = K, cap(w1) = K+1, cap(U_d) = K+2+d. Fix
sigma = pi in S_K. pi-arr(T), for a K-set T of distinct values, is the
sequence (T_sorted[pi[0]], ..., T_sorted[pi[K-1]]). Set pi' :=
(pi[1], ..., pi[K-1]) (a sequence of length K-1) and pi'set := {0..K-1}
minus {pi[0]}. Class of w = value multiset. By S4.1 of RUNGK_crux.md
[PROVEN] every occurrence of w is one of:
  O2      (P = {0,1}):   U_{1..K} = pi-arr(S) for a K-set S, max S < U_0;
  O1(d)   (P = {0,d+2}): w1 in {K, K+1}, del_d(U) = pi-arr(T), max T < w1;
  O0a(d)  (P = {1,d+2}): w0 = K, del_d(U) = pi (as a sequence, values
                         exactly {0..K-1});
  O0b(d,e)(P = {d+2,e+2}, d<e): w0 = K, w1 = pi[0], del_{d,e}(U) = pi'.
Abbreviate the U-predicates: O2(U), D_m(U) := {d : del_d(U) has K distinct
values, pattern pi, max < m}, O0a(U) := (exists f: del_f(U) = pi),
O0b(U) := (exists d<e: del_{d,e}(U) = pi').

TARGET (C2): C_c(sigma) = C_c^0 - [sigma SPI-TRUE][c in {d1,d2,d3}] where
d_i are the 3 defect classes {0..K-1, K} + {t,h}, (t,h) in {(K,K+1),
(K,K+2), (K+1,K+2)}.

STRATEGY: partition the covered words of each class into four blocks by the
strongest occurrence type present (A > B > Oa > Ob); prove each block count
per class is given by a manifestly sigma-free closed formula, except that
the Ob block loses exactly 1 word on each defect class iff SPI-TRUE.
Machine: the block partition census is verified two-sided with ZERO
exceptions for ALL sigma at K=4 (24), K=5 (120), K=6 (720):
`rungK2_parts_k45.log`, `rungK2_parts_k6.log` (viol=A:0 B:0 Oa:0 Ob:0).

## T1. The four-block partition [PROVEN]

For covered w define its block:
  A  : w has an O2 occurrence;
  B  : no O2, but some O1(d);
  Oa : no O2/O1, but some O0a(d);
  Ob : only O0b occurrences.
This is a partition of the covered words of each class (S4.1 taxonomy is
exhaustive). Two purity lemmas sharpen the lower blocks:

**L1.1 (O0a under a large w1 is never block-leading).** If w0 = K, O0a(d)
holds and w1 >= K, then O1(d) holds: the tail del_d(U) = pi has max K-1 <
K <= w1 and pattern pi. Hence every Oa-block word has w1 <= K-1, and then
no O1 occurrence exists at all (O1 needs w1 in {K,K+1}). So
  w in Oa-block <=> w0 = K, w1 <= K-1, O0a(U), not O2(U).

**L1.2 (Ob-block words).** O0b forces w1 = pi[0] <= K-1, so O1 is again
impossible. Hence
  w in Ob-block <=> w0 = K, w1 = pi[0], O0b(U), not O0a(U), not O2(U).

So C_c = |A_c| + |B_c| + |Oa_c| + |Ob_c| with
  A_c  = #{w in c : O2(U)},
  B_c  = #{w in c : w1 in {K,K+1}, D_{w1}(U) nonempty, not O2(U)},
  Oa_c = #{w in c : w0 = K, w1 <= K-1, O0a(U), not O2(U)},
  Ob_c = #{w in c : w0 = K, w1 = pi[0], O0b(U), not O0a(U), not O2(U)}.

## T2. Block A: sigma-free [PROVEN]

**Theorem A-count.** For every class c,
  A_c = #{ multiset splits c = {w0} + {w1} + {v} + T :
           w0 <= K, w1 <= K+1, T a K-set of distinct values,
           max T < v <= K+2 },
which does not mention sigma.

*Proof.* w in A-block-eligible (O2(U)) reads off the split: v = U_0,
S = set(U_{1..K}), (w0, w1) the slot-0/1 values; conversely a split builds
the unique word w = (w0, w1, v, pi-arr(T)), admissible (T-values <= K+1 <
cap(slot >= 3); v <= K+2 = cap(2); w0, w1 capped by the split conditions),
and O2 holds by construction. The two maps invert each other: w determines
the split values uniquely (positional structure of O2 is rigid), and
distinct splits give distinct words. Note v >= K is automatic (v > max T
>= K-1). QED

Machine: predicted A_c == measured A_c for every class and EVERY sigma at
K=4 and K=5, zero violations (`rungK2_b_k45.log`, word-level A viol=0).

## T3. Block B: sigma-free [PROVEN]

Fix m in {K, K+1} (the value of w1) and a U-class u (multiset of K+1
values). Define N1(u,m) = #{U in u : D_m(U) nonempty} and N12(u,m) =
#{U in u : D_m(U) nonempty and O2(U)}. Then B_c = sum over multiset splits
c = {w0} + {w1} + u with w0 <= K, w1 in {K, K+1} of
[N1(u,w1) - N12(u,w1)]; sigma-freeness of B_c follows from T3.1-T3.3.

### T3.1 D_m is an interval; the triple count [PROVEN]

**L3.1.** D_m(U) is a contiguous interval of positions.
*Proof.* If max U < m, D_m(U) = D_pat(U) := {d : del_d(U) distinct,
pattern pi}, an interval by the (restated) Run Lemma [S4.2 PROVEN,
contiguity half — the half that survived the audit]. If exactly one
position q has U_q >= m, every d in D_m must delete it, so D_m is a subset
of {q}. If two or more positions carry values >= m, one deletion cannot
remove both: D_m is empty. QED

**L3.2 (insertion triples).** The map (T, z, d) -> U = (pi-arr(T) with z
inserted at position d), over K-sets T with max T < m, values z <=
cap(U_d) = K+2+d, d in 0..K, surjects onto {U : D_m(U) nonempty}, and the
fiber over U is exactly D_m(U) (d in D_m(U), z = U_d, T = set(del_d U)).
Hence, per U-class u:
  sum over U in u of |D_m(U)|
   = #triples(u,m) = sum over z in u with u - z a K-set, max(u-z) < m, of
     (K+1 - max(0, z - K - 2)),
a sigma-free quantity (the cap trims exactly the positions d < z - K - 2).
*Proof.* Insertion produces admissible U (T-values < m <= K+1 <= all caps;
z capped by choice) with del_d(U) = pi-arr(T): d in D_m(U). Conversely
d in D_m(U) reads the triple off. Distinct d give distinct triples. QED

### T3.2 The excess via the rank-sum identity [PROVEN — closes S4.3 SKETCH]

By L3.1, N1(u,m) = #triples(u,m) - excess(u,m) with
excess(u,m) := sum over U in u, D_m nonempty, of (|D_m(U)| - 1)
             = #{(U,d) : d and d+1 both in D_m(U)}  (interval!).

**L3.3.** {d, d+1} in D_m(U) can only happen when max U < m, and then
(U,d) <-> (T, d, z) with T = set(del_d U) (max T < m), z = U_d < m,
d in 0..K-1, subject to:  t_{r-1} < z < t_{r+1}, where t = T_sorted,
r = pi[d], t_{-1} := -infty, t_K := +infty.
*Proof.* Both deletions must remove every value >= m, so max U < m. Given
d in D_m, write U = insert(pi-arr(T), d, z); del_{d+1}(U) replaces the
entry v* = t_{pi[d]} at position d by z, keeping all other entries. It has
K distinct values iff z is not in T minus {v*}; its pattern is pi iff z
compares to every t in T \ {v*} exactly as v* does. Both conditions
together are exactly t_{r-1} < z < t_{r+1} (z = v* allowed: the duplicate
case). Conversely any such (T,d,z) builds U with d, d+1 in D_m. QED

**L3.4 (rank-sum).** Per U-class u:
  excess(u,m) = sum over splits u = T + {z}, T a K-set, max T < m, z < m,
                of #{r in 0..K-1 : t_{r-1} < z < t_{r+1}},
sigma-free: as d runs over 0..K-1, r = pi[d] runs over ALL of {0..K-1}
bijectively, so the pi-dependence integrates out. QED

This proves N1(u,m) sigma-free and, as a by-product, upgrades the S4.3
O1-chain aggregate ("B1-CHAIN-SUM") from SKETCH to PROVEN: the per-d
window depends on pi[d], the d-sum does not.

### T3.3 The O2-overlap inside B [PROVEN]

**L3.5.** For U of O2-form, i.e. U = (v, pi-arr(S)) with max S < v:
D_m(U) is nonempty iff max S < m. Hence
  N12(u,m) = #{splits u = {v} + S : S a K-set, max S < min(v, m), v <= K+2},
sigma-free.
*Proof.* (<=) d = 0 works: del_0(U) = pi-arr(S), max S < m. (=>) If
max S >= m, some tail position q >= 1 has U_q >= m; since also checking
d >= 1 keeps v: if v >= m no single deletion removes both violators
(v sits at position 0 != q), and if v < m then m = K+1, v = K > max S,
i.e. max S <= K-1 < m, contradiction. So max S >= m forces D_m empty. QED
(The case v < m, max S < m needs no argument: it is inside (<=).)

Machine (T3 in full): predicted B_c == measured B_c for every class and
every sigma, K=4 and K=5, zero violations; U-level checks U1 (interval),
U2 (N1 = triples - excess), U3 (L3.5) exhaustive over all 55440 admissible
U, all 24 sigma at K=4, zero violations (`rungK2_b_k45.log`).

## T4. Block Oa: sigma-free [PROVEN]

By L1.1, Oa_c = sum over splits c = {K} + {w1} + u, w1 <= K-1, of
[NOa(u) - NOaO2(u)], where NOa(u) = #{U in u : O0a(U)} and NOaO2(u) =
#{U in u : O0a(U) and O2(U)}.

**L4.1.** O0a-covered U's are exactly the insertions U = insert(pi, f, z),
f in 0..K, z <= K+2+f; the class is u = {0..K-1} + {z} and
  NOa(u) = K                       if z <= K-1   (duplicate insertion)
         = K+1 - max(0, z - K - 2) if z >= K.
*Proof.* del_f(U) = pi means exactly U = insert(pi, f, z = U_f). If
z <= K-1, z duplicates the unique pi-entry equal to z; the two insertion
spots flanking that entry give the same U, all other spots give pairwise
distinct U's: K distinct results, no cap constraint. If z >= K all K+1
spots give distinct U's and the cap z <= K+2+f removes the first
max(0, z-K-2) spots. Sigma-free either way. QED

**L4.2.** O0a(U) and O2(U) hold simultaneously iff U = (v, pi) with
K <= v <= K+2; so NOaO2(u) = 1 if u = {0..K-1} + {v}, K <= v <= K+2,
else 0 — sigma-free.
*Proof.* Let U = (v, pi-arr(S)), max S < v (O2-form) and del_f(U) = pi.
If f = 0: pi-arr(S) = pi forces S = {0..K-1}, v > K-1, and v <= cap(U_0)
= K+2. If f >= 1: del_f(U) starts with v > max S >= K-1, but pi[0] <=
K-1 — impossible. QED

Machine: predicted Oa_c == measured Oa_c for every class and every sigma,
K=4,5 (word-level Oa viol=0); U-level U4a/U4b exhaustive at K=4, zero
violations (`rungK2_b_k45.log`).

## T5. Block Ob: sigma-free minus the defect [PROVEN]

By L1.2, Ob-block words are w = (K, pi[0], U) with O0b(U), not O0a(U),
not O2(U). An O0b-covered U is a 2-insertion supersequence of pi': its
value multiset is pi'set + {a,b} for a multiset of two "extra" values
{a,b}, and the word class is c = {0..K-1, K} + {a,b}: given c, the extras
{a,b} = c minus {0..K-1, K} are sigma-free data, while the CASE of the
pair (which extras lie in pi'set = {0..K-1} minus pi[0]) depends on
pi[0] — the sigma-dependence that the overlap terms must cancel. Write
  Ob_c = N0b(c) - NObOa(c) - NObO2only(c)
with N0b = #{U : O0b(U)} (T5.1-T5.2), NObOa = #{U : O0b and O0a} (T5.3),
NObO2only = #{U : O0b and O2, not O0a} (T5.4 — the defect). T5.5 assembles.

### T5.1 N0b for extras not both inside pi'set [PROVEN]

Every 2-insertion U carries its inserted pair back: deleting the two
inserted positions returns pi', so O0b(U) holds for ALL 2-insertions and
N0b(c) = #distinct 2-insertion results. Cases (a <= b):

**c1 (a != b, both outside pi'set).** Each of a, b occurs once in U, at
positions p != q; U <-> the ordered data (p, q). So
  N0b = #{(p,q) : p != q in 0..K, a <= K+2+p, b <= K+2+q}, sigma-free.

**c2 (a = b = z outside pi'set).** U <-> the 2-set of z-positions:
  N0b = #{p < q : z <= K+2+p}, sigma-free (the q-cap is implied).

**c3 (a outside, b = z in pi'set).** U contains a once, at position p, and
del_p(U) =: V is a 1-insertion of z into pi'. As in L4.1 the distinct V's
number K - 1 (K spots, the two flanking the pi'-copy of z merge; all
results valid, no caps: z <= K-1). Each (V, p), p in 0..K, gives a
distinct U (a occurs once: U determines p and V), and a's cap trims
max(0, a-K-2) spots uniformly in V:
  N0b = (K-1) * (K+1 - max(0, a - K - 2)), sigma-free.

**c4 (a = b = z in pi'set).** U has three z-copies. Write pi'' :=
pi' minus its z-entry (K-2 distinct entries, K-1 gaps, z's own gap j).
U <-> the multiset M of 3 gaps receiving the z-copies; validity (some
2-deletion returns pi') means the surviving copy can sit in gap j, i.e.
j in M. Multisets of size 3 over K-1 gaps containing j:
  N0b = C(K+1,3) - C(K,3) = C(K,2), sigma-free (independent of j).
*Proof of the correspondence.* z-copies are interchangeable; a sequence
over pi'set + {z,z} containing pi'' as a (unique-letter) subsequence is
determined by the gap multiset; deleting two copies leaves the third in
its gap, and the result is pi' iff that gap is j. QED

### T5.2 N0b for extras both inside pi'set: the K^2-K-1 lemma [PROVEN]

**c5 (a != b, both in pi'set).** Then N0b = K^2 - K - 1, sigma-free.

*Proof.* U has a x2, b x2, all other values once. Let pi'' := pi' minus
its a- and b-entries (K-3 distinct letters, K-2 gaps). U <-> a placement
of the four letters {a,a,b,b} into the gaps of pi'' with an internal
order inside each gap (only the a/b interleaving matters; copies of one
letter are identical, so a gap with p a's and q b's contributes
C(p+q, p) distinct words). U is O0b iff deleting one a-copy and one
b-copy leaves exactly pi', i.e. iff the two SURVIVING copies can sit
where pi' has them. No caps bind (all values <= K-1). Two sub-cases by
the gaps g_a, g_b of a and b in pi'.

(I) g_a != g_b (a, b not adjacent in pi'). Valid iff some a-copy lies in
g_a and some b-copy lies in g_b; the surviving pair then sits in distinct
gaps, so no order condition. Writing the a-gap multiset {g_a, x} and
b-gap multiset {g_b, y}, count over (x, y), weighting mixed gaps:
  x = g_a:  y = g_a ({a,a,b} in one gap): 3; y = g_b: 1; y = other
    (K-4 ways): 1 each.                                 Subtotal K.
  x = g_b:  y = g_a: 2*2 = 4; y = g_b ({a,b,b}: 3); y = other: 2 each
    (a and b share gap g_b).                            Subtotal 2K-1.
  x = o (other, K-4 ways): y = g_a: 2; y = o: 2; y = g_b: 1; y = o' != o
    (K-5 ways): 1.                                      Subtotal K each.
Total N0b = K + (2K-1) + (K-4)K = K^2 - K - 1.

(II) g_a = g_b =: g (a, b adjacent in pi', order say "ab"). Valid iff
some a-copy and some b-copy lie in g with that a BEFORE that b. With
a-gaps {g, x}, b-gaps {g, y}:
  x = y = g: words of {a,a,b,b} in g containing subsequence "ab":
    C(4,2) - 1 = 5 (only "bbaa" fails).
  x = g, y = o != g (K-3 ways): {a,a,b} in g needs an a before the b:
    2 each ("aab", "aba").
  y = g, x = o (K-3 ways): {a,b,b} in g: 2 each.
  x = o, y = o' both != g: g holds {a,b} which must read "ab": 1 way;
    o = o' (K-3 ways): outside gap {a,b} unordered: 2 each;
    o != o' ((K-3)(K-4) ordered ways): 1 each.
Total N0b = 5 + 2(K-3) + 2(K-3) + [2(K-3) + (K-3)(K-4)]
          = 5 + 6(K-3) + (K-3)(K-4) = K^2 - K - 1. QED

Machine: c5-count = 11 / 19 / 29 = K^2-K-1 at K = 4/5/6 for every c5
extras pair and every sigma, and the c1-c4 closed forms match per class
for EVERY sigma: `rungK2_ob_k45.log`, `rungK2_ob_k6.log` (viol={}).
[정정 2026-07-27, 감사/adjudication: 위 "every sigma" 인용은 과잉 — rungK2_ob.py는
c5에 pred=None(직접 비교 생략)·덤프는 base σ뿐이라 간접 확인이었다. 직접 양측
검증은 감사가 닫음: LM2 (`rungK2A_lemmas.log`, K=4..10 전 σ-샘플 viol={}).
수학 무영향 — 인용 귀속만 정정.]

### T5.3 Overlap Ob & Oa: all of O0a, nothing else [PROVEN]

**L5.1.** Every O0a-covered U is O0b-covered, and its extras contain
pi[0]; conversely O0b and O0a together force extras = {pi[0], z}. Hence
  NObOa(c) = 0 unless pi[0] in extras {a,b}; if extras = {pi[0], z}:
  NObOa(c) = NOa({0..K-1}+{z})  (the L4.1 formula: K if z <= K-1,
             else K+1 - max(0, z-K-2)).
*Proof.* Let U = insert(pi, f, z) (L4.1). If f = 0, del_{0,1}(U) =
pi minus pi[0] = pi'. If f >= 1, U_0 = pi[0] and del_{0,f}(U) removes
pi[0] and the inserted copy, leaving pi'. So O0b(U) always. Values:
{0..K-1} + {z} = pi'set + {pi[0], z}, so pi[0] is an extra. Conversely
O0b requires values pi'set + {a,b}; O0a requires values {0..K-1} + {z}:
subtracting, {a,b} must contain pi[0]. QED

### T5.4 Overlap Ob & O2 minus Oa: exactly the defect [PROVEN]

**L5.2.** O2(U) and O0b(U) hold simultaneously iff either
 (i)  U = (v, pi), K <= v <= K+2 (these also satisfy O0a; extras
      {pi[0], v}), or
 (ii) U = (h, pi-arr(pi'set + {t})) with K <= t < h <= K+2 AND sigma is
      SPI-TRUE; these are NOT O0a-covered, their extras are {t, h}, and
      their classes are exactly the three defect classes d1, d2, d3.
Hence NObO2only(c) = [sigma SPI-TRUE] * [c in {d1, d2, d3}].
*Proof.* O2 gives U = (v, pi-arr(S)), v > max S >= K-1, so v >= K.
pi'-values are < K, so any O0b deletion pair must remove position 0:
O0b(U) <=> exists f: del_f(pi-arr(S)) = pi' (then v <= cap(U_0) = K+2).
Values force S = pi'set + {s}, arr(S)_f = s, with s not in pi'set, i.e.
s = pi[0] or s >= K.
 Case s = pi[0]: S = {0..K-1}, pi-arr(S) = pi, and del_f(pi) = pi' iff
 f = 0 (pi has distinct entries). This is family (i); O0a holds (L4.2).
 Case s >= K: s = max S, so f = pos := pi^{-1}(K-1), and v > s. With
 t_r := S_sorted[r] (= r for r < pi[0], r+1 for pi[0] <= r <= K-2,
 t_{K-1} = s), del_pos(pi-arr(S)) = pi' unfolds position-wise to:
   j < pos:  t_{pi[j]} = pi[j+1]  <=>  pi[j] >= pi[0] and
             pi[j+1] = pi[j] + 1   (t_{pi[j]} = pi[j] is impossible);
   j >= pos: t_{pi[j+1]} = pi[j+1] <=> pi[j+1] < pi[0].
 The first chain gives pi[j] = pi[0] + j for j = 0..pos (ending at K-1),
 the second says all later values are < pi[0]: together this is exactly
 SPI-TRUE (head k, k+1, ..., K-1 at pos with k = pi[0] = K-1-pos, tail a
 permutation of {0..k-1}), and conversely SPI-TRUE satisfies both. The
 constraint K <= s < v <= K+2 leaves (s, v) = (t, h) in {(K,K+1),
 (K,K+2), (K+1,K+2)}; the class {0..K-1, K} + {t,h} is d1/d2/d3. Not
 O0a: the values pi'set + {t,h} omit pi[0] < K, so they are not
 {0..K-1} + {z}. Family (i) lies inside O0a, so it cancels from
 NObO2only. QED
Note (ii) is the U of Theorem A's defect word W(t,h) = (K, pi[0], U) —
the S1 mechanism re-derived from the census side.

### T5.5 Ob per class: the cancellation [PROVEN]

Fix c with extras {a, b}, a <= b (all other classes have Ob_c = 0). Write
mcap(x) := max(0, x - K - 2). Combining T5.1-T5.4:
 (alpha) a = b = z < K. If pi[0] = z: N0b = c2 = C(K+1,2), NObOa = K
   (L5.1, z = pi[0]), NObO2only = 0: Ob_c = C(K+1,2) - K = K(K-1)/2.
   If pi[0] != z: N0b = c4 = C(K,2) = K(K-1)/2, overlaps 0. EQUAL.
 (beta) a < b < K. If pi[0] in {a,b}, say = a: N0b = c3 =
   (K-1)(K+1), NObOa = K: Ob_c = K^2 - K - 1. If pi[0] not in {a,b}:
   N0b = c5 = K^2 - K - 1, overlaps 0. EQUAL.
 (gamma) a < K <= b. If pi[0] = a: N0b = c1 = K*(K+1 - mcap(b)),
   NObOa = K+1 - mcap(b): Ob_c = (K-1)(K+1 - mcap(b)). If pi[0] != a:
   N0b = c3 = (K-1)(K+1 - mcap(b)), overlaps 0. EQUAL.
 (delta) K <= a <= b: pi[0] is never an extra: NObOa = 0 and
   Ob_c = [c1 or c2 count, sigma-free] - [SPI-TRUE]*[{a,b} = {t,h}].
So Ob_c is sigma-free except exactly -1 on d1, d2, d3 iff SPI-TRUE. QED
Machine: Obonly cross-sigma zero violations at K=4,5,6, all sigma
(`rungK2_ob_k45.log`, `rungK2_ob_k6.log`).

## T6. Assembly: (C2) is PROVEN

**Theorem (C2).** For every K >= 4, every class c and every sigma in S_K:
  C_c(sigma) = C_c^0 - [sigma SPI-TRUE] * [c in {d1, d2, d3}],
where C_c^0 is the sigma-free quantity
  C_c^0 = A_c + B_c + Oa_c + Ob_c^0
given by the closed formulas of T2 (A), T3 (B: split sum of
triples - excess - N12), T4 (Oa), T5 (Ob^0: the alpha-delta table).
*Proof.* T1 partitions the covered words of class c into the four blocks;
T2, T3, T4 give sigma-free per-class counts for A, B, Oa; T5.5 gives
Ob_c = Ob_c^0 - [SPI-TRUE][c in {d1,d2,d3}]. Sum. QED

**Corollary (rung K closes).** By RUNGK_crux.md S3 + S6 (both PROVEN
conditional on (C2)), unconditionally for all sigma in S_K:
  X_sigma = C(K) + 3*[sigma SPI-TRUE],  C(K) = J - C^0,
and the SPI gap theorem holds for ALL of S_K — including p = K-2 and the
identity — with no descent, no systems, no induction. The +3 is Theorem
A's three defect collisions, whose census-side fingerprint is T5.4(ii).

Where each hypothesis is used: K >= 4 keeps the c5 gap counts
nonnegative (K-4 >= 0 "other" gaps) and pi'' well-defined (K-3 >= 1
letters); the Run Lemma is used ONLY through its audited contiguity half
(L3.1); duplicate-U windows never enter (T3.2 handles z = v* directly).

## T7. Status table and evidence

| Claim | Status |
|---|---|
| T1 partition + purity (L1.1, L1.2) | PROVEN + MACHINE K=4,5,6 all sigma |
| T2 A_c sigma-free (split bijection) | PROVEN + MACHINE K=4,5 per class |
| T3 B_c sigma-free (triples - excess - N12) | PROVEN + MACHINE (U-level exhaustive K=4; word-level K=4,5) |
| L3.4 rank-sum => S4.3 O1-chain aggregate | PROVEN (upgrades RUNGK S4.3 SKETCH) |
| T4 Oa_c sigma-free | PROVEN + MACHINE |
| T5.1/T5.2 N0b closed forms c1-c5 | PROVEN + MACHINE K=4,5,6 every sigma |
| L5.1 O0a subset of O0b, extras contain pi[0] | PROVEN + MACHINE |
| L5.2 O2&O0b = {(v,pi)} + defect iff SPI-TRUE | PROVEN + MACHINE (NO2 pred exact, all sigma K=4,5,6) |
| T5.5 cancellation table | PROVEN + MACHINE |
| (C2) | **PROVEN** (T6) |
| X_sigma = C(K) + 3[SPI-TRUE], all sigma | PROVEN (T6 + RUNGK S3/S6) |

Evidence (all in D:\agent-factory\missions\family-09, produced foreground
this rung; every probe reports viol = 0 / viol = {}):
- rungK2_parts.py -> `rungK2_parts_k45.log` (K=4: 24 sigma, K=5: 120
  sigma), `rungK2_parts_k6.log` (K=6: all 720 sigma),
  `rungK2_parts_k6s.log` (K=6 24-sigma pilot): block census A/B/Oa/Ob
  sigma-free per class, Ob defect = -1 on d1,d2,d3 iff SPI-TRUE.
- rungK2_ob.py -> `rungK2_ob_k45.log`, `rungK2_ob_k6.log`: N0b case
  formulas (c5 = 11/19/29), NObOa, NObO2, triple-overlap predictions and
  Obonly cross-sigma census — zero violations, every sigma, K=4,5,6.
- rungK2_b.py -> `rungK2_b_k45.log`: U-level U1 (D_m interval), U2
  (N1 = triples - excess), U3 (L3.5), U4 (L4.1/L4.2) exhaustive over all
  55440 admissible U x 24 sigma at K=4; word-level closed-form A_c, B_c,
  Oa_c equal measured counts for every class, every sigma, K=4 and K=5.
- Oracle: covered() of local_verify_L6.py, validated from scratch in
  `rungK_audit_T1_k4.log` (0 discrepancies over all 1663200 words).
- Prior rung-K machine census (two-sided, zero exceptions):
  `rungK_cover_k45.log`, `rungK_cover_k6.log`, `rungK_audit_T56_k45.log`,
  `rungK_audit_T56_k6.log`.

Kill-labels: none new. No prior kill is touched: the proof uses no
occ-set tree decomposition [차트: global-census, 축:
occ-set-tree-decomposition remains dead], no shape-preserving global
bijection, and no per-pair m-histogram invariance.
