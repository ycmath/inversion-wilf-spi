# RUNGK crux — global identity via (DW) + (CLS)
[차트: global-census, 축: certificate] Level K, L=K+3, sizes[s]=K+1+s.
Status tags: PROVEN / SKETCH / CONJECTURE / MACHINE(K=...) / GAP.

## S0. Notation and occurrence anatomy [PROVEN]

Slots s = 0..L-1, L = K+3; cap(s) = K+s (word w admissible iff w[s] <= cap(s)
for all s; sizes[s] = K+1+s values 0..K+s). Fix sigma = pi in S_K (pattern on
ranks 0..K-1). An **occurrence** of w with complement P (a 2-subset of slots)
means: with cb = slots \ P listed increasingly, j = min(cb) (the **peak**),
w[j] > w[s] for all s in cb\{j}, the K tail values are distinct, and their
rank sequence equals pi. occ(w) = set of complements; m_w = |occ(w)|;
X_sigma = sum over covered w of (m_w - 1); class of w = sorted value multiset.

**L0.1 (peak trichotomy).** |P| = 2, so j = min(slots\P) is 0 (if 0 not in P),
1 (if 0 in P, 1 not in P), or 2 (iff P = {0,1}). Hence every occurrence has
peak slot j in {0,1,2}, and v0 := w[j] <= cap(j) = K+j.

**L0.2 (forced peak values).** The tail consists of K distinct values < v0,
so v0 >= K. Combined with L0.1: peak-0 forces v0 = K and tail set exactly
{0,...,K-1}; peak-1 forces v0 in {K, K+1}; peak-2 forces v0 in {K, K+1, K+2}.
In particular the tail set T obeys T_sorted[r] <= v0 - K + r <= r + j.

**L0.3 (forced arrangement).** Given the tail slot set (K slots, increasing
s_1 < ... < s_K) and the tail value set T, the requirement "rank sequence
= pi" places value T_sorted[pi[i]] at slot s_i — a UNIQUE arrangement.

**L0.4 (caps never bind on tails).** For peak j the tail slots satisfy
s_i >= i + j (peak 0: tail in {1..L-1}; peak 1: 0 in P so tail in {2..L-1};
peak 2: tail = {3..L-1}). The value placed at s_i is T_sorted[pi[i]] <=
pi[i] + j <= K - 1 + j < K + i + j <= cap(s_i). So the forced arrangement of
ANY admissible (P, v0, T) satisfies the slot caps, for EVERY sigma. QED

**Frames.** A *frame* for class c is F = (P, v0, T, rho) with: P a 2-subset
of slots, v0 a value of c with K <= v0 <= K + peak(P), T a K-subset of
distinct values of c\{v0} with max(T) < v0, and rho an assignment of the two
leftover values of c to the two slots of P respecting caps. By L0.3/L0.4,
each frame determines exactly one incidence (w(F,sigma), P), and every
incidence arises from exactly one frame. The frame COUNT J_c is manifestly
sigma-free; only the resulting WORD w(F,sigma) depends on sigma.

## S1. (A) Defect-word theorem (DW) [PROVEN]

Let pi be SPI-TRUE: pos = pi^{-1}(K-1), k = K-1-pos, pi = (k, k+1, ..., K-2,
K-1, rho) with rho a permutation of {0..k-1}. For (t,h) in {(K,K+1), (K,K+2),
(K+1,K+2)} (note h > t always) the Lemma-5 word is
  W(t,h): slot 0: K | slot 1: k | slot 2: h | slots 3..pos+2: k+1,...,K-1
          | slot pos+3: t | slots pos+4..K+2: rho.
Admissibility: w[0] = K = cap(0); w[2] = h <= K+2 = cap(2); all other entries
<= K+2 <= their caps. The values >= K sit exactly at slots 0, 2, pos+3.

**Theorem A.** occ(W(t,h)) = { {2, pos+3}, {0,1} }, so m = 2 (excess 1) for
each of the 3 words; total defect excess +3 per SPI-TRUE sigma.

*Proof.* (i) P = {2, pos+3} is an occurrence: peak = 0, v0 = K; tail slots
1, 3..pos+2, pos+4..K+2 carry k, k+1..K-1, rho — exactly {0..K-1}, distinct,
all < K; ranks equal values, giving (k, k+1, ..., K-1, rho) = pi.
(ii) P = {0,1} is an occurrence: peak = 2, v0 = h; tail = slots 3..K+2 with
values k+1..K-1, t, rho — distinct, and h > t (h is the larger of the pair),
h > K-1, so h is a strict max. Ranks: value k+1+i has k+i smaller values
({0..k-1} and k+1..k+i), giving ranks k..K-2 on slots 3..pos+2; t > all
others gives rank K-1 at slot pos+3; rho values rank as themselves. Rank
sequence = (k,...,K-2, K-1, rho) = pi.
(iii) No others. If 0 not in P (peak 0): the tail must avoid values >= K
= w[0], which sit at slots 2 and pos+3; both must be removed, so
P = {2, pos+3}. If 0 in P, 1 not in P (peak 1): v0 = w[1] = k <= K-1, but at
most one of the two values h, t >= K is removed by P's second slot, so the
tail retains a value > k — no occurrence. The only remaining case is
P = {0,1}, case (ii). QED

Machine: rungK_probe_k{4,5,6}.log — defect-m-hist = {2: 30/102/462},
dw-not-multi = 0, zero exceptions over all SPI-TRUE sigma, K = 4,5,6.

## S2. R1: per-class incidence count I_c is sigma-free [PROVEN]

**Theorem R1.** For every class c, I_c(sigma) := sum over covered w in c of
m_w equals the frame count J_c, hence is the SAME for all sigma in S_K.

*Proof.* Incidences (w,P) with w in class c biject with frames F: given
(w,P) read off (P, v0 = w[peak], T = tail values, rho = w restricted to P);
conversely a frame builds the unique word w(F,sigma) (L0.3) which is
admissible (peak and P-slot caps are frame conditions; tail caps are free by
L0.4) and (w(F,sigma), P) is an occurrence by construction. J_c does not
mention sigma. QED

Explicit sigma-free formula (implemented in rungK_frames.py):
  J_c = sum over 2-subsets P = {a,b}, over values v0 of c with
        K <= v0 <= K + peak(P), over K-subsets T of the distinct values of
        c - v0 lying below v0, of #(cap-respecting assignments of the two
        leftover values to slots a, b).

Machine: rungK_frames_k456.log — formula-match=YES for all 380/696/1176
covered classes (K=4/5/6); rungK_cover_k45.log + rungK_cover_k6.log —
raw-I_c-invariant=YES over ALL sigma (24/120/720), zero exceptions.

**Boundary correction.** rungK_reduction.log ("I_c and C_c individually not
sigma-invariant, only X_c is") compared DEFECT-CORRECTED I_c/C_c; its
violation counts 14/24 (K=4) and 86/120 (K=5) are exactly #SPI-FALSE — the
correction itself broke the comparison. RAW I_c is invariant (R1), and the
kill "coverage/incidence-preserving per-class maps cannot exist" is hereby
WITHDRAWN for raw counts. [차트: global-census, 축: certificate] The
excess-only constraint on correspondences was an artifact.

## S3. Reduction: (CLS) <=> coverage census [PROVEN reduction; census = C2]

Write C_c(sigma) = #distinct covered words of class c, X_c = I_c - C_c.
The three defect classes are d1 = {0..K-1, K, K, K+1}, d2 = {0..K-1, K, K,
K+2}, d3 = {0..K-1, K, K+1, K+2} (one per (t,h); sigma-independent).

**(C2) Coverage census (the reduced crux).** For every class c:
  C_c(sigma) = C_c^0 - [sigma SPI-TRUE] * [c in {d1,d2,d3}],
i.e. all sigma cover the same number of words in each class, except that a
SPI-TRUE sigma covers exactly ONE fewer word in each of the 3 defect classes.

**Proposition.** Given R1, (C2) is EQUIVALENT to (CLS) (defect-corrected X_c
sigma-invariant), and implies the global identity: summing X_c = J_c - C_c
over classes, X_sigma = (J - C^0) + 3[sigma SPI-TRUE], so C(K) = J - C^0 and
the SPI gap theorem follows for all of S_K (via X = I - C, I invariant).
*Proof.* X_c = J_c - C_c with J_c sigma-free (R1), so X_c defect-corrected
invariant <=> C_c + #dw_c*[T] invariant <=> (C2). Assembly is (A) + summing.

Machine (C2): rungK_cover_k45.log, rungK_cover_k6.log — census holds with
ZERO exceptions for all sigma at K=4 (T-ok 10, F-ok 14), K=5 (34/86),
K=6 (154/566); dw-classes match {d1,d2,d3} exactly.

**Mechanism (witness, rungK_witness_k4.log).** J_c fixed; C_c counts
DISTINCT images of the frame map F -> w(F,sigma). Under SPI-FALSE sigma the
peak-2 frame ({0,1},...) and the peak-0 frame ({2,pos+3},...) produce two
different single-covered words; under SPI-TRUE they collide into the single
defect word W(t,h) (occ = [[0,1],[2,pos+3]] in the log). Same frames, one
extra collision, one fewer distinct word — exactly (C2)'s -1.

## S4. Collision architecture toward (C2)

### S4.1 Deletion coordinates [PROVEN]
Write w = (w0, w1, U) with U = (w[2],...,w[L-1]), |U| = K+1, and del_d(U) =
U with position d removed (d = 0..K). Every occurrence is one of:
  O2:      P = {0,1}:    del_0(U) pi-arranged, max < U[0] <= K+2;
  O1(d):   P = {0,d+2}:  del_d(U) pi-arranged, max < w1 <= K+1;
  O0a(d):  P = {1,d+2}:  del_d(U) pi-arranged with value set {0..K-1}, w0=K;
  O0b(d,e): P = {d+2,e+2} (d<e): (w1, del_{d,e}(U)) pi-arranged with value
            set {0..K-1}, w0 = K.
(Direct translation of L0.1/L0.2; peak-0 keeps slot 1 in its tail unless
P contains 1.) So occ(w) is governed by the deletion sets of U.

### S4.2 Run Lemma [PROVEN]
D(U,pi) := {d : del_d(U) has K distinct values and pattern pi} is a
CONTIGUOUS interval of positions. Moreover on the interval [i,j] = D the
entries are strictly monotone and value-adjacent within U.
*Proof.* (a) U has >= 2 duplicate value pairs: every deletion keeps a
duplicate, D empty. (b) exactly one duplicated value, at positions p < q:
deleting d not in {p,q} keeps the duplicate, so D <= {p,q}; del_p = del_q as
patterns forces del_p = del_q as sequences (equal multisets, distinct
values, equal pattern => equal sequence), i.e. U[p..q] constant, so q = p+1;
D contiguous. (c) U distinct, i < j both in D: pattern(del_i) =
pattern(del_j); the sequences agree outside window positions [i, j-1], where
del_i carries U[t+1] and del_j carries U[t]. Position-pair comparisons give:
 (ii) (U[i..j-1]) and (U[i+1..j]) are order-isomorphic; taking consecutive
      pairs, U[t] < U[t+1] iff U[t+1] < U[t+2]: the window U[i..j] is
      strictly monotone;
 (i)  no value of U outside the window separates U[t] and U[t+1] (compare
      with a fixed position outside the window); with monotonicity, no
      window value separates either: consecutive window entries are
      value-adjacent in U.
Then for any t in (i,j), del_t agrees with del_j outside [t,j-1] and shifts
a monotone value-adjacent run inside, preserving all comparisons: t in D. QED
Machine: rungK_runs.log — 12096 + 22008 deletion sets (K=3 vals 0..8, K=4
vals 0..6, exhaustive windows), contiguity-viol = 0.

Consequences: O1-occurrence sets are contiguous runs in d (the side
condition max(del_d U) < w1 can only trim run ends: the removed value must
be max(U), which sits at an end of the monotone run). O0a sets are sub-runs
(value-set condition picks the positions of the unique surplus value).

### S4.3 Pairwise collision counts [partial]
A collision = two frames with the same image word. Per unordered complement
pair, the number of jointly-covered words in class c:
- ({0,1},{0,2}) [O2 & O1(0), same tail slots]: word = (u0, u1, u2, pi-arr
  of T) with u1, u2 > max T, u1 <= K+1, u2 <= K+2, u0 <= K. Count = #splits
  (T, u0, u1, u2) of c — sigma-free. [PROVEN]
- ({0,x},{1,x}) [O1(d) & O0a(d), same tail slots]: forces w0 = K,
  T = {0..K-1}, w1 in {K, K+1}, w[x] free. Count sigma-free. [PROVEN]
- ({0,x},{0,x+1}) [O1(d) & O1(d+1)]: by S4.2 the joint condition is
  "insert z next to the run": U = pi-arrangement of T with z inserted at
  position d, z equal-or-value-adjacent to v* = T_sorted[pi[d]]. The
  z-window depends on pi[d]; summing over d = 0..K-1 exhausts v* over ALL
  of T, so the TOTAL over the O1-chain, sum_x N_({0,x},{0,x+1})(c), is
  sigma-free although individual terms are not. [SKETCH — rank-sum trick;
  consistent with per-edge-inv=NO / total-inv=YES in rungK_pairs logs]
- O0b family: words with w0 = K and TWO surplus values over {0..K-1} give
  occurrence sets that are PRODUCTS (K_{2,2}) or triangles/cliques of
  complements (rungK_pairs TREEVIOL examples: occ = all pairs from removing
  one slot of each duplicated block). [MACHINE structure]

### S4.4 Falsification: tree decomposition of occ-sets is DEAD
Hypothesis "occ(w) induces a tree (m-1 edges) in the graph G of m=2
co-occurrence pairs" is FALSIFIED: duplicate-block words give cliques,
e.g. K=4, w=(4,0,1,2,3,3,3), occ = {{4,5},{4,6},{5,6}}, m=3 but 3 induced
edges; 576 violations at K=4, 3720 at K=5 (rungK_pairs_k{4,5}.log).
[차트: global-census, 축: occ-set-tree-decomposition] — kill applies to this
axis only; the interval/run structure (S4.2) survives and is proven.
NOTE (unexplained, machine-true): the per-class TOTAL count of induced
G-edges IS sigma-invariant (total-inv=YES, K=4,5) — a second invariant
census, not needed for (C2) but a possible lever.

### S4.5 Defect isolation [MACHINE]
The defect pairs {{0,1},{2,y}} (y = 3..K+2) never occur in any non-defect
occurrence set, any sigma: overlap=0, defect-viol=0 (rungK_pairs_k{4,5}.log).
Defect words are the only observed words whose occ-set mixes O2 with O0b
(occ = {{0,1},{2,pos+3}} = O2 + O0b(0,pos+1), no shared tail slots).

## S5. The remaining gap: hand proof of (C2) [GAP]

What remains is exactly: prove the coverage census (C2). Reduced shape:
count DISTINCT images of the sigma-free frame set under F -> w(F,sigma).
Assets now available: forced peaks (L0.1-0.4), Run Lemma (S4.2) controlling
O1/O0a multiplicity, O0b product structure, defect isolation (S4.5), and
the witness mechanism (S3). Suggested route: canonicalize each covered word
by the LEFTMOST run element of its occurrence structure; count canonical
frames per class by a sigma-free formula using the run/insertion
parametrization (S4.3), with the single SPI-TRUE exception arising exactly
from the O2/O0a collision of Theorem A. GAP-C2 is the only unproven step
between here and the full theorem.

## S6. Assembly (C) [PROVEN conditional on (C2)]

Theorem (conditional). Assume (C2). Then for all sigma in S_K:
  X_sigma = sum_c (J_c - C_c(sigma)) = (J - C^0) + 3*[sigma SPI-TRUE],
with J = sum_c J_c, C^0 = sum_c C_c^0 both sigma-free. Hence C(K) = J - C^0
(matching 518/832/1251 at K=4/5/6), and since X_sigma = I_sigma - C_sigma
with I_sigma = J invariant (R1 — independent re-proof of Lemma 3, per-class
strengthened), the coverage count satisfies C_sigma = J - C(K) - 3[SPI-TRUE]:
the SPI gap theorem for ALL of S_K, with no descent, systems, or induction.
The +3 is Theorem A's three defect collisions ((t,h) in {(K,K+1),(K,K+2),
(K+1,K+2)}), one per defect class. Unconditional inputs: (A) [S1], R1 [S2],
(CLS)<=>(C2) [S3]. Conditional input: (C2) [S5 GAP; MACHINE K=4,5,6].

## S7. Status table, evidence, kill-labels

| Claim | Status |
|---|---|
| (A) defect words m=2, excess +3 | PROVEN (S1) + MACHINE K=4,5,6 |
| L0.1-L0.4 anatomy/caps | PROVEN (S0) |
| R1: raw I_c sigma-free per class | PROVEN (S2) + MACHINE K=4,5,6 |
| Old kill "no coverage/incidence-preserving maps" | WITHDRAWN for raw counts (S2) |
| (CLS) <=> (C2) given R1 | PROVEN (S3) |
| (C2) coverage census | MACHINE K=4,5,6 (all sigma, 0 exceptions); GAP: hand proof |
| Run Lemma (deletion sets contiguous) | PROVEN (S4.2) + MACHINE |
| Pairwise counts ({0,1},{0,2}), ({0,x},{1,x}) sigma-free | PROVEN (S4.3) |
| O1-chain total sigma-free (rank-sum trick) | SKETCH (S4.3) |
| occ-set tree decomposition | FALSIFIED [차트: global-census, 축: occ-set-tree-decomposition] |
| Global identity X = C(K)+3[T] | PROVEN conditional on (C2) (S6) |

Evidence (all in D:\agent-factory\missions\family-09):
rungK_cover.py -> rungK_cover_k45.log, rungK_cover_k6.log;
rungK_frames.py -> rungK_frames_k456.log; rungK_pairs.py ->
rungK_pairs_k4.log, rungK_pairs_k5.log; rungK_runs.py -> rungK_runs.log;
rungK_witness.py -> rungK_witness_k4.log; prior: rungK_probe_k{4,5,6}.log.
