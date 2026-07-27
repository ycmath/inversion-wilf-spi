# RUNGK2 audit — adversarial review of the (C2) hand proof
[차트: global-census, 축: certificate] Audit of RUNGK2_crux.md (rung K2).
Verdicts: SURVIVES / BROKEN(+counterexample) / GAP.
Method: counterexample-first. Every PROVEN claim was attacked by (a) re-deriving
the hand argument line by line, (b) building INDEPENDENT probes that do not
reuse the crux's prediction code, (c) pushing K past the crux's evidence
horizon (K<=6) to K=7..10.

## A0. Evidence gate [PASS, with a noted lint artifact]

`python D:\agent-factory\tools\evidence_lint.py` on every rung-K/K2 artifact:
- RUNGK2_crux.md — "clean (11 evidence refs checked)", 10 WARN lines, no FATAL.
- RUNGK_crux.md  — "clean (0 evidence refs checked)" (no backticked refs; the
  A0 finding of RUNGK_audit.md still applies to that file, not to K2's).
- RUNGK_audit.md — "clean (21 evidence refs checked)".
Unlike the prior rung, the K2 gate is NOT vacuous: 11 refs actually matched.

The 10 WARNs are a lint artifact, not a citation defect. The linter takes the
union of all numbers appearing anywhere in the document and complains when a
given log does not contain all of them. Checked by hand:
- `rungK_audit_T1_k4.log` contains 1663200 (2 occurrences) — the oracle
  validation figure the crux cites it for;
- `rungK2_b_k45.log` contains "U-space=55440" — the U-count the crux cites it for;
- `rungK_audit_T56_k45.log` and `rungK_audit_T56_k6.log` contain X(FALSE)=[518],
  [832], [1251];
- `rungK2_ob_k45.log` and `rungK2_ob_k6.log` contain the c5 values 11 / 19 / 29.
Every number the crux attributes to a named log is present in that log.
Verdict: PASS. No pre-cited evidence (G23) anywhere: every log referenced by
RUNGK2_crux.md existed on disk before the crux text was written.
## A1. Claim C2-proven — SURVIVES (end-to-end gap closed by this audit)

**The attack.** The crux's three probes each test a PIECE: `rungK2_parts_*.log`
tests only RELATIVE sigma-freeness (each pi against pi = identity), never a
closed formula; `rungK2_b_k45.log` tests A/B/Oa closed forms but not Ob;
`rungK2_ob_*.log` tests the N0b/NOa/NO2 pieces but never assembles Ob_c and
never adds the four blocks. So T6 — the actual statement C_c = C_c^0 - defect,
with C_c^0 = A_c + B_c + Oa_c + Ob_c^0 — had NEVER been evaluated. A sign error
or a missed case in the T5.5 alpha-delta table could survive all three probes
(parts compares pi to pi, so any pi-independent error cancels).

**New probe** `rungK2A_e2e.py` (this audit, foreground): reconstructs C_c from
the paper's formulas using ONLY the class multiset c and K — predA (T2), predB
(T3: triples - excess - N12), predOa (T4), predOb0 (the T5.5 alpha-delta
table) — then subtracts [SPI-TRUE][c in d1,d2,d3] and compares against the
measured number of distinct covered words of class c from the covered() oracle.
No crux code is reused for the Ob branch; predOb0 is transcribed from the
alpha-delta prose, so a prose error would show up as a mismatch.

Result — zero violations, every class, every sigma:
- `rungK2A_e2e_k4.log`: K=4, 24 sigma, 380 classes, viol={}
- `rungK2A_e2e_k5.log`: K=5, 120 sigma, 696 classes, viol={}
- `rungK2A_e2e_k6.log`: K=6, 720 sigma, 1176 classes, viol={}
Out of sample, beyond the crux's evidence horizon:
- `rungK2A_e2e_k7.log`: K=7, 200/5040 sigma (60 SPI-TRUE + 140 SPI-FALSE,
  deterministic stratified sample), 1868 classes, viol={}
- `rungK2A_e2e_k8.log`: K=8, 200/40320 sigma, 2826 classes, viol={}

**Support check** (the probe above only evaluates classes that ARE covered, so
an over-predicting formula on an empty class would be invisible).
`rungK2A_ghost.py` sweeps EVERY value multiset of size L=K+3 over the full pool
0..2K+2 and requires pred>0 <=> covered. `rungK2A_ghost_k45.log`:
K=4 multisets=19448 pred>0=380 covered-classes=380 ghosts=0;
K=5 multisets=125970 pred>0=696 covered-classes=696 ghosts=0.
The formula's support is EXACTLY the covered-class set, two-sided.

Verdict: SURVIVES. The claim is now stronger than submitted: the assembled
census is machine-exact for all sigma at K=4,5,6 and holds out of sample at
K=7,8, and the closed forms have exactly the right support.
## A2. Claim partition-census — SURVIVES

Re-derived independently from RUNGK S0 rather than trusting S4.1's summary.

(1) *Taxonomy exhaustiveness.* An occurrence is a 2-subset P of slots; the peak
is j = min(slots \ P). Split on |P ∩ {0,1}|: P={0,1} => j=2 (O2); 0 in P,
1 not => j=1 (O1); 1 in P, 0 not => j=0 (O0a); neither => j=0 (O0b). Four
mutually exclusive, jointly exhaustive cases. Peak values are then forced by
L0.2 + cap(j)=K+j: O2 gives K<=U_0<=K+2; O1 gives w1 in {K,K+1} (cap(1)=K+1);
O0a and O0b give w0=K, tail value set exactly {0..K-1}, hence for O0b
(w1, del_{d,e}U) = pi, i.e. w1 = pi[0] and del_{d,e}(U) = pi'. This matches
RUNGK2 T0 exactly; RUNGK S4.1's phrasing ("pi-arranged with value set
{0..K-1}") is the same statement. No fifth case exists.

(2) *Purity lemmas.* L1.1: w0=K, O0a(d), w1>=K. Since cap(1)=K+1 we always
have w1<=K+1, so w1 in {K,K+1}; del_d(U)=pi has distinct values, pattern pi,
max = K-1 < K <= w1 — that is precisely an O1(d) occurrence. Hence an Oa-block
word has w1<=K-1, and then O1 is impossible outright. L1.2: O0b forces
w1 = pi[0] <= K-1, again killing O1. Both check out; the resulting four block
descriptions in T1 are correct, and the priority order A>B>Oa>Ob makes block
membership well defined (a word can carry several occurrence types; it is
assigned to the strongest).

(3) *Inclusion-exclusion.* Ob_c = N0b - #(O0b & O0a) - #(O0b & O2 & !O0a) is
the correct expansion of #(O0b & !O0a & !O2); Oa_c = NOa - NOaO2 likewise.
Checked by hand; no double subtraction.

(4) *Probe fidelity.* `rungK2_parts.py` classifies by the complement pair P
(P==(0,1)->A, P[0]==0->B, P[0]==1->Oa, else Ob), which is exactly the doc's
taxonomy; `covered()` stores complements, so the probe measures what the doc
defines. Base sigma is the identity, which IS SPI-TRUE — the probe handles
the tT/bT asymmetry explicitly, so no defect is silently absorbed into the
baseline. Logs re-read: `rungK2_parts_k45.log`, `rungK2_parts_k6.log`,
`rungK2_parts_k6s.log` — viol=A:0 B:0 Oa:0 Ob:0 at K=4 (24), K=5 (120),
K=6 (720 sigma). Base block totals K=4: A=630 B=1120 Oa=152 Ob=632.

Verdict: SURVIVES.
## A3. Claim rank-sum-closed (L3.3/L3.4) — SURVIVES

This is where the prior rung BROKE (RUNGK_audit A5: strict monotonicity false
for duplicate U, counterexample U=(0,0,1,2), pi=(0,1,2), constant window), so
it got the hardest look.

(1) *Does K2 lean on the broken half?* No. L3.1 uses only contiguity, the half
that survived (`rungK_audit_runs.log`: contiguity-viol=0, value-adjacency-viol
=0, monotone violations 1512/3360 ALL with duplicate U). More importantly
L3.3 does not use the Run Lemma at all: it characterises {d,d+1} in D_m
directly, and its window condition t_{r-1} < z < t_{r+1} EXPLICITLY admits
z = t_r — i.e. the duplicate-U case is inside the statement, not excluded from
it. The exact habitat of the prior break is handled head on.

(2) *Re-derivation.* For d in D_m write U = insert(pi-arr(T), d, z). Then
del_{d+1}(U) is pi-arr(T) with the entry t_{pi[d]} at position d replaced by z
and nothing else moved. Distinctness + pattern pi <=> z compares to every
t_s (s != pi[d]) exactly as t_{pi[d]} does <=> t_{r-1} < z < t_{r+1}, r=pi[d]
(strictness gives distinctness for free). max<m follows from max T<m, z<m, and
z<m itself follows because both deletions must remove every entry >= m, so
max U < m. Correct as written.

(3) *The rank sum.* excess(u,m) = #{(T,d,z) : window(pi[d])}; d runs over
0..K-1 and pi restricted to those indices is a bijection onto {0..K-1}, so
sum_d f(pi[d]) = sum_r f(r) — the pi-dependence integrates out. This is a
genuine proof of the RUNGK S4.3 "B1-CHAIN-SUM" SKETCH, and it explains the
prior measurement `rungK_audit_pairs.log` (B1-viol=23 at K=4, 119 at K=5, but
B1-chain-sum-viol=0): the PER-d counts are pi-dependent, the d-SUM is not.
The upgrade SKETCH -> PROVEN is legitimate.

(4) *Independent test past the evidence horizon.* The crux's U-level check is
K=4 only (`rungK2_b_k45.log`, U-space=55440, 24 sigma). New probe
`rungK2A_lemmas.py` LM1 tests the L3.3 biconditional two-sidedly (every U with
d,d+1 in D_m arises as such an insertion, so enumerating (T,d,z) is complete)
plus interval-ness, at K=4..10. `rungK2A_lemmas.log`: viol={} at K=4 (24/24
sigma), K=5 (120/120), K=6 (720/720), K=7 (240), K=8 (120), K=9 (60), K=10
(40 sigma). Zero violations including all duplicate-U windows.

(5) *L3.5 / N12.* Re-derived: for O2-form U=(v, pi-arr(S)) with max S < v, if
max S >= m then v > max S >= m puts TWO entries >= m in U (position 0 and the
argmax), so D_m is empty; if max S < m then d=0 is in D_m. Correct.

Verdict: SURVIVES.
## A4. Claim c5-lemma — SURVIVES (evidence GAP found and closed)

(1) *Arithmetic re-derivation, both sub-cases.* Case (I), g_a != g_b, a-gap
multiset {g_a,x}, b-gap multiset {g_b,y}, a gap holding p a's and q b's
contributing C(p+q,p) interleavings:
  x=g_a: y=g_a -> C(3,1)=3; y=g_b -> 1; y=other (K-4) -> 1.        = K
  x=g_b: y=g_a -> 2*2=4;    y=g_b -> C(3,1)=3; y=other (K-4) -> 2.  = 2K-1
  x=o (K-4 choices): y=g_a -> 2; y=o -> 2; y=g_b -> 1; y=o' (K-5) -> 1. = K
  Total K + (2K-1) + (K-4)K = K^2-K-1. Reproduced exactly.
Case (II), g_a=g_b=g, pi' reading "ab" there:
  5 + 2(K-3) + 2(K-3) + [2(K-3) + (K-3)(K-4)] = 5 + 6(K-3) + (K-3)(K-4)
  = K^2-K-1. Reproduced exactly. The "only bbaa fails" step (C(4,2)-1=5) and
  the three-letter counts (aab/aba pass, baa fails) are correct.
The validity criterion used in both cases ("some a-copy in g_a AND some b-copy
in g_b", resp. "some a-copy before some b-copy inside g") is the right one:
deleting one a and one b leaves exactly one of each, so all other gaps are
automatically empty, and the survivors reconstruct pi' iff they sit in the
right gaps in the right order. WLOG on the "ab" vs "ba" order in case (II) is
legitimate — the sub-case counts map to each other under a<->b.

(2) *K>=4 edge.* At K=4 the case-(I) "x = o" branch is EMPTY (K-4 = 0), so the
nested "(K-5 ways)" term — which is negative at K=4 — is never evaluated;
total = K + (2K-1) = 11. The crux's "where each hypothesis is used" note flags
K-4>=0 but not this second-order point. Cosmetic (see A8-2).

(3) **EVIDENCE GAP FOUND.** The crux writes "c5-count = 11/19/29 = K^2-K-1 at
K=4/5/6 for every c5 extras pair and every sigma" and cites `rungK2_ob_k45.log`
/ `rungK2_ob_k6.log`. Reading `rungK2_ob.py`: for the c5 case it sets
`pred = None`, so the N0b violation counter SKIPS c5 entirely; and the c5 dump
loop is guarded by `if p != base`, so the printed 11/19/29 are the BASE sigma
only. The "every sigma" half is therefore not directly measured. It does follow
indirectly — for a class with extras a<b<K the Obonly cross-sigma check (0
violations) forces the c5 value at any sigma to equal the c3-based value
(K-1)(K+1) - K = K^2-K-1 at a sigma with pi[0] in {a,b}, and c3 IS checked
against its closed form. The claim is true; the citation overstates what the
cited log shows.

(4) *Gap closed directly.* `rungK2A_lemmas.py` LM2 counts the distinct
2-insertions for EVERY c5 extras pair and every sampled sigma and compares to
K^2-K-1. `rungK2A_lemmas.log`: viol={} at K=4 (all 24 sigma), K=5 (all 120),
K=6 (all 720), K=7 (240), K=8 (120), K=9 (60), K=10 (40). The lemma now has
direct two-sided evidence up to K=10, four levels past the crux.

Verdict: SURVIVES (claim), GAP (evidence presentation only) — now closed.
## A5. Claim defect-mechanism (L5.2) — SURVIVES

This is the load-bearing step: it is the only place SPI-TRUE enters the census.

(1) *Re-derivation.* O2 gives U = (v, pi-arr(S)), v > max S >= K-1, so v >= K
> K-1 >= every pi'-value; hence any O0b deletion pair must include position 0,
and O0b(U) <=> exists f with del_f(pi-arr S) = pi'. Value matching forces
S = pi'set + {s} with s = (pi-arr S)_f not in pi'set, so s = pi[0] or s >= K.
 - s = pi[0]: S = {0..K-1}, pi-arr(S) = pi, del_f(pi) = pi' forces f=0 (pi has
   distinct entries, so f>0 would leave pi[0] != pi[1] in front). Family (i).
 - s >= K: s = max S = t_{K-1}, so pi[f] = K-1, f = pos := pi^{-1}(K-1), and
   the position-wise unfolding is:
     j < pos:  t_{pi[j]} = pi[j+1]. With t_r = r (r<pi[0]) / r+1
       (pi[0]<=r<=K-2), the branch t_{pi[j]} = pi[j] is impossible (pi
       injective), so pi[j] >= pi[0] and pi[j+1] = pi[j]+1.
     j >= pos: t_{pi[j+1]} = pi[j+1] <=> pi[j+1] < pi[0].
   The first chain gives pi[j] = pi[0]+j for j=0..pos, ending pi[pos]=K-1, so
   pi[0] = K-1-pos; the second is then AUTOMATIC (the complement of
   {pi[0]..K-1} is {0..pi[0]-1}). Family (ii).
Checked against the oracle's definition: `spi_true(pi,K)` requires
`pi[:pos] == tuple(range(k, K-1))` and `sorted(pi[pos+1:]) == list(range(k))`
with k = K-1-pos — literally "pi[j] = k+j up to pos, tail a permutation of
{0..k-1}". The derived condition and the code's predicate are the SAME set.
No off-by-one, and the degenerate ends behave: pos=0 (pi[0]=K-1, any tail) and
pos=K-1 (identity) are both SPI-TRUE under both descriptions.

(2) *Defect placement.* K <= s < v <= K+2 leaves (s,v) = (t,h) in
{(K,K+1),(K,K+2),(K+1,K+2)}; class = {0..K-1,K} + {t,h} = d1/d2/d3. Family (ii)
is NOT O0a (its values omit pi[0] < K, so they are not {0..K-1}+{z}), while
family (i) IS O0a (L4.2) and therefore cancels out of NObO2only. Both checks
reproduce. The defect U also lies in case c1 of T5.1 (extras t,h both >= K,
both outside pi'set) with caps t <= K+2+pos+1 and h <= K+2 satisfied — so it
is genuinely inside the count it is subtracted from, not double-counted.

(3) *Independent test.* `rungK2A_lemmas.py` LM3 enumerates every O2-form U
(v in K..K+2, S a K-subset of 0..v-1), tests O0b by brute-force 2-deletion,
and compares the resulting SET against {(v,pi)} plus the three defect U iff
SPI-TRUE. `rungK2A_lemmas.log`: viol={} at K=4..10 (all sigma for K<=6). The
SET, not just the count, matches — so no compensating pair of errors.

(4) *Consistency with Theorem A.* Family (ii) is the U of W(t,h), whose
occurrence set {{0,1},{2,pos+3}} was independently machine-verified in the
prior rung (`rungK_witness_k4.log`, RUNGK_audit A1 SURVIVES). Two independent
routes to the same +3.

Verdict: SURVIVES.
## A6. Claim rung-K-closes — SURVIVES (inherited-status caveat)

The corollary X_sigma = C(K) + 3[SPI-TRUE] is pure bookkeeping on top of (C2):
X_c = J_c - C_c with J_c sigma-free (R1), so summing (C2) over classes gives
X_sigma = (J - C^0) + 3[SPI-TRUE]. Arithmetic re-checked; non-circular — RUNGK
S3/S6 never assume the conclusion. Numeric closure re-read from the prior
rung's logs: `rungK_audit_T56_k45.log` X(FALSE)=[518] (K=4), [832] (K=5);
`rungK_audit_T56_k6.log` X(FALSE)=[1251] (K=6); gap=3 in all three.

Caveat (not a defect): the corollary's unconditional status is inherited from
RUNGK S1 (Theorem A), S2 (R1) and S3 (the reduction), each audited SURVIVES in
RUNGK_audit.md A1/A2/A7. If any of those were later broken, this corollary
would fall with them; (C2) itself would not. Worth carrying forward as a
dependency note, since K2 states the corollary as if self-standing.

Also inherited, and correctly untouched: RUNGK_audit A3's finding that raw C_c
is NOT sigma-invariant on the defect classes. RUNGK2 relies on exactly that
(-1 on d1,d2,d3) rather than contradicting it.

Verdict: SURVIVES.

## A7b. Case-exhaustiveness sweep (the item the task flagged)

The brief asked for special attention to the pairwise collision catalog. The
crux does NOT complete that catalog — it REPLACES it with the strongest-
occurrence-type partition (the suggested decomposition was non-binding, so
this is legitimate, but it means "pairwise catalog exhaustiveness" must be
re-asked of the new case tree). Enumerated and checked closed:
- occurrence types: 4 (by |P ∩ {0,1}|) — exhaustive, A2(1).
- blocks: 4, priority-ordered, mutually exclusive — A2(2).
- D_m shape: max U < m / exactly one entry >= m / two or more — exhaustive
  (L3.1), each yielding an interval.
- N0b extras cases c1..c5: (both outside, a!=b), (both outside, a=b), (exactly
  one inside), (both inside, a=b), (both inside, a!=b) — exhaustive over the
  pair (a,b) with a<=b, since "inside" means a in pi'set = {0..K-1}\{pi[0]}.
- T5.5 assembly shapes: a=b<K / a<b<K / a<K<=b / K<=a<=b — exhaustive for
  a<=b. In each, the pi[0]-in-extras sub-case and its complement are the only
  two, because any value < K is either pi[0] or in pi'set.
- L5.2 s-cases: s = pi[0] or s >= K — exhaustive because s not in pi'set and
  s is a value of a K-set of non-negative integers.
No missing branch found. The (gamma) row is the one worth naming: it changes
CASE (c1 vs c3) across the pi[0] split, not merely its overlap term, and both
sides land on (K-1)(K+1-mcap(b)) — the tightest cancellation in the table, and
it survives.
## A7. Attacks that failed to break anything

Recorded so the next rung does not repeat them.
1. *Assemble the formulas and look for a sign error* (the biggest hole: T6 was
   never evaluated). Closed-form C_c^0 matches measured C_c exactly, all sigma,
   K=4,5,6, and out of sample K=7,8. `rungK2A_e2e_k{4,5,6,7,8}.log`.
2. *Ghost classes* — over-prediction on classes covered by no sigma.
   pred>0 <=> covered, exactly 380/380 and 696/696. `rungK2A_ghost_k45.log`.
3. *Duplicate-U windows* (habitat of the prior rung's break). L3.3 admits
   z = t_r by construction; LM1 two-sided at K=4..10, viol={}.
4. *c5 at non-base sigma and at non-adjacent vs adjacent extras* (case I vs II
   of T5.2). LM2, every extras pair, K=4..10, viol={}.
5. *L5.2 as a SET not a count* — a compensating pair (one spurious U, one
   missing U) would preserve the count. LM3 compares sets; viol={}.
6. *SPI-TRUE definition drift* — the derived head/tail condition vs the
   oracle's `spi_true`. Identical predicates, including the pos=0 and identity
   ends. A5(1).
7. *Base-sigma contamination in `rungK2_parts.py`* — base is the identity,
   which is SPI-TRUE, so a defect could hide in the baseline. The probe
   handles tT/bT explicitly and A1's absolute (non-relative) reconstruction
   is immune to this failure mode anyway.
8. *K=4 degeneracies* (K-4=0, K-5<0, pi'' with a single letter). All the
   negative-count terms sit inside loops that are empty at K=4; totals correct.

## A8. Named gaps (none mathematical)

1. **Evidence-citation overstatement (c5).** "for every c5 extras pair and
   every sigma" is not what `rungK2_ob_*.log` shows; c5 is `pred=None` in the
   probe and the dump is base-sigma only. Claim true, support indirect.
   CLOSED by `rungK2A_lemmas.log` (direct, K=4..10).
2. **Cosmetic, T5.2 case (I).** The "(K-5 ways)" term is negative at K=4; it is
   unreachable there, but the crux's hypothesis note only mentions K-4>=0.
   One clause would fix it.
3. **Cosmetic, L3.5 proof.** The (=>) direction contains a dead branch: "if
   v < m then m = K+1, v = K > max S ... contradiction". Since v > max S >= m
   in that direction, v < m is impossible and the branch never applies. The
   clean argument is one line: max S >= m implies v > max S >= m, so positions
   0 and argmax both carry values >= m, so D_m is empty. Lemma is true.
4. **Dependency note (A6).** The corollary's unconditional status is inherited
   from RUNGK S1/S2/S3; K2 states it as self-standing.
5. **Scope of machine evidence, as submitted.** U-level identities: K=4 only;
   word-level A/B/Oa closed forms: K=4,5. This audit extends the ASSEMBLED
   census to K=7,8 and the three hand lemmas to K=10, so the residual scope
   risk is now small. No gap remains in the hand proof itself: T2-T5 are
   complete for all K>=4 as written.
## A8. Named gaps (none mathematical)
## A9. Verdict table

| # | Claim (as submitted) | Tier claimed | Audit verdict |
|---|---|---|---|
| 1 | C2-proven: C_c(sigma) = C_c^0 - [SPI][c in d1,d2,d3] | PROVEN | **SURVIVES** — hand proof re-derived complete for all K>=4; the never-run end-to-end assembly now matches measured C_c for every class and every sigma at K=4,5,6 and out of sample at K=7,8; formula support exactly = covered-class set |
| 2 | partition-census: A/B/Oa sigma-free, Ob -1 on defect classes iff SPI-TRUE | PROVEN | **SURVIVES** — taxonomy re-derived from L0.1/L0.2 (4 cases, exhaustive), purity lemmas L1.1/L1.2 correct, inclusion-exclusion correct, probe measures what the doc defines |
| 3 | rank-sum-closed (L3.3/L3.4 upgrade RUNGK S4.3 SKETCH) | PROVEN | **SURVIVES** — the upgrade is real; does NOT use the broken monotonicity half; duplicate-U case (z = t_r) is explicitly inside L3.3; LM1 two-sided K=4..10 viol={} |
| 4 | c5-lemma: N0b = K^2-K-1 for extras both in pi'set | PROVEN | **SURVIVES** — both sub-case enumerations reproduce exactly; **GAP (evidence)**: crux's probe skips c5 (pred=None) and dumps base sigma only, so "every sigma" was indirect. Closed here directly at K=4..10 |
| 5 | defect-mechanism (L5.2): O2&O0b = {(v,pi)} + defect iff SPI-TRUE | PROVEN | **SURVIVES** — position-wise unfolding re-derived; derived condition IS the oracle's `spi_true` predicate, ends included; LM3 matches as a SET, K=4..10 |
| 6 | rung-K-closes: X_sigma = C(K)+3[SPI-TRUE], all sigma | PROVEN | **SURVIVES** — bookkeeping correct, non-circular, numerics 518/832/1251 gap=3 re-read from logs; caveat: unconditional status inherited from RUNGK S1/S2/S3 |

Net: 0 claims BROKEN, 0 mathematical gaps, 1 evidence-citation gap (c5,
closed by this audit), 3 cosmetic prose items. The single biggest structural
risk — that T6's assembly had never been evaluated even once — was found and
cleared. GAP-C2 of rung K is genuinely closed.

Kill-labels: none asserted, none touched. This audit does not revive or
extend [차트: global-census, 축: occ-set-tree-decomposition] (dead), the
RUNGF-SHAPE kill, or the m-histogram kill; the K2 proof uses none of them.

## A10. Audit evidence produced (foreground, this rung)

- `rungK2A_e2e.py` -> `rungK2A_e2e_k4.log`, `rungK2A_e2e_k5.log`,
  `rungK2A_e2e_k6.log`: class-only closed-form reconstruction of C_c vs the
  covered() oracle. K=4 (24 sigma, 380 classes), K=5 (120, 696), K=6 (720,
  1176). viol={} throughout.
- `rungK2A_k7.py` -> `rungK2A_e2e_k7.log` (K=7, 200/5040 sigma, 1868 classes),
  `rungK2A_e2e_k8.log` (K=8, 200/40320 sigma, 2826 classes). viol={}.
- `rungK2A_lemmas.py` -> `rungK2A_lemmas.log`: LM1 (L3.3 window, two-sided +
  interval), LM2 (c5 = K^2-K-1), LM3 (L5.2 as a set). K=4,5,6 all sigma;
  K=7 (240), K=8 (120), K=9 (60), K=10 (40 sigma). viol={} at every K.
- `rungK2A_ghost.py` -> `rungK2A_ghost_k45.log`: support sweep over all value
  multisets of size K+3. K=4: 19448 multisets, pred>0 = 380 = covered classes,
  ghosts=0. K=5: 125970, 696 = 696, ghosts=0.
- Re-read (not re-run): `rungK2_parts_k45.log`, `rungK2_parts_k6.log`,
  `rungK2_parts_k6s.log`, `rungK2_b_k45.log`, `rungK2_ob_k45.log`,
  `rungK2_ob_k6.log`, `rungK_audit_T1_k4.log`, `rungK_audit_runs.log`,
  `rungK_audit_pairs.log`, `rungK_audit_T56_k45.log`, `rungK_audit_T56_k6.log`,
  `rungK_cover_k45.log`, `rungK_cover_k6.log`.
