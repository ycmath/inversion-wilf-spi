# RUNGK adversarial audit — global-census / certificate frame
[차트: global-census, 축: certificate] Auditing RUNGK_crux.md (rung K, family-09).
Method: counterexample-first. Every PROVEN claim gets an independent re-derivation
AND an independent machine probe written from scratch (rungK_audit_*.py).
Verdicts: SURVIVES / BROKEN(+counterexample) / GAP.

## A0. Evidence-gate result — the lint pass is VACUOUS [GAP, process]

`python D:/agent-factory/tools/evidence_lint.py RUNGK_crux.md` prints
"EVIDENCE LINT: clean (0 evidence refs checked)". Zero. evidence_lint scans for
BACKTICKED filenames (regex `` `...(log|jsonl)` ``); RUNGK_crux.md cites every log
in bare prose (`rungK_cover_k45.log` without backticks), so the gate matched
nothing and the "clean" verdict certifies nothing — in particular the numeric
cross-check (cited numbers present in the log) never ran on a single claim.
The handoff's MECHANICAL CHECK reports this as a pass; it is a null result.
Verdict: not a math defect, but the G23 gate did NOT cover this deliverable.
Remedy: backtick the filenames in S7 (or run the lint with a prose-mode regex).
All numeric citations were therefore re-checked BY HAND in this audit (A9 table).
This audit file itself lints with 21 refs checked, exit 0. The 5 residual WARNs
are a known lint artifact: it scans only the FIRST paragraph containing a ref, so
the K=6 figure 10402 is reported "not found" against the K=4/K=5 logs; it is
present in rungK_audit_T34_k6.log (`J_total=10402`), verified by hand.

## A0b. Ground-truth validation of the shared oracle [SURVIVES]

Every rung-K probe trusts `local_verify_L6.covered()`. An audit that reuses it
proves nothing about it, so it was validated against a from-scratch occurrence
test (`occ_of` in rungK_audit_probe.py, written directly from the definition)
over the FULL admissible word space at K=4 (all 1,663,200 words, both an
SPI-TRUE and an SPI-FALSE sigma): covered() has zero missing words, zero
spurious words, and zero occurrence-set mismatches.
Evidence: rungK_audit_T1_k4.log — `occ-mismatch=0 missing/spurious=0` twice.

## A1. Claim A-defect-words (Theorem A) — SURVIVES

Re-derivation of the S1 hand proof, step by step, with the edge cases the write-up
compresses:
- pos = K-1 (pi = identity, k=0, rho empty) and pos = 0 (k = K-1, the block
  slots 3..pos+2 empty) both instantiate correctly; slot count 3+pos+1+k = K+3 = L.
- Case (i) P={2,pos+3}: needs 2 != pos+3, true since pos >= 0. Tail multiset is
  {k..K-1} U rho = {0..K-1}: distinct, all < K = v0. Rank sequence = the values
  themselves = (k,...,K-2,K-1,rho) = pi. Valid.
- Case (ii) P={0,1}: peak 2, v0 = h. h > t holds for ALL three (t,h) pairs
  (the crux's "h is the larger" is correct by inspection of {(K,K+1),(K,K+2),
  (K+1,K+2)}), and h >= K+1 > K-1 so h is a strict max. Rank of k+1+i is
  k+i (k values below k, plus k+1..k+i), so slots 3..pos+2 take ranks k..K-2,
  t takes K-1, rho self-ranks. Valid.
- Case (iii) exhaustion: peak-0 must delete BOTH slots carrying values >= K
  (slots 2 and pos+3) and |P| = 2, forcing P = {2,pos+3}. Peak-1 means P={0,x},
  x >= 2, so the tail retains at least one of {h,t}, both > K-1 >= k = v0.
  Peak-2 means P={0,1}. Exhaustive by L0.1.
No gap found. Admissibility of W(t,h) itself also checks (w[0]=K=cap(0),
w[2]=h<=K+2=cap(2)).

MACHINE (audit, independent): the crux's prior evidence (rungK_probe logs) only
recorded the multiplicity m=2, NOT the claimed occ SET. The stronger claim was
re-tested here: for every SPI-TRUE sigma at K=4,5,6, occ(W(t,h)) equals
{{0,1},{2,pos+3}} exactly — 30/102/462 defect words, zero violations.
Evidence: rungK_audit_T2.log (`exact-occ-viol=0` at K=4,5,6).
## A2. Claim R1 (raw I_c sigma-free = frame count J_c) — SURVIVES

Attack 1 (the bijection). Frame -> incidence: L0.3 gives a unique arrangement,
L0.4 gives admissibility. Incidence -> frame: read off (P, v0=w[peak], T=tail
value set, rho=w|_P); injective because the frame plus L0.3 reconstructs w.
Multiset bookkeeping survives duplicates in c: T is a set of DISTINCT values but
c is a multiset, and the leftover pair is the multiset difference c - v0 - T, so a
repeated value can sit once in T and once in the leftover — rungK_frames.py
implements exactly this (Counter arithmetic, `sorted(c3.elements())`), and the
r1==r2 branch correctly counts ONE assignment instead of two. No overcount found.

Attack 2 (L0.4 is the load-bearing step — if any tail cap could bind, J_c would
become sigma-dependent and R1 collapses). Re-derivation: for peak j the i-th tail
slot obeys s_i >= i+j (peak 0: worst case P={K+1,K+2}, tail={1..K}; peak 1:
tail = {2..L-1} minus one slot; peak 2: tail = {3..L-1}). The value at s_i is
T_sorted[pi[i]] <= v0-K+pi[i] <= j + (K-1) < K + i + j <= cap(s_i). Tight but
strict; holds for every sigma. Verified.

Attack 3 (the machine evidence is weaker than the claim). rungK_frames.py
evaluates the J_c formula for pi = IDENTITY ONLY (`pid = tuple(range(K))`), so
by itself it does not show J_c = I_c(sigma) for all sigma; the crux leans on
rungK_cover's separate raw-I_c-invariance to close that. Legitimate but indirect.
Re-tested here CONSTRUCTIVELY and per-sigma with an independent frame
enumerator (`frames()` in rungK_audit_probe.py, which builds the actual word and
CHECKS every tail cap rather than assuming L0.4):
  K=4, all 24 sigma; K=5, all 120 sigma; K=6, 24 sampled sigma:
  tail-cap-violations = 0, frame-set == incidence-set exactly (no frame-only and
  no incidence-only elements), no duplicate frames, and J_c identical across all
  tested sigma. Class counts 380/696/1176, J_total = 3055/5908/10402.
Evidence: rungK_audit_T34_k4.log, rungK_audit_T34_k5.log, rungK_audit_T34_k6.log.
This is strictly stronger than rungK_frames_k456.log: it verifies L0.4 and the
bijection itself, not just a numeric coincidence of two counts.

Cross-check of the assembly constant at K=4: J_total = 3055 and the full-sweep
covered counts from A0b (2534 for an SPI-TRUE sigma, 2537 for an SPI-FALSE one)
give X = 3055-2534 = 521 and 3055-2537 = 518 — the claimed C(4)=518 and the +3.
## A3. Claim boundary-withdrawn — SURVIVES for incidence, OVER-BROAD for coverage [GAP]

The diagnosis is right and now has direct evidence. rungK_reduction.py takes
base = perms[0] = identity, which is SPI-TRUE, and subtracts the defect
contribution ONLY from SPI-TRUE sigma; if raw I_c is invariant this necessarily
makes every SPI-FALSE sigma "violate". Re-run with violator IDENTITIES exposed:
  K=4 base=identity(TRUE): 14 violators, all SPI-FALSE (allFALSE=True);
      base=first-FALSE:    10 violators, all SPI-TRUE;
  K=5 base=identity(TRUE): 86 violators, all SPI-FALSE; base=FALSE: 34, all TRUE;
  raw-I-viol = 0 at both K. (#SPI-TRUE/#SPI-FALSE = 10/14 and 34/86.)
Evidence: rungK_audit_red.log. So the old "only excess-preserving maps can exist"
boundary was indeed a correction artifact for INCIDENCE. Withdrawal justified.

BUT the crux over-states the scope. S2 writes: the kill "coverage/incidence-
preserving per-class maps cannot exist" is "hereby WITHDRAWN for raw counts".
For coverage this is false, and (C2) itself says so: raw C_c is NOT sigma-free —
it drops by exactly 1 on each of the 3 defect classes for SPI-TRUE sigma. Machine:
rungK_audit_red.log `raw-C-viol(vs identity)=14` (K=4), `=86` (K=5), all
violators SPI-FALSE; and rungK_audit_T56_k45.log / _k6.log show the difference is
exactly {c: -1} on the dw classes. Hence a COVERAGE-preserving per-class
correspondence between an SPI-TRUE and an SPI-FALSE sigma still cannot exist on
the 3 defect classes — that part of the old kill stands, and it is precisely the
content of (C2).
Verdict: GAP (scoping error in S2's prose). Correct statement: "WITHDRAWN for raw
INCIDENCE counts; raw coverage counts remain non-invariant, by exactly -1 on each
defect class." No downstream claim depends on the over-broad version (S3/S6 use
only R1 for incidence), so the assembly is unaffected.
## A4. Claim C2-coverage-census — SURVIVES as SKETCH; the GAP is correctly named

The crux is honest here: (C2) is machine-only and labelled GAP. Two things audited.

(a) Is the reduction "(CLS) <=> (C2) given R1" airtight? Yes. X_c = I_c - C_c
= J_c - C_c with J_c sigma-free (R1, A2), and the defect correction subtracts
exactly 1 per defect class for SPI-TRUE (Theorem A, A1). So
  defect-corrected X_c sigma-free  <=>  C_c + [SPI-TRUE]*[c in dw] sigma-free
class by class, including classes where X_c = 0 (there C_c is still pinned by
J_c). No circularity: R1 and Theorem A are independent of (C2).

(b) Is the machine evidence as strong as advertised? Re-verified independently
(rungK_audit_probe.py T5/T6), and made two-sided — the crux's rungK_cover.py only
compares against a FALSE base:
  K=4: T-vsF-ok 10, T-vsT-ok 10, F-vsF-ok 14, F-vsT-ok 14
  K=5: 34 / 34 / 86 / 86;  K=6: 154 / 154 / 566 / 566; zero VIOL in any cell.
i.e. all SPI-TRUE sigma agree with each other exactly, all SPI-FALSE agree with
each other exactly, and the TRUE-vs-FALSE difference is exactly {c: -1} on the 3
defect classes and nothing else — and the 3 dw classes are literally the same
class triple for every SPI-TRUE sigma (dw-class-sets-distinct=1).
Evidence: rungK_audit_T56_k45.log, rungK_audit_T56_k6.log.
Verdict: SKETCH label is correct and if anything conservative; GAP-C2 stands as
the single unproven step. No counterexample found at K=4,5,6.

## A5. Claim run-lemma — BROKEN as stated (contiguity SURVIVES, strict monotonicity FALSE)

The claim asserts two things: (1) D(U,pi) is a contiguous interval; (2) "on the
interval the entries form a strictly monotone value-adjacent run".
(1) SURVIVES: re-verified, contiguity-viol = 0.
(2) BROKEN. Counterexample (smallest, K=3): U = (0,0,1,2), pi = (0,1,2).
del_0(U) = del_1(U) = (0,1,2), so D = {0,1}, and the window U[0..1] = (0,0) is
CONSTANT — not strictly monotone. The crux's own proof exposes this: branch (b)
(one duplicated value) concludes U[p] = U[p+1], which contradicts strict
monotonicity; only branch (c) (U distinct) proves monotonicity, and the write-up
then states the conclusion for the whole interval.
Machine, exhaustive: strict-monotone-viol = 1512 at K=3 (of 5040 cases with
|D|>=2) and 3360 at K=4 (of 6636) — and ALL of them have a duplicate in U
(dup-U 1512/3360, distinct-U 0/0). Value-adjacency-viol = 0 in both.
Evidence: rungK_audit_runs.log (`MONO-VIOL U=(0, 0, 1, 2) pi=(0, 1, 2) D=[0, 1]
window=(0, 0)`).
Severity: LOW / containable. Correct statement: "D is a contiguous interval;
its entries are value-adjacent, and strictly monotone WHEN U has distinct values
(if U has a duplicate, |D| <= 2 and the window is constant)." Downstream use in
S4.2's consequences survives under the corrected statement, because in the
duplicate branch both deletions remove the SAME value, so the O1 side condition
max(del_d U) < w1 is identical at both ends and cannot trim asymmetrically.
Also audited and CORRECT: branch (c)'s hand proof (order-isomorphism of the two
windows gives consecutive-comparison equality hence monotonicity; comparison
against a position outside the window gives value-adjacency; both together let
any interior t be inserted into D). That part is genuinely PROVEN.

## A6. Claim tree-decomposition-dead — SURVIVES

The falsification is real and reproduced with the independent occurrence test:
  K=4, pi=(0,1,2,3), w=(4,0,1,2,3,3,3): occ = {{4,5},{4,6},{5,6}}, m=3 but the
  induced co-occurrence subgraph is a triangle (3 edges != m-1 = 2);
  w=(4,0,1,2,2,3,3): m=4, occ = K_{2,2} = {3,4}x{5,6};
  K=5, w=(5,0,1,2,3,4,4,4): m=3, triangle {5,6},{5,7},{6,7}.
The kill-label is properly scoped [차트: global-census, 축: occ-set-tree-
decomposition] and does not leak onto the interval/run structure. Verdict:
SURVIVES (a falsification that reproduces).
Caveat on the "side fact": per-class TOTAL induced-G-edge invariance is
MACHINE-only at K=4,5 and depends on G being defined as a union over ALL sigma
(rungK_pairs.py builds G in a first pass over every sigma, so G is sigma-free by
construction). That is legitimate, but the fact is an observation, not a lever
with a proof attached — correctly tagged as unexplained.
## A7. Claim assembly-conditional — SURVIVES (and the interface closes)

Arithmetic: X = I - C; I = J (R1, A2); C = C^0 - 3[SPI-TRUE] (C2); hence
X = (J - C^0) + 3[SPI-TRUE] and C(K) = J - C^0. Correct, and no step re-uses
(C2) to prove R1 or Theorem A (checked for circularity — the frame count J_c is
built without any reference to coverage).
Numerically closed end to end by this audit, at all three K:
  J_total = 3055 / 5908 / 10402 (K=4/5/6, rungK_audit_T34_k*.log),
  X(SPI-TRUE) = {521} / {835} / {1254}, X(SPI-FALSE) = {518} / {832} / {1251}
  — SINGLETON sets over all sigma, gap exactly 3 (rungK_audit_T56_k45.log,
  rungK_audit_T56_k6.log). C(K) = 518/832/1251 as claimed.
Note this is stronger evidence than the crux cites: rungK_probe.py records
`res['X-total-T'] = max(res[...], sum(...))`, i.e. only the MAXIMUM X over sigma,
so the probe log line "X-total-T: 521" alone never ruled out variation among
SPI-TRUE sigma. The audit's T6 reports the full value SET and it is a singleton.

Interface check (the claim "the SPI gap theorem for ALL of S_K follows"). The
crux never states that theorem, so it was traced. In family-08/PROOF_LB_LC.md
sec. 1: U(sigma) = #{w : m >= 1}, C(sigma) = sum_{m>=1}(m-1) = N1(sigma) -
U(sigma); L-B: sigma TRUE, tau = sigma s_p FALSE => C(sigma) - C(tau) = 3;
L-C: both FALSE => C(sigma) = C(tau).
WARNING (notation collision, no math error): PROOF_LB_LC's C(sigma) is rung K's
X_sigma, and PROOF_LB_LC's U(sigma) is rung K's C_sigma. Under that dictionary
the rung-K identity X_sigma = C(K) + 3[SPI-TRUE] gives
X(sigma) - X(tau) = 3([sigma T] - [tau T]) for ANY pair, which yields L-B (+3)
and L-C (0) immediately — and more: it needs neither adjacency, nor p <= pos,
nor the exceptional-TT carve-out that PROOF_LEMMA6.md's delta bookkeeping needs.
So the "no descent, no systems, no induction" claim is justified. Recommend the
crux add this dictionary explicitly; a reader who imports C(sigma) from the
parent documents will read S6 backwards (there, TRUE covers 3 FEWER words —
witness log 65 vs 66 — while parent-C is 3 LARGER).

## A8. Also audited, and residual risk

S4.3 pairwise claims (tagged PROVEN in the S7 table) were tested directly. Note
rungK_pairs.py measures a DIFFERENT quantity (G-edges inside occ-sets), so the
PROVEN claims had no matching evidence; this audit measures the claimed quantity
#{w in class c : {P,Q} subset occ(w)}:
  K=4 (24 sigma) / K=5 (120 sigma): type A ({0,1},{0,2}) per-class count viol = 0;
  type C ({0,x},{1,x}) viol = 0; type B1 ({0,x},{0,x+1}) viol = 23 / 119 (i.e.
  every non-base sigma — correctly labelled NOT sigma-free); B1-CHAIN-SUM per
  class viol = 0 / 0, corroborating the SKETCH rank-sum trick.
Evidence: rungK_audit_pairs.log. Verdict: the two PROVEN pairwise claims SURVIVE
and now have direct evidence; the SKETCH is corroborated but still a sketch
(the "summing over d exhausts v* over all of T" step is asserted, not proved).

Residual risk / not audited:
- (C2) itself remains unproven by hand at any K (the crux says so). Nothing in
  this audit narrows it; the S5 route (canonicalize by leftmost run element) is
  a plan, not a partial proof.
- K >= 7 is untested everywhere in rung K (cost). All invariance statements are
  K = 4,5,6 only. No asymptotic argument exists for J_c, C_c^0, or the -1.
- rungK_pairs' "per-class total induced-edge count is sigma-invariant" side fact:
  K = 4,5 only, no proof, and G is a union over sigma — reproduced, not explained.
- The Run Lemma probe space is abstract windows (K=3 vals 0..8, K=4 vals 0..6),
  not the actual U-sequences arising in the census; adequate for the lemma as
  stated (it quantifies over all U), noted for completeness.
## A9. Verdict table

| # | Claim (as submitted) | Tier claimed | Audit verdict |
|---|---|---|---|
| 1 | A-defect-words: occ(W(t,h)) = {{2,pos+3},{0,1}}, m=2, +3 total | PROVEN | SURVIVES — hand proof exhaustive; exact occ SET now machine-verified K=4,5,6 (was only m) |
| 2 | R1: raw I_c = sigma-free frame count J_c | PROVEN | SURVIVES — bijection + L0.4 re-derived; constructive per-sigma verification, 0 tail-cap violations |
| 3 | boundary-withdrawn (old kill was an artifact) | FALSIFIED (of the old kill) | SURVIVES for INCIDENCE; **GAP**: over-broad for COVERAGE — raw C_c is NOT sigma-invariant (-1 on 3 dw classes), so the coverage half of the old kill stands |
| 4 | C2-coverage-census (CLS <=> C2, C2 machine-only) | SKETCH | SURVIVES — reduction airtight, no counterexample; census re-verified two-sided at K=4,5,6. GAP-C2 correctly named |
| 5 | run-lemma: D contiguous AND strictly monotone value-adjacent | PROVEN | **BROKEN as stated** — counterexample U=(0,0,1,2), pi=(0,1,2), D={0,1}, window (0,0) constant; 1512/3360 such cases, all with duplicate U. Contiguity + value-adjacency + monotonicity-on-distinct-U all SURVIVE. Downstream use unaffected |
| 6 | tree-decomposition-dead | FALSIFIED | SURVIVES — counterexamples reproduce independently; kill-label correctly scoped |
| 7 | assembly-conditional | PROVEN (cond. on C2) | SURVIVES — arithmetic correct, non-circular, numerically closed at K=4,5,6; note the C/X notation collision with PROOF_LB_LC |
| 8 | S4.3 type-A / type-C pairwise counts sigma-free | PROVEN (S7 table) | SURVIVES — first direct evidence produced here (0 violations, K=4,5) |
| 9 | evidence_lint pass reported in MECHANICAL CHECK | (process) | **GAP** — vacuous: 0 refs matched (no backticks); the gate certified nothing |

Net: 1 claim BROKEN as stated (run-lemma, low severity, containable by restating),
2 GAPs (one scoping error in S2, one vacuous evidence gate), 6 SURVIVE.
The load-bearing chain — Theorem A, R1, (CLS)<=>(C2), assembly — is intact, and
GAP-C2 remains the single mathematical obstruction, exactly as the crux states.

Audit scripts/logs (D:\agent-factory\missions\family-09) — filenames backticked
so that evidence_lint.py actually matches them (see A0):
rungK_audit_probe.py -> `rungK_audit_T1_k4.log`, `rungK_audit_T2.log`,
`rungK_audit_T34_k4.log`, `rungK_audit_T34_k5.log`, `rungK_audit_T34_k6.log`,
`rungK_audit_T56_k45.log`, `rungK_audit_T56_k6.log`;
rungK_audit_red.py -> `rungK_audit_red.log`;
rungK_audit_runs.py -> `rungK_audit_runs.log`;
rungK_audit_pairs.py -> `rungK_audit_pairs.log`.
Audited crux evidence (re-read, all present and non-empty): `rungK_probe_k4.log`,
`rungK_probe_k5.log`, `rungK_probe_k6.log`, `rungK_reduction.log`,
`rungK_frames_k456.log`, `rungK_cover_k45.log`, `rungK_cover_k6.log`,
`rungK_runs.log`, `rungK_pairs_k4.log`, `rungK_pairs_k5.log`,
`rungK_witness_k4.log`.
