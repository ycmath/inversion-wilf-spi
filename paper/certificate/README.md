# The certificate identity — proof documents and machine verification

This directory contains the complete proof chain behind the paper's Theorem
"certificate identity; Δ=3 for all K" (v1.1.0): for every K ≥ 4 and every
tail permutation σ,

    C(σ) = C₀(K) + 3·[σ ∈ SPI]

over the suffix space at n = 2K+3 — no descent, no induction, no
connectivity argument.

## Documents

- `RUNGK_crux.md` — frame opening: occurrence anatomy, Theorem A (each defect
  word carries exactly two occurrences, with forced occurrence sets), Theorem R1
  (per-class incidence equals a manifestly σ-free frame count; caps lemma), and
  the reduction of the identity to the coverage census (C2).
- `RUNGK_audit.md` — independent adversarial audit of the above (includes a
  from-scratch validation of the occurrence oracle over all 1,663,200 K=4 words,
  zero discrepancies).
- `RUNGK2_crux.md` — the closing proof of (C2): partition of covered words by
  strongest occurrence type, σ-free closed block formulas, the rank-sum
  cancellation, and the O2/O0b frame collision that produces exactly the three
  defect words iff σ ∈ SPI.
- `RUNGK2_audit.md` — adversarial audit: 6/6 claims survive, 0 broken, 0
  mathematical gaps; end-to-end closed-form reconstruction against the oracle.

These documents were produced by an autonomous research loop (see the top-level
README's disclosure); the mathematics is checked by the probes below and is
independent of any trust in the loop.

## Machine verification (Python 3, no dependencies)

Every lemma has a dedicated zero-violation probe. The two headline checks:

```
python rungK2A_e2e.py 4     # closed-form census vs oracle: every class, every sigma (24) — expect TOTAL-VIOL=0
python rungK2A_e2e.py 5     # same at K=5 (120 sigma)
```

Further probes: `rungK2A_lemmas.py` (key lemmas two-sided, K=4..10),
`rungK2A_ghost.py` (the formulas predict no spurious classes),
`rungK_probe.py` (defect words m=2 exactly; per-class excess invariance),
`rungK_cover.py` / `rungK_frames.py` (R1 / census, two-sided),
`rungK2_parts.py` / `rungK2_ob.py` / `rungK2_b.py` (block census fine structure).
`local_verify_L6.py` is the shared oracle (validated from scratch in the audit).

K=4 runs complete in seconds; K=6 in ~a minute.
