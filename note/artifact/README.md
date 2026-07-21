# Formal artifact: Wilf equivalence of 3012 and 3201 on inversion sequences

**Theorem.** For all n, |Av_n(3012)| = |Av_n(3201)| (inversion sequences, classical
subsequence containment). This resolves the single open case of Hong & Li's length-four
Wilf classification (Electron. J. Combin. 29(4) (2022), #P4.37, Conjecture 20).

## Contents
- `Wilf_3012_3201.lean` — the complete, self-contained proof (~1,800 lines).
  Main theorem: `Wilf_3012_3201 (n : ℕ) : Fintype.card {e : ISeq n // Avoids 3 0 1 2 e}
  = Fintype.card {e : ISeq n // Avoids 3 2 0 1 e}`.

## Verifying
Requires Lean 4.31.0 with Mathlib (tested at Mathlib tag `v4.31.0`). In any Lake project
depending on Mathlib:
```
lake env lean Wilf_3012_3201.lean
```
Expected: exit 0, no errors (unused-variable linter warnings only), and the final line
prints `'Wilf_3012_3201' depends on axioms: [propext, Classical.choice, Quot.sound]`
— the standard Mathlib base; no `sorry`, no `native_decide`, no custom axioms.

## Proof shape (human outline)
Symmetric-difference reduction + an explicit bijection built from iterated 3-cycle value
rotations (`rotL`/`rotR`, mutual inverses) at canonically selected occurrence triples,
with termination by the weighted measure `Mval e = Σ i·e_i` and a triple-based invariant
system; assembled as an explicit `Equiv` (`sdEquiv`) and the complement-splitting count.
