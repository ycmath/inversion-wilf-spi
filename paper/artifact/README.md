# Formal artifact bundle: length-five Wilf equivalences and the SPI program

Companion artifact for the paper *"Wilf equivalences of length-five patterns and the
staircase-prefix invariant"*. All files are self-contained single-file Lean proofs
(Lean 4.31.0, Mathlib tag `v4.31.0`).

## Contents

### SPI spine (∀K-generic theorems, Section 3–5 of the paper)
- `SPIGen.lean` — containment/forcing basics, `card_iseq`, suffix factorization
  (`card_avoid_factor`), minimal-length counts (`card_contains_min`, `card_avoid_min`),
  the `SPIpred` invariant with decidable instances and the anchors 10/34, and both
  split conjectures as named `Prop`s (no axioms, no `sorry`).
- `SPIGap.lean` — SPI block form (`spi_iff_block`), the class-size theorem
  `card_spi_true` (|SPI-TRUE| = Σ_{c<K} c!), the class-transition law
  (`class_transition`), the census model with the Ψ-involution (`psi_incidence`),
  window locality, and incidence uniformity (`incidence_card_uniform`).

### Fifteen length-five Wilf equivalences (Theorem 2.1 of the paper)
Transposition doubletons (8):
- `Wilf5_03412_03421.lean`, `Wilf5_10122_11022.lean`, `Wilf5_10123_11023.lean`,
  `Wilf5_10132_11032.lean`, `Wilf5_22301_22310.lean`, `Wilf5_02123_02213.lean`,
  `Wilf5_23301_23310.lean`, `Wilf5_23401_23410.lean`

Chain classes (7 pairwise links):
- `10111≡11011≡11101≡11110`: `Wilf5_10111_11011.lean`, `Wilf5_11011_11101.lean`,
  `Wilf5_11101_11110.lean`
- `02122≡02212≡02221`: `Wilf5_02122_02212.lean`, `Wilf5_02212_02221.lean`
- `10112≡11012≡11102`: `Wilf5_10112_11012.lean`, `Wilf5_11012_11102.lean`

Each file proves `Fintype.card {e : ISeq n // Avoids p e} = Fintype.card {e : ISeq n //
Avoids q e}` for all n, by a symmetric-difference bijection with an explicit move system
(termination by the weighted measure M(e) = Σ i·e_i).

## Verifying

In any Lake project depending on Mathlib (tested at tag `v4.31.0`):

```
lake env lean <file>.lean
```

Expected for every file: exit 0, no errors (unused-variable linter warnings only), and
every `#print axioms` line reporting a subset of
`[propext, Classical.choice, Quot.sound]` — the standard Mathlib base; no `sorry`,
no `native_decide`, no custom axioms. (`SPIGen.lean`/`SPIGap.lean` state the two split
conjectures as named `Prop` definitions only — they contribute no axioms.)
