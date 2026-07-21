/- family-10: Lean-first formalization of the K-uniform SPI-gap chain (Lean 4.31.0 + Mathlib).
   Lead-designed skeleton. STATEMENT SHAPES ARE FIXED — do not weaken; fill sorries.
   Self-contained (defs consistent with SPIGen.lean / PROOF_LB_LC.md sections 1-3).

   Packages:
   A: SPI block form + card(SPI-TRUE) = ∑_{c<K} c!   (the ∀K class-size theorem)
   B: class-transition law (family-08 Lemma 4) for adjacent transpositions
   C: census model (Word/occAt/psi) + swap-involution (Lemma 3) + S1 window locality
   D (stretch): N1 sigma-uniformity (family-08 Lemma 1) -/
import Mathlib

set_option maxHeartbeats 1600000

namespace SPIGap

attribute [local instance 0] Classical.propDecidable

variable {K : ℕ}

/-! ## Package A: SPI predicate, block form, class size -/

/-- SPI (general form, as in SPIGen.lean): entries strictly before the position m of the
    value K−1 form the run (K−1−m, …, K−2), entries after are < K−1−m. -/
def SPIpred (σ : Equiv.Perm (Fin K)) : Prop :=
  ∃ m : Fin K, (σ m).val = K - 1 ∧
    (∀ j : Fin K, j < m → (σ j).val = K - 1 - m.val + j.val) ∧
    (∀ j : Fin K, m < j → (σ j).val < K - 1 - m.val)

instance (σ : Equiv.Perm (Fin K)) : Decidable (SPIpred σ) := by
  unfold SPIpred; infer_instance

/-- block form: σ = (c, c+1, …, K−1) followed by a permutation of {0..c−1}. -/
def BlockForm (σ : Equiv.Perm (Fin K)) (c : ℕ) : Prop :=
  c < K ∧ (∀ j : Fin K, j.val < K - c → (σ j).val = c + j.val) ∧
    (∀ j : Fin K, K - c ≤ j.val → (σ j).val < c)

/-- A1: SPI ⟺ block form (support Lemma 0). -/
theorem spi_iff_block (hK : 1 ≤ K) (σ : Equiv.Perm (Fin K)) :
    SPIpred σ ↔ ∃ c, BlockForm σ c := by
  constructor
  · rintro ⟨m, hm, hrun, htail⟩
    have hmlt := m.isLt
    refine ⟨K - 1 - m.val, by omega, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j.val m.val with h | h
      · have := hrun j (Fin.lt_def.mpr h); omega
      · have hjm : j = m := Fin.ext (by omega)
        subst hjm; omega
    · intro j hj
      have := htail j (Fin.lt_def.mpr (by omega)); omega
  · rintro ⟨c, hc, hhead, htail⟩
    have hmlt : K - 1 - c < K := by omega
    have hv : (⟨K - 1 - c, hmlt⟩ : Fin K).val = K - 1 - c := rfl
    refine ⟨⟨K - 1 - c, hmlt⟩, ?_, ?_, ?_⟩
    · have := hhead ⟨K - 1 - c, hmlt⟩ (by omega); omega
    · intro j hj
      have hlt := Fin.lt_def.mp hj
      have := hhead j (by omega); omega
    · intro j hj
      have hgt := Fin.lt_def.mp hj
      have := htail j (by omega); omega

/-- block parameter is unique (read off at position 0). -/
private theorem blockform_unique {c c' : ℕ} (hK : 1 ≤ K) (σ : Equiv.Perm (Fin K))
    (hb : BlockForm σ c) (hb' : BlockForm σ c') : c = c' := by
  have hc := hb.1; have hc' := hb'.1
  have h0 : (0 : ℕ) < K := by omega
  have e1 := hb.2.1 ⟨0, h0⟩ (by show (0:ℕ) < K - c; omega)
  have e2 := hb'.2.1 ⟨0, h0⟩ (by show (0:ℕ) < K - c'; omega)
  have hz : (⟨0, h0⟩ : Fin K).val = 0 := rfl
  omega

/-- fiber equivalence: BlockForm-c permutations ≃ Perm (Fin c) via tail restriction. -/
noncomputable def blockEquiv {c : ℕ} (hc : c < K) :
    {σ : Equiv.Perm (Fin K) // BlockForm σ c} ≃ Equiv.Perm (Fin c) where
  toFun := fun σ => Equiv.ofBijective
    (fun i : Fin c =>
      (⟨(σ.1 ⟨K - c + i.val, by omega⟩).val,
        σ.2.2.2 ⟨K - c + i.val, by omega⟩ (by show K - c ≤ K - c + i.val; omega)⟩ : Fin c))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i i' h
      rw [Fin.mk.injEq] at h
      have h2 : σ.1 ⟨K - c + i.val, by omega⟩ = σ.1 ⟨K - c + i'.val, by omega⟩ := Fin.ext h
      have h3 := σ.1.injective h2
      rw [Fin.mk.injEq] at h3
      exact Fin.ext (by omega), rfl⟩)
  invFun := fun ρ => ⟨Equiv.ofBijective
    (fun j : Fin K => if h : j.val < K - c then (⟨c + j.val, by omega⟩ : Fin K)
      else (⟨(ρ ⟨j.val - (K - c), by omega⟩).val, by omega⟩ : Fin K))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro j1 j2 h
      simp only at h
      split_ifs at h with h1 h2 h2
      · rw [Fin.mk.injEq] at h; exact Fin.ext (by omega)
      · rw [Fin.mk.injEq] at h
        have := (ρ ⟨j2.val - (K - c), by omega⟩).isLt; omega
      · rw [Fin.mk.injEq] at h
        have := (ρ ⟨j1.val - (K - c), by omega⟩).isLt; omega
      · rw [Fin.mk.injEq] at h
        have h3 : ρ ⟨j1.val - (K - c), by omega⟩ = ρ ⟨j2.val - (K - c), by omega⟩ := Fin.ext h
        have h4 := ρ.injective h3
        rw [Fin.mk.injEq] at h4
        exact Fin.ext (by omega), rfl⟩),
    by
      refine ⟨hc, ?_, ?_⟩
      · intro j hj
        rw [Equiv.ofBijective_apply, dif_pos hj]
      · intro j hj
        have hnl : ¬ j.val < K - c := by omega
        rw [Equiv.ofBijective_apply, dif_neg hnl]
        exact (ρ ⟨j.val - (K - c), by omega⟩).isLt⟩
  left_inv := by
    rintro ⟨σ, hb⟩
    apply Subtype.ext
    apply Equiv.ext
    intro j
    simp only [Equiv.ofBijective_apply]
    split_ifs with h
    · apply Fin.ext
      show c + j.val = (σ j).val
      exact (hb.2.1 j h).symm
    · have hpos : (⟨K - c + (j.val - (K - c)), by omega⟩ : Fin K) = j := by
        apply Fin.ext; show K - c + (j.val - (K - c)) = j.val; omega
      apply Fin.ext
      show (σ (⟨K - c + (j.val - (K - c)), by omega⟩ : Fin K)).val = (σ j).val
      rw [hpos]
  right_inv := by
    intro ρ
    apply Equiv.ext
    intro i
    simp only [Equiv.ofBijective_apply]
    split_ifs with hcond
    · exfalso
      have : K - c + i.val < K - c := hcond
      omega
    · have hpos : (⟨K - c + i.val - (K - c), by omega⟩ : Fin c) = i := by
        apply Fin.ext; show K - c + i.val - (K - c) = i.val; omega
      apply Fin.ext
      show (ρ (⟨K - c + i.val - (K - c), by omega⟩ : Fin c)).val = (ρ i).val
      rw [hpos]

/-- fiber card = c!. -/
private theorem card_blockform {c : ℕ} (hc : c < K) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => BlockForm σ c)).card = c.factorial := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (blockEquiv hc), Fintype.card_perm, Fintype.card_fin]

/-- A2: the ∀K class-size theorem — |SPI-TRUE| = ∑_{c<K} c!  (10, 34, 154, 874, …). -/
theorem card_spi_true (hK : 1 ≤ K) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => SPIpred σ)).card
      = (Finset.range K).sum Nat.factorial := by
  have hdisj : ∀ c ∈ Finset.range K, ∀ c' ∈ Finset.range K, c ≠ c' →
      Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => BlockForm σ c))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => BlockForm σ c')) := by
    intro c _ c' _ hne
    rw [Finset.disjoint_left]
    intro σ hσ hσ'
    rw [Finset.mem_filter] at hσ hσ'
    exact hne (blockform_unique hK σ hσ.2 hσ'.2)
  have hset : (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => SPIpred σ))
      = (Finset.range K).biUnion
        (fun c => Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => BlockForm σ c)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    rw [spi_iff_block hK]
    constructor
    · rintro ⟨c, hb⟩; exact ⟨c, hb.1, hb⟩
    · rintro ⟨c, _, hb⟩; exact ⟨c, hb⟩
  rw [hset, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro c hc
  exact card_blockform (Finset.mem_range.mp hc)

example : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => SPIpred σ)).card = 10 := by decide
example : (Finset.range 4).sum Nat.factorial = 10 := by decide
example : (Finset.range 5).sum Nat.factorial = 34 := by decide

/-! ## Package B: class transition under adjacent transpositions (family-08 Lemma 4) -/

/-- the adjacent transposition s_p as a Perm (swap positions p, p+1), acting on the RIGHT:
    (σ * swapPerm p) j = σ (swap p (p+1) j). -/
def swapPerm (p : Fin K) (hp : p.val + 1 < K) : Equiv.Perm (Fin K) :=
  Equiv.swap p ⟨p.val + 1, hp⟩

/-- B1: for SPI-TRUE σ with block c (pos = K−1−c... run length K−c), the neighbor σ∘s_p is
    SPI-TRUE iff the swap acts inside the tail (p ≥ K−c) or the exceptional head pair
    (p = 0 and c = K−2, i.e. σ starts (K−2, K−1)). -/
theorem class_transition (hK : 4 ≤ K) (σ : Equiv.Perm (Fin K)) (c : ℕ)
    (hb : BlockForm σ c) (p : Fin K) (hp : p.val + 1 < K) :
    SPIpred (σ * swapPerm p hp) ↔ (K - c ≤ p.val ∨ (p.val = 0 ∧
      (((σ ⟨0, by omega⟩).val = K - 2 ∧ (σ ⟨1, by omega⟩).val = K - 1) ∨
       ((σ ⟨0, by omega⟩).val = K - 1 ∧ (σ ⟨1, by omega⟩).val = K - 2)))) := by
  obtain ⟨hc, hrun, htail⟩ := hb
  set q : Fin K := ⟨p.val + 1, hp⟩ with hqdef
  set τ : Equiv.Perm (Fin K) := σ * swapPerm p hp with hτdef
  have hτ : ∀ j : Fin K, τ j = σ (Equiv.swap p q j) := by
    intro j; rw [hτdef, Equiv.Perm.mul_apply]; rfl
  have hqv : q.val = p.val + 1 := rfl
  have hposlt : K - 1 - c < K := by omega
  set posF : Fin K := ⟨K - 1 - c, hposlt⟩ with hposdef
  have hpv : posF.val = K - 1 - c := rfl
  have hσpos : (σ posF).val = K - 1 := by
    have h := hrun posF (by omega); omega
  have hm0 : τ (Equiv.swap p q posF) = σ posF := by
    rw [hτ, Equiv.swap_apply_self]
  have huniq : ∀ m : Fin K, (τ m).val = K - 1 → m = Equiv.swap p q posF := by
    intro m hmval
    have he : τ m = τ (Equiv.swap p q posF) := by
      apply Fin.ext; rw [hmval, hm0, hσpos]
    exact τ.injective he
  have hlt : ∀ j : Fin K, (τ j).val < K := fun j => (τ j).isLt
  have hafter : ∀ mm : Fin K, (τ mm).val = K - 1 → ∀ j : Fin K, j ≠ mm →
      (τ j).val < K - 1 := by
    intro mm hmm j hj
    have hne : (τ j).val ≠ (τ mm).val := fun h => hj (τ.injective (Fin.ext h))
    have := hlt j; omega
  have hz0v : (⟨0, by omega⟩ : Fin K).val = 0 := rfl
  have hz1v : (⟨1, by omega⟩ : Fin K).val = 1 := rfl
  have hc0 : (σ ⟨0, by omega⟩).val = c := by
    have h := hrun ⟨0, by omega⟩ (by omega); rw [hz0v] at h; omega
  by_cases hcase : K - c ≤ p.val
  · -- p ≥ K-c: swap acts inside the tail; τ keeps BlockForm c. TRUE.
    refine iff_of_true ?_ (Or.inl hcase)
    refine ⟨posF, ?_, ?_, ?_⟩
    · have hpne : posF ≠ p := by intro h; rw [h] at hpv; omega
      have hqne : posF ≠ q := by intro h; rw [h] at hpv; omega
      rw [hτ, Equiv.swap_apply_of_ne_of_ne hpne hqne]; exact hσpos
    · intro j hj
      rw [Fin.lt_def, hpv] at hj
      have hjp : j ≠ p := by intro h; rw [h] at hj; omega
      have hjq : j ≠ q := by intro h; rw [h] at hj; omega
      rw [hτ, Equiv.swap_apply_of_ne_of_ne hjp hjq, hrun j (by omega)]; omega
    · intro j hj
      rw [Fin.lt_def, hpv] at hj
      have hcc : K - 1 - posF.val = c := by rw [hpv]; omega
      have hsw : K - c ≤ (Equiv.swap p q j).val := by
        rcases eq_or_ne j p with rfl | hjp
        · rw [Equiv.swap_apply_left, hqv]; omega
        · rcases eq_or_ne j q with rfl | hjq
          · rw [Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; omega
      rw [hτ, hcc]; exact htail _ hsw
  · push_neg at hcase  -- hcase : p.val < K - c
    rcases lt_trichotomy (p.val + 1) (K - 1 - c) with h1 | h2 | h3
    · -- p+1 < pos: descent in the run before K-1 ⇒ FALSE
      refine iff_of_false ?_ ?_
      · rintro ⟨m, hmax, hru, -⟩
        have hmeq : m = posF := by
          have h := huniq m hmax
          have hpne : posF ≠ p := by intro hh; rw [hh] at hpv; omega
          have hqne : posF ≠ q := by intro hh; rw [hh] at hpv; omega
          rwa [Equiv.swap_apply_of_ne_of_ne hpne hqne] at h
        have hplt : p < m := by rw [hmeq, Fin.lt_def, hpv]; omega
        have key := hru p hplt
        rw [hmeq, hτ, Equiv.swap_apply_left, hrun q (by rw [hqv]; omega)] at key
        rw [hpv, hqv] at key; omega
      · rintro (h | ⟨hp0, hmem⟩)
        · omega
        · rcases hmem with ⟨e0, -⟩ | ⟨e0, -⟩ <;> omega
    · -- p+1 = pos (h2 : p.val+1 = K-1-c): TRUE iff p=0 (exceptional member 1)
      have hposq : posF = q := by apply Fin.ext; rw [hpv, hqv]; omega
      by_cases hp0 : p.val = 0
      · have hcval : c = K - 2 := by omega
        have hτp : (τ p).val = K - 1 := by
          rw [hτ, Equiv.swap_apply_left, hrun q (by rw [hqv]; omega)]; rw [hqv]; omega
        refine iff_of_true ⟨p, hτp, ?_, ?_⟩ (Or.inr ⟨hp0, Or.inl ⟨by omega, ?_⟩⟩)
        · intro j hj; rw [Fin.lt_def, hp0] at hj; omega
        · intro j hj; have hh := hafter p hτp j hj.ne'; omega
        · have h1' := hrun ⟨1, by omega⟩ (by omega); rw [hz1v] at h1'; omega
      · refine iff_of_false ?_ ?_
        · rintro ⟨m, hmax, hru, -⟩
          have hmeq : m = p := by
            have h := huniq m hmax; rwa [hposq, Equiv.swap_apply_right] at h
          have hz0lt : (⟨0, by omega⟩ : Fin K) < m := by
            rw [hmeq, Fin.lt_def, hz0v]; omega
          have hznep : (⟨0, by omega⟩ : Fin K) ≠ p := by
            intro hh; rw [Fin.ext_iff, hz0v] at hh; omega
          have hzneq : (⟨0, by omega⟩ : Fin K) ≠ q := by
            intro hh; rw [Fin.ext_iff, hz0v, hqv] at hh; omega
          have key := hru ⟨0, by omega⟩ hz0lt
          rw [hmeq, hτ, Equiv.swap_apply_of_ne_of_ne hznep hzneq, hz0v, hc0] at key
          omega
        · rintro (h | ⟨hp0', -⟩)
          · omega
          · exact hp0 hp0'
    · -- p = pos (h3 : K-1-c < p.val+1): TRUE iff p=0 (exceptional member 2)
      have hpp : p.val = K - 1 - c := by omega
      have hposp : posF = p := by apply Fin.ext; rw [hpv]; omega
      by_cases hp0 : p.val = 0
      · have hcval : c = K - 1 := by omega
        have hqeq1 : q = (⟨1, by omega⟩ : Fin K) := by
          apply Fin.ext; rw [hqv, hp0, hz1v]
        by_cases hq2 : (σ ⟨1, by omega⟩).val = K - 2
        · have hσq : (σ q).val = K - 2 := by rw [hqeq1]; exact hq2
          have hτq : (τ q).val = K - 1 := by
            rw [hτ, Equiv.swap_apply_right, hrun p (by omega)]; omega
          refine iff_of_true ⟨q, hτq, ?_, ?_⟩ (Or.inr ⟨hp0, Or.inr ⟨by omega, hq2⟩⟩)
          · intro j hj
            rw [Fin.lt_def, hqv, hp0] at hj
            have hjp : j = p := by apply Fin.ext; rw [hp0]; omega
            rw [hjp, hτ, Equiv.swap_apply_left]; omega
          · intro j hj
            rw [Fin.lt_def, hqv, hp0] at hj
            have hjnep : j ≠ p := by intro hh; rw [hh] at hj; omega
            have hjneq : j ≠ q := by intro hh; rw [hh] at hj; omega
            have hjne1 : j ≠ (⟨1, by omega⟩ : Fin K) := by
              intro hh; rw [Fin.ext_iff, hz1v] at hh; omega
            have ht := htail j (by omega)
            have hne : (σ j).val ≠ K - 2 := fun hh =>
              hjne1 (σ.injective (Fin.ext (by rw [hh, ← hq2])))
            rw [hτ, Equiv.swap_apply_of_ne_of_ne hjnep hjneq]; omega
        · refine iff_of_false ?_ ?_
          · rintro ⟨m, hmax, hru, -⟩
            have hmeq : m = q := by
              have h := huniq m hmax; rwa [hposp, Equiv.swap_apply_left] at h
            have hpq : p < m := by rw [hmeq, Fin.lt_def, hqv]; omega
            have key := hru p hpq
            rw [hmeq, hτ, Equiv.swap_apply_left] at key
            apply hq2; rw [← hqeq1]; omega
          · rintro (h | ⟨-, hmem⟩)
            · omega
            · rcases hmem with ⟨e0, -⟩ | ⟨-, e1⟩
              · omega
              · exact hq2 e1
      · refine iff_of_false ?_ ?_
        · rintro ⟨m, hmax, hru, -⟩
          have hmeq : m = q := by
            have h := huniq m hmax; rwa [hposp, Equiv.swap_apply_left] at h
          have hpq : p < m := by rw [hmeq, Fin.lt_def, hqv]; omega
          have key := hru p hpq
          rw [hmeq, hτ, Equiv.swap_apply_left] at key
          have ht := htail q (by rw [hqv]; omega)
          omega
        · rintro (h | ⟨hp0', -⟩)
          · omega
          · exact hp0 hp0'
-- recipe: mirror PROOF_LB_LC Lemma 4 cases on p vs pos = K−1−c (note: pos = K−1−c and
--         run occupies positions 0..K−1−c; p ≥ K−c ⟺ p > pos ⟺ swap inside the tail ρ).
--         Evaluate (σ * swapPerm p hp) j = σ (Equiv.swap … j); Equiv.swap_apply lemmas;
--         case p+1 < pos / p+1 = pos / p = pos / p > pos; use spi_iff_block both ways.

/-! ## Package C: the census model, the swap involution, window locality -/

/-- census words: suffix slots 0..K+2 at n = 2K+3; slot i carries a value in 0..K+i. -/
abbrev Word (K : ℕ) := (i : Fin (K + 3)) → Fin (K + i.val + 1)

/-- the strictly monotone enumeration of the K+1 slots avoiding the complement {a, b}:
    t a b hab j = the j-th slot of {0..K+2} \ {a,b}. -/
def occSlots (a b : Fin (K + 3)) (hab : a < b) : Fin (K + 1) → Fin (K + 3) := fun j =>
  (Fin.succAbove b) ((Fin.succAbove (a.castPred (Fin.ne_last_of_lt hab))) j)

theorem occSlots_strictMono (a b : Fin (K + 3)) (hab : a < b) :
    StrictMono (occSlots a b hab) :=
  (Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove _)

/-- val of `succAbove` shifts an index by 0 or 1. -/
private lemma succAbove_val_bound {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    i.val ≤ (p.succAbove i).val ∧ (p.succAbove i).val ≤ i.val + 1 := by
  rcases lt_or_ge (Fin.castSucc i) p with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]; omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]; omega

theorem occSlots_ne (a b : Fin (K + 3)) (hab : a < b) (j : Fin (K + 1)) :
    occSlots a b hab j ≠ a ∧ occSlots a b hab j ≠ b := by
  set hne := Fin.ne_last_of_lt hab
  set x : Fin (K + 2) := (a.castPred hne).succAbove j with hx
  refine ⟨?_, Fin.succAbove_ne b x⟩
  -- b.succAbove (a.castPred hne) = a  (since (a.castPred).castSucc = a < b)
  have hcast : (a.castPred hne).castSucc = a := Fin.castSucc_castPred a hne
  have hba : b.succAbove (a.castPred hne) = a := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [hcast]; exact hab), hcast]
  intro heq
  rw [show occSlots a b hab j = b.succAbove x from rfl, ← hba,
    Fin.succAbove_right_inj] at heq
  exact Fin.succAbove_ne (a.castPred hne) j heq

/-- occurrence of pattern σ at the complement {a,b}: head at the first slot, strict max;
    tail distinct and order-iso σ. -/
def occAt (σ : Equiv.Perm (Fin K)) (w : Word K) (a b : Fin (K + 3)) (hab : a < b) : Prop :=
  (∀ j : Fin K, (w (occSlots a b hab j.succ)).val < (w (occSlots a b hab 0)).val) ∧
  (∀ j k : Fin K, ((w (occSlots a b hab j.succ)).val < (w (occSlots a b hab k.succ)).val
      ↔ σ j < σ k))

/-- value swap at two slots, guarded by capacity (identity if the values do not fit). -/
def vswap (w : Word K) (s1 s2 : Fin (K + 3)) : Word K :=
  if h : (w s2).val ≤ K + s1.val ∧ (w s1).val ≤ K + s2.val then
    fun i => if h1 : i = s1 then ⟨(w s2).val, by omega⟩
             else if h2 : i = s2 then ⟨(w s1).val, by omega⟩
             else w i
  else w

/-- the swap pair of the complement {a,b} at parameter p: the slots of tail positions
    p, p+1 (i.e. occSlots indices p+1, p+2). -/
def swapPairFst (a b : Fin (K + 3)) (hab : a < b) (p : ℕ) (hp : p + 2 < K + 1) : Fin (K + 3) :=
  occSlots a b hab ⟨p + 1, by omega⟩
def swapPairSnd (a b : Fin (K + 3)) (hab : a < b) (p : ℕ) (hp : p + 2 < K + 1) : Fin (K + 3) :=
  occSlots a b hab ⟨p + 2, by omega⟩

/-- C1 = S1 window locality: the swap pair lies in [p+1, p+4]. -/
theorem swap_pair_window (a b : Fin (K + 3)) (hab : a < b) (p : ℕ) (hp : p + 2 < K + 1) :
    p + 1 ≤ (swapPairFst a b hab p hp).val ∧ (swapPairSnd a b hab p hp).val ≤ p + 4 := by
  set hne := Fin.ne_last_of_lt hab
  constructor
  · have h1 := succAbove_val_bound (a.castPred hne) (⟨p + 1, by omega⟩ : Fin (K + 1))
    have h2 := succAbove_val_bound b ((a.castPred hne).succAbove ⟨p + 1, by omega⟩)
    simp only [swapPairFst, occSlots] at *
    omega
  · have h1 := succAbove_val_bound (a.castPred hne) (⟨p + 2, by omega⟩ : Fin (K + 1))
    have h2 := succAbove_val_bound b ((a.castPred hne).succAbove ⟨p + 2, by omega⟩)
    simp only [swapPairSnd, occSlots] at *
    omega

/-- C2 = Lemma 3 (swap involution on incidences): w has a σ-occurrence at {a,b} iff
    the value-swapped word has a (σ ∘ s_p)-occurrence at {a,b}. -/
theorem psi_incidence (σ : Equiv.Perm (Fin K)) (w : Word K) (a b : Fin (K + 3))
    (hab : a < b) (p : Fin K) (hp : p.val + 1 < K) (hp2 : p.val + 2 < K + 1)
    (hocc : occAt σ w a b hab) :
    occAt (σ * swapPerm p hp) (vswap w (swapPairFst a b hab p.val hp2)
      (swapPairSnd a b hab p.val hp2)) a b hab := by
  set s1 : Fin (K + 3) := swapPairFst a b hab p.val hp2 with hs1def
  set s2 : Fin (K + 3) := swapPairSnd a b hab p.val hp2 with hs2def
  set w' : Word K := vswap w s1 s2 with hw'def
  have hmono := occSlots_strictMono a b hab
  have hinj : Function.Injective (occSlots a b hab) := hmono.injective
  have hs1i : s1 = occSlots a b hab ⟨p.val + 1, by omega⟩ := by rw [hs1def]; rfl
  have hs2i : s2 = occSlots a b hab ⟨p.val + 2, by omega⟩ := by rw [hs2def]; rfl
  have hsucc1 : (p.succ : Fin (K + 1)) = ⟨p.val + 1, by omega⟩ := by ext; simp
  have hsucc2 : ((⟨p.val + 1, hp⟩ : Fin K).succ) = (⟨p.val + 2, by omega⟩ : Fin (K + 1)) := by
    ext; simp
  have hcap : ∀ i : Fin (K + 3), (w i).val ≤ K + i.val := fun i => Nat.lt_succ_iff.mp (w i).isLt
  have hlt1 : occSlots a b hab 0 < s1 := by rw [hs1i]; exact hmono (Fin.lt_def.mpr (by simp))
  have hlt2 : occSlots a b hab 0 < s2 := by rw [hs2i]; exact hmono (Fin.lt_def.mpr (by simp))
  have hne1 : occSlots a b hab 0 ≠ s1 := ne_of_lt hlt1
  have hne2 : occSlots a b hab 0 ≠ s2 := ne_of_lt hlt2
  have h0lt1 : (occSlots a b hab 0).val ≤ s1.val := le_of_lt (Fin.lt_def.mp hlt1)
  have h0lt2 : (occSlots a b hab 0).val ≤ s2.val := le_of_lt (Fin.lt_def.mp hlt2)
  have hw1 : (w s1).val < (w (occSlots a b hab 0)).val := by
    have h := hocc.1 p; rwa [hsucc1, ← hs1i] at h
  have hw2 : (w s2).val < (w (occSlots a b hab 0)).val := by
    have h := hocc.1 ⟨p.val + 1, hp⟩; rwa [hsucc2, ← hs2i] at h
  have hHcap : (w (occSlots a b hab 0)).val ≤ K + (occSlots a b hab 0).val := hcap _
  have hg : (w s2).val ≤ K + s1.val ∧ (w s1).val ≤ K + s2.val := ⟨by omega, by omega⟩
  have hval : ∀ i, (w' i).val
      = if i = s1 then (w s2).val else if i = s2 then (w s1).val else (w i).val := by
    intro i
    rw [hw'def]; simp only [vswap]; rw [dif_pos hg]; split_ifs <;> rfl
  have key : ∀ j : Fin K, (w' (occSlots a b hab j.succ)).val
      = (w (occSlots a b hab (swapPerm p hp j).succ)).val := by
    intro j
    rw [hval]
    rcases eq_or_ne j p with hjp | hjp
    · have e1 : occSlots a b hab j.succ = s1 := by rw [hs1i, hjp, hsucc1]
      have e2 : swapPerm p hp j = (⟨p.val + 1, hp⟩ : Fin K) := by
        rw [hjp]; exact Equiv.swap_apply_left _ _
      rw [if_pos e1, e2, hsucc2, ← hs2i]
    · rcases eq_or_ne j (⟨p.val + 1, hp⟩ : Fin K) with hjq | hjq
      · have e1 : occSlots a b hab j.succ ≠ s1 := by
          rw [hs1i, hjq, hsucc2]; intro h
          have hh := hinj h; rw [Fin.mk.injEq] at hh; omega
        have e2 : occSlots a b hab j.succ = s2 := by rw [hs2i, hjq, hsucc2]
        have e3 : swapPerm p hp j = p := by rw [hjq]; exact Equiv.swap_apply_right _ _
        rw [if_neg e1, if_pos e2, e3, hsucc1, ← hs1i]
      · have e1 : occSlots a b hab j.succ ≠ s1 := by
          rw [hs1i]; intro h
          have hh := hinj h; rw [← hsucc1] at hh; exact hjp (Fin.succ_injective _ hh)
        have e2 : occSlots a b hab j.succ ≠ s2 := by
          rw [hs2i]; intro h
          have hh := hinj h; rw [← hsucc2] at hh; exact hjq (Fin.succ_injective _ hh)
        have e3 : swapPerm p hp j = j := Equiv.swap_apply_of_ne_of_ne hjp hjq
        rw [if_neg e1, if_neg e2, e3]
  have hhead : (w' (occSlots a b hab 0)).val = (w (occSlots a b hab 0)).val := by
    rw [hval, if_neg hne1, if_neg hne2]
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · rw [key j, hhead]; exact hocc.1 (swapPerm p hp j)
  · rw [key j, key k, hocc.2 (swapPerm p hp j) (swapPerm p hp k),
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

/-! ## Package D (stretch): N1 sigma-uniformity (family-08 Lemma 1) -/

namespace IncUnif

/-- occSlots packaged as an embedding (injective, from strict monotonicity). -/
noncomputable def occEmb (a b : Fin (K + 3)) (hab : a < b) : Fin (K + 1) ↪ Fin (K + 3) :=
  ⟨occSlots a b hab, (occSlots_strictMono a b hab).injective⟩

/-- tail-index permutation of `Fin (K+1)`: fixes `0`, sends `r.succ ↦ (e r).succ`. -/
def tailPerm (e : Equiv.Perm (Fin K)) : Equiv.Perm (Fin (K + 1)) where
  toFun x := Fin.cases 0 (fun r => (e r).succ) x
  invFun x := Fin.cases 0 (fun r => (e.symm r).succ) x
  left_inv x := by
    obtain rfl | ⟨r, rfl⟩ := x.eq_zero_or_eq_succ <;> simp
  right_inv x := by
    obtain rfl | ⟨r, rfl⟩ := x.eq_zero_or_eq_succ <;> simp

@[simp] lemma tailPerm_zero (e : Equiv.Perm (Fin K)) : tailPerm e 0 = 0 := rfl
@[simp] lemma tailPerm_succ (e : Equiv.Perm (Fin K)) (r : Fin K) :
    tailPerm e r.succ = (e r).succ := rfl

/-- the slot permutation induced by `e` on the tail slots, fixing `a` and `b`. -/
noncomputable def slotPerm (a b : Fin (K + 3)) (hab : a < b) (e : Equiv.Perm (Fin K)) :
    Equiv.Perm (Fin (K + 3)) :=
  (tailPerm e).viaEmbedding (occEmb a b hab)

lemma slotPerm_occSlots (a b : Fin (K + 3)) (hab : a < b) (e : Equiv.Perm (Fin K))
    (m : Fin (K + 1)) :
    slotPerm a b hab e (occSlots a b hab m) = occSlots a b hab (tailPerm e m) := by
  show (tailPerm e).viaEmbedding (occEmb a b hab) (occEmb a b hab m)
      = occSlots a b hab (tailPerm e m)
  rw [Equiv.Perm.viaEmbedding_apply]; rfl

lemma slotPerm_a (a b : Fin (K + 3)) (hab : a < b) (e : Equiv.Perm (Fin K)) :
    slotPerm a b hab e a = a := by
  have hmem : a ∉ Set.range (occEmb a b hab) := by
    rintro ⟨m, hm⟩; exact (occSlots_ne a b hab m).1 hm
  simpa [slotPerm] using
    Equiv.Perm.viaEmbedding_apply_of_notMem (e := tailPerm e) (ι := occEmb a b hab) a hmem

lemma slotPerm_b (a b : Fin (K + 3)) (hab : a < b) (e : Equiv.Perm (Fin K)) :
    slotPerm a b hab e b = b := by
  have hmem : b ∉ Set.range (occEmb a b hab) := by
    rintro ⟨m, hm⟩; exact (occSlots_ne a b hab m).2 hm
  simpa [slotPerm] using
    Equiv.Perm.viaEmbedding_apply_of_notMem (e := tailPerm e) (ι := occEmb a b hab) b hmem

/-- every slot is `a`, `b`, or in the image of `occSlots`. -/
lemma occSlots_surj (a b : Fin (K + 3)) (hab : a < b) (i : Fin (K + 3))
    (ha : i ≠ a) (hb : i ≠ b) : ∃ m, occSlots a b hab m = i := by
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hb
  have hne : i' ≠ a.castPred (Fin.ne_last_of_lt hab) := by
    intro h; apply ha
    rw [← hi', h, Fin.succAbove_castPred_of_lt b a hab]
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
  exact ⟨m, by simp only [occSlots, hm, hi']⟩

/-- capacity: relocating a slot value through `slotPerm` always fits. -/
lemma cap (σ : Equiv.Perm (Fin K)) (w : Word K) (a b : Fin (K + 3)) (hab : a < b)
    (hocc : occAt σ w a b hab) (e : Equiv.Perm (Fin K)) (i : Fin (K + 3)) :
    (w (slotPerm a b hab e i)).val < K + i.val + 1 := by
  by_cases ha : i = a
  · rw [ha, slotPerm_a]; exact (w a).isLt
  by_cases hb : i = b
  · rw [hb, slotPerm_b]; exact (w b).isLt
  obtain ⟨m, rfl⟩ := occSlots_surj a b hab i ha hb
  rw [slotPerm_occSlots]
  obtain rfl | ⟨r, rfl⟩ := m.eq_zero_or_eq_succ
  · simp only [tailPerm_zero]; exact (w (occSlots a b hab 0)).isLt
  · simp only [tailPerm_succ]
    have h1 : (w (occSlots a b hab (e r).succ)).val < (w (occSlots a b hab 0)).val := hocc.1 (e r)
    have h2 : (w (occSlots a b hab 0)).val < K + (occSlots a b hab 0).val + 1 := (w _).isLt
    have h3 : (occSlots a b hab 0).val ≤ (occSlots a b hab r.succ).val :=
      (occSlots_strictMono a b hab).monotone (Fin.zero_le _)
    omega

/-- the re-indexed word: tail values re-arranged from `σ`-order to `τ`-order via `e`. -/
noncomputable def transWord (a b : Fin (K + 3)) (hab : a < b) (σ e : Equiv.Perm (Fin K))
    (w : Word K) (hocc : occAt σ w a b hab) : Word K :=
  fun i => ⟨(w (slotPerm a b hab e i)).val, cap σ w a b hab hocc e i⟩

lemma transWord_occSlots (a b : Fin (K + 3)) (hab : a < b) (σ e : Equiv.Perm (Fin K))
    (w : Word K) (hocc : occAt σ w a b hab) (m : Fin (K + 1)) :
    (transWord a b hab σ e w hocc (occSlots a b hab m)).val
      = (w (occSlots a b hab (tailPerm e m))).val := by
  show (w (slotPerm a b hab e (occSlots a b hab m))).val = _
  rw [slotPerm_occSlots]

/-- the re-arranged word is a `τ`-occurrence (`e := τ.trans σ.symm`). -/
lemma occAt_transWord (a b : Fin (K + 3)) (hab : a < b) (σ τ : Equiv.Perm (Fin K))
    (w : Word K) (hocc : occAt σ w a b hab) :
    occAt τ (transWord a b hab σ (τ.trans σ.symm) w hocc) a b hab := by
  set e := τ.trans σ.symm with he
  have hst : ∀ x, σ (e x) = τ x := fun x => by rw [he, Equiv.trans_apply, Equiv.apply_symm_apply]
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · simp only [transWord_occSlots, tailPerm_succ, tailPerm_zero]
    exact hocc.1 (e j)
  · simp only [transWord_occSlots, tailPerm_succ]
    rw [hocc.2 (e j) (e k), hst j, hst k]

lemma tailPerm_comp_eq (e₁ e₂ : Equiv.Perm (Fin K)) (h : ∀ r, e₁ (e₂ r) = r)
    (m : Fin (K + 1)) : tailPerm e₁ (tailPerm e₂ m) = m := by
  obtain rfl | ⟨r, rfl⟩ := m.eq_zero_or_eq_succ
  · simp
  · simp [h r]

lemma slotPerm_comp (a b : Fin (K + 3)) (hab : a < b) (e₁ e₂ : Equiv.Perm (Fin K))
    (h : ∀ m, tailPerm e₁ (tailPerm e₂ m) = m) (i : Fin (K + 3)) :
    slotPerm a b hab e₁ (slotPerm a b hab e₂ i) = i := by
  by_cases ha : i = a
  · rw [ha, slotPerm_a, slotPerm_a]
  by_cases hb : i = b
  · rw [hb, slotPerm_b, slotPerm_b]
  obtain ⟨m, rfl⟩ := occSlots_surj a b hab i ha hb
  rw [slotPerm_occSlots, slotPerm_occSlots, h]

/-- the σ-to-τ re-indexing bijection on occurrences. -/
noncomputable def transEquiv (a b : Fin (K + 3)) (hab : a < b) (σ τ : Equiv.Perm (Fin K)) :
    {w : Word K // occAt σ w a b hab} ≃ {w : Word K // occAt τ w a b hab} where
  toFun w := ⟨transWord a b hab σ (τ.trans σ.symm) w.1 w.2,
    occAt_transWord a b hab σ τ w.1 w.2⟩
  invFun w := ⟨transWord a b hab τ (σ.trans τ.symm) w.1 w.2,
    occAt_transWord a b hab τ σ w.1 w.2⟩
  left_inv w := by
    apply Subtype.ext; funext i; apply Fin.ext
    show (w.1 (slotPerm a b hab (τ.trans σ.symm)
      (slotPerm a b hab (σ.trans τ.symm) i))).val = (w.1 i).val
    rw [slotPerm_comp a b hab (τ.trans σ.symm) (σ.trans τ.symm)
      (tailPerm_comp_eq _ _ (fun r => by simp [Equiv.trans_apply])) i]
  right_inv w := by
    apply Subtype.ext; funext i; apply Fin.ext
    show (w.1 (slotPerm a b hab (σ.trans τ.symm)
      (slotPerm a b hab (τ.trans σ.symm) i))).val = (w.1 i).val
    rw [slotPerm_comp a b hab (σ.trans τ.symm) (τ.trans σ.symm)
      (tailPerm_comp_eq _ _ (fun r => by simp [Equiv.trans_apply])) i]

end IncUnif

/-- D1: the number of (word, complement)-incidences does not depend on σ. -/
theorem incidence_card_uniform (σ τ : Equiv.Perm (Fin K)) (a b : Fin (K + 3)) (hab : a < b) :
    Fintype.card {w : Word K // occAt σ w a b hab}
      = Fintype.card {w : Word K // occAt τ w a b hab} :=
  Fintype.card_congr (IncUnif.transEquiv a b hab σ τ)
-- recipe: both count (head value v, tail value K-subset of range v, two free values):
--         build the bijection that re-arranges the tail values from σ-order to τ-order
--         (values at occSlots j.succ ↦ value of rank τ j where the σ-word had rank σ j);
--         or construct each card as an explicit product via an Equiv to a sigma-type.
--         Capacity vacuous for tails (Lemma 1 argument: u < v ≤ K + s_0 < K + s_j).

end SPIGap

-- Verification hooks (axiom audit of the main theorems)
#print axioms SPIGap.spi_iff_block
#print axioms SPIGap.card_spi_true
#print axioms SPIGap.class_transition
#print axioms SPIGap.psi_incidence
#print axioms SPIGap.incidence_card_uniform
