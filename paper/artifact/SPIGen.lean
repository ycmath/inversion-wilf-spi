/- family-07: the general SPI program — structural spine, ∀K ∀σ (Lean 4.31.0 + Mathlib).
   Lead-designed skeleton. STATEMENT SHAPES ARE FIXED — do not weaken; fill sorries.
   Private helper lemmas may be added freely. OUTPUT DISCIPLINE: edit on disk, ≤50 lines/response.

   Scientific content (battery-verified L=5,6,7,8 before formalization; missions/family-06,07):
   T1 (forcing)      : n ≤ 2K ⇒ no max-first (K,σ)-pattern occurrence in any e : ISeq n.
   card_iseq         : |ISeq m| = m!.
   T3 (min-n count)  : at n = 2K+1 exactly K! sequences contain (suffix forced, prefix free)
                       ⇒ avoiders = (2K+1)! − K!  — the program's first ∀L closed form.
   T2 (factorization): avoiders in ISeq n = K! · (suffix avoiders)  [n ≥ K].
   SPIpred + conjectures: statement-only Props (NO axiom, NO sorry) + decide anchors 10/34. -/
import Mathlib

set_option maxHeartbeats 1600000

namespace SPIGen

/- classical decidability at the LOWEST priority: real instances still win (the two
   `decide` anchors below must keep evaluating); only the card-subtype Fintypes use this. -/
attribute [local instance 0] Classical.propDecidable

/-- inversion sequences of length n (0-indexed: e i ≤ i). -/
abbrev ISeq (n : ℕ) := (i : Fin n) → Fin (i.val + 1)

variable {n K : ℕ}

/-- e contains the max-first pattern of tail permutation σ: strictly increasing positions
    t 0 < t 1 < … < t K, head value strictly above all tail values, tail values order-iso σ. -/
def Contains (K : ℕ) (σ : Equiv.Perm (Fin K)) {n : ℕ} (e : ISeq n) : Prop :=
  ∃ t : Fin (K + 1) → Fin n, StrictMono t ∧
    (∀ j : Fin K, (e (t j.succ)).val < (e (t 0)).val) ∧
    (∀ j k : Fin K, ((e (t j.succ)).val < (e (t k.succ)).val ↔ σ j < σ k))

/-- |ISeq m| = m! . -/
theorem card_iseq (m : ℕ) : Fintype.card (ISeq m) = m.factorial := by
  simp only [ISeq, Fintype.card_pi, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) m]
  exact Finset.prod_range_add_one_eq_factorial m

/-- any occurrence head value is ≥ K (it strictly dominates K pairwise-distinct values). -/
theorem head_ge (σ : Equiv.Perm (Fin K)) (e : ISeq n)
    (t : Fin (K + 1) → Fin n) (hmax : ∀ j : Fin K, (e (t j.succ)).val < (e (t 0)).val)
    (hiso : ∀ j k : Fin K, ((e (t j.succ)).val < (e (t k.succ)).val ↔ σ j < σ k)) :
    K ≤ (e (t 0)).val := by
  have hmap : StrictMono
      (fun j : Fin K => (⟨(e (t (σ.symm j).succ)).val, hmax (σ.symm j)⟩ : Fin (e (t 0)).val)) := by
    intro j k hjk
    rw [Fin.mk_lt_mk, hiso (σ.symm j) (σ.symm k), σ.apply_symm_apply, σ.apply_symm_apply]
    exact hjk
  have hcard := Fintype.card_le_of_injective _ hmap.injective
  simpa using hcard

/-- StrictMono gap: a strictly monotone map on Fin (K+1) advances at least by the index. -/
private theorem sm_gap {N K : ℕ} (t : Fin (K + 1) → Fin N) (ht : StrictMono t) :
    ∀ (jv : ℕ) (hj : jv < K + 1), (t 0).val + jv ≤ (t ⟨jv, hj⟩).val := by
  intro jv
  induction jv with
  | zero =>
    intro hj
    have h0 : (⟨0, hj⟩ : Fin (K + 1)) = 0 := rfl
    rw [h0]; omega
  | succ p ih =>
    intro hj
    have hp : p < K + 1 := by omega
    have hstep : (t ⟨p, hp⟩).val < (t ⟨p + 1, hj⟩).val :=
      Fin.lt_def.mp (ht (Fin.mk_lt_mk.mpr (by omega)))
    have := ih hp
    omega

/-- T1 (forcing): below n = 2K+1 there is no occurrence at all. -/
theorem not_contains_of_le (σ : Equiv.Perm (Fin K)) (hn : n ≤ 2 * K) (e : ISeq n) :
    ¬ Contains K σ e := by
  rintro ⟨t, hm, hmax, hiso⟩
  have hK : K ≤ (e (t 0)).val := head_ge σ e t hmax hiso
  have h1 : (e (t 0)).val ≤ (t 0).val := by have := (e (t 0)).isLt; omega
  have hlast := sm_gap t hm K (Nat.lt_succ_self K)
  have hbound := (t ⟨K, Nat.lt_succ_self K⟩).isLt
  omega

section MinN

variable (σ : Equiv.Perm (Fin K))

/-- the canonical containing element of ISeq (2K+1) over an arbitrary prefix p:
    positions 0..K−1 carry p, position K carries value K, position K+1+j carries σ j. -/
def glue (p : ISeq K) : ISeq (2 * K + 1) := fun i =>
  if h : i.val < K then ⟨(p ⟨i.val, h⟩).val, by
    have := (p ⟨i.val, h⟩).isLt; omega⟩
  else if h2 : i.val = K then ⟨K, by omega⟩
  else
    let j : Fin K := ⟨i.val - (K + 1), by have := i.isLt; omega⟩
    ⟨(σ j).val, by have := (σ j).isLt; omega⟩

private lemma glue_lt (p : ISeq K) (i : Fin (2 * K + 1)) (h : i.val < K) :
    (glue σ p i).val = (p ⟨i.val, h⟩).val := by
  simp only [glue, dif_pos h]

private lemma glue_mid (p : ISeq K) (i : Fin (2 * K + 1)) (h : i.val = K) :
    (glue σ p i).val = K := by
  simp only [glue, dif_neg (by omega : ¬ i.val < K), dif_pos h]

private lemma glue_gt (p : ISeq K) (i : Fin (2 * K + 1)) (h : K < i.val) :
    (glue σ p i).val = (σ ⟨i.val - (K + 1), by have := i.isLt; omega⟩).val := by
  simp only [glue, dif_neg (by omega : ¬ i.val < K), dif_neg (by omega : ¬ i.val = K)]

private lemma glue_tail (p : ISeq K) (j : Fin K) (i : Fin (2 * K + 1))
    (h : i.val = K + 1 + j.val) : (glue σ p i).val = (σ j).val := by
  have hij : (⟨i.val - (K + 1), by have := i.isLt; omega⟩ : Fin K) = j :=
    Fin.ext (by show i.val - (K + 1) = j.val; omega)
  rw [glue_gt σ p i (by omega), hij]

theorem contains_glue (p : ISeq K) : Contains K σ (glue σ p) := by
  refine ⟨fun j => ⟨K + j.val, by have := j.isLt; omega⟩, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [Fin.lt_def] at hab ⊢
    omega
  · intro j
    have h0 : (glue σ p ⟨K + (0 : Fin (K + 1)).val, by omega⟩).val = K :=
      glue_mid σ p _ (by simp)
    have hj : (glue σ p ⟨K + (j.succ).val, by have := j.isLt; omega⟩).val = (σ j).val :=
      glue_tail σ p j _ (by simp [Fin.val_succ]; omega)
    rw [h0, hj]; exact (σ j).isLt
  · intro j k
    have hj : (glue σ p ⟨K + (j.succ).val, by have := j.isLt; omega⟩).val = (σ j).val :=
      glue_tail σ p j _ (by simp [Fin.val_succ]; omega)
    have hk : (glue σ p ⟨K + (k.succ).val, by have := k.isLt; omega⟩).val = (σ k).val :=
      glue_tail σ p k _ (by simp [Fin.val_succ]; omega)
    rw [hj, hk, Fin.lt_def]
-- recipe: witness t j = ⟨K + j.val, by have := j.isLt; omega⟩; StrictMono by Fin.lt_def+omega;
--         evaluate glue: at t 0 value K, at t j.succ value (σ j).val (dif_neg branches, omega);
--         hmax: (σ j).isLt; hiso: Fin.lt_def both sides.

/-- strict-mono functions on Fin advance by at least the index gap. -/
private lemma sm_add {L M : ℕ} (t : Fin (L + 1) → Fin M) (ht : StrictMono t) :
    ∀ b a : Fin (L + 1), a ≤ b → (t a).val + (b.val - a.val) ≤ (t b).val := by
  intro b
  induction b using Fin.induction with
  | zero =>
    intro a ha
    have : a = 0 := le_antisymm ha (Fin.zero_le a)
    subst this; simp
  | succ i ih =>
    intro a ha
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp
    · have ha' : a.val ≤ i.val := by
        rw [Fin.lt_def] at h; simp only [Fin.val_succ] at h; omega
      have hle : a ≤ i.castSucc := by rw [Fin.le_def]; simpa using ha'
      have hIH := ih a hle
      have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
      rw [Fin.lt_def] at hlt
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega

/-- a strictly monotone self-map of Fin L is the identity (via injectivity + sum pinch). -/
private lemma strictMono_le {L : ℕ} (g : Fin L → Fin L) (hg : StrictMono g) :
    ∀ (v : ℕ) (hv : v < L), v ≤ (g ⟨v, hv⟩).val := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    match v, hv with
    | 0, _ => omega
    | w + 1, hv =>
      have hw : w < L := by omega
      have hlt : g ⟨w, hw⟩ < g ⟨w + 1, hv⟩ := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self w))
      rw [Fin.lt_def] at hlt
      have hprev := ih w (by omega) hw
      omega

private lemma strictMono_id_fin {L : ℕ} (g : Fin L → Fin L) (hg : StrictMono g) (i : Fin L) :
    g i = i := by
  have hle : ∀ i : Fin L, (i : ℕ) ≤ (g i : ℕ) := by
    intro i; exact strictMono_le g hg i.val i.isLt
  have hbij : Function.Bijective g := (Finite.injective_iff_bijective).mp hg.injective
  have hsum : ∑ x : Fin L, (g x).val = ∑ x : Fin L, x.val :=
    Equiv.sum_comp (Equiv.ofBijective g hbij) (fun x : Fin L => x.val)
  have heq : ∀ x ∈ (Finset.univ : Finset (Fin L)), x.val = (g x).val :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ => hle x)).mp hsum.symm
  exact Fin.ext (heq i (Finset.mem_univ i)).symm

/-- forced suffix: any containing e : ISeq (2K+1) equals glue σ (its own prefix). -/
theorem eq_glue_of_contains (e : ISeq (2 * K + 1)) (hc : Contains K σ e) :
    e = glue σ (fun i => ⟨(e ⟨i.val, by have := i.isLt; omega⟩).val, (e _).isLt⟩) := by
  obtain ⟨t, hm, hmax, hiso⟩ := hc
  have hhead : K ≤ (e (t 0)).val := head_ge σ e t hmax hiso
  have hle0 : (e (t 0)).val ≤ (t 0).val := Nat.lt_succ_iff.mp (e (t 0)).isLt
  have hlastval : (Fin.last K).val = K := Fin.val_last K
  have hlastlt : (t (Fin.last K)).val ≤ 2 * K := Nat.lt_succ_iff.mp (t (Fin.last K)).isLt
  have hlast : (t 0).val + K ≤ (t (Fin.last K)).val := by
    have := sm_add t hm (Fin.last K) 0 (Fin.zero_le _); simpa using this
  have ht00 : (t 0).val = K := by omega
  have heheadK : (e (t 0)).val = K := by omega
  have hpinch : ∀ j : Fin (K + 1), (t j).val = K + j.val := by
    intro j
    have hlo := sm_add t hm j 0 (Fin.zero_le _)
    have hhi := sm_add t hm (Fin.last K) j (Fin.le_last j)
    have hjK : j.val ≤ K := Nat.lt_succ_iff.mp j.isLt
    simp only [Fin.val_zero, Nat.sub_zero] at hlo
    omega
  have hbound : ∀ j : Fin K, (e (t j.succ)).val < K := by
    intro j; have := hmax j; omega
  let v : Fin K → Fin K := fun j => ⟨(e (t j.succ)).val, hbound j⟩
  have hviso : ∀ j k : Fin K, v j < v k ↔ σ j < σ k := by
    intro j k; rw [Fin.lt_def]; exact hiso j k
  have hgs : StrictMono (fun a => v (σ.symm a)) := by
    intro a b hab; rw [hviso]; simpa using hab
  have hgid := strictMono_id_fin (fun a => v (σ.symm a)) hgs
  have hval : ∀ j : Fin K, (e (t j.succ)).val = (σ j).val := by
    intro j
    have h1 := hgid (σ j)
    rw [Equiv.symm_apply_apply] at h1
    exact congrArg Fin.val h1
  funext i
  apply Fin.ext
  rcases lt_trichotomy i.val K with hlt | heq | hgt
  · rw [glue_lt σ _ i hlt]
  · rw [glue_mid σ _ i heq]
    have hti : t 0 = i := by
      apply Fin.ext; have := hpinch 0; simp only [Fin.val_zero, Nat.add_zero] at this
      rw [this]; omega
    rw [← hti]; exact heheadK
  · have hjlt : i.val - (K + 1) < K := by have := i.isLt; omega
    rw [glue_tail σ _ ⟨i.val - (K + 1), hjlt⟩ i (by show i.val = K + 1 + (i.val - (K + 1)); omega),
      ← hval ⟨i.val - (K + 1), hjlt⟩]
    have hij : t (Fin.succ ⟨i.val - (K + 1), hjlt⟩) = i := by
      apply Fin.ext; have := hpinch (Fin.succ ⟨i.val - (K + 1), hjlt⟩)
      simp only [Fin.val_succ] at this; rw [this]; omega
    rw [hij]
-- recipe: from ⟨t, hm, hmax, hiso⟩: as in not_contains_of_le get (t j).val ≥ (t 0).val + j.val
--         and (t 0).val ≥ K; last index gives (t ⟨K,_⟩).val ≤ 2K ⇒ pinch: (t j).val = K + j.val,
--         (e (t 0)).val = K. tail: v : Fin K → Fin K, v j := ⟨(e (t j.succ)).val, by omega⟩
--         (bound: < head = K); j ↦ v (σ.symm j) is StrictMono Fin K → Fin K hence = id
--         (StrictMono f : Fin K → Fin K ⇒ f = id: id ≤ f by induction, f = id by card/omega
--          or Fin.strictMono_unique with id — prove as a private helper).
--         So (e (t j.succ)).val = (σ j).val; funext i + trichotomy i.val vs K; Fin.ext.

/-- T3: at the minimal containing length there are EXACTLY K! containing sequences. -/
theorem card_contains_min :
    Fintype.card {e : ISeq (2 * K + 1) // Contains K σ e} = K.factorial := by
  rw [← card_iseq K]
  apply Fintype.card_congr
  refine {
    toFun := fun e => fun i => ⟨(e.1 ⟨i.val, by have := i.isLt; omega⟩).val, (e.1 _).isLt⟩
    invFun := fun p => ⟨glue σ p, contains_glue σ p⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro e
    apply Subtype.ext
    exact (eq_glue_of_contains σ e.1 e.2).symm
  · intro p
    funext i
    apply Fin.ext
    rw [glue_lt σ p ⟨i.val, by have := i.isLt; omega⟩ i.isLt]
-- recipe: Equiv to ISeq K: fwd = prefix restriction, inv = fun p => ⟨glue σ p, contains_glue⟩;
--         left/right inverse via eq_glue_of_contains + glue prefix-evaluation (dif_pos);
--         then card_iseq K.

/-- T3 corollary: the avoider count closed form at n = 2K+1. -/
theorem card_avoid_min :
    Fintype.card {e : ISeq (2 * K + 1) // ¬ Contains K σ e}
      = (2 * K + 1).factorial - K.factorial := by
  rw [Fintype.card_subtype_compl, card_iseq, card_contains_min]
-- recipe: Fintype.card_subtype_compl (or card_add: containing + avoiding = card ISeq);
--         card_iseq (2K+1); card_contains_min; Nat.sub arithmetic
--         (K! ≤ (2K+1)! : Nat.factorial_le, monotone; omega-safe form).

end MinN

section Factorization

/-- the suffix space: slot i sits at global position K+i, value range 0..K+i. -/
abbrev SSeq (K n : ℕ) := (i : Fin (n - K)) → Fin (K + i.val + 1)

/-- suffix-level containment (global positions shifted by K). -/
def SContains (K : ℕ) (σ : Equiv.Perm (Fin K)) {n : ℕ} (s : SSeq K n) : Prop :=
  ∃ t : Fin (K + 1) → Fin (n - K), StrictMono t ∧
    (∀ j : Fin K, (s (t j.succ)).val < (s (t 0)).val) ∧
    (∀ j k : Fin K, ((s (t j.succ)).val < (s (t k.succ)).val ↔ σ j < σ k))

variable (σ : Equiv.Perm (Fin K))

/-- the suffix of an inversion sequence (global position K+i). -/
def suffixOf (h : K ≤ n) (e : ISeq n) : SSeq K n := fun i =>
  ⟨(e ⟨K + i.val, by have := i.isLt; omega⟩).val,
   (e ⟨K + i.val, by have := i.isLt; omega⟩).isLt⟩

/-- containment lives entirely in the suffix (occurrence positions are all ≥ K). -/
theorem contains_iff_scontains (h : K ≤ n) (e : ISeq n) :
    Contains K σ e ↔ SContains K σ (suffixOf h e) := by
  constructor
  · rintro ⟨t, hm, hmax, hiso⟩
    have h0 : K ≤ (e (t 0)).val := head_ge σ e t hmax hiso
    have hK0 : K ≤ (t 0).val := le_trans h0 (Fin.is_le _)
    have hKi : ∀ i, K ≤ (t i).val := fun i =>
      le_trans hK0 (Fin.le_def.mp (hm.monotone (Fin.zero_le i)))
    set t' : Fin (K + 1) → Fin (n - K) :=
      fun i => ⟨(t i).val - K, by have := (t i).isLt; have := hKi i; omega⟩ with ht'
    have veq : ∀ i, ((suffixOf h e) (t' i)).val = (e (t i)).val := by
      intro i
      have hA : (⟨K + (t' i).val, by have := (t' i).isLt; omega⟩ : Fin n) = t i := by
        apply Fin.ext; simp only [ht']; have := hKi i; omega
      exact congrArg (fun x : Fin n => (e x).val) hA
    refine ⟨t', ?_, ?_, ?_⟩
    · intro a b hab
      have hlt := Fin.lt_def.mp (hm hab)
      have := hKi a; have := hKi b
      simp only [Fin.lt_def, ht']; omega
    · intro j; simp only [veq]; exact hmax j
    · intro j k; simp only [veq]; exact hiso j k
  · rintro ⟨t', hm', hmax', hiso'⟩
    refine ⟨fun i => ⟨K + (t' i).val, by have := (t' i).isLt; omega⟩, ?_, ?_, ?_⟩
    · intro a b hab
      have hlt := Fin.lt_def.mp (hm' hab)
      simp only [Fin.lt_def]; omega
    · intro j; exact hmax' j
    · intro j k; exact hiso' j k
-- recipe: (→) any occurrence has (t 0).val ≥ (e (t 0)).val ≥ K (head_ge + Fin.is_le);
--         shift t' j := ⟨(t j).val - K, by have := (t j).isLt; omega⟩; StrictMono by omega;
--         values transported by rewriting K + ((t j).val - K) = (t j).val (Fin.ext on the
--         underlying index). (←) embed t' j := ⟨K + (t j).val, omega⟩; direct.

/-- prefix/suffix split of an inversion sequence at position K. -/
private def prefixSuffixEquiv (K n : ℕ) (h : K ≤ n) : ISeq n ≃ ISeq K × SSeq K n where
  toFun e := (fun i => e ⟨i.val, by have := i.isLt; omega⟩, suffixOf h e)
  invFun ps := fun i =>
    if hi : i.val < K then ps.1 ⟨i.val, hi⟩
    else ⟨(ps.2 ⟨i.val - K, by have := i.isLt; omega⟩).val, by
      have hb := (ps.2 ⟨i.val - K, by have := i.isLt; omega⟩).isLt
      simp only [Fin.val_mk] at hb; omega⟩
  left_inv := by
    intro e; funext i; dsimp only
    by_cases hi : i.val < K
    · rw [dif_pos hi]
    · rw [dif_neg hi]; apply Fin.ext
      simp only [suffixOf]
      refine congrArg (fun x : Fin n => (e x).val) ?_
      apply Fin.ext; show K + (i.val - K) = i.val; omega
  right_inv := by
    intro ps; apply Prod.ext
    · funext i; dsimp only; split_ifs with hc
      · rfl
      · exact absurd i.isLt hc
    · funext i; apply Fin.ext
      simp only [suffixOf]; split_ifs with hc
      · exact absurd hc (by omega)
      · refine congrArg (fun x : Fin (n - K) => (ps.2 x).val) ?_
        apply Fin.ext; show K + i.val - K = i.val; omega

/-- T2: the avoider count factorizes through the suffix, uniformly in n. -/
theorem card_avoid_factor (h : K ≤ n) :
    Fintype.card {e : ISeq n // ¬ Contains K σ e}
      = K.factorial * Fintype.card {s : SSeq K n // ¬ SContains K σ s} := by
  have hpred : ∀ e : ISeq n,
      ¬ Contains K σ e ↔ ¬ SContains K σ (prefixSuffixEquiv K n h e).2 :=
    fun e => not_congr (contains_iff_scontains σ h e)
  let E1 : {e : ISeq n // ¬ Contains K σ e} ≃
      {q : ISeq K × SSeq K n // ¬ SContains K σ q.2} :=
    (prefixSuffixEquiv K n h).subtypeEquiv hpred
  let E2 : {q : ISeq K × SSeq K n // ¬ SContains K σ q.2} ≃
      ISeq K × {s : SSeq K n // ¬ SContains K σ s} :=
    { toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      invFun := fun ps => ⟨(ps.1, ps.2.1), ps.2.2⟩
      left_inv := by rintro ⟨⟨a, b⟩, hb⟩; rfl
      right_inv := by rintro ⟨a, ⟨b, hb⟩⟩; rfl }
  rw [Fintype.card_congr (E1.trans E2), Fintype.card_prod, card_iseq]
-- recipe: E : ISeq n ≃ ISeq K × SSeq K n (prefix/suffix split; inverse by i.val < K cases;
--         funext + dif + Fin.ext + omega). Under E the predicate ¬Contains depends only on
--         the SSeq component (contains_iff_scontains + the suffix of E.symm (p, s) is s —
--         a computation lemma). Then subtype-of-prod-with-snd-predicate ≃ ISeq K × subtype
--         (Equiv.subtypeEquiv + Equiv.prodSubtypeSndEquivSubtypeProd or a hand-rolled equiv);
--         Fintype.card_prod; card_iseq K.

end Factorization

section SPI

/-- SPI (STAIRCASE-PREFIX INVARIANT), general form: the entries of σ strictly before the
    position m of the maximal value K−1 form the increasing consecutive run
    (K−1−m, …, K−2), and every entry after position m is < K−1−m. -/
def SPIpred (σ : Equiv.Perm (Fin K)) : Prop :=
  ∃ m : Fin K, (σ m).val = K - 1 ∧
    (∀ j : Fin K, j < m → (σ j).val = K - 1 - m.val + j.val) ∧
    (∀ j : Fin K, m < j → (σ j).val < K - 1 - m.val)

instance (σ : Equiv.Perm (Fin K)) : Decidable (SPIpred σ) := by
  unfold SPIpred; infer_instance

/-- faithfulness anchors: the locked class sizes at K=4 (family-04-kp R-011: 10)
    and K=5 (family-05 R-014/015: 34). -/
example : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => SPIpred σ)).card = 10 := by decide
example : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => SPIpred σ)).card = 34 := by decide

/-- ★CONJECTURE (statement only; verified computationally at L=5,6,7 = K=4,5,6 and battery
    L=8: missions/family-06, family-07): at the first distinguishing length n = 2K+3 the
    containing-count takes exactly two values and the level sets are the SPI classes. -/
def SPIFirstSplitConjecture : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ σ τ : Equiv.Perm (Fin K),
    (Fintype.card {e : ISeq (2 * K + 3) // Contains K σ e}
       = Fintype.card {e : ISeq (2 * K + 3) // Contains K τ e})
      ↔ (SPIpred σ ↔ SPIpred τ)

/-- ★CONJECTURE (statement only; Δ = 3·K! ambient, verified L=5,6,7,8): the two class
    counts differ by exactly 3·K!. -/
def SPIGapConjecture : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ σ τ : Equiv.Perm (Fin K), SPIpred σ → ¬ SPIpred τ →
    Fintype.card {e : ISeq (2 * K + 3) // Contains K τ e}
      = Fintype.card {e : ISeq (2 * K + 3) // Contains K σ e} + 3 * K.factorial

end SPI

end SPIGen

-- Verification hooks (axiom audit of the main theorems)
#print axioms SPIGen.card_iseq
#print axioms SPIGen.not_contains_of_le
#print axioms SPIGen.card_contains_min
#print axioms SPIGen.card_avoid_min
#print axioms SPIGen.card_avoid_factor
