/- Wilf5_03412_03421: the patterns 03412 and 03421 are Wilf-equivalent on inversion sequences.
   Length-5 artifact bundle for the SPI paper (kernel-checked, self-contained).
   Lean 4.31.0 + Mathlib (tag v4.31.0). Verify:  lake env lean Wilf5_03412_03421.lean
   Expected: compiles clean; #print axioms Wilf5_03412_03421 = [propext, Classical.choice, Quot.sound]. -/
import Mathlib

-- WILF SUMMIT skeleton: the min-pair/max-pair greedy bijection SD_A <-> SD_B.
-- Lead-designed. Statement shapes are FIXED (do not weaken). Workers fill sorries.
abbrev ISeq (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
def cmpN (x y : ℕ) : Ordering := if x < y then .lt else if x = y then .eq else .gt
def isoTo5 (s0 s1 s2 s3 s4 w0 w1 w2 w3 w4 : ℕ) : Bool :=
  (cmpN w0 w1 == cmpN s0 s1) && (cmpN w0 w2 == cmpN s0 s2) && (cmpN w0 w3 == cmpN s0 s3) &&
  (cmpN w0 w4 == cmpN s0 s4) && (cmpN w1 w2 == cmpN s1 s2) && (cmpN w1 w3 == cmpN s1 s3) &&
  (cmpN w1 w4 == cmpN s1 s4) && (cmpN w2 w3 == cmpN s2 s3) && (cmpN w2 w4 == cmpN s2 s4) &&
  (cmpN w3 w4 == cmpN s3 s4)
abbrev Contains5 (s0 s1 s2 s3 s4 : ℕ) {n : ℕ} (e : ISeq n) : Prop :=
  ∃ i0 i1 i2 i3 i4 : Fin n, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧
    isoTo5 s0 s1 s2 s3 s4 (e i0).val (e i1).val (e i2).val (e i3).val (e i4).val = true
abbrev Avoids5 (s0 s1 s2 s3 s4 : ℕ) {n : ℕ} (e : ISeq n) : Prop := ¬ Contains5 s0 s1 s2 s3 s4 e

namespace WilfSummit
variable {n : ℕ}

-- ═══ cmpN characterizations (W1 infrastructure) ═══
lemma cmpN_lt_iff {x y : ℕ} : cmpN x y = .lt ↔ x < y := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

lemma cmpN_eq_iff {x y : ℕ} : cmpN x y = .eq ↔ x = y := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

lemma cmpN_gt_iff {x y : ℕ} : cmpN x y = .gt ↔ y < x := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

/-- value-shape lemma (W1): B=Q=(0,3,4,2,1)-iso ⟺ w0<w4<w3<w1<w2 (chain). -/
lemma isoB_iff (w0 w1 w2 w3 w4 : ℕ) :
    isoTo5 0 3 4 2 1 w0 w1 w2 w3 w4 = true ↔ w0 < w4 ∧ w4 < w3 ∧ w3 < w1 ∧ w1 < w2 := by
  have e01 : cmpN 0 3 = .lt := by decide
  have e02 : cmpN 0 4 = .lt := by decide
  have e03 : cmpN 0 2 = .lt := by decide
  have e04 : cmpN 0 1 = .lt := by decide
  have e12 : cmpN 3 4 = .lt := by decide
  have e13 : cmpN 3 2 = .gt := by decide
  have e14 : cmpN 3 1 = .gt := by decide
  have e23 : cmpN 4 2 = .gt := by decide
  have e24 : cmpN 4 1 = .gt := by decide
  have e34 : cmpN 2 1 = .gt := by decide
  simp only [isoTo5, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34, Bool.and_eq_true,
             beq_iff_eq, cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

/-- value-shape lemma (W1): A=P=(0,3,4,1,2)-iso ⟺ w0<w3<w4<w1<w2 (chain). -/
lemma isoA_iff (w0 w1 w2 w3 w4 : ℕ) :
    isoTo5 0 3 4 1 2 w0 w1 w2 w3 w4 = true ↔ w0 < w3 ∧ w3 < w4 ∧ w4 < w1 ∧ w1 < w2 := by
  have e01 : cmpN 0 3 = .lt := by decide
  have e02 : cmpN 0 4 = .lt := by decide
  have e03 : cmpN 0 1 = .lt := by decide
  have e04 : cmpN 0 2 = .lt := by decide
  have e12 : cmpN 3 4 = .lt := by decide
  have e13 : cmpN 3 1 = .gt := by decide
  have e14 : cmpN 3 2 = .gt := by decide
  have e23 : cmpN 4 1 = .gt := by decide
  have e24 : cmpN 4 2 = .gt := by decide
  have e34 : cmpN 1 2 = .lt := by decide
  simp only [isoTo5, e01, e02, e03, e04, e12, e13, e14, e23, e24, e34, Bool.and_eq_true,
             beq_iff_eq, cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

abbrev isBTail (e : ISeq n) (p : Fin n × Fin n) : Prop :=
  ∃ i0 i1 i2 : Fin n, i0 < i1 ∧ i1 < i2 ∧ i2 < p.1 ∧ p.1 < p.2 ∧
    isoTo5 0 3 4 2 1 (e i0).val (e i1).val (e i2).val (e p.1).val (e p.2).val = true
abbrev isATail (e : ISeq n) (p : Fin n × Fin n) : Prop :=
  ∃ i0 i1 i2 : Fin n, i0 < i1 ∧ i1 < i2 ∧ i2 < p.1 ∧ p.1 < p.2 ∧
    isoTo5 0 3 4 1 2 (e i0).val (e i1).val (e i2).val (e p.1).val (e p.2).val = true

def Bpairs (e : ISeq n) : Finset (Fin n × Fin n) := Finset.univ.filter (isBTail e)
def Apairs (e : ISeq n) : Finset (Fin n × Fin n) := Finset.univ.filter (isATail e)

/-- lex code of a pair (order-embedding since the second component is < n). -/
def code (p : Fin n × Fin n) : ℕ := p.1.val * n + p.2.val

lemma code_inj {p q : Fin n × Fin n} (h : code p = code q) : p = q := by
  have hn : 0 < n := p.2.pos
  have hmod : ∀ r : Fin n × Fin n, code r % n = r.2.val := fun r => by
    simp [code, Nat.mod_eq_of_lt r.2.isLt]
  have hdiv : ∀ r : Fin n × Fin n, code r / n = r.1.val := fun r => by
    have hc : code r = n * r.1.val + r.2.val := by rw [code, Nat.mul_comm]
    rw [hc, Nat.mul_add_div hn, Nat.div_eq_of_lt r.2.isLt]
    omega
  have h1 : p.1.val = q.1.val := by rw [← hdiv p, ← hdiv q, h]
  have h2 : p.2.val = q.2.val := by rw [← hmod p, ← hmod q, h]
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- total value-swap at p=(i2,i3); identity if the swapped values would not fit their slots
    (for genuine A/B tail pairs the fit ALWAYS holds — a W1 lemma). -/
abbrev swapOK (e : ISeq n) (p : Fin n × Fin n) : Prop :=
  (e p.2).val ≤ p.1.val ∧ (e p.1).val ≤ p.2.val
def trySwap (e : ISeq n) (p : Fin n × Fin n) : ISeq n :=
  if h : swapOK e p then
    fun i => if h1 : i = p.1 then ⟨(e p.2).val, by rw [h1]; exact Nat.lt_succ_of_le h.1⟩
             else if h2 : i = p.2 then ⟨(e p.1).val, by rw [h2]; exact Nat.lt_succ_of_le h.2⟩
             else e i
  else e

lemma trySwap_apply {e : ISeq n} {p : Fin n × Fin n} (h : swapOK e p) (i : Fin n) :
    (trySwap e p i).val =
      if i = p.1 then (e p.2).val else if i = p.2 then (e p.1).val else (e i).val := by
  simp only [trySwap, dif_pos h]
  split_ifs <;> rfl

lemma swapOK_of_BTail {e : ISeq n} {p : Fin n × Fin n} (h : isBTail e p) : swapOK e p := by
  obtain ⟨i0, i1, i2, h01, h12, h2p, hp, hiso⟩ := h
  rw [isoB_iff] at hiso
  obtain ⟨ha, hb, hc, hd⟩ := hiso
  have hbd1 : (e p.1).val < p.1.val + 1 := (e p.1).isLt
  have hbd2 : (e p.2).val < p.2.val + 1 := (e p.2).isLt
  have hlt : p.1.val < p.2.val := hp
  exact ⟨by omega, by omega⟩

lemma swapOK_of_ATail {e : ISeq n} {p : Fin n × Fin n} (h : isATail e p) : swapOK e p := by
  obtain ⟨i0, i1, i2, h01, h12, h2p, hp, hiso⟩ := h
  rw [isoA_iff] at hiso
  obtain ⟨ha, hb, hc, hd⟩ := hiso
  have hbd1 : (e i1).val < i1.val + 1 := (e i1).isLt
  have hbdp : (e p.1).val < p.1.val + 1 := (e p.1).isLt
  have h12' : i1.val < i2.val := h12
  have h2p' : i2.val < p.1.val := h2p
  have hlt : p.1.val < p.2.val := hp
  exact ⟨by omega, by omega⟩

lemma trySwap_trySwap {e : ISeq n} {p : Fin n × Fin n} (h : swapOK e p)
    (h' : swapOK (trySwap e p) p) : trySwap (trySwap e p) p = e := by
  funext i
  apply Fin.ext
  rw [trySwap_apply h']
  by_cases h1 : i = p.1
  · subst h1
    rw [if_pos rfl, trySwap_apply h]
    by_cases h2 : p.2 = p.1
    · rw [if_pos h2, h2]
    · rw [if_neg h2, if_pos rfl]
  · rw [if_neg h1]
    by_cases h2 : i = p.2
    · subst h2
      rw [if_pos rfl, trySwap_apply h, if_pos rfl]
    · rw [if_neg h2, trySwap_apply h, if_neg h1, if_neg h2]

/-- W1: the selected pair. selBF = the lex-MIN B-tail pair; selGA = the lex-MAX A-tail pair.
    Implement sorry-free (e.g. nested Finset.min'/max', or min' over `image code` with decode);
    the ONLY facts downstream proofs may use are the two spec lemmas. -/
def selBF (e : ISeq n) (h : (Bpairs e).Nonempty) : Fin n × Fin n :=
  (⟨((Bpairs e).image code).min' (h.image code) / n, by
      obtain ⟨q, _, hcode⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
      apply Nat.div_lt_of_lt_mul
      rw [← hcode]
      have h1 : q.1.val < n := q.1.isLt
      have h2 : q.2.val < n := q.2.isLt
      calc code q = q.1.val * n + q.2.val := rfl
        _ < q.1.val * n + n := by omega
        _ = (q.1.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n h1⟩,
   ⟨((Bpairs e).image code).min' (h.image code) % n, by
      obtain ⟨q, _, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
      exact Nat.mod_lt _ q.2.pos⟩)

def selGA (e : ISeq n) (h : (Apairs e).Nonempty) : Fin n × Fin n :=
  (⟨((Apairs e).image code).max' (h.image code) / n, by
      obtain ⟨q, _, hcode⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
      apply Nat.div_lt_of_lt_mul
      rw [← hcode]
      have h1 : q.1.val < n := q.1.isLt
      have h2 : q.2.val < n := q.2.isLt
      calc code q = q.1.val * n + q.2.val := rfl
        _ < q.1.val * n + n := by omega
        _ = (q.1.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n h1⟩,
   ⟨((Apairs e).image code).max' (h.image code) % n, by
      obtain ⟨q, _, _⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
      exact Nat.mod_lt _ q.2.pos⟩)

lemma selBF_code (e : ISeq n) (h : (Bpairs e).Nonempty) :
    code (selBF e h) = ((Bpairs e).image code).min' (h.image code) := by
  show _ / n * n + _ % n = _
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ n

lemma selGA_code (e : ISeq n) (h : (Apairs e).Nonempty) :
    code (selGA e h) = ((Apairs e).image code).max' (h.image code) := by
  show _ / n * n + _ % n = _
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ n

lemma selBF_spec (e : ISeq n) (h : (Bpairs e).Nonempty) :
    selBF e h ∈ Bpairs e ∧ ∀ q ∈ Bpairs e, code (selBF e h) ≤ code q := by
  obtain ⟨q, hq, hcode⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
  have hc := selBF_code e h
  constructor
  · have heq : selBF e h = q := code_inj (by rw [hc, hcode])
    rwa [heq]
  · intro r hr
    rw [hc]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem code hr)

lemma selGA_spec (e : ISeq n) (h : (Apairs e).Nonempty) :
    selGA e h ∈ Apairs e ∧ ∀ q ∈ Apairs e, code q ≤ code (selGA e h) := by
  obtain ⟨q, hq, hcode⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
  have hc := selGA_code e h
  constructor
  · have heq : selGA e h = q := code_inj (by rw [hc, hcode])
    rwa [heq]
  · intro r hr
    rw [hc]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem code hr)

def stepF (e : ISeq n) : ISeq n :=
  if h : (Bpairs e).Nonempty then trySwap e (selBF e h) else e
def stepG (e : ISeq n) : ISeq n :=
  if h : (Apairs e).Nonempty then trySwap e (selGA e h) else e

def iterF : ℕ → ISeq n → ISeq n
  | 0, e => e
  | k+1, e => if (Bpairs e).Nonempty then iterF k (stepF e) else e
def iterG : ℕ → ISeq n → ISeq n
  | 0, e => e
  | k+1, e => if (Apairs e).Nonempty then iterG k (stepG e) else e

def fuel (n : ℕ) : ℕ := n * n * n + 1
def Fmap (e : ISeq n) : ISeq n := iterF (fuel n) e
def Gmap (e : ISeq n) : ISeq n := iterG (fuel n) e

def Mval (e : ISeq n) : ℕ := Finset.univ.sum (fun i : Fin n => i.val * (e i).val)

-- ═══ W1: base lemmas ═══
lemma mval_lt_fuel (e : ISeq n) : Mval e < fuel n := by
  have h1 : Finset.univ.sum (fun i : Fin n => i.val * (e i).val)
      ≤ Finset.univ.sum (fun _ : Fin n => n * n) := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul (le_of_lt i.isLt) (le_of_lt (lt_of_lt_of_le (e i).isLt i.isLt))
  have h2 : Finset.univ.sum (fun _ : Fin n => n * n) = n * (n * n) := by
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc Mval e ≤ Finset.univ.sum (fun _ : Fin n => n * n) := h1
    _ = n * (n * n) := h2
    _ < n * n * n + 1 := by rw [← Nat.mul_assoc]; exact Nat.lt_succ_self _
    _ = fuel n := rfl

/-- sum decomposition: pull the two swapped slots out of Mval. -/
lemma mval_split (e : ISeq n) {p : Fin n × Fin n} (hne : p.1 ≠ p.2) :
    Mval e = p.1.val * (e p.1).val + p.2.val * (e p.2).val +
      Finset.sum ((Finset.univ.erase p.1).erase p.2) (fun i => i.val * (e i).val) := by
  have h2 : p.2 ∈ Finset.univ.erase p.1 :=
    Finset.mem_erase.mpr ⟨fun hh => hne hh.symm, Finset.mem_univ _⟩
  rw [Mval, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
      ← Finset.add_sum_erase _ _ h2]
  ring

lemma sum_erase_trySwap {e : ISeq n} {p : Fin n × Fin n} (hok : swapOK e p) :
    Finset.sum ((Finset.univ.erase p.1).erase p.2) (fun i => i.val * (trySwap e p i).val)
    = Finset.sum ((Finset.univ.erase p.1).erase p.2) (fun i => i.val * (e i).val) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_erase] at hi
  obtain ⟨hne2, hi⟩ := hi
  rw [Finset.mem_erase] at hi
  obtain ⟨hne1, -⟩ := hi
  rw [trySwap_apply hok, if_neg hne1, if_neg hne2]

/-- rearrangement core: a<b, c<d ⟹ a*d + b*c < a*c + b*d. -/
lemma rearrange {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    a * d + b * c < a * c + b * d := by nlinarith

lemma mval_trySwap_gt {e : ISeq n} {p : Fin n × Fin n} (hok : swapOK e p)
    (hlt : p.1 < p.2) (hval : (e p.2).val < (e p.1).val) :
    Mval e < Mval (trySwap e p) := by
  have hne : p.1 ≠ p.2 := Fin.ne_of_lt hlt
  have ha : (trySwap e p p.1).val = (e p.2).val := by
    rw [trySwap_apply hok, if_pos rfl]
  have hb : (trySwap e p p.2).val = (e p.1).val := by
    rw [trySwap_apply hok, if_neg (Ne.symm hne), if_pos rfl]
  rw [mval_split e hne, mval_split (trySwap e p) hne, ha, hb, sum_erase_trySwap hok]
  exact Nat.add_lt_add_right (rearrange hlt hval) _

lemma mval_trySwap_lt {e : ISeq n} {p : Fin n × Fin n} (hok : swapOK e p)
    (hlt : p.1 < p.2) (hval : (e p.1).val < (e p.2).val) :
    Mval (trySwap e p) < Mval e := by
  have hne : p.1 ≠ p.2 := Fin.ne_of_lt hlt
  have ha : (trySwap e p p.1).val = (e p.2).val := by
    rw [trySwap_apply hok, if_pos rfl]
  have hb : (trySwap e p p.2).val = (e p.1).val := by
    rw [trySwap_apply hok, if_neg (Ne.symm hne), if_pos rfl]
  rw [mval_split e hne, mval_split (trySwap e p) hne, ha, hb, sum_erase_trySwap hok]
  exact Nat.add_lt_add_right (rearrange hlt hval) _

lemma stepF_mval {e : ISeq n} (h : (Bpairs e).Nonempty) : Mval e < Mval (stepF e) := by
  rw [stepF, dif_pos h]
  have hmem := (selBF_spec e h).1
  rw [Bpairs, Finset.mem_filter] at hmem
  have htail := hmem.2
  have hok := swapOK_of_BTail htail
  obtain ⟨i0, i1, i2, h01, h12, h2p, hp, hiso⟩ := htail
  rw [isoB_iff] at hiso
  exact mval_trySwap_gt hok hp (by omega)

lemma stepG_mval {e : ISeq n} (h : (Apairs e).Nonempty) : Mval (stepG e) < Mval e := by
  rw [stepG, dif_pos h]
  have hmem := (selGA_spec e h).1
  rw [Apairs, Finset.mem_filter] at hmem
  have htail := hmem.2
  have hok := swapOK_of_ATail htail
  obtain ⟨i0, i1, i2, h01, h12, h2p, hp, hiso⟩ := htail
  rw [isoA_iff] at hiso
  exact mval_trySwap_lt hok hp (by omega)

-- ═══ stabilization helpers (for W5) ═══
lemma iterF_of_bfree {e : ISeq n} (h : Bpairs e = ∅) : ∀ k, iterF k e = e := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
      rw [iterF, if_neg (by rw [h]; exact Finset.not_nonempty_empty)]

lemma iterG_of_afree {e : ISeq n} (h : Apairs e = ∅) : ∀ k, iterG k e = e := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
      rw [iterG, if_neg (by rw [h]; exact Finset.not_nonempty_empty)]

lemma iterF_succ_of_nonempty {e : ISeq n} (h : (Bpairs e).Nonempty) (k : ℕ) :
    iterF (k+1) e = iterF k (stepF e) := by
  rw [iterF, if_pos h]

lemma iterG_succ_of_nonempty {e : ISeq n} (h : (Apairs e).Nonempty) (k : ℕ) :
    iterG (k+1) e = iterG k (stepG e) := by
  rw [iterG, if_pos h]

lemma iterF_bfree_of_ge {k : ℕ} : ∀ {e : ISeq n}, fuel n ≤ Mval e + k →
    Bpairs (iterF k e) = ∅ := by
  induction k with
  | zero =>
      intro e hk
      exact absurd (mval_lt_fuel e) (by omega)
  | succ k ih =>
      intro e hk
      by_cases h : (Bpairs e).Nonempty
      · rw [iterF_succ_of_nonempty h]
        exact ih (by have := stepF_mval h; omega)
      · rw [iterF, if_neg h]
        exact Finset.not_nonempty_iff_eq_empty.mp h

lemma iterG_afree_of_lt {k : ℕ} : ∀ {e : ISeq n}, Mval e < k →
    Apairs (iterG k e) = ∅ := by
  induction k with
  | zero => intro e hk; omega
  | succ k ih =>
      intro e hk
      by_cases h : (Apairs e).Nonempty
      · rw [iterG_succ_of_nonempty h]
        exact ih (by have := stepG_mval h; omega)
      · rw [iterG, if_neg h]
        exact Finset.not_nonempty_iff_eq_empty.mp h

lemma Fmap_bfree (e : ISeq n) : Bpairs (Fmap e) = ∅ :=
  iterF_bfree_of_ge (by omega)

lemma Gmap_afree (e : ISeq n) : Apairs (Gmap e) = ∅ :=
  iterG_afree_of_lt (mval_lt_fuel e)

lemma bpairs_nonempty_iff (e : ISeq n) : (Bpairs e).Nonempty ↔ Contains5 0 3 4 2 1 e := by
  constructor
  · rintro ⟨p, hp⟩
    rw [Bpairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i2, h01, h12, h2p, hp12, hiso⟩ := hp
    exact ⟨i0, i1, i2, p.1, p.2, h01, h12, h2p, hp12, hiso⟩
  · rintro ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, hiso⟩
    exact ⟨(i3, i4), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i0, i1, i2, h01, h12, h23, h34, hiso⟩⟩

lemma apairs_nonempty_iff (e : ISeq n) : (Apairs e).Nonempty ↔ Contains5 0 3 4 1 2 e := by
  constructor
  · rintro ⟨p, hp⟩
    rw [Apairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i2, h01, h12, h2p, hp12, hiso⟩ := hp
    exact ⟨i0, i1, i2, p.1, p.2, h01, h12, h2p, hp12, hiso⟩
  · rintro ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, hiso⟩
    exact ⟨(i3, i4), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i0, i1, i2, h01, h12, h23, h34, hiso⟩⟩

-- ═══ THE CRUX (W2/W3 forward; W4 mirror). INV: every A-pair strictly below every B-pair. ═══
def INV (e : ISeq n) : Prop := ∀ p ∈ Apairs e, ∀ q ∈ Bpairs e, code p < code q

-- ═══ W2 helpers: occurrence builders (universal witness at position 0), code arith, swap transport ═══
lemma val_zero (e : ISeq n) (h : 0 < n) : (e ⟨0, h⟩).val = 0 :=
  Nat.lt_one_iff.mp (e ⟨0, h⟩).isLt

/-- B-pair builder: two genuine flanks x1<x2 (values above the pair), position 0 = smallest.
    Shape:  0 < e q2 < e q1 < e x1 < e x2  (a<b<c<d<e with pos0=a). -/
lemma mem_Bpairs_of (e : ISeq n) (x1 x2 q1 q2 : Fin n) (h0 : 0 < x1.val)
    (h12 : x1 < x2) (h23 : x2 < q1) (h34 : q1 < q2)
    (hpos : 0 < (e q2).val) (h_p2p1 : (e q2).val < (e q1).val)
    (h_p1x1 : (e q1).val < (e x1).val) (h_x1x2 : (e x1).val < (e x2).val) :
    (q1, q2) ∈ Bpairs e := by
  have hn : 0 < n := x1.pos
  rw [Bpairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ⟨0, hn⟩, x1, x2, Fin.lt_def.mpr h0, h12, h23, h34, ?_⟩
  rw [isoB_iff, val_zero e hn]
  exact ⟨hpos, h_p2p1, h_p1x1, h_x1x2⟩

/-- A-pair builder: two genuine flanks x1<x2, position 0 = smallest.
    Shape:  0 < e q1 < e q2 < e x1 < e x2. -/
lemma mem_Apairs_of (e : ISeq n) (x1 x2 q1 q2 : Fin n) (h0 : 0 < x1.val)
    (h12 : x1 < x2) (h23 : x2 < q1) (h34 : q1 < q2)
    (hpos : 0 < (e q1).val) (h_p1p2 : (e q1).val < (e q2).val)
    (h_p2x1 : (e q2).val < (e x1).val) (h_x1x2 : (e x1).val < (e x2).val) :
    (q1, q2) ∈ Apairs e := by
  have hn : 0 < n := x1.pos
  rw [Apairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ⟨0, hn⟩, x1, x2, Fin.lt_def.mpr h0, h12, h23, h34, ?_⟩
  rw [isoA_iff, val_zero e hn]
  exact ⟨hpos, h_p1p2, h_p2x1, h_x1x2⟩

lemma code_lt_of_fst_lt {p q : Fin n × Fin n} (h : p.1 < q.1) : code p < code q :=
  calc code p = p.1.val * n + p.2.val := rfl
    _ < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val + 1) * n := by ring
    _ ≤ q.1.val * n := Nat.mul_le_mul_right n (Fin.lt_def.mp h)
    _ ≤ code q := Nat.le_add_right _ _

lemma code_le_of_eq_le {p q : Fin n × Fin n} (h1 : p.1 = q.1) (h2 : p.2.val ≤ q.2.val) :
    code p ≤ code q := by
  simp only [code, h1]
  exact Nat.add_le_add_left h2 _

lemma code_lt_of_eq_lt {p q : Fin n × Fin n} (h1 : p.1 = q.1) (h2 : p.2.val < q.2.val) :
    code p < code q := by
  simp only [code, h1]
  exact Nat.add_lt_add_left h2 _

lemma snd_le_of_code_le {p q : Fin n × Fin n} (h1 : p.1 = q.1) (h : code p ≤ code q) :
    p.2.val ≤ q.2.val := by
  simp only [code, h1] at h
  exact Nat.le_of_add_le_add_left h

lemma tsw_fst {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) :
    (trySwap e m m.1).val = (e m.2).val := by
  rw [trySwap_apply hok, if_pos rfl]

lemma tsw_snd {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) (hne : m.1 ≠ m.2) :
    (trySwap e m m.2).val = (e m.1).val := by
  rw [trySwap_apply hok, if_neg (Ne.symm hne), if_pos rfl]

lemma tsw_other {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) {j : Fin n}
    (h1 : j ≠ m.1) (h2 : j ≠ m.2) : (trySwap e m j).val = (e j).val := by
  rw [trySwap_apply hok, if_neg h1, if_neg h2]

section CruxStages
variable {e : ISeq n} {m : Fin n × Fin n} {i0 i1 i2 : Fin n}

/-- stage1: after the swap, m is an A-tail (same three flanks i0, i1, i2).
    B-shape of m in e:  e i0 < e m.2 < e m.1 < e i1 < e i2  (a<b<c<d<e). -/
lemma crux_stage1 (h01 : i0 < i1) (h12 : i1 < i2) (h2m : i2 < m.1) (hm : m.1 < m.2)
    (va : (e i0).val < (e m.2).val) (vb : (e m.2).val < (e m.1).val)
    (vc : (e m.1).val < (e i1).val) (vd : (e i1).val < (e i2).val)
    (hok : swapOK e m) : m ∈ Apairs (trySwap e m) := by
  have hne : m.1 ≠ m.2 := Fin.ne_of_lt hm
  have hi1m1 : i1 ≠ m.1 := Fin.ne_of_lt (lt_trans h12 h2m)
  have hi1m2 : i1 ≠ m.2 := Fin.ne_of_lt (lt_trans (lt_trans h12 h2m) hm)
  have hi2m1 : i2 ≠ m.1 := Fin.ne_of_lt h2m
  have hi2m2 : i2 ≠ m.2 := Fin.ne_of_lt (lt_trans h2m hm)
  have hi1pos : 0 < i1.val := by have : i0.val < i1.val := h01; omega
  refine mem_Apairs_of (trySwap e m) i1 i2 m.1 m.2 hi1pos h12 h2m hm ?_ ?_ ?_ ?_
  · rw [tsw_fst hok]; omega
  · rw [tsw_fst hok, tsw_snd hok hne]; exact vb
  · rw [tsw_snd hok hne, tsw_other hok hi1m1 hi1m2]; exact vc
  · rw [tsw_other hok hi1m1 hi1m2, tsw_other hok hi2m1 hi2m2]; exact vd

/-- stage4: given stage1 and stage2, stepG undoes the swap. -/
lemma crux_stage4 (hs1 : m ∈ Apairs (trySwap e m))
    (hs2 : ∀ p ∈ Apairs (trySwap e m), code p ≤ code m)
    (hok : swapOK e m) : stepG (trySwap e m) = e := by
  have hA : (Apairs (trySwap e m)).Nonempty := ⟨m, hs1⟩
  rw [stepG, dif_pos hA]
  have hspec := selGA_spec (trySwap e m) hA
  have hsel : selGA (trySwap e m) hA = m :=
    code_inj (Nat.le_antisymm (hs2 _ hspec.1) (hspec.2 m hs1))
  rw [hsel]
  have htail : isATail (trySwap e m) m := by
    have hmem := hs1
    rw [Apairs, Finset.mem_filter] at hmem
    exact hmem.2
  exact trySwap_trySwap hok (swapOK_of_ATail htail)

/-- stage2: after the swap, every A-pair has code ≤ code m. -/
lemma crux_stage2 (h01 : i0 < i1) (h12 : i1 < i2) (h2m : i2 < m.1) (hm : m.1 < m.2)
    (va : (e i0).val < (e m.2).val) (vb : (e m.2).val < (e m.1).val)
    (vc : (e m.1).val < (e i1).val) (vd : (e i1).val < (e i2).val) (hok : swapOK e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q)
    (hINVm : ∀ p ∈ Apairs e, code p < code m) :
    ∀ p ∈ Apairs (trySwap e m), code p ≤ code m := by
  intro p hp
  rw [Apairs, Finset.mem_filter] at hp
  obtain ⟨-, j0, j1, j2, hj01, hj12, hj2p, hjp, hiso⟩ := hp
  rw [isoA_iff] at hiso
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hiso
  have hj01v : j0.val < j1.val := hj01
  have hj12v : j1.val < j2.val := hj12
  have hj2pv : j2.val < p.1.val := hj2p
  have hjpv : p.1.val < p.2.val := hjp
  have h01v : i0.val < i1.val := h01
  have h12v : i1.val < i2.val := h12
  have h2mv : i2.val < m.1.val := h2m
  have hmv : m.1.val < m.2.val := hm
  rcases lt_trichotomy p.1.val m.1.val with hc | hc | hc
  · exact le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))
  · -- p.1 = m.1
    have hp1 : p.1 = m.1 := Fin.ext hc
    have hj1m1 : j1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj1m2 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hj2m1 : j2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj2m2 : j2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hp1, tsw_fst hok] at hu1
    rw [tsw_other hok hj1m1 hj1m2] at hu2 hu3
    rw [tsw_other hok hj2m1 hj2m2] at hu3
    by_cases h2' : p.2.val ≤ m.2.val
    · exact code_le_of_eq_le hp1 h2'
    · have h2 : m.2.val < p.2.val := by omega
      have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hp2m2 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      rw [tsw_other hok hp2m1 hp2m2] at hu1 hu2
      have hmemA : (m.2, p.2) ∈ Apairs e :=
        mem_Apairs_of e j1 j2 m.2 p.2 (by omega) hj12 (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr h2) (by omega) hu1 hu2 hu3
      exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hm)))
  · -- m.1 < p.1  (impossible: contradicts hmin or hINVm)
    by_cases hp1m2 : p.1 = m.2
    · -- p.1 = m.2 : e' p.1 = e m.1
      have hp1m2v : p.1.val = m.2.val := congrArg Fin.val hp1m2
      rw [hp1m2, tsw_snd hok (Fin.ne_of_lt hm)] at hu0 hu1
      have hj1m2 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      have hj2m2 : j2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      by_cases hj1m1 : j1 = m.1
      · rw [hj1m1, tsw_fst hok] at hu2
        exact absurd hu1 (by omega)
      · by_cases hj2m1 : j2 = m.1
        · rw [hj2m1, tsw_fst hok] at hu3
          exact absurd hu1 (by omega)
        · rw [tsw_other hok hj1m1 hj1m2] at hu2 hu3
          rw [tsw_other hok hj2m1 hj2m2] at hu3
          have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hp2m2 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
          rw [tsw_other hok hp2m1 hp2m2] at hu1 hu2
          have hmemA : (m.2, p.2) ∈ Apairs e :=
            mem_Apairs_of e j1 j2 m.2 p.2 (by omega) hj12 (Fin.lt_def.mpr (by omega))
              (Fin.lt_def.mpr (by omega)) (by omega) (by omega) hu2 hu3
          exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hm)))
    · -- p.1 ≠ m.2
      have hp1m1 : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      rw [tsw_other hok hp1m1 hp1m2] at hu0 hu1
      have hpos1 : 0 < (e p.1).val := by omega
      by_cases hp2m2 : p.2 = m.2
      · have hp2m2v : p.2.val = m.2.val := congrArg Fin.val hp2m2
        rw [hp2m2, tsw_snd hok (Fin.ne_of_lt hm)] at hu1
        have hmemB : (m.1, p.1) ∈ Bpairs e :=
          mem_Bpairs_of e i1 i2 m.1 p.1 (by omega) h12 h2m (Fin.lt_def.mpr hc)
            hpos1 hu1 vc vd
        have hpm2 : p.1.val < m.2.val := by omega
        exact absurd (hmin _ hmemB) (not_le.mpr (code_lt_of_eq_lt rfl hpm2))
      · have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hp2m1 hp2m2] at hu1 hu2
        by_cases hj1m1 : j1 = m.1
        · rw [hj1m1, tsw_fst hok] at hu2
          have hmemA : (p.1, p.2) ∈ Apairs e :=
            mem_Apairs_of e i1 i2 p.1 p.2 (by omega) h12 (Fin.lt_def.mpr (by omega))
              hjp hpos1 hu1 (by omega) vd
          exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))))
        · by_cases hj1m2 : j1 = m.2
          · rw [hj1m2, tsw_snd hok (Fin.ne_of_lt hm)] at hu2
            have hmemA : (p.1, p.2) ∈ Apairs e :=
              mem_Apairs_of e i1 i2 p.1 p.2 (by omega) h12 (Fin.lt_def.mpr (by omega))
                hjp hpos1 hu1 (by omega) vd
            exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))))
          · rw [tsw_other hok hj1m1 hj1m2] at hu2 hu3
            by_cases hj2m1 : j2 = m.1
            · rw [hj2m1, tsw_fst hok] at hu3
              have hmemA : (p.1, p.2) ∈ Apairs e :=
                mem_Apairs_of e i1 i2 p.1 p.2 (by omega) h12 (Fin.lt_def.mpr (by omega))
                  hjp hpos1 hu1 (by omega) vd
              exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))))
            · by_cases hj2m2 : j2 = m.2
              · rw [hj2m2, tsw_snd hok (Fin.ne_of_lt hm)] at hu3
                have hmemA : (p.1, p.2) ∈ Apairs e :=
                  mem_Apairs_of e i1 i2 p.1 p.2 (by omega) h12 (Fin.lt_def.mpr (by omega))
                    hjp hpos1 hu1 (by omega) vd
                exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))))
              · rw [tsw_other hok hj2m1 hj2m2] at hu3
                have hmemA : (p.1, p.2) ∈ Apairs e :=
                  mem_Apairs_of e j1 j2 p.1 p.2 (by omega) hj12 hj2p hjp hpos1 hu1 hu2 hu3
                exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hc))))

/-- stage3: after the swap, every B-pair has code strictly above code m. -/
lemma crux_stage3 (h01 : i0 < i1) (h12 : i1 < i2) (h2m : i2 < m.1) (hm : m.1 < m.2)
    (va : (e i0).val < (e m.2).val) (vb : (e m.2).val < (e m.1).val)
    (vc : (e m.1).val < (e i1).val) (vd : (e i1).val < (e i2).val) (hok : swapOK e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q) :
    ∀ q ∈ Bpairs (trySwap e m), code m < code q := by
  intro q hq
  rw [Bpairs, Finset.mem_filter] at hq
  obtain ⟨-, j0, j1, j2, hj01, hj12, hj2q, hjq, hiso⟩ := hq
  rw [isoB_iff] at hiso
  obtain ⟨hu0, hu1, hu2, hu3⟩ := hiso
  have hj01v : j0.val < j1.val := hj01
  have hj12v : j1.val < j2.val := hj12
  have hj2qv : j2.val < q.1.val := hj2q
  have hjqv : q.1.val < q.2.val := hjq
  have h01v : i0.val < i1.val := h01
  have h12v : i1.val < i2.val := h12
  have h2mv : i2.val < m.1.val := h2m
  have hmv : m.1.val < m.2.val := hm
  rcases lt_trichotomy q.1.val m.1.val with hc | hc | hc
  · -- q.1 < m.1 : produces a B-pair of e with first coord < m.1, contradicting hmin
    have hq1m1 : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq1m2 : q.1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hj1m1 : j1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj1m2 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hj2m1 : j2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj2m2 : j2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [tsw_other hok hq1m1 hq1m2] at hu1 hu2
    rw [tsw_other hok hj1m1 hj1m2] at hu2 hu3
    rw [tsw_other hok hj2m1 hj2m2] at hu3
    by_cases hq2a : q.2 = m.1
    · rw [hq2a, tsw_fst hok] at hu1 hu0
      have hmemB : (q.1, m.2) ∈ Bpairs e :=
        mem_Bpairs_of e j1 j2 q.1 m.2 (by omega) hj12 hj2q
          (Fin.lt_def.mpr (by omega)) (by omega) hu1 hu2 hu3
      exact absurd (hmin _ hmemB) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hc)))
    · by_cases hq2b : q.2 = m.2
      · rw [hq2b, tsw_snd hok (Fin.ne_of_lt hm)] at hu1 hu0
        have hmemB : (q.1, m.2) ∈ Bpairs e :=
          mem_Bpairs_of e j1 j2 q.1 m.2 (by omega) hj12 hj2q
            (Fin.lt_def.mpr (by omega)) (by omega) (by omega) hu2 hu3
        exact absurd (hmin _ hmemB) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hc)))
      · rw [tsw_other hok hq2a hq2b] at hu1 hu0
        have hmemB : (q.1, q.2) ∈ Bpairs e :=
          mem_Bpairs_of e j1 j2 q.1 q.2 (by omega) hj12 hj2q hjq (by omega) hu1 hu2 hu3
        exact absurd (hmin _ hmemB) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hc)))
  · -- q.1 = m.1 : the old B-tail is dead; anything left sits strictly above m
    have hq1 : q.1 = m.1 := Fin.ext hc
    have hj1m1 : j1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj1m2 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hj2m1 : j2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj2m2 : j2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hq1, tsw_fst hok] at hu1 hu2
    rw [tsw_other hok hj1m1 hj1m2] at hu2 hu3
    rw [tsw_other hok hj2m1 hj2m2] at hu3
    by_cases hq2 : q.2 = m.2
    · rw [hq2, tsw_snd hok (Fin.ne_of_lt hm)] at hu1
      exact absurd hu1 (by omega)
    · have hq2m1 : q.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      rw [tsw_other hok hq2m1 hq2] at hu1 hu0
      rcases lt_trichotomy q.2.val m.2.val with h2 | h2 | h2
      · have hmemB : (m.1, q.2) ∈ Bpairs e :=
          mem_Bpairs_of e i1 i2 m.1 q.2 (by omega) h12 h2m (Fin.lt_def.mpr (by omega))
            (by omega) (by omega) vc vd
        exact absurd (hmin _ hmemB) (not_le.mpr (code_lt_of_eq_lt rfl (by omega)))
      · exact absurd (Fin.ext h2) hq2
      · exact code_lt_of_eq_lt hq1.symm h2
  · exact code_lt_of_fst_lt (Fin.lt_def.mpr hc)


end CruxStages

/-- forward crux: from an INV state, swapping at the min B-pair m makes m the MAX A-pair,
    pushes all remaining B-pairs strictly above m, and stepG undoes the step. -/
lemma crux_step (e : ISeq n) (hB : (Bpairs e).Nonempty) (hI : INV e) :
    (selBF e hB ∈ Apairs (stepF e)) ∧
    (∀ p ∈ Apairs (stepF e), code p ≤ code (selBF e hB)) ∧
    (∀ q ∈ Bpairs (stepF e), code (selBF e hB) < code q) ∧
    stepG (stepF e) = e := by
  obtain ⟨hmB, hmin⟩ := selBF_spec e hB
  have htail : isBTail e (selBF e hB) := by
    have h := hmB
    rw [Bpairs, Finset.mem_filter] at h
    exact h.2
  have hok : swapOK e (selBF e hB) := swapOK_of_BTail htail
  obtain ⟨i0, i1, i2, h01, h12, h2m, hm, hiso⟩ := htail
  rw [isoB_iff] at hiso
  obtain ⟨va, vb, vc, vd⟩ := hiso
  have hINVm : ∀ p ∈ Apairs e, code p < code (selBF e hB) := fun p hp => hI p hp _ hmB
  have hstep : stepF e = trySwap e (selBF e hB) := by rw [stepF, dif_pos hB]
  rw [hstep]
  have s1 := crux_stage1 h01 h12 h2m hm va vb vc vd hok
  have s2 := crux_stage2 h01 h12 h2m hm va vb vc vd hok hmin hINVm
  exact ⟨s1, s2, crux_stage3 h01 h12 h2m hm va vb vc vd hok hmin, crux_stage4 s1 s2 hok⟩

-- ═══ W4 helper block: value transfer + code order + 0-position pair characterizations ═══
lemma trySwap_val_fst {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) :
    (trySwap e m m.1).val = (e m.2).val := by
  rw [trySwap_apply hok, if_pos rfl]

lemma trySwap_val_snd {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) (hne : m.1 ≠ m.2) :
    (trySwap e m m.2).val = (e m.1).val := by
  rw [trySwap_apply hok, if_neg (Ne.symm hne), if_pos rfl]

lemma trySwap_val_other {e : ISeq n} {m : Fin n × Fin n} (hok : swapOK e m) {i : Fin n}
    (h1 : i ≠ m.1) (h2 : i ≠ m.2) : (trySwap e m i).val = (e i).val := by
  rw [trySwap_apply hok, if_neg h1, if_neg h2]

lemma code_lt_of_fst {p q : Fin n × Fin n} (h : p.1 < q.1) : code p < code q := by
  have h1 : p.1.val < q.1.val := h
  have h2 : p.2.val < n := p.2.isLt
  show p.1.val * n + p.2.val < q.1.val * n + q.2.val
  nlinarith

lemma code_lt_of_snd {p q : Fin n × Fin n} (h1 : p.1 = q.1) (h2 : p.2 < q.2) : code p < code q := by
  have h1' : p.1.val = q.1.val := congrArg Fin.val h1
  have h2' : p.2.val < q.2.val := h2
  show p.1.val * n + p.2.val < q.1.val * n + q.2.val
  rw [h1']
  exact Nat.add_lt_add_left h2' _

lemma code_lt_iff {p q : Fin n × Fin n} :
    code p < code q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  constructor
  · intro h
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      have h1' : p.1.val = q.1.val := congrArg Fin.val h1
      have h' : p.1.val * n + p.2.val < q.1.val * n + q.2.val := h
      rw [h1'] at h'
      exact Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left h')
    · exact absurd (code_lt_of_fst h1) (Nat.lt_asymm h)
  · rintro (h | ⟨h1, h2⟩)
    · exact code_lt_of_fst h
    · exact code_lt_of_snd h1 h2

/-- A-pair characterization (two genuine flanks x1<x2; smallest witness at position 0). -/
lemma apair_mem_iff (e : ISeq n) (p : Fin n × Fin n) :
    p ∈ Apairs e ↔ ∃ x1 x2 : Fin n, 0 < x1.val ∧ x1 < x2 ∧ x2 < p.1 ∧ p.1 < p.2 ∧
      (e p.1).val < (e p.2).val ∧ (e p.2).val < (e x1).val ∧ (e x1).val < (e x2).val ∧
      1 ≤ (e p.1).val := by
  constructor
  · intro hp
    rw [Apairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i2, h01f, h12f, h2pf, hpp, hiso⟩ := hp
    rw [isoA_iff] at hiso
    obtain ⟨ha, hb, hc, hd⟩ := hiso
    have h01' : i0.val < i1.val := h01f
    exact ⟨i1, i2, by omega, h12f, h2pf, hpp, hb, hc, hd, by omega⟩
  · rintro ⟨x1, x2, hpos, h12, h2p, hpp, hb, hc, hd, h1⟩
    have hn : 0 < n := p.1.pos
    rw [Apairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨0, hn⟩, x1, x2, Fin.lt_def.mpr hpos, h12, h2p, hpp, ?_⟩
    rw [isoA_iff]
    have h0 : (e ⟨0, hn⟩).val = 0 := Nat.lt_one_iff.mp (e ⟨0, hn⟩).isLt
    exact ⟨by omega, hb, hc, hd⟩

/-- B-pair characterization (two genuine flanks x1<x2; smallest witness at position 0). -/
lemma bpair_mem_iff (e : ISeq n) (p : Fin n × Fin n) :
    p ∈ Bpairs e ↔ ∃ x1 x2 : Fin n, 0 < x1.val ∧ x1 < x2 ∧ x2 < p.1 ∧ p.1 < p.2 ∧
      (e p.2).val < (e p.1).val ∧ (e p.1).val < (e x1).val ∧ (e x1).val < (e x2).val ∧
      1 ≤ (e p.2).val := by
  constructor
  · intro hp
    rw [Bpairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i2, h01f, h12f, h2pf, hpp, hiso⟩ := hp
    rw [isoB_iff] at hiso
    obtain ⟨ha, hb, hc, hd⟩ := hiso
    have h01' : i0.val < i1.val := h01f
    exact ⟨i1, i2, by omega, h12f, h2pf, hpp, hb, hc, hd, by omega⟩
  · rintro ⟨x1, x2, hpos, h12, h2p, hpp, hb, hc, hd, h1⟩
    have hn : 0 < n := p.1.pos
    rw [Bpairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨0, hn⟩, x1, x2, Fin.lt_def.mpr hpos, h12, h2p, hpp, ?_⟩
    rw [isoB_iff]
    have h0 : (e ⟨0, hn⟩).val = 0 := Nat.lt_one_iff.mp (e ⟨0, hn⟩).isLt
    exact ⟨by omega, hb, hc, hd⟩

/-- after swapping at an A-pair m, m is a B-pair of the result. -/
lemma mirror_isB (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e) :
    m ∈ Bpairs (trySwap e m) := by
  obtain ⟨x1, x2, hpos, h12, h2m, hm12, hb, hc, hd, h1⟩ := (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  have hne : m.1 ≠ m.2 := ne_of_lt hm12
  have hx1m1 : x1 ≠ m.1 := ne_of_lt (lt_trans h12 h2m)
  have hx1m2 : x1 ≠ m.2 := ne_of_lt (lt_trans (lt_trans h12 h2m) hm12)
  have hx2m1 : x2 ≠ m.1 := ne_of_lt h2m
  have hx2m2 : x2 ≠ m.2 := ne_of_lt (lt_trans h2m hm12)
  have hvx1 : (trySwap e m x1).val = (e x1).val := trySwap_val_other hok hx1m1 hx1m2
  have hvx2 : (trySwap e m x2).val = (e x2).val := trySwap_val_other hok hx2m1 hx2m2
  rw [bpair_mem_iff]
  refine ⟨x1, x2, hpos, h12, h2m, hm12, ?_, ?_, ?_, ?_⟩
  · rw [trySwap_val_snd hok hne, trySwap_val_fst hok]; exact hb
  · rw [trySwap_val_fst hok, hvx1]; exact hc
  · rw [hvx1, hvx2]; exact hd
  · rw [trySwap_val_snd hok hne]; exact h1

/-- after swapping at the MAX A-pair m of an INV state, every B-pair of the result is ≥ m. -/
lemma mirror_minB (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e)
    (hmax : ∀ q ∈ Apairs e, code q ≤ code m) (hI : INV e) :
    ∀ q ∈ Bpairs (trySwap e m), code m ≤ code q := by
  intro q hq
  by_contra hcon
  push_neg at hcon
  obtain ⟨i1, i2, hi1pos, hi12, hi2m, hm12, hAB, hBC, hCD, h1⟩ := (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  have hne : m.1 ≠ m.2 := ne_of_lt hm12
  obtain ⟨l1, l2, hl1pos, hl12, hl2q, hq12, hDB, hBL, hLL, hq1⟩ := (bpair_mem_iff _ q).mp hq
  have hi12v : i1.val < i2.val := hi12
  have hi2mv : i2.val < m.1.val := hi2m
  have hmv : m.1.val < m.2.val := hm12
  have hl12v : l1.val < l2.val := hl12
  have hl2qv : l2.val < q.1.val := hl2q
  have hq12v : q.1.val < q.2.val := hq12
  rcases code_lt_iff.mp hcon with hfst | ⟨hfst, hsnd⟩
  · -- q.1 < m.1
    have hfstv : q.1.val < m.1.val := hfst
    have hq1m1 : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq1m2 : q.1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hl1m1 : l1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hl1m2 : l1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hl2m1 : l2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hl2m2 : l2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [trySwap_val_other hok hq1m1 hq1m2] at hDB hBL
    rw [trySwap_val_other hok hl1m1 hl1m2] at hBL hLL
    rw [trySwap_val_other hok hl2m1 hl2m2] at hLL
    by_cases h21 : q.2 = m.1
    · rw [h21, trySwap_val_fst hok] at hDB hq1
      have hBe : ((q.1, m.2) : Fin n × Fin n) ∈ Bpairs e :=
        mem_Bpairs_of e l1 l2 q.1 m.2 (by omega) hl12 hl2q
          (Fin.lt_def.mpr (by omega)) (by omega) hDB hBL hLL
      exact absurd (hI m hmem _ hBe) (Nat.lt_asymm (code_lt_of_fst hfst))
    · by_cases h22 : q.2 = m.2
      · rw [h22, trySwap_val_snd hok hne] at hDB hq1
        have hBe : ((q.1, m.1) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e l1 l2 q.1 m.1 (by omega) hl12 hl2q
            (Fin.lt_def.mpr (by omega)) (by omega) hDB hBL hLL
        exact absurd (hI m hmem _ hBe) (Nat.lt_asymm (code_lt_of_fst hfst))
      · rw [trySwap_val_other hok h21 h22] at hDB hq1
        have hBe : q ∈ Bpairs e :=
          mem_Bpairs_of e l1 l2 q.1 q.2 (by omega) hl12 hl2q hq12 (by omega) hDB hBL hLL
        exact absurd (hI m hmem _ hBe) (Nat.lt_asymm hcon)
  · -- q.1 = m.1, q.2 < m.2
    have hq1v : q.1.val = m.1.val := congrArg Fin.val hfst
    have hsndv : q.2.val < m.2.val := hsnd
    have hq2m1 : q.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq2m2 : q.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hfst, trySwap_val_fst hok] at hDB
    rw [trySwap_val_other hok hq2m1 hq2m2] at hDB hq1
    have hAe : ((q.2, m.2) : Fin n × Fin n) ∈ Apairs e :=
      mem_Apairs_of e i1 i2 q.2 m.2 (by omega) hi12 (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (by omega) hDB hBC hCD
    exact absurd (hmax _ hAe)
      (not_le.mpr (code_lt_of_fst (Fin.lt_def.mpr (show m.1.val < q.2.val by omega))))

/-- after swapping at the MAX A-pair m of an INV state, every A-pair of the result is < m. -/
lemma mirror_maxA (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e)
    (hmax : ∀ q ∈ Apairs e, code q ≤ code m) (hI : INV e) :
    ∀ p ∈ Apairs (trySwap e m), code p < code m := by
  intro p hp
  by_contra hcon
  push_neg at hcon
  obtain ⟨i1, i2, hi1pos, hi12, hi2m, hm12, hAB, hBC, hCD, h1⟩ := (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  have hne : m.1 ≠ m.2 := ne_of_lt hm12
  obtain ⟨k1, k2, hk1pos, hk12, hk2p, hp12, hPB, hBK, hKK, hp1⟩ := (apair_mem_iff _ p).mp hp
  have hi12v : i1.val < i2.val := hi12
  have hi2mv : i2.val < m.1.val := hi2m
  have hmv : m.1.val < m.2.val := hm12
  have hk12v : k1.val < k2.val := hk12
  have hk2pv : k2.val < p.1.val := hk2p
  have hp12v : p.1.val < p.2.val := hp12
  have hge : m.1.val < p.1.val ∨ (p.1.val = m.1.val ∧ m.2.val ≤ p.2.val) := by
    rcases lt_trichotomy p.1.val m.1.val with h | h | h
    · exact absurd (code_lt_of_fst_lt (Fin.lt_def.mpr h)) (not_lt.mpr hcon)
    · refine Or.inr ⟨h, ?_⟩
      by_contra hh
      push_neg at hh
      exact absurd (code_lt_of_eq_lt (Fin.ext h) hh) (not_lt.mpr hcon)
    · exact Or.inl h
  rcases hge with hgt | ⟨heq1, hge2⟩
  · -- m.1 < p.1
    by_cases hp1m2 : p.1 = m.2
    · -- p.1 = m.2
      have hp1m2v : p.1.val = m.2.val := congrArg Fin.val hp1m2
      have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hp2m2 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      rw [hp1m2, trySwap_val_snd hok hne] at hPB
      rw [trySwap_val_other hok hp2m1 hp2m2] at hPB hBK
      by_cases hpd : (e p.2).val < (e i1).val
      · have hAe : ((m.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
          mem_Apairs_of e i1 i2 m.1 p.2 (by omega) hi12 hi2m (Fin.lt_def.mpr (by omega))
            (by omega) hPB (by omega) hCD
        have hlt : m.2.val < p.2.val := by omega
        exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_snd rfl (Fin.lt_def.mpr hlt)))
      · have hk1m2 : k1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        have hk2m2 : k2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        by_cases hk1m1 : k1 = m.1
        · rw [hk1m1, trySwap_val_fst hok] at hBK
          exact absurd hBK (by omega)
        · by_cases hk2m1 : k2 = m.1
          · rw [trySwap_val_other hok hk1m1 hk1m2] at hBK hKK
            rw [hk2m1, trySwap_val_fst hok] at hKK
            exact absurd hKK (by omega)
          · rw [trySwap_val_other hok hk1m1 hk1m2] at hBK hKK
            rw [trySwap_val_other hok hk2m1 hk2m2] at hKK
            have hAe : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
              mem_Apairs_of e k1 k2 m.2 p.2 (by omega) hk12 (Fin.lt_def.mpr (by omega))
                (Fin.lt_def.mpr (by omega)) (by omega) (by omega) hBK hKK
            exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt hm12))
    · -- p.1 ≠ m.2
      have hp1m1 : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      rw [trySwap_val_other hok hp1m1 hp1m2] at hPB hp1
      have hpos1 : 0 < (e p.1).val := by omega
      by_cases hp2m2 : p.2 = m.2
      · have hp2m2v : p.2.val = m.2.val := congrArg Fin.val hp2m2
        rw [hp2m2, trySwap_val_snd hok hne] at hPB
        have hBe : ((m.1, p.1) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e i1 i2 m.1 p.1 (by omega) hi12 hi2m (Fin.lt_def.mpr hgt)
            hpos1 hPB (by omega) hCD
        have hpm1 : p.1.val < m.2.val := by omega
        have hcd : code ((m.1, p.1) : Fin n × Fin n) < code m := code_lt_of_eq_lt rfl hpm1
        exact absurd (hI m hmem _ hBe) (Nat.lt_asymm hcd)
      · have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        rw [trySwap_val_other hok hp2m1 hp2m2] at hPB hBK
        by_cases hk1m1 : k1 = m.1
        · rw [hk1m1, trySwap_val_fst hok] at hBK
          have hAe : (p.1, p.2) ∈ Apairs e :=
            mem_Apairs_of e i1 i2 p.1 p.2 (by omega) hi12 (Fin.lt_def.mpr (by omega))
              hp12 hpos1 hPB (by omega) hCD
          exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hgt)))
        · by_cases hk1m2 : k1 = m.2
          · rw [hk1m2, trySwap_val_snd hok hne] at hBK
            have hAe : (p.1, p.2) ∈ Apairs e :=
              mem_Apairs_of e i1 i2 p.1 p.2 (by omega) hi12 (Fin.lt_def.mpr (by omega))
                hp12 hpos1 hPB (by omega) hCD
            exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hgt)))
          · rw [trySwap_val_other hok hk1m1 hk1m2] at hBK hKK
            by_cases hk2m1 : k2 = m.1
            · rw [hk2m1, trySwap_val_fst hok] at hKK
              have hAe : (p.1, p.2) ∈ Apairs e :=
                mem_Apairs_of e i1 i2 p.1 p.2 (by omega) hi12 (Fin.lt_def.mpr (by omega))
                  hp12 hpos1 hPB (by omega) hCD
              exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hgt)))
            · by_cases hk2m2 : k2 = m.2
              · rw [hk2m2, trySwap_val_snd hok hne] at hKK
                have hAe : (p.1, p.2) ∈ Apairs e :=
                  mem_Apairs_of e i1 i2 p.1 p.2 (by omega) hi12 (Fin.lt_def.mpr (by omega))
                    hp12 hpos1 hPB (by omega) hCD
                exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hgt)))
              · rw [trySwap_val_other hok hk2m1 hk2m2] at hKK
                have hAe : (p.1, p.2) ∈ Apairs e :=
                  mem_Apairs_of e k1 k2 p.1 p.2 (by omega) hk12 hk2p hp12 hpos1 hPB hBK hKK
                exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hgt)))
  · -- p.1 = m.1, m.2 ≤ p.2
    have heq1' : p.1 = m.1 := Fin.ext heq1
    have hk1m1 : k1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hk1m2 : k1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hk2m1 : k2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hk2m2 : k2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [heq1', trySwap_val_fst hok] at hPB
    rw [trySwap_val_other hok hk1m1 hk1m2] at hBK hKK
    rw [trySwap_val_other hok hk2m1 hk2m2] at hKK
    by_cases h2 : p.2 = m.2
    · rw [h2, trySwap_val_snd hok hne] at hPB
      exact absurd hPB (by omega)
    · have hp2gt : m.2.val < p.2.val := lt_of_le_of_ne hge2 (fun h => h2 (Fin.ext h.symm))
      have hp2m1 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      rw [trySwap_val_other hok hp2m1 h2] at hPB hBK
      have hAe : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
        mem_Apairs_of e k1 k2 m.2 p.2 (by omega) hk12 (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr hp2gt) (by omega) hPB hBK hKK
      exact absurd (hmax _ hAe) (not_le.mpr (code_lt_of_fst_lt hm12))

/-- mirror crux: from an INV state, swapping at the max A-pair m makes m the MIN B-pair,
    pushes all remaining A-pairs strictly below m, and stepF undoes the step. -/
lemma crux_step_mirror (e : ISeq n) (hA : (Apairs e).Nonempty) (hI : INV e) :
    (selGA e hA ∈ Bpairs (stepG e)) ∧
    (∀ q ∈ Bpairs (stepG e), code (selGA e hA) ≤ code q) ∧
    (∀ p ∈ Apairs (stepG e), code p < code (selGA e hA)) ∧
    stepF (stepG e) = e := by
  have hmem := (selGA_spec e hA).1
  have hmax := (selGA_spec e hA).2
  have hsG : stepG e = trySwap e (selGA e hA) := by rw [stepG, dif_pos hA]
  have hg1 : selGA e hA ∈ Bpairs (stepG e) := by
    rw [hsG]; exact mirror_isB e _ hmem
  have hg2 : ∀ q ∈ Bpairs (stepG e), code (selGA e hA) ≤ code q := by
    rw [hsG]; exact mirror_minB e _ hmem hmax hI
  have hg3 : ∀ p ∈ Apairs (stepG e), code p < code (selGA e hA) := by
    rw [hsG]; exact mirror_maxA e _ hmem hmax hI
  refine ⟨hg1, hg2, hg3, ?_⟩
  have hBne : (Bpairs (stepG e)).Nonempty := ⟨_, hg1⟩
  have hsel : selBF (stepG e) hBne = selGA e hA :=
    code_inj (le_antisymm ((selBF_spec _ hBne).2 _ hg1) (hg2 _ (selBF_spec _ hBne).1))
  have hok : swapOK e (selGA e hA) := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  have hok' : swapOK (trySwap e (selGA e hA)) (selGA e hA) := by
    rw [← hsG]
    exact swapOK_of_BTail (Finset.mem_filter.mp hg1).2
  rw [stepF, dif_pos hBne, hsel, hsG]
  exact trySwap_trySwap hok hok'

-- ═══ W5 helpers: stabilization ═══
lemma iterF_stable : ∀ (k : ℕ) {e : ISeq n}, Bpairs (iterF k e) = ∅ →
    iterF (k+1) e = iterF k e := by
  intro k
  induction k with
  | zero =>
      intro e h
      have h' : ¬ (Bpairs e).Nonempty := by
        have he : Bpairs e = ∅ := h
        rw [he]; exact Finset.not_nonempty_empty
      show (if (Bpairs e).Nonempty then iterF 0 (stepF e) else e) = iterF 0 e
      rw [if_neg h']
      rfl
  | succ k ih =>
      intro e h
      by_cases hB : (Bpairs e).Nonempty
      · rw [iterF_succ_of_nonempty hB (k+1), iterF_succ_of_nonempty hB k]
        exact ih (by rwa [iterF_succ_of_nonempty hB k] at h)
      · rw [iterF, if_neg hB, iterF, if_neg hB]

lemma iterF_add_eq : ∀ (j k : ℕ) {e : ISeq n}, Bpairs (iterF k e) = ∅ →
    iterF (k + j) e = iterF k e := by
  intro j
  induction j with
  | zero => intro k e _; rfl
  | succ j ih =>
      intro k e h
      have hj := ih k h
      have hfree : Bpairs (iterF (k + j) e) = ∅ := by rw [hj]; exact h
      calc iterF (k + (j+1)) e = iterF ((k+j)+1) e := rfl
        _ = iterF (k+j) e := iterF_stable _ hfree
        _ = iterF k e := hj

lemma iterG_stable : ∀ (k : ℕ) {e : ISeq n}, Apairs (iterG k e) = ∅ →
    iterG (k+1) e = iterG k e := by
  intro k
  induction k with
  | zero =>
      intro e h
      have h' : ¬ (Apairs e).Nonempty := by
        have he : Apairs e = ∅ := h
        rw [he]; exact Finset.not_nonempty_empty
      show (if (Apairs e).Nonempty then iterG 0 (stepG e) else e) = iterG 0 e
      rw [if_neg h']
      rfl
  | succ k ih =>
      intro e h
      by_cases hA : (Apairs e).Nonempty
      · rw [iterG_succ_of_nonempty hA (k+1), iterG_succ_of_nonempty hA k]
        exact ih (by rwa [iterG_succ_of_nonempty hA k] at h)
      · rw [iterG, if_neg hA, iterG, if_neg hA]

lemma iterG_add_eq : ∀ (j k : ℕ) {e : ISeq n}, Apairs (iterG k e) = ∅ →
    iterG (k + j) e = iterG k e := by
  intro j
  induction j with
  | zero => intro k e _; rfl
  | succ j ih =>
      intro k e h
      have hj := ih k h
      have hfree : Apairs (iterG (k + j) e) = ∅ := by rw [hj]; exact h
      calc iterG (k + (j+1)) e = iterG ((k+j)+1) e := rfl
        _ = iterG (k+j) e := iterG_stable _ hfree
        _ = iterG k e := hj

lemma fuel_pos (n : ℕ) : 0 < fuel n := Nat.succ_pos _

lemma Fmap_stepF {e : ISeq n} (hB : (Bpairs e).Nonempty) : Fmap (stepF e) = Fmap e := by
  obtain ⟨k, hk⟩ : ∃ k, fuel n = k + 1 := ⟨fuel n - 1, by have := fuel_pos n; omega⟩
  have hm := stepF_mval hB
  have hfree : Bpairs (iterF k (stepF e)) = ∅ :=
    iterF_bfree_of_ge (by omega)
  rw [Fmap, Fmap, hk, iterF_succ_of_nonempty hB]
  exact iterF_stable k hfree

lemma Gmap_stepG {e : ISeq n} (hA : (Apairs e).Nonempty) : Gmap (stepG e) = Gmap e := by
  obtain ⟨k, hk⟩ : ∃ k, fuel n = k + 1 := ⟨fuel n - 1, by have := fuel_pos n; omega⟩
  have hm := stepG_mval hA
  have hml := mval_lt_fuel e
  have hfree : Apairs (iterG k (stepG e)) = ∅ :=
    iterG_afree_of_lt (by omega)
  rw [Gmap, Gmap, hk, iterG_succ_of_nonempty hA]
  exact iterG_stable k hfree

lemma INV_stepF {e : ISeq n} (hB : (Bpairs e).Nonempty) (hI : INV e) : INV (stepF e) :=
  fun p hp q hq =>
    lt_of_le_of_lt ((crux_step e hB hI).2.1 p hp) ((crux_step e hB hI).2.2.1 q hq)

lemma INV_stepG {e : ISeq n} (hA : (Apairs e).Nonempty) (hI : INV e) : INV (stepG e) :=
  fun p hp q hq =>
    lt_of_lt_of_le ((crux_step_mirror e hA hI).2.2.1 p hp) ((crux_step_mirror e hA hI).2.1 q hq)

lemma retrace_F : ∀ (k : ℕ) (e : ISeq n), fuel n ≤ Mval e + k → INV e →
    Gmap (Fmap e) = Gmap e := by
  intro k
  induction k with
  | zero => intro e hk _; exact absurd (mval_lt_fuel e) (by omega)
  | succ k ih =>
      intro e hk hI
      by_cases hB : (Bpairs e).Nonempty
      · have hc := crux_step e hB hI
        have hm := stepF_mval hB
        have h1 : Gmap (Fmap (stepF e)) = Gmap (stepF e) :=
          ih (stepF e) (by omega) (INV_stepF hB hI)
        have hA' : (Apairs (stepF e)).Nonempty := ⟨_, hc.1⟩
        calc Gmap (Fmap e) = Gmap (Fmap (stepF e)) := by rw [Fmap_stepF hB]
          _ = Gmap (stepF e) := h1
          _ = Gmap (stepG (stepF e)) := (Gmap_stepG hA').symm
          _ = Gmap e := by rw [hc.2.2.2]
      · rw [Fmap, iterF_of_bfree (Finset.not_nonempty_iff_eq_empty.mp hB)]

lemma retrace_G : ∀ (k : ℕ) (e : ISeq n), Mval e ≤ k → INV e →
    Fmap (Gmap e) = Fmap e := by
  intro k
  induction k with
  | zero =>
      intro e hk hI
      by_cases hA : (Apairs e).Nonempty
      · exact absurd (stepG_mval hA) (by omega)
      · rw [Gmap, iterG_of_afree (Finset.not_nonempty_iff_eq_empty.mp hA)]
  | succ k ih =>
      intro e hk hI
      by_cases hA : (Apairs e).Nonempty
      · have hc := crux_step_mirror e hA hI
        have hm := stepG_mval hA
        have h1 : Fmap (Gmap (stepG e)) = Fmap (stepG e) :=
          ih (stepG e) (by omega) (INV_stepG hA hI)
        have hB' : (Bpairs (stepG e)).Nonempty := ⟨_, hc.1⟩
        calc Fmap (Gmap e) = Fmap (Gmap (stepG e)) := by rw [Gmap_stepG hA]
          _ = Fmap (stepG e) := h1
          _ = Fmap (stepF (stepG e)) := (Fmap_stepF hB').symm
          _ = Fmap e := by rw [hc.2.2.2]
      · rw [Gmap, iterG_of_afree (Finset.not_nonempty_iff_eq_empty.mp hA)]

lemma Fmap_apairs : ∀ (k : ℕ) (e : ISeq n), fuel n ≤ Mval e + k → INV e →
    (Bpairs e).Nonempty → (Apairs (Fmap e)).Nonempty := by
  intro k
  induction k with
  | zero => intro e hk _ _; exact absurd (mval_lt_fuel e) (by omega)
  | succ k ih =>
      intro e hk hI hB
      have hc := crux_step e hB hI
      have hm := stepF_mval hB
      by_cases hB' : (Bpairs (stepF e)).Nonempty
      · have h := ih (stepF e) (by omega) (INV_stepF hB hI) hB'
        rwa [Fmap_stepF hB] at h
      · have hfe : Fmap (stepF e) = stepF e := by
          rw [Fmap, iterF_of_bfree (Finset.not_nonempty_iff_eq_empty.mp hB')]
        rw [← Fmap_stepF hB, hfe]
        exact ⟨_, hc.1⟩

lemma Gmap_bpairs : ∀ (k : ℕ) (e : ISeq n), Mval e ≤ k → INV e →
    (Apairs e).Nonempty → (Bpairs (Gmap e)).Nonempty := by
  intro k
  induction k with
  | zero =>
      intro e hk hI hA
      exact absurd (stepG_mval hA) (by omega)
  | succ k ih =>
      intro e hk hI hA
      have hc := crux_step_mirror e hA hI
      have hm := stepG_mval hA
      by_cases hA' : (Apairs (stepG e)).Nonempty
      · have h := ih (stepG e) (by omega) (INV_stepG hA hI) hA'
        rwa [Gmap_stepG hA] at h
      · have hge : Gmap (stepG e) = stepG e := by
          rw [Gmap, iterG_of_afree (Finset.not_nonempty_iff_eq_empty.mp hA')]
        rw [← Gmap_stepG hA, hge]
        exact ⟨_, hc.1⟩

-- ═══ W5: assembly ═══
lemma G_F_id (e : ISeq n) (hA : Apairs e = ∅) : Gmap (Fmap e) = e := by
  have hI : INV e := by intro p hp q hq; rw [hA] at hp; simp at hp
  have h := retrace_F (fuel n) e (by omega) hI
  rw [h, Gmap, iterG_of_afree hA]

lemma F_G_id (e : ISeq n) (hB : Bpairs e = ∅) : Fmap (Gmap e) = e := by
  have hI : INV e := by intro p hp q hq; rw [hB] at hq; simp at hq
  have h := retrace_G (Mval e) e le_rfl hI
  rw [h, Fmap, iterF_of_bfree hB]
lemma Fmap_mem (e : ISeq n) (hA : Avoids5 0 3 4 1 2 e) (hB : Contains5 0 3 4 2 1 e) :
    Avoids5 0 3 4 2 1 (Fmap e) ∧ Contains5 0 3 4 1 2 (Fmap e) := by
  have hAe : Apairs e = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun h => hA ((apairs_nonempty_iff e).mp h))
  have hI : INV e := by intro p hp q hq; rw [hAe] at hp; simp at hp
  have hBne : (Bpairs e).Nonempty := (bpairs_nonempty_iff e).mpr hB
  constructor
  · intro hc
    have h := (bpairs_nonempty_iff (Fmap e)).mpr hc
    rw [Fmap_bfree e] at h
    exact absurd h Finset.not_nonempty_empty
  · exact (apairs_nonempty_iff (Fmap e)).mp (Fmap_apairs (fuel n) e (by omega) hI hBne)

lemma Gmap_mem (e : ISeq n) (hB : Avoids5 0 3 4 2 1 e) (hA : Contains5 0 3 4 1 2 e) :
    Avoids5 0 3 4 1 2 (Gmap e) ∧ Contains5 0 3 4 2 1 (Gmap e) := by
  have hBe : Bpairs e = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun h => hB ((bpairs_nonempty_iff e).mp h))
  have hI : INV e := by intro p hp q hq; rw [hBe] at hq; simp at hq
  have hAne : (Apairs e).Nonempty := (apairs_nonempty_iff e).mpr hA
  constructor
  · intro hc
    have h := (apairs_nonempty_iff (Gmap e)).mpr hc
    rw [Gmap_afree e] at h
    exact absurd h Finset.not_nonempty_empty
  · exact (bpairs_nonempty_iff (Gmap e)).mp (Gmap_bpairs (Mval e) e le_rfl hI hAne)

def sdEquiv (n : ℕ) :
    {e : ISeq n // Avoids5 0 3 4 1 2 e ∧ Contains5 0 3 4 2 1 e} ≃
    {e : ISeq n // Avoids5 0 3 4 2 1 e ∧ Contains5 0 3 4 1 2 e} where
  toFun x := ⟨Fmap x.1, Fmap_mem x.1 x.2.1 x.2.2⟩
  invFun y := ⟨Gmap y.1, Gmap_mem y.1 y.2.1 y.2.2⟩
  left_inv x := Subtype.ext (G_F_id x.1
    (Finset.not_nonempty_iff_eq_empty.mp (fun h => x.2.1 ((apairs_nonempty_iff x.1).mp h))))
  right_inv y := Subtype.ext (F_G_id y.1
    (Finset.not_nonempty_iff_eq_empty.mp (fun h => y.2.1 ((bpairs_nonempty_iff y.1).mp h))))

end WilfSummit

-- R-015 kernel-clean reduction (verbatim, already lead-verified) + the final theorem.
private theorem split_helper (n : ℕ) (P Q : ISeq n → Prop) [DecidablePred P] [DecidablePred Q] :
    Fintype.card {e : ISeq n // P e} =
      Fintype.card {e : ISeq n // P e ∧ Q e} + Fintype.card {e : ISeq n // P e ∧ ¬ Q e} := by
  classical
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.filter_filter, ← Finset.filter_filter,
      Finset.card_filter_add_card_filter_not]

theorem Wilf5_03412_03421 (n : ℕ) :
    Fintype.card {e : ISeq n // Avoids5 0 3 4 1 2 e} = Fintype.card {e : ISeq n // Avoids5 0 3 4 2 1 e} := by
  classical
  have splitA := split_helper n (Avoids5 0 3 4 1 2) (Contains5 0 3 4 2 1)
  have splitB := split_helper n (Avoids5 0 3 4 2 1) (Contains5 0 3 4 1 2)
  have h : Fintype.card {e : ISeq n // Avoids5 0 3 4 1 2 e ∧ Contains5 0 3 4 2 1 e}
         = Fintype.card {e : ISeq n // Avoids5 0 3 4 2 1 e ∧ Contains5 0 3 4 1 2 e} :=
    Fintype.card_congr (WilfSummit.sdEquiv n)
  have hcomm : Fintype.card {e : ISeq n // Avoids5 0 3 4 1 2 e ∧ ¬ Contains5 0 3 4 2 1 e}
             = Fintype.card {e : ISeq n // Avoids5 0 3 4 2 1 e ∧ ¬ Contains5 0 3 4 1 2 e} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · rintro ⟨hA, hB⟩; exact ⟨hB, hA⟩
      · rintro ⟨hB, hA⟩; exact ⟨hA, hB⟩))
  rw [splitA, splitB, h, hcomm]

#print axioms Wilf5_03412_03421
