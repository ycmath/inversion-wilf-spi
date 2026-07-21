/- Wilf5_02122_02212: the patterns 02122 and 02212 are Wilf-equivalent on inversion sequences.
   Length-5 artifact bundle for the SPI paper (kernel-checked, self-contained).
   Lean 4.31.0 + Mathlib (tag v4.31.0). Verify:  lake env lean Wilf5_02122_02212.lean
   Expected: compiles clean; #print axioms Wilf5_02122_02212 = [propext, Classical.choice, Quot.sound]. -/
import Mathlib

-- WILF SUMMIT L6: length-5 min-pair/max-pair greedy bijection SD_P <-> SD_Q.
-- Pair P=(0 2 1 2 2) ~ Q=(0 2 2 1 2), differing pair = occurrence positions (2,3).
-- B := Q (big,small at the pair, eliminated by F); A := P (small,big, eliminated by G).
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

/-- value-shape lemma: Q=(0,2,2,1,2)-iso (occ roles v0<v3<v1=v2=v4).
    Roles: v0=flank0(a), v1=flank1(c), v2=pair.1(c), v3=pair.2(b), v4=flank4(c). -/
lemma isoB_iff (w0 w1 w2 w3 w4 : ℕ) :
    isoTo5 0 2 2 1 2 w0 w1 w2 w3 w4 = true ↔ w0 < w3 ∧ w3 < w1 ∧ w1 = w2 ∧ w1 = w4 := by
  have e1 : cmpN 0 2 = .lt := by decide
  have e2 : cmpN 0 1 = .lt := by decide
  have e4 : cmpN 2 2 = .eq := by decide
  have e5 : cmpN 2 1 = .gt := by decide
  have e8 : cmpN 1 2 = .lt := by decide
  simp only [isoTo5, e1, e2, e4, e5, e8, Bool.and_eq_true, beq_iff_eq,
             cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

/-- value-shape lemma: P=(0,2,1,2,2)-iso (occ roles v0<v2<v1=v3=v4).
    Roles: v0=flank0(a), v1=flank1(c), v2=pair.1(b), v3=pair.2(c), v4=flank4(c). -/
lemma isoA_iff (w0 w1 w2 w3 w4 : ℕ) :
    isoTo5 0 2 1 2 2 w0 w1 w2 w3 w4 = true ↔ w0 < w2 ∧ w2 < w1 ∧ w1 = w3 ∧ w3 = w4 := by
  have e1 : cmpN 0 2 = .lt := by decide
  have e2 : cmpN 0 1 = .lt := by decide
  have e5 : cmpN 2 1 = .gt := by decide
  have e4 : cmpN 2 2 = .eq := by decide
  have e8 : cmpN 1 2 = .lt := by decide
  simp only [isoTo5, e1, e2, e4, e5, e8, Bool.and_eq_true, beq_iff_eq,
             cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

abbrev isBTail (e : ISeq n) (p : Fin n × Fin n) : Prop :=
  ∃ i0 i1 i4 : Fin n, i0 < i1 ∧ i1 < p.1 ∧ p.1 < p.2 ∧ p.2 < i4 ∧
    isoTo5 0 2 2 1 2 (e i0).val (e i1).val (e p.1).val (e p.2).val (e i4).val = true
abbrev isATail (e : ISeq n) (p : Fin n × Fin n) : Prop :=
  ∃ i0 i1 i4 : Fin n, i0 < i1 ∧ i1 < p.1 ∧ p.1 < p.2 ∧ p.2 < i4 ∧
    isoTo5 0 2 1 2 2 (e i0).val (e i1).val (e p.1).val (e p.2).val (e i4).val = true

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
  obtain ⟨i0, i1, i4, h01, h1p, hp, h2i4, hiso⟩ := h
  rw [isoB_iff] at hiso
  obtain ⟨ha, hb, hc, hd⟩ := hiso
  have hbd1 : (e p.1).val < p.1.val + 1 := (e p.1).isLt
  have hlt : p.1.val < p.2.val := hp
  exact ⟨by omega, by omega⟩

lemma swapOK_of_ATail {e : ISeq n} {p : Fin n × Fin n} (h : isATail e p) : swapOK e p := by
  obtain ⟨i0, i1, i4, h01, h1p, hp, h2i4, hiso⟩ := h
  rw [isoA_iff] at hiso
  obtain ⟨ha, hb, hc, hd⟩ := hiso
  have hbd1 : (e i1).val < i1.val + 1 := (e i1).isLt
  have hbdp : (e p.1).val < p.1.val + 1 := (e p.1).isLt
  have h1p' : i1.val < p.1.val := h1p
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
  obtain ⟨i0, i1, i4, h01, h1p, hp, h2i4, hiso⟩ := htail
  rw [isoB_iff] at hiso
  exact mval_trySwap_gt hok hp (by omega)

lemma stepG_mval {e : ISeq n} (h : (Apairs e).Nonempty) : Mval (stepG e) < Mval e := by
  rw [stepG, dif_pos h]
  have hmem := (selGA_spec e h).1
  rw [Apairs, Finset.mem_filter] at hmem
  have htail := hmem.2
  have hok := swapOK_of_ATail htail
  obtain ⟨i0, i1, i4, h01, h1p, hp, h2i4, hiso⟩ := htail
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

lemma bpairs_nonempty_iff (e : ISeq n) : (Bpairs e).Nonempty ↔ Contains5 0 2 2 1 2 e := by
  constructor
  · rintro ⟨p, hp⟩
    rw [Bpairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i4, h01, h1p, hp12, h2i4, hiso⟩ := hp
    exact ⟨i0, i1, p.1, p.2, i4, h01, h1p, hp12, h2i4, hiso⟩
  · rintro ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, hiso⟩
    exact ⟨(i2, i3), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i0, i1, i4, h01, h12, h23, h34, hiso⟩⟩

lemma apairs_nonempty_iff (e : ISeq n) : (Apairs e).Nonempty ↔ Contains5 0 2 1 2 2 e := by
  constructor
  · rintro ⟨p, hp⟩
    rw [Apairs, Finset.mem_filter] at hp
    obtain ⟨-, i0, i1, i4, h01, h1p, hp12, h2i4, hiso⟩ := hp
    exact ⟨i0, i1, p.1, p.2, i4, h01, h1p, hp12, h2i4, hiso⟩
  · rintro ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, hiso⟩
    exact ⟨(i2, i3), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, i0, i1, i4, h01, h12, h23, h34, hiso⟩⟩

-- ═══ THE CRUX (W2/W3 forward; W4 mirror). INV: every A-pair strictly below every B-pair. ═══
def INV (e : ISeq n) : Prop := ∀ p ∈ Apairs e, ∀ q ∈ Bpairs e, code p < code q

-- ═══ W2 helpers: occurrence builders (universal witness at position 0), code arith, swap transport ═══
lemma val_zero (e : ISeq n) (h : 0 < n) : (e ⟨0, h⟩).val = 0 :=
  Nat.lt_one_iff.mp (e ⟨0, h⟩).isLt

/-- B-pair (Q) builder: flanks w0(a) w1(c) before, w4(d) after; pair (y1,y2)=(c,b). -/
lemma mem_Bpairs_of (e : ISeq n) (w0 w1 y1 y2 w4 : Fin n) (h01 : w0 < w1)
    (h1y : w1 < y1) (h12 : y1 < y2) (h2w : y2 < w4)
    (hlow : (e w0).val < (e y2).val) (hmid : (e y2).val < (e w1).val)
    (heq : (e w1).val = (e y1).val) (hgt : (e w1).val = (e w4).val) :
    (y1, y2) ∈ Bpairs e := by
  rw [Bpairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, w0, w1, w4, h01, h1y, h12, h2w, ?_⟩
  rw [isoB_iff]
  exact ⟨hlow, hmid, heq, hgt⟩

/-- A-pair (P) builder: flanks w0(a) w1(c) before, w4(d) after; pair (y1,y2)=(b,c). -/
lemma mem_Apairs_of (e : ISeq n) (w0 w1 y1 y2 w4 : Fin n) (h01 : w0 < w1)
    (h1y : w1 < y1) (h12 : y1 < y2) (h2w : y2 < w4)
    (hlow : (e w0).val < (e y1).val) (hmid : (e y1).val < (e w1).val)
    (heq : (e w1).val = (e y2).val) (hgt : (e y2).val = (e w4).val) :
    (y1, y2) ∈ Apairs e := by
  rw [Apairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, w0, w1, w4, h01, h1y, h12, h2w, ?_⟩
  rw [isoA_iff]
  exact ⟨hlow, hmid, heq, hgt⟩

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

/-- the universal position-0 flank: ⟨0,h⟩ sits strictly before any position of positive index. -/
lemma zlt {h : 0 < n} {w : Fin n} (hw : 0 < w.val) : (⟨0, h⟩ : Fin n) < w :=
  Fin.lt_def.mpr hw

section CruxStages
variable {e : ISeq n} {m : Fin n × Fin n} {i0 i1 i4 : Fin n}

/-- stage1: after the swap, m is a P-pair (A) with same flank witnesses i0, i1, i4.
    isoB value roles: ha:(e i0)<(e m.2) hb:(e m.2)<(e i1) hc:(e i1)=(e m.1) hd:(e i1)<(e i4). -/
lemma crux_stage1 (h01 : i0 < i1) (h1m : i1 < m.1) (h23 : m.1 < m.2) (h2i4 : m.2 < i4)
    (ha : (e i0).val < (e m.2).val) (hb : (e m.2).val < (e i1).val)
    (hc : (e i1).val = (e m.1).val) (hd : (e i1).val = (e i4).val) (hok : swapOK e m) :
    m ∈ Apairs (trySwap e m) := by
  have hi0a : i0 ≠ m.1 := Fin.ne_of_lt (lt_trans h01 h1m)
  have hi0b : i0 ≠ m.2 := Fin.ne_of_lt (lt_trans (lt_trans h01 h1m) h23)
  have hi1a : i1 ≠ m.1 := Fin.ne_of_lt h1m
  have hi1b : i1 ≠ m.2 := Fin.ne_of_lt (lt_trans h1m h23)
  have hi4a : i4 ≠ m.1 := Ne.symm (Fin.ne_of_lt (lt_trans h23 h2i4))
  have hi4b : i4 ≠ m.2 := Ne.symm (Fin.ne_of_lt h2i4)
  rw [Apairs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, i0, i1, i4, h01, h1m, h23, h2i4, ?_⟩
  rw [isoA_iff, tsw_other hok hi0a hi0b, tsw_other hok hi1a hi1b,
      tsw_fst hok, tsw_snd hok (Fin.ne_of_lt h23), tsw_other hok hi4a hi4b]
  exact ⟨ha, hb, hc, by omega⟩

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

/-- stage2: after the swap at m (min B-pair of INV state e), every A-pair of the result has code ≤ code m. -/
lemma crux_stage2 (h01 : i0 < i1) (h1m : i1 < m.1) (h23 : m.1 < m.2) (h2i4 : m.2 < i4)
    (ha : (e i0).val < (e m.2).val) (hb : (e m.2).val < (e i1).val)
    (hc : (e i1).val = (e m.1).val) (hd : (e i1).val = (e i4).val) (hok : swapOK e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q)
    (hINVm : ∀ p ∈ Apairs e, code p < code m) :
    ∀ p ∈ Apairs (trySwap e m), code p ≤ code m := by
  -- BLOCKED (L6-crux): 3-flank port of p3.crux_stage2. Recipe verified for the first
  -- two branches: obtain P-occurrence of trySwap via (apair_mem_iff _ p).mp with flanks
  -- j0<j1<p.1<p.2<j4 (hu_a:(tsw j0)<(tsw p.1), hu_b:(tsw p.1)<(tsw j1),
  -- hu_c:(tsw j1)=(tsw p.2), hu_d:(tsw p.2)<(tsw j4)); trichotomy p.1.val vs m.1.val.
  --   p.1<m.1  : code_lt_of_fst_lt → ≤. DONE-recipe.
  --   p.1=m.1  : by_cases p.2≤m.2; else build (m.2,p.2)∈Apairs e via
  --              mem_Apairs_of e j0 j1 m.2 p.2 j4 ⟨hu_a,hu_b,hu_c,hu_d⟩, absurd hINVm
  --              with code_lt_of_fst_lt h23. DONE-recipe.
  --   m.1<p.1  : whole case is False (code p>code m). ~80-line nested by_cases on
  --              p.1=m.2 / j0,j1=m.1,m.2 / p.2=m.2 etc., each reconstructing an A-pair of e
  --              (violating hINVm) or a B-pair of e below m (violating hmin). Extra below-
  --              flank i0 (val a<b) supplies the mem_*_of hlow witness.
  intro p hp
  rw [Apairs, Finset.mem_filter] at hp
  obtain ⟨-, j0, j1, j4, hj01, hj1p, hp12, hp2j4, hiso⟩ := hp
  rw [isoA_iff] at hiso
  obtain ⟨hu_a, hu_b, hu_c, hu_d⟩ := hiso
  have hn : 0 < n := m.1.pos
  have h01v : i0.val < i1.val := h01
  have h1mv : i1.val < m.1.val := h1m
  have h23v : m.1.val < m.2.val := h23
  have h2i4v : m.2.val < i4.val := h2i4
  have hj01v : j0.val < j1.val := hj01
  have hj1pv : j1.val < p.1.val := hj1p
  have hp12v : p.1.val < p.2.val := hp12
  have hp2j4v : p.2.val < j4.val := hp2j4
  rcases lt_trichotomy p.1.val m.1.val with hcm | hcm | hcm
  · exact le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hcm))
  · -- p.1 = m.1
    have hp1 : p.1 = m.1 := Fin.ext hcm
    have hne1 : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne2 : j0 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne3 : j1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hp1, tsw_fst hok] at hu_a hu_b
    rw [tsw_other hok hne1 hne2] at hu_a
    rw [tsw_other hok hne3 hne4] at hu_b hu_c
    by_cases h2' : p.2.val ≤ m.2.val
    · exact code_le_of_eq_le hp1 h2'
    · have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      have hne7 : j4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne8 : j4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      rw [tsw_other hok hne5 hne6] at hu_c hu_d
      rw [tsw_other hok hne7 hne8] at hu_d
      have hmemA : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
        mem_Apairs_of e j0 j1 m.2 p.2 j4 hj01 (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega)) hp2j4 hu_a hu_b hu_c hu_d
      exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt h23)))
  · -- m.1 < p.1 : contradiction in every configuration
    exfalso
    by_cases hp1m2 : p.1 = m.2
    · -- p.1 = m.2
      have hp1v : p.1.val = m.2.val := by rw [hp1m2]
      rw [hp1m2, tsw_snd hok (Fin.ne_of_lt h23)] at hu_a hu_b
      by_cases hj1m1 : j1 = m.1
      · rw [hj1m1, tsw_fst hok] at hu_b
        omega
      · have hj1m2 : j1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hj1m1 hj1m2] at hu_b hu_c
        have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hne5 hne6] at hu_c hu_d
        have hne7 : j4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne8 : j4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hne7 hne8] at hu_d
        have hmemA : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
          mem_Apairs_of e ⟨0, hn⟩ j1 m.2 p.2 j4 (zlt (by omega))
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hp2j4
            (by rw [val_zero e hn]; omega) (by omega) hu_c hu_d
        exact absurd (hINVm _ hmemA) (not_lt.mpr (le_of_lt (code_lt_of_fst_lt h23)))
    · -- p.1 ∉ {m.1, m.2}
      have hp1m1 : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hp1vne : p.1.val ≠ m.2.val := fun h => hp1m2 (Fin.ext h)
      rw [tsw_other hok hp1m1 hp1m2] at hu_a hu_b
      have hpos : 0 < (e p.1).val := by omega
      by_cases hj1m1 : j1 = m.1
      · -- j1 = m.1
        have hj1v : j1.val = m.1.val := by rw [hj1m1]
        rw [hj1m1, tsw_fst hok] at hu_b hu_c
        by_cases hp2m2 : p.2 = m.2
        · rw [hp2m2, tsw_snd hok (Fin.ne_of_lt h23)] at hu_c
          omega
        · have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          rw [tsw_other hok hne5 hp2m2] at hu_c hu_d
          rcases Nat.lt_or_ge m.2.val p.1.val with hm2p1 | hm2p1
          · have hne7 : j4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hne8 : j4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
            rw [tsw_other hok hne7 hne8] at hu_d
            have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
              mem_Apairs_of e ⟨0, hn⟩ m.2 p.1 p.2 j4 (zlt (by omega))
                (Fin.lt_def.mpr hm2p1) hp12 hp2j4
                (by rw [val_zero e hn]; omega) hu_b hu_c hu_d
            exact absurd (hINVm _ hmemA)
              (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hcm))))
          · have hmemB : ((m.1, p.1) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e ⟨0, hn⟩ i1 m.1 p.1 i4 (zlt (by omega)) h1m
                (Fin.lt_def.mpr hcm) (Fin.lt_def.mpr (by omega))
                (by rw [val_zero e hn]; omega) (by omega) hc hd
            exact absurd (hmin _ hmemB)
              (not_le.mpr (code_lt_of_eq_lt rfl (show p.1.val < m.2.val by omega)))
      · -- j1 ≠ m.1
        by_cases hj1m2 : j1 = m.2
        · have hj1v : j1.val = m.2.val := by rw [hj1m2]
          rw [hj1m2, tsw_snd hok (Fin.ne_of_lt h23)] at hu_b hu_c
          have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
          rw [tsw_other hok hne5 hne6] at hu_c hu_d
          have hne7 : j4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hne8 : j4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
          rw [tsw_other hok hne7 hne8] at hu_d
          have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
            mem_Apairs_of e ⟨0, hn⟩ m.1 p.1 p.2 j4 (zlt (by omega))
              (Fin.lt_def.mpr hcm) hp12 hp2j4
              (by rw [val_zero e hn]; omega) hu_b hu_c hu_d
          exact absurd (hINVm _ hmemA)
            (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hcm))))
        · rw [tsw_other hok hj1m1 hj1m2] at hu_b hu_c
          by_cases hp2m2 : p.2 = m.2
          · have hp2v : p.2.val = m.2.val := by rw [hp2m2]
            rw [hp2m2, tsw_snd hok (Fin.ne_of_lt h23)] at hu_c
            have hmemB : ((m.1, p.1) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e ⟨0, hn⟩ i1 m.1 p.1 i4 (zlt (by omega)) h1m
                (Fin.lt_def.mpr hcm) (Fin.lt_def.mpr (by omega))
                (by rw [val_zero e hn]; omega) (by omega) hc hd
            exact absurd (hmin _ hmemB)
              (not_le.mpr (code_lt_of_eq_lt rfl (show p.1.val < m.2.val by omega)))
          · have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            rw [tsw_other hok hne5 hp2m2] at hu_c hu_d
            by_cases hj4m2 : j4 = m.2
            · have hj4v : j4.val = m.2.val := by rw [hj4m2]
              rw [hj4m2, tsw_snd hok (Fin.ne_of_lt h23)] at hu_d
              have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ j1 p.1 p.2 i4 (zlt (by omega)) hj1p hp12
                  (Fin.lt_def.mpr (by omega))
                  (by rw [val_zero e hn]; omega) hu_b hu_c (by omega)
              exact absurd (hINVm _ hmemA)
                (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hcm))))
            · have hj4m1 : j4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
              rw [tsw_other hok hj4m1 hj4m2] at hu_d
              have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ j1 p.1 p.2 j4 (zlt (by omega)) hj1p hp12 hp2j4
                  (by rw [val_zero e hn]; omega) hu_b hu_c hu_d
              exact absurd (hINVm _ hmemA)
                (not_lt.mpr (le_of_lt (code_lt_of_fst_lt (Fin.lt_def.mpr hcm))))

/-- stage3: after the swap at m, every B-pair of the result has code strictly above code m. -/
lemma crux_stage3 (h01 : i0 < i1) (h1m : i1 < m.1) (h23 : m.1 < m.2) (h2i4 : m.2 < i4)
    (ha : (e i0).val < (e m.2).val) (hb : (e m.2).val < (e i1).val)
    (hc : (e i1).val = (e m.1).val) (hd : (e i1).val = (e i4).val) (hok : swapOK e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q) :
    ∀ q ∈ Bpairs (trySwap e m), code m < code q := by
  -- BLOCKED (L6-crux): 3-flank port of p3.crux_stage3. Obtain Q-occurrence of trySwap for q
  -- via (bpair_mem_iff _ q).mp: flanks l0<l1<q.1<q.2<l4, hv:(tsw l0)<(tsw q.2),
  -- (tsw q.2)<(tsw l1), (tsw l1)=(tsw q.1), (tsw l1)<(tsw l4). Trichotomy q.1.val vs m.1.val:
  --   q.1<m.1 : every config reconstructs a B-pair of e with first coord q.1<m.1, i.e.
  --             code < code m, contradicting hmin (m is the min B-pair). ~50-line by_cases
  --             on q.2=m.1 / q.2=m.2 / l4=m.2, using mem_Bpairs_of with below-flank i0/l0.
  --   q.1=m.1 : sub-trichotomy q.2 vs m.2; q.2<m.2 builds B-pair (m.1,q.2) of e below m
  --             (contra hmin); q.2=m.2 gives (tsw q.2)=(e m.1) contradicting shape; q.2>m.2
  --             gives code m<code q via code_lt_of_eq_lt.
  --   m.1<q.1 : code_lt_of_fst_lt gives code m<code q directly.
  intro q hq
  rw [Bpairs, Finset.mem_filter] at hq
  obtain ⟨-, l0, l1, l4, hl01, hl1q, hq12, hq2l4, hiso⟩ := hq
  rw [isoB_iff] at hiso
  obtain ⟨hv_a, hv_b, hv_c, hv_d⟩ := hiso
  have hn : 0 < n := m.1.pos
  have h01v : i0.val < i1.val := h01
  have h1mv : i1.val < m.1.val := h1m
  have h23v : m.1.val < m.2.val := h23
  have h2i4v : m.2.val < i4.val := h2i4
  have hl01v : l0.val < l1.val := hl01
  have hl1qv : l1.val < q.1.val := hl1q
  have hq12v : q.1.val < q.2.val := hq12
  have hq2l4v : q.2.val < l4.val := hq2l4
  rcases lt_trichotomy q.1.val m.1.val with hcm | hcm | hcm
  · -- q.1 < m.1 : every configuration yields a B-pair of e below m
    have hne1 : l0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne2 : l0 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne3 : l1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : l1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne9 : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne10 : q.1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [tsw_other hok hne1 hne2] at hv_a
    rw [tsw_other hok hne3 hne4] at hv_b hv_c hv_d
    rw [tsw_other hok hne9 hne10] at hv_c
    by_cases hq2m1 : q.2 = m.1
    · have hq2v : q.2.val = m.1.val := by rw [hq2m1]
      rw [hq2m1, tsw_fst hok] at hv_a hv_b
      by_cases hl4m2 : l4 = m.2
      · rw [hl4m2, tsw_snd hok (Fin.ne_of_lt h23)] at hv_d
        have hmemB : ((q.1, m.2) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e l0 l1 q.1 m.2 i4 hl01 hl1q
            (Fin.lt_def.mpr (by omega)) h2i4 hv_a hv_b hv_c (by omega)
        exact absurd (hmin _ hmemB)
          (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
      · have hl4m1 : l4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hl4m1 hl4m2] at hv_d
        rcases Nat.lt_or_ge (e i1).val (e l1).val with hcv | hcv
        · have hmemB : ((q.1, m.1) : Fin n × Fin n) ∈ Bpairs e :=
            mem_Bpairs_of e l0 l1 q.1 m.1 l4 hl01 hl1q (Fin.lt_def.mpr hcm)
              (Fin.lt_def.mpr (by omega)) (by omega) (by omega) hv_c hv_d
          exact absurd (hmin _ hmemB)
            (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
        · rcases eq_or_lt_of_le hcv with hce | hce
          · -- (e l1) = (e i1): after-flank i4 carries the anchor value
            have hmemB : ((q.1, m.2) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e l0 l1 q.1 m.2 i4 hl01 hl1q
                (Fin.lt_def.mpr (by omega)) h2i4 hv_a hv_b hv_c (by omega)
            exact absurd (hmin _ hmemB)
              (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
          · -- (e l1) < (e i1): split on l4 vs m.2
            by_cases hl4lt : l4.val < m.2.val
            · -- l4 ∈ (m.1, m.2): (m.1, l4) is a B-pair of e strictly below m
              have hmemB : ((m.1, l4) : Fin n × Fin n) ∈ Bpairs e :=
                mem_Bpairs_of e i0 i1 m.1 l4 i4 h01 h1m
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
                  (by omega) (by omega) hc hd
              exact absurd (hmin _ hmemB)
                (not_le.mpr (code_lt_of_eq_lt rfl (show l4.val < m.2.val from hl4lt)))
            · -- l4 > m.2: after-flank l4 carries the anchor value
              have hmemB : ((q.1, m.2) : Fin n × Fin n) ∈ Bpairs e :=
                mem_Bpairs_of e l0 l1 q.1 m.2 l4 hl01 hl1q
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
                  hv_a hv_b hv_c hv_d
              exact absurd (hmin _ hmemB)
                (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
    · by_cases hq2m2 : q.2 = m.2
      · have hq2v : q.2.val = m.2.val := by rw [hq2m2]
        rw [hq2m2, tsw_snd hok (Fin.ne_of_lt h23)] at hv_a hv_b
        have hne7 : l4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne8 : l4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hne7 hne8] at hv_d
        have hmemB : ((q.1, m.2) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e ⟨0, hn⟩ l1 q.1 m.2 l4 (zlt (by omega)) hl1q
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            (by rw [val_zero e hn]; omega) (by omega) hv_c hv_d
        exact absurd (hmin _ hmemB)
          (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
      · rw [tsw_other hok hq2m1 hq2m2] at hv_a hv_b
        by_cases hl4m1 : l4 = m.1
        · have hl4v : l4.val = m.1.val := by rw [hl4m1]
          rw [hl4m1, tsw_fst hok] at hv_d
          have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
            mem_Bpairs_of e l0 l1 q.1 q.2 m.2 hl01 hl1q hq12
              (Fin.lt_def.mpr (by omega)) hv_a hv_b hv_c hv_d
          exact absurd (hmin _ hmemB)
            (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
        · by_cases hl4m2 : l4 = m.2
          · have hl4v : l4.val = m.2.val := by rw [hl4m2]
            rw [hl4m2, tsw_snd hok (Fin.ne_of_lt h23)] at hv_d
            have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e l0 l1 q.1 q.2 i4 hl01 hl1q hq12
                (Fin.lt_def.mpr (by omega)) hv_a hv_b hv_c (by omega)
            exact absurd (hmin _ hmemB)
              (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
          · rw [tsw_other hok hl4m1 hl4m2] at hv_d
            have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e l0 l1 q.1 q.2 l4 hl01 hl1q hq12 hq2l4 hv_a hv_b hv_c hv_d
            exact absurd (hmin _ hmemB)
              (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hcm)))
  · -- q.1 = m.1
    have hq1 : q.1 = m.1 := Fin.ext hcm
    have hne3 : l1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : l1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hq1, tsw_fst hok] at hv_c
    rw [tsw_other hok hne3 hne4] at hv_b hv_c hv_d
    rcases lt_trichotomy q.2.val m.2.val with hc2 | hc2 | hc2
    · -- q.2 < m.2 : B-pair (m.1, q.2) of e sits strictly below m
      have hne5 : q.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne6 : q.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      rw [tsw_other hok hne5 hne6] at hv_a hv_b
      have hmemB : ((m.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
        mem_Bpairs_of e ⟨0, hn⟩ i1 m.1 q.2 i4 (zlt (by omega)) h1m
          (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          (by rw [val_zero e hn]; omega) (by omega) hc hd
      exact absurd (hmin _ hmemB)
        (not_le.mpr (code_lt_of_eq_lt rfl (show q.2.val < m.2.val by omega)))
    · -- q.2 = m.2 : value contradiction
      have hq2 : q.2 = m.2 := Fin.ext hc2
      rw [hq2, tsw_snd hok (Fin.ne_of_lt h23)] at hv_b
      exact absurd hv_b (by omega)
    · exact code_lt_of_eq_lt (Fin.ext hcm).symm hc2
  · exact code_lt_of_fst_lt (Fin.lt_def.mpr hcm)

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
  obtain ⟨i0, i1, i4, h01, h1m, h23, h2i4, hiso⟩ := htail
  rw [isoB_iff] at hiso
  obtain ⟨ha, hb, hc, hd⟩ := hiso
  have hINVm : ∀ p ∈ Apairs e, code p < code (selBF e hB) := fun p hp => hI p hp _ hmB
  have hstep : stepF e = trySwap e (selBF e hB) := by rw [stepF, dif_pos hB]
  rw [hstep]
  have s1 := crux_stage1 h01 h1m h23 h2i4 ha hb hc hd hok
  have s2 := crux_stage2 h01 h1m h23 h2i4 ha hb hc hd hok hmin hINVm
  exact ⟨s1, s2, crux_stage3 h01 h1m h23 h2i4 ha hb hc hd hok hmin, crux_stage4 s1 s2 hok⟩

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

/-- P-pair (A) characterization: 3 flanks w0(a) w1(c) before, w4(d) after. -/
lemma apair_mem_iff (e : ISeq n) (p : Fin n × Fin n) :
    p ∈ Apairs e ↔ ∃ w0 w1 w4 : Fin n, w0 < w1 ∧ w1 < p.1 ∧ p.1 < p.2 ∧ p.2 < w4 ∧
      (e w0).val < (e p.1).val ∧ (e p.1).val < (e w1).val ∧
      (e w1).val = (e p.2).val ∧ (e p.2).val = (e w4).val := by
  rw [Apairs, Finset.mem_filter]
  constructor
  · rintro ⟨-, w0, w1, w4, h1, h2, h3, h4, hiso⟩
    rw [isoA_iff] at hiso
    exact ⟨w0, w1, w4, h1, h2, h3, h4, hiso.1, hiso.2.1, hiso.2.2.1, hiso.2.2.2⟩
  · rintro ⟨w0, w1, w4, h1, h2, h3, h4, ha, hb, hc, hdd⟩
    refine ⟨Finset.mem_univ _, w0, w1, w4, h1, h2, h3, h4, ?_⟩
    rw [isoA_iff]
    exact ⟨ha, hb, hc, hdd⟩

/-- Q-pair (B) characterization: 3 flanks w0(a) w1(c) before, w4(d) after. -/
lemma bpair_mem_iff (e : ISeq n) (p : Fin n × Fin n) :
    p ∈ Bpairs e ↔ ∃ w0 w1 w4 : Fin n, w0 < w1 ∧ w1 < p.1 ∧ p.1 < p.2 ∧ p.2 < w4 ∧
      (e w0).val < (e p.2).val ∧ (e p.2).val < (e w1).val ∧
      (e w1).val = (e p.1).val ∧ (e w1).val = (e w4).val := by
  rw [Bpairs, Finset.mem_filter]
  constructor
  · rintro ⟨-, w0, w1, w4, h1, h2, h3, h4, hiso⟩
    rw [isoB_iff] at hiso
    exact ⟨w0, w1, w4, h1, h2, h3, h4, hiso.1, hiso.2.1, hiso.2.2.1, hiso.2.2.2⟩
  · rintro ⟨w0, w1, w4, h1, h2, h3, h4, ha, hb, hc, hdd⟩
    refine ⟨Finset.mem_univ _, w0, w1, w4, h1, h2, h3, h4, ?_⟩
    rw [isoB_iff]
    exact ⟨ha, hb, hc, hdd⟩

/-- after swapping at an A-pair m, m is a B-pair of the result. -/
lemma mirror_isB (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e) :
    m ∈ Bpairs (trySwap e m) := by
  obtain ⟨w0, w1, w4, h01, h1m, hm12, h2w4, hlt0, hmid0, heq0, hgt0⟩ :=
    (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  have hne : m.1 ≠ m.2 := ne_of_lt hm12
  have hv0 : (trySwap e m w0).val = (e w0).val :=
    trySwap_val_other hok (ne_of_lt (lt_trans h01 h1m))
      (ne_of_lt (lt_trans (lt_trans h01 h1m) hm12))
  have hv1 : (trySwap e m w1).val = (e w1).val :=
    trySwap_val_other hok (ne_of_lt h1m) (ne_of_lt (lt_trans h1m hm12))
  have hv4 : (trySwap e m w4).val = (e w4).val :=
    trySwap_val_other hok (Ne.symm (ne_of_lt (lt_trans hm12 h2w4))) (Ne.symm (ne_of_lt h2w4))
  rw [bpair_mem_iff]
  refine ⟨w0, w1, w4, h01, h1m, hm12, h2w4, ?_, ?_, ?_, ?_⟩
  · rw [hv0, trySwap_val_snd hok hne]; omega
  · rw [trySwap_val_snd hok hne, hv1]; omega
  · rw [hv1, trySwap_val_fst hok]; omega
  · rw [hv1, hv4]; omega

/-- after swapping at the MAX A-pair m of an INV state, every B-pair of the result is ≥ m. -/
lemma mirror_minB (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e)
    (hmax : ∀ q ∈ Apairs e, code q ≤ code m) (hI : INV e) :
    ∀ q ∈ Bpairs (trySwap e m), code m ≤ code q := by
  -- BLOCKED (L6-crux): 3-flank port of p3.mirror_minB. m is the MAX A-pair (P) of INV e;
  -- obtain P-occurrence flanks i0<i1<m.1<m.2<i4 via (apair_mem_iff e m).mp
  -- (hlt0:(e i0)<(e m.1), hmid0:(e m.1)<(e i1), heq0:(e i1)=(e m.2), hgt0:(e m.2)<(e i4)).
  -- by_contra + push Not (push_neg deprecated); code_lt_iff.mp splits q.1<m.1 vs q.1=m.1∧q.2<m.2.
  -- Reconstruct B-pairs of e (contra hI: A-below-B) or A-pairs of e above m (contra hmax).
  -- Extra before-flank obligations satisfied by i0/l0 (val a) and i1/l1 (anchor c).
  obtain ⟨i0, i1, i4, h01, h1m, hm12, h2i4, hlt0, hmid0, heq0, hgt0⟩ :=
    (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  intro q hq
  obtain ⟨l0, l1, l4, hl01, hl1q, hq12, hq2l4, hv_a, hv_b, hv_c, hv_d⟩ :=
    (bpair_mem_iff _ q).mp hq
  have hn : 0 < n := m.1.pos
  have h01v : i0.val < i1.val := h01
  have h1mv : i1.val < m.1.val := h1m
  have h23v : m.1.val < m.2.val := hm12
  have h2i4v : m.2.val < i4.val := h2i4
  have hl01v : l0.val < l1.val := hl01
  have hl1qv : l1.val < q.1.val := hl1q
  have hq12v : q.1.val < q.2.val := hq12
  have hq2l4v : q.2.val < l4.val := hq2l4
  by_contra hcon
  have hcode : code q < code m := not_le.mp hcon
  rcases code_lt_iff.mp hcode with hf | ⟨hf1, hf2⟩
  · -- q.1 < m.1
    have hfv : q.1.val < m.1.val := hf
    have hne1 : l0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne2 : l0 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne3 : l1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : l1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne9 : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne10 : q.1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [tsw_other hok hne1 hne2] at hv_a
    rw [tsw_other hok hne3 hne4] at hv_b hv_c hv_d
    rw [tsw_other hok hne9 hne10] at hv_c
    by_cases hq2m1 : q.2 = m.1
    · have hq2v : q.2.val = m.1.val := by rw [hq2m1]
      rw [hq2m1, tsw_fst hok] at hv_a hv_b
      by_cases hl4m2 : l4 = m.2
      · rw [hl4m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hv_d
        exact absurd hv_d (by omega)
      · have hl4m1 : l4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hl4m1 hl4m2] at hv_d
        have hmemB : ((q.1, m.1) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e ⟨0, hn⟩ l1 q.1 m.1 l4 (zlt (by omega)) hl1q hf
            (Fin.lt_def.mpr (by omega))
            (by rw [val_zero e hn]; omega) (by omega) hv_c hv_d
        exact absurd (hI m hmem _ hmemB)
          (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hf)))
    · by_cases hq2m2 : q.2 = m.2
      · have hq2v : q.2.val = m.2.val := by rw [hq2m2]
        rw [hq2m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hv_a hv_b
        have hne7 : l4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne8 : l4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hne7 hne8] at hv_d
        -- pair.2 = m.1 (value b in e), anchor l1 (value c_q), after-flank l4 (same c_q)
        have hmemB : ((q.1, m.1) : Fin n × Fin n) ∈ Bpairs e :=
          mem_Bpairs_of e l0 l1 q.1 m.1 l4 hl01 hl1q hf
            (Fin.lt_def.mpr (by omega)) hv_a hv_b hv_c hv_d
        exact absurd (hI m hmem _ hmemB)
          (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hf)))
      · rw [tsw_other hok hq2m1 hq2m2] at hv_a hv_b
        by_cases hl4m1 : l4 = m.1
        · have hl4v : l4.val = m.1.val := by rw [hl4m1]
          rw [hl4m1, tsw_fst hok] at hv_d
          have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
            mem_Bpairs_of e l0 l1 q.1 q.2 i4 hl01 hl1q hq12
              (Fin.lt_def.mpr (by omega)) hv_a hv_b hv_c (by omega)
          exact absurd (hI m hmem _ hmemB)
            (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hf)))
        · by_cases hl4m2 : l4 = m.2
          · have hl4v : l4.val = m.2.val := by rw [hl4m2]
            -- l4 = m.2: anchor value = (e m.1) (= b), realized at m.1 (a b-flank)
            rw [hl4m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hv_d
            by_cases hq2m1lt : q.2.val < m.1.val
            · -- q.2 < m.1: use m.1 as the after-flank (value (e m.1) = (e l1))
              have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
                mem_Bpairs_of e l0 l1 q.1 q.2 m.1 hl01 hl1q hq12
                  (Fin.lt_def.mpr hq2m1lt) hv_a hv_b hv_c hv_d
              exact absurd (hI m hmem _ hmemB)
                (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hf)))
            · -- m.1 < q.2 < m.2 : (q.2, m.2) is an A-pair of e strictly above m
              -- (flanks ⟨0⟩ < i1 < q.2 < m.2 < i4; e q.2 = b_q < b_m < c_m = e i1 = e m.2 = e i4)
              have hq2ne : q.2.val ≠ m.1.val := fun h => hq2m1 (Fin.ext h)
              have hmemA : ((q.2, m.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ i1 q.2 m.2 i4 (zlt (by omega))
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h2i4
                  (by rw [val_zero e hn]; omega) (by omega) heq0 hgt0
              exact absurd (hmax _ hmemA)
                (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr (show m.1.val < q.2.val by omega))))
          · rw [tsw_other hok hl4m1 hl4m2] at hv_d
            have hmemB : ((q.1, q.2) : Fin n × Fin n) ∈ Bpairs e :=
              mem_Bpairs_of e l0 l1 q.1 q.2 l4 hl01 hl1q hq12 hq2l4 hv_a hv_b hv_c hv_d
            exact absurd (hI m hmem _ hmemB)
              (not_lt.mpr (le_of_lt (code_lt_of_fst_lt hf)))
  · -- q.1 = m.1 ∧ q.2 < m.2 : (q.2, m.2) is an A-pair of e strictly above m
    have hf1v : q.1.val = m.1.val := by rw [hf1]
    have hf2v : q.2.val < m.2.val := hf2
    have hne1 : l0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne2 : l0 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne3 : l1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : l1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    have hne5 : q.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne6 : q.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hf1, tsw_fst hok] at hv_c
    rw [tsw_other hok hne3 hne4] at hv_b hv_c
    rw [tsw_other hok hne1 hne2] at hv_a
    rw [tsw_other hok hne5 hne6] at hv_a hv_b
    have hmemA : ((q.2, m.2) : Fin n × Fin n) ∈ Apairs e :=
      mem_Apairs_of e l0 l1 q.2 m.2 i4 hl01 (Fin.lt_def.mpr (by omega)) hf2 h2i4
        hv_a hv_b hv_c hgt0
    exact absurd (hmax _ hmemA)
      (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr (show m.1.val < q.2.val by omega))))

/-- after swapping at the MAX A-pair m of an INV state, every A-pair of the result is < m. -/
lemma mirror_maxA (e : ISeq n) (m : Fin n × Fin n) (hmem : m ∈ Apairs e)
    (hmax : ∀ q ∈ Apairs e, code q ≤ code m) (hI : INV e) :
    ∀ p ∈ Apairs (trySwap e m), code p < code m := by
  -- BLOCKED (L6-crux): 3-flank port of p3.mirror_maxA (the longest case-bash, ~160 lines in p3).
  -- m = MAX A-pair (P) of INV e; obtain flanks i0<i1<m.1<m.2<i4 via apair_mem_iff. by_contra;
  -- p is an A-pair of trySwap with code p≥code m; derive (m.1<p.1) ∨ (p.1=m.1 ∧ m.2≤p.2) via
  -- code trichotomy; nested by_cases on p.1=m.2 / k0,k1=m.1,m.2 / p.2=m.2 / k4=m.2 reconstruct
  -- A-pairs of e strictly above m (contra hmax) or B-pairs of e (contra hI). Extra below-flank
  -- i0/k0 (val a) discharges the mem_Apairs_of/mem_Bpairs_of hlow obligation.
  obtain ⟨i0, i1, i4, h01, h1m, hm12, h2i4, hlt0, hmid0, heq0, hgt0⟩ :=
    (apair_mem_iff e m).mp hmem
  have hok : swapOK e m := swapOK_of_ATail (Finset.mem_filter.mp hmem).2
  intro p hp
  obtain ⟨k0, k1, k4, hk01, hk1p, hp12, hp2k4, hw_a, hw_b, hw_c, hw_d⟩ :=
    (apair_mem_iff _ p).mp hp
  have hn : 0 < n := m.1.pos
  have h01v : i0.val < i1.val := h01
  have h1mv : i1.val < m.1.val := h1m
  have h23v : m.1.val < m.2.val := hm12
  have h2i4v : m.2.val < i4.val := h2i4
  have hk01v : k0.val < k1.val := hk01
  have hk1pv : k1.val < p.1.val := hk1p
  have hp12v : p.1.val < p.2.val := hp12
  have hp2k4v : p.2.val < k4.val := hp2k4
  by_contra hcon
  have hge : code m ≤ code p := not_lt.mp hcon
  rcases Nat.eq_or_lt_of_le hge with heqc | hltc
  · -- code m = code p : then p = m, and its P-occurrence in trySwap is contradictory
    have hpm : p = m := code_inj heqc.symm
    have hp1v : p.1.val = m.1.val := by rw [hpm]
    have hne3 : k1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hne4 : k1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
    rw [hpm] at hw_b hw_c
    rw [tsw_fst hok] at hw_b
    rw [tsw_snd hok (Fin.ne_of_lt hm12)] at hw_c
    rw [tsw_other hok hne3 hne4] at hw_b hw_c
    omega
  · rcases code_lt_iff.mp hltc with hf | ⟨hf1, hf2⟩
    · -- m.1 < p.1
      have hfv : m.1.val < p.1.val := hf
      by_cases hp1m2 : p.1 = m.2
      · -- p.1 = m.2
        have hp1v : p.1.val = m.2.val := by rw [hp1m2]
        rw [hp1m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_a hw_b
        have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        have hne7 : k4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hne8 : k4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
        by_cases hk1m1 : k1 = m.1
        · rw [hk1m1, tsw_fst hok] at hw_b hw_c
          rw [tsw_other hok hne5 hne6] at hw_c hw_d
          rw [tsw_other hok hne7 hne8] at hw_d
          have hmemA : ((m.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
            mem_Apairs_of e i0 i1 m.1 p.2 k4 h01 h1m (Fin.lt_def.mpr (by omega)) hp2k4
              hlt0 hmid0 (by omega) hw_d
          exact absurd (hmax _ hmemA)
            (not_le.mpr (code_lt_of_eq_lt rfl (show m.2.val < p.2.val by omega)))
        · have hk1m2 : k1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
          rw [tsw_other hok hk1m1 hk1m2] at hw_b hw_c
          rw [tsw_other hok hne5 hne6] at hw_c hw_d
          rw [tsw_other hok hne7 hne8] at hw_d
          by_cases hk1lt : k1.val < m.1.val
          · have hmemA : ((m.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
              mem_Apairs_of e ⟨0, hn⟩ k1 m.1 p.2 k4 (zlt (by omega))
                (Fin.lt_def.mpr hk1lt) (Fin.lt_def.mpr (by omega)) hp2k4
                (by rw [val_zero e hn]; omega) hw_b hw_c hw_d
            exact absurd (hmax _ hmemA)
              (not_le.mpr (code_lt_of_eq_lt rfl (show m.2.val < p.2.val by omega)))
          · have hk1ne : k1.val ≠ m.1.val := fun h => hk1m1 (Fin.ext h)
            have hk1gt : m.1.val < k1.val := by omega
            rcases lt_trichotomy (e k1).val (e i1).val with hw' | hw' | hw'
            · have hmemA : ((k1, m.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ i1 k1 m.2 i4 (zlt (by omega))
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h2i4
                  (by rw [val_zero e hn]; omega) hw' heq0 hgt0
              exact absurd (hmax _ hmemA)
                (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr hk1gt)))
            · have hmemA : ((m.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e i0 i1 m.1 p.2 k4 h01 h1m (Fin.lt_def.mpr (by omega)) hp2k4
                  hlt0 hmid0 (by omega) hw_d
              exact absurd (hmax _ hmemA)
                (not_le.mpr (code_lt_of_eq_lt rfl (show m.2.val < p.2.val by omega)))
            · have hmemA : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ k1 m.2 p.2 k4 (zlt (by omega))
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) hp2k4
                  (by rw [val_zero e hn]; omega) (by omega) hw_c hw_d
              exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hm12))
      · -- p.1 ∉ {m.1, m.2}
        have hp1m1 : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        rw [tsw_other hok hp1m1 hp1m2] at hw_a hw_b
        have hpos : 0 < (e p.1).val := by omega
        by_cases hk1m1 : k1 = m.1
        · rw [hk1m1, tsw_fst hok] at hw_b hw_c
          by_cases hp2m2 : p.2 = m.2
          · rw [hp2m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_c
            omega
          · have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            rw [tsw_other hok hne5 hp2m2] at hw_c hw_d
            by_cases hk4m2 : k4 = m.2
            · rw [hk4m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_d
              omega
            · have hk4m1 : k4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
              rw [tsw_other hok hk4m1 hk4m2] at hw_d
              have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ i1 p.1 p.2 k4 (zlt (by omega))
                  (Fin.lt_def.mpr (by omega)) hp12 hp2k4
                  (by rw [val_zero e hn]; omega) (by omega) (by omega) hw_d
              exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hf))
        · by_cases hk1m2 : k1 = m.2
          · have hk1v : k1.val = m.2.val := by rw [hk1m2]
            rw [hk1m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_b hw_c
            have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
            rw [tsw_other hok hne5 hne6] at hw_c hw_d
            have hne7 : k4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hne8 : k4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
            rw [tsw_other hok hne7 hne8] at hw_d
            have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
              mem_Apairs_of e ⟨0, hn⟩ m.1 p.1 p.2 k4 (zlt (by omega))
                (Fin.lt_def.mpr hfv) hp12 hp2k4
                (by rw [val_zero e hn]; omega) hw_b hw_c hw_d
            exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hf))
          · rw [tsw_other hok hk1m1 hk1m2] at hw_b hw_c
            by_cases hp2m2 : p.2 = m.2
            · have hp2v : p.2.val = m.2.val := by rw [hp2m2]
              rw [hp2m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_c
              have hmemA : ((p.1, m.2) : Fin n × Fin n) ∈ Apairs e :=
                mem_Apairs_of e ⟨0, hn⟩ i1 p.1 m.2 i4 (zlt (by omega))
                  (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h2i4
                  (by rw [val_zero e hn]; omega) (by omega) heq0 hgt0
              exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hf))
            · have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
              rw [tsw_other hok hne5 hp2m2] at hw_c hw_d
              by_cases hk4m2 : k4 = m.2
              · have hk4v : k4.val = m.2.val := by rw [hk4m2]
                rw [hk4m2, tsw_snd hok (Fin.ne_of_lt hm12)] at hw_d
                -- k4 = m.2: p nests inside (m.1, m.2) with e k1 = e p.2 = e m.1 = b.
                -- Trichotomy on k1 vs m.1 pivots to a different contradicting pair.
                have hk1ne : k1.val ≠ m.1.val := fun h => hk1m1 (Fin.ext h)
                rcases Nat.lt_or_ge k1.val m.1.val with hk1lt | hk1ge
                · -- k1 < m.1 : B-pair (m.1, p.1) of e sits below m (same fst, p.1 < m.2)
                  have hmemB : ((m.1, p.1) : Fin n × Fin n) ∈ Bpairs e :=
                    mem_Bpairs_of e ⟨0, hn⟩ k1 m.1 p.1 p.2 (zlt (by omega))
                      (Fin.lt_def.mpr hk1lt) (Fin.lt_def.mpr hfv) hp12
                      (by rw [val_zero e hn]; omega) hw_b (by omega) hw_c
                  exact absurd (hI m hmem _ hmemB)
                    (not_lt.mpr (le_of_lt (code_lt_of_eq_lt rfl (show p.1.val < m.2.val by omega))))
                · -- m.1 < k1 : A-pair (k1, m.2) of e sits strictly above m
                  have hmemA : ((k1, m.2) : Fin n × Fin n) ∈ Apairs e :=
                    mem_Apairs_of e ⟨0, hn⟩ i1 k1 m.2 i4 (zlt (by omega))
                      (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h2i4
                      (by rw [val_zero e hn]; omega) (by omega) heq0 hgt0
                  exact absurd (hmax _ hmemA)
                    (not_le.mpr (code_lt_of_fst_lt (Fin.lt_def.mpr (show m.1.val < k1.val by omega))))
              · have hk4m1 : k4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
                rw [tsw_other hok hk4m1 hk4m2] at hw_d
                have hmemA : ((p.1, p.2) : Fin n × Fin n) ∈ Apairs e :=
                  mem_Apairs_of e ⟨0, hn⟩ k1 p.1 p.2 k4 (zlt (by omega)) hk1p hp12 hp2k4
                    (by rw [val_zero e hn]; omega) hw_b hw_c hw_d
                exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hf))
    · -- m.1 = p.1 ∧ m.2 < p.2 : (m.2, p.2) is an A-pair of e strictly above m
      have hf1v : m.1.val = p.1.val := by rw [hf1]
      have hf2v : m.2.val < p.2.val := hf2
      have hne3 : k1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne4 : k1 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      have hne5 : p.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne6 : p.2 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      have hne7 : k4 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hne8 : k4 ≠ m.2 := Fin.ne_of_val_ne (by omega)
      rw [← hf1, tsw_fst hok] at hw_b
      rw [tsw_other hok hne3 hne4] at hw_b hw_c
      rw [tsw_other hok hne5 hne6] at hw_c hw_d
      rw [tsw_other hok hne7 hne8] at hw_d
      have hmemA : ((m.2, p.2) : Fin n × Fin n) ∈ Apairs e :=
        mem_Apairs_of e ⟨0, hn⟩ k1 m.2 p.2 k4 (zlt (by omega))
          (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr hf2v) hp2k4
          (by rw [val_zero e hn]; omega) hw_b hw_c hw_d
      exact absurd (hmax _ hmemA) (not_le.mpr (code_lt_of_fst_lt hm12))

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
lemma Fmap_mem (e : ISeq n) (hA : Avoids5 0 2 1 2 2 e) (hB : Contains5 0 2 2 1 2 e) :
    Avoids5 0 2 2 1 2 (Fmap e) ∧ Contains5 0 2 1 2 2 (Fmap e) := by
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

lemma Gmap_mem (e : ISeq n) (hB : Avoids5 0 2 2 1 2 e) (hA : Contains5 0 2 1 2 2 e) :
    Avoids5 0 2 1 2 2 (Gmap e) ∧ Contains5 0 2 2 1 2 (Gmap e) := by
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
    {e : ISeq n // Avoids5 0 2 1 2 2 e ∧ Contains5 0 2 2 1 2 e} ≃
    {e : ISeq n // Avoids5 0 2 2 1 2 e ∧ Contains5 0 2 1 2 2 e} where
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

theorem Wilf5_02122_02212 (n : ℕ) :
    Fintype.card {e : ISeq n // Avoids5 0 2 1 2 2 e} = Fintype.card {e : ISeq n // Avoids5 0 2 2 1 2 e} := by
  classical
  have splitA := split_helper n (Avoids5 0 2 1 2 2) (Contains5 0 2 2 1 2)
  have splitB := split_helper n (Avoids5 0 2 2 1 2) (Contains5 0 2 1 2 2)
  have h : Fintype.card {e : ISeq n // Avoids5 0 2 1 2 2 e ∧ Contains5 0 2 2 1 2 e}
         = Fintype.card {e : ISeq n // Avoids5 0 2 2 1 2 e ∧ Contains5 0 2 1 2 2 e} :=
    Fintype.card_congr (WilfSummit.sdEquiv n)
  have hcomm : Fintype.card {e : ISeq n // Avoids5 0 2 1 2 2 e ∧ ¬ Contains5 0 2 2 1 2 e}
             = Fintype.card {e : ISeq n // Avoids5 0 2 2 1 2 e ∧ ¬ Contains5 0 2 1 2 2 e} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · rintro ⟨hA, hB⟩; exact ⟨hB, hA⟩
      · rintro ⟨hB, hA⟩; exact ⟨hA, hB⟩))
  rw [splitA, splitB, h, hcomm]

#print axioms Wilf5_02122_02212
