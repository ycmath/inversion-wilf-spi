/- Wilf_3012_3201: the patterns 3012 and 3201 are Wilf-equivalent on inversion sequences.
   Resolves the open case of Hong & Li, Electron. J. Combin. 29(4) (2022), #P4.37 (Conjecture 20).
   Lean 4.31.0 + Mathlib (tag v4.31.0). Verify:  lake env lean Wilf_3012_3201.lean
   Expected: compiles clean; #print axioms Wilf_3012_3201 = [propext, Classical.choice, Quot.sound]. -/
import Mathlib

-- WILF ROTATION: the min/max-triple greedy bijection for the ROTATION doubleton.
-- P=(3,0,1,2) ~ Q=(3,2,0,1).  The move is a 3-CYCLE of values at a triple (i1,i2,i3)
-- with a flank i0<i1 carrying the MAX value.  Forward rotL repairs a Q-occurrence
-- (c,a,b)->(a,b,c); backward rotR un-rotates a P-occurrence (a,b,c)->(c,a,b).
abbrev ISeq (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
def cmpN (x y : ℕ) : Ordering := if x < y then .lt else if x = y then .eq else .gt
def isoTo (s0 s1 s2 s3 w0 w1 w2 w3 : ℕ) : Bool :=
  (cmpN w0 w1 == cmpN s0 s1) && (cmpN w0 w2 == cmpN s0 s2) && (cmpN w0 w3 == cmpN s0 s3) &&
  (cmpN w1 w2 == cmpN s1 s2) && (cmpN w1 w3 == cmpN s1 s3) && (cmpN w2 w3 == cmpN s2 s3)
abbrev Contains (s0 s1 s2 s3 : ℕ) {n : ℕ} (e : ISeq n) : Prop :=
  ∃ i0 i1 i2 i3 : Fin n, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧
    isoTo s0 s1 s2 s3 (e i0).val (e i1).val (e i2).val (e i3).val = true
abbrev Avoids (s0 s1 s2 s3 : ℕ) {n : ℕ} (e : ISeq n) : Prop := ¬ Contains s0 s1 s2 s3 e

namespace WilfSummit
variable {n : ℕ}

-- ═══ cmpN characterizations ═══
lemma cmpN_lt_iff {x y : ℕ} : cmpN x y = .lt ↔ x < y := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

lemma cmpN_eq_iff {x y : ℕ} : cmpN x y = .eq ↔ x = y := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

lemma cmpN_gt_iff {x y : ℕ} : cmpN x y = .gt ↔ y < x := by
  unfold cmpN
  split_ifs with h1 h2 <;> simp <;> omega

/-- value-shape (Q=3201): iso ⟺ w2<w3 ∧ w3<w1 ∧ w1<w0. -/
lemma isoB_iff (w0 w1 w2 w3 : ℕ) :
    isoTo 3 2 0 1 w0 w1 w2 w3 = true ↔ w2 < w3 ∧ w3 < w1 ∧ w1 < w0 := by
  have e1 : cmpN 3 2 = .gt := by decide
  have e2 : cmpN 3 0 = .gt := by decide
  have e3 : cmpN 3 1 = .gt := by decide
  have e4 : cmpN 2 0 = .gt := by decide
  have e5 : cmpN 2 1 = .gt := by decide
  have e6 : cmpN 0 1 = .lt := by decide
  simp only [isoTo, e1, e2, e3, e4, e5, e6, Bool.and_eq_true, beq_iff_eq,
             cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

/-- value-shape (P=3012): iso ⟺ w1<w2 ∧ w2<w3 ∧ w3<w0. -/
lemma isoA_iff (w0 w1 w2 w3 : ℕ) :
    isoTo 3 0 1 2 w0 w1 w2 w3 = true ↔ w1 < w2 ∧ w2 < w3 ∧ w3 < w0 := by
  have e1 : cmpN 3 0 = .gt := by decide
  have e2 : cmpN 3 1 = .gt := by decide
  have e3 : cmpN 3 2 = .gt := by decide
  have e4 : cmpN 0 1 = .lt := by decide
  have e5 : cmpN 0 2 = .lt := by decide
  have e6 : cmpN 1 2 = .lt := by decide
  simp only [isoTo, e1, e2, e3, e4, e5, e6, Bool.and_eq_true, beq_iff_eq,
             cmpN_lt_iff, cmpN_eq_iff, cmpN_gt_iff]
  omega

-- ═══ occurrence triples (single flank i0<i1 carrying the max value) ═══
abbrev isBTail (e : ISeq n) (t : Fin n × Fin n × Fin n) : Prop :=
  ∃ i0 : Fin n, i0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    isoTo 3 2 0 1 (e i0).val (e t.1).val (e t.2.1).val (e t.2.2).val = true
abbrev isATail (e : ISeq n) (t : Fin n × Fin n × Fin n) : Prop :=
  ∃ i0 : Fin n, i0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    isoTo 3 0 1 2 (e i0).val (e t.1).val (e t.2.1).val (e t.2.2).val = true

def Bpairs (e : ISeq n) : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter (isBTail e)
def Apairs (e : ISeq n) : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter (isATail e)

/-- lex code of a triple. -/
def code (t : Fin n × Fin n × Fin n) : ℕ := (t.1.val * n + t.2.1.val) * n + t.2.2.val

lemma code_mod (r : Fin n × Fin n × Fin n) : code r % n = r.2.2.val := by
  have hc : code r = n * (r.1.val * n + r.2.1.val) + r.2.2.val := by
    rw [code, Nat.mul_comm (r.1.val * n + r.2.1.val) n]
  rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2.2.isLt]

lemma code_div (r : Fin n × Fin n × Fin n) : code r / n = r.1.val * n + r.2.1.val := by
  have hn : 0 < n := r.1.pos
  have hc : code r = n * (r.1.val * n + r.2.1.val) + r.2.2.val := by
    rw [code, Nat.mul_comm (r.1.val * n + r.2.1.val) n]
  rw [hc, Nat.mul_add_div hn, Nat.div_eq_of_lt r.2.2.isLt, Nat.add_zero]

lemma code_div_div (r : Fin n × Fin n × Fin n) : code r / n / n = r.1.val := by
  have hn : 0 < n := r.1.pos
  rw [code_div]
  have hc : r.1.val * n + r.2.1.val = n * r.1.val + r.2.1.val := by rw [Nat.mul_comm]
  rw [hc, Nat.mul_add_div hn, Nat.div_eq_of_lt r.2.1.isLt, Nat.add_zero]

lemma code_div_mod (r : Fin n × Fin n × Fin n) : code r / n % n = r.2.1.val := by
  rw [code_div]
  have hc : r.1.val * n + r.2.1.val = n * r.1.val + r.2.1.val := by rw [Nat.mul_comm]
  rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2.1.isLt]

lemma code_inj {t s : Fin n × Fin n × Fin n} (h : code t = code s) : t = s := by
  have h1 : t.1.val = s.1.val := by rw [← code_div_div t, ← code_div_div s, h]
  have h2 : t.2.1.val = s.2.1.val := by rw [← code_div_mod t, ← code_div_mod s, h]
  have h3 : t.2.2.val = s.2.2.val := by rw [← code_mod t, ← code_mod s, h]
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

-- ═══ the two rotations (forward rotL, backward rotR) ═══
abbrev rotOKF (e : ISeq n) (t : Fin n × Fin n × Fin n) : Prop :=
  (e t.2.1).val ≤ t.1.val ∧ (e t.2.2).val ≤ t.2.1.val ∧ (e t.1).val ≤ t.2.2.val
abbrev rotOKG (e : ISeq n) (t : Fin n × Fin n × Fin n) : Prop :=
  (e t.2.2).val ≤ t.1.val ∧ (e t.1).val ≤ t.2.1.val ∧ (e t.2.1).val ≤ t.2.2.val

def rotL (e : ISeq n) (t : Fin n × Fin n × Fin n) : ISeq n :=
  if h : rotOKF e t then
    fun i =>
      if h1 : i = t.1 then ⟨(e t.2.1).val, by rw [h1]; exact Nat.lt_succ_of_le h.1⟩
      else if h2 : i = t.2.1 then ⟨(e t.2.2).val, by rw [h2]; exact Nat.lt_succ_of_le h.2.1⟩
      else if h3 : i = t.2.2 then ⟨(e t.1).val, by rw [h3]; exact Nat.lt_succ_of_le h.2.2⟩
      else e i
  else e

def rotR (e : ISeq n) (t : Fin n × Fin n × Fin n) : ISeq n :=
  if h : rotOKG e t then
    fun i =>
      if h1 : i = t.1 then ⟨(e t.2.2).val, by rw [h1]; exact Nat.lt_succ_of_le h.1⟩
      else if h2 : i = t.2.1 then ⟨(e t.1).val, by rw [h2]; exact Nat.lt_succ_of_le h.2.1⟩
      else if h3 : i = t.2.2 then ⟨(e t.2.1).val, by rw [h3]; exact Nat.lt_succ_of_le h.2.2⟩
      else e i
  else e

lemma rotL_apply {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t) (i : Fin n) :
    (rotL e t i).val =
      if i = t.1 then (e t.2.1).val
      else if i = t.2.1 then (e t.2.2).val
      else if i = t.2.2 then (e t.1).val else (e i).val := by
  simp only [rotL, dif_pos h]; split_ifs <;> rfl

lemma rotR_apply {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t) (i : Fin n) :
    (rotR e t i).val =
      if i = t.1 then (e t.2.2).val
      else if i = t.2.1 then (e t.1).val
      else if i = t.2.2 then (e t.2.1).val else (e i).val := by
  simp only [rotR, dif_pos h]; split_ifs <;> rfl

lemma rotL_v1 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t) :
    (rotL e t t.1).val = (e t.2.1).val := by rw [rotL_apply h, if_pos rfl]
lemma rotL_v2 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t) (h12 : t.1 ≠ t.2.1) :
    (rotL e t t.2.1).val = (e t.2.2).val := by rw [rotL_apply h, if_neg (Ne.symm h12), if_pos rfl]
lemma rotL_v3 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t)
    (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    (rotL e t t.2.2).val = (e t.1).val := by
  rw [rotL_apply h, if_neg (Ne.symm h13), if_neg (Ne.symm h23), if_pos rfl]
lemma rotL_vo {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t) {j : Fin n}
    (h1 : j ≠ t.1) (h2 : j ≠ t.2.1) (h3 : j ≠ t.2.2) :
    (rotL e t j).val = (e j).val := by rw [rotL_apply h, if_neg h1, if_neg h2, if_neg h3]

lemma rotR_v1 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t) :
    (rotR e t t.1).val = (e t.2.2).val := by rw [rotR_apply h, if_pos rfl]
lemma rotR_v2 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t) (h12 : t.1 ≠ t.2.1) :
    (rotR e t t.2.1).val = (e t.1).val := by rw [rotR_apply h, if_neg (Ne.symm h12), if_pos rfl]
lemma rotR_v3 {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t)
    (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    (rotR e t t.2.2).val = (e t.2.1).val := by
  rw [rotR_apply h, if_neg (Ne.symm h13), if_neg (Ne.symm h23), if_pos rfl]
lemma rotR_vo {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t) {j : Fin n}
    (h1 : j ≠ t.1) (h2 : j ≠ t.2.1) (h3 : j ≠ t.2.2) :
    (rotR e t j).val = (e j).val := by rw [rotR_apply h, if_neg h1, if_neg h2, if_neg h3]

lemma rotOKF_of_Btail {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : isBTail e t) : rotOKF e t := by
  obtain ⟨i0, h01, h12, h23, hiso⟩ := h
  rw [isoB_iff] at hiso
  obtain ⟨hw23, hw31, hw10⟩ := hiso
  have b0 : (e i0).val ≤ i0.val := Nat.lt_succ_iff.mp (e i0).isLt
  have h01v : i0.val < t.1.val := h01
  have h12v : t.1.val < t.2.1.val := h12
  have h23v : t.2.1.val < t.2.2.val := h23
  exact ⟨by omega, by omega, by omega⟩

lemma rotOKG_of_Atail {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : isATail e t) : rotOKG e t := by
  obtain ⟨i0, h01, h12, h23, hiso⟩ := h
  rw [isoA_iff] at hiso
  obtain ⟨hw12, hw23, hw30⟩ := hiso
  have b0 : (e i0).val ≤ i0.val := Nat.lt_succ_iff.mp (e i0).isLt
  have h01v : i0.val < t.1.val := h01
  have h12v : t.1.val < t.2.1.val := h12
  have h23v : t.2.1.val < t.2.2.val := h23
  exact ⟨by omega, by omega, by omega⟩

lemma rotR_rotL {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKF e t)
    (h' : rotOKG (rotL e t) t) (h12 : t.1 ≠ t.2.1) (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    rotR (rotL e t) t = e := by
  funext i; apply Fin.ext; rw [rotR_apply h']
  by_cases c1 : i = t.1
  · subst c1; rw [if_pos rfl, rotL_v3 h h13 h23]
  · rw [if_neg c1]
    by_cases c2 : i = t.2.1
    · subst c2; rw [if_pos rfl, rotL_v1 h]
    · rw [if_neg c2]
      by_cases c3 : i = t.2.2
      · subst c3; rw [if_pos rfl, rotL_v2 h h12]
      · rw [if_neg c3, rotL_vo h c1 c2 c3]

lemma rotL_rotR {e : ISeq n} {t : Fin n × Fin n × Fin n} (h : rotOKG e t)
    (h' : rotOKF (rotR e t) t) (h12 : t.1 ≠ t.2.1) (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    rotL (rotR e t) t = e := by
  funext i; apply Fin.ext; rw [rotL_apply h']
  by_cases c1 : i = t.1
  · subst c1; rw [if_pos rfl, rotR_v2 h h12]
  · rw [if_neg c1]
    by_cases c2 : i = t.2.1
    · subst c2; rw [if_pos rfl, rotR_v3 h h13 h23]
    · rw [if_neg c2]
      by_cases c3 : i = t.2.2
      · subst c3; rw [if_pos rfl, rotR_v1 h]
      · rw [if_neg c3, rotR_vo h c1 c2 c3]

-- ═══ selectors: selBF = lex-MIN Q-triple, selGA = lex-MAX P-triple ═══
def selBF (e : ISeq n) (h : (Bpairs e).Nonempty) : Fin n × Fin n × Fin n :=
  (⟨((Bpairs e).image code).min' (h.image code) / n / n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
      have hh : ((Bpairs e).image code).min' (h.image code) / n / n = q.1.val := by
        rw [← hq]; exact code_div_div q
      rw [hh]; exact q.1.isLt⟩,
   ⟨((Bpairs e).image code).min' (h.image code) / n % n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
      have hh : ((Bpairs e).image code).min' (h.image code) / n % n = q.2.1.val := by
        rw [← hq]; exact code_div_mod q
      rw [hh]; exact q.2.1.isLt⟩,
   ⟨((Bpairs e).image code).min' (h.image code) % n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
      have hh : ((Bpairs e).image code).min' (h.image code) % n = q.2.2.val := by
        rw [← hq]; exact code_mod q
      rw [hh]; exact q.2.2.isLt⟩)

def selGA (e : ISeq n) (h : (Apairs e).Nonempty) : Fin n × Fin n × Fin n :=
  (⟨((Apairs e).image code).max' (h.image code) / n / n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
      have hh : ((Apairs e).image code).max' (h.image code) / n / n = q.1.val := by
        rw [← hq]; exact code_div_div q
      rw [hh]; exact q.1.isLt⟩,
   ⟨((Apairs e).image code).max' (h.image code) / n % n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
      have hh : ((Apairs e).image code).max' (h.image code) / n % n = q.2.1.val := by
        rw [← hq]; exact code_div_mod q
      rw [hh]; exact q.2.1.isLt⟩,
   ⟨((Apairs e).image code).max' (h.image code) % n, by
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
      have hh : ((Apairs e).image code).max' (h.image code) % n = q.2.2.val := by
        rw [← hq]; exact code_mod q
      rw [hh]; exact q.2.2.isLt⟩)

lemma selBF_code (e : ISeq n) (h : (Bpairs e).Nonempty) :
    code (selBF e h) = ((Bpairs e).image code).min' (h.image code) := by
  obtain ⟨q, hqmem, hq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
  have k1 : (selBF e h).1.val = q.1.val := by
    show ((Bpairs e).image code).min' (h.image code) / n / n = q.1.val
    rw [← hq]; exact code_div_div q
  have k2 : (selBF e h).2.1.val = q.2.1.val := by
    show ((Bpairs e).image code).min' (h.image code) / n % n = q.2.1.val
    rw [← hq]; exact code_div_mod q
  have k3 : (selBF e h).2.2.val = q.2.2.val := by
    show ((Bpairs e).image code).min' (h.image code) % n = q.2.2.val
    rw [← hq]; exact code_mod q
  have hcode : code (selBF e h) = code q := by unfold code; rw [k1, k2, k3]
  rw [hcode, hq]

lemma selGA_code (e : ISeq n) (h : (Apairs e).Nonempty) :
    code (selGA e h) = ((Apairs e).image code).max' (h.image code) := by
  obtain ⟨q, hqmem, hq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
  have k1 : (selGA e h).1.val = q.1.val := by
    show ((Apairs e).image code).max' (h.image code) / n / n = q.1.val
    rw [← hq]; exact code_div_div q
  have k2 : (selGA e h).2.1.val = q.2.1.val := by
    show ((Apairs e).image code).max' (h.image code) / n % n = q.2.1.val
    rw [← hq]; exact code_div_mod q
  have k3 : (selGA e h).2.2.val = q.2.2.val := by
    show ((Apairs e).image code).max' (h.image code) % n = q.2.2.val
    rw [← hq]; exact code_mod q
  have hcode : code (selGA e h) = code q := by unfold code; rw [k1, k2, k3]
  rw [hcode, hq]

lemma selBF_spec (e : ISeq n) (h : (Bpairs e).Nonempty) :
    selBF e h ∈ Bpairs e ∧ ∀ q ∈ Bpairs e, code (selBF e h) ≤ code q := by
  obtain ⟨q, hq, hcode⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image code))
  have hc := selBF_code e h
  constructor
  · have heq : selBF e h = q := code_inj (by rw [hc, hcode])
    rwa [heq]
  · intro r hr; rw [hc]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem code hr)

lemma selGA_spec (e : ISeq n) (h : (Apairs e).Nonempty) :
    selGA e h ∈ Apairs e ∧ ∀ q ∈ Apairs e, code q ≤ code (selGA e h) := by
  obtain ⟨q, hq, hcode⟩ := Finset.mem_image.mp (Finset.max'_mem _ (h.image code))
  have hc := selGA_code e h
  constructor
  · have heq : selGA e h = q := code_inj (by rw [hc, hcode])
    rwa [heq]
  · intro r hr; rw [hc]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem code hr)

def stepF (e : ISeq n) : ISeq n :=
  if h : (Bpairs e).Nonempty then rotL e (selBF e h) else e
def stepG (e : ISeq n) : ISeq n :=
  if h : (Apairs e).Nonempty then rotR e (selGA e h) else e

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

-- ═══ measure base + monotonicity ═══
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

lemma mval_split3 (e : ISeq n) {t : Fin n × Fin n × Fin n}
    (h12 : t.1 ≠ t.2.1) (h13 : t.1 ≠ t.2.2) (h23 : t.2.1 ≠ t.2.2) :
    Mval e = t.1.val * (e t.1).val + t.2.1.val * (e t.2.1).val + t.2.2.val * (e t.2.2).val +
      Finset.sum (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
        (fun i => i.val * (e i).val) := by
  have m2 : t.2.1 ∈ Finset.univ.erase t.1 :=
    Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
  have m3 : t.2.2 ∈ (Finset.univ.erase t.1).erase t.2.1 :=
    Finset.mem_erase.mpr ⟨Ne.symm h23, Finset.mem_erase.mpr ⟨Ne.symm h13, Finset.mem_univ _⟩⟩
  rw [Mval, ← Finset.add_sum_erase _ _ (Finset.mem_univ t.1),
      ← Finset.add_sum_erase _ _ m2, ← Finset.add_sum_erase _ _ m3]
  ring

lemma sum_erase3_rotL {e : ISeq n} {t : Fin n × Fin n × Fin n} (hok : rotOKF e t) :
    Finset.sum (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
      (fun i => i.val * (rotL e t i).val)
    = Finset.sum (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
      (fun i => i.val * (e i).val) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_erase] at hi; obtain ⟨h3, hi⟩ := hi
  rw [Finset.mem_erase] at hi; obtain ⟨h2, hi⟩ := hi
  rw [Finset.mem_erase] at hi; obtain ⟨h1, -⟩ := hi
  rw [rotL_vo hok h1 h2 h3]

lemma sum_erase3_rotR {e : ISeq n} {t : Fin n × Fin n × Fin n} (hok : rotOKG e t) :
    Finset.sum (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
      (fun i => i.val * (rotR e t i).val)
    = Finset.sum (((Finset.univ.erase t.1).erase t.2.1).erase t.2.2)
      (fun i => i.val * (e i).val) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_erase] at hi; obtain ⟨h3, hi⟩ := hi
  rw [Finset.mem_erase] at hi; obtain ⟨h2, hi⟩ := hi
  rw [Finset.mem_erase] at hi; obtain ⟨h1, -⟩ := hi
  rw [rotR_vo hok h1 h2 h3]

/-- 3-slot rearrangement: p1<p2<p3, a<b<c ⟹ p1*c+p2*a+p3*b < p1*a+p2*b+p3*c. -/
lemma rearrange3 {p1 p2 p3 a b c : ℕ} (hp12 : p1 < p2) (hp23 : p2 < p3)
    (hab : a < b) (hbc : b < c) :
    p1 * c + p2 * a + p3 * b < p1 * a + p2 * b + p3 * c := by
  zify
  have h1 : (0 : ℤ) < (c - a) * (p2 - p1) := by
    apply mul_pos <;> [linarith; linarith]
  have h2 : (0 : ℤ) < (c - b) * (p3 - p2) := by
    apply mul_pos <;> [linarith; linarith]
  nlinarith [h1, h2]

lemma mval_rotL_gt {e : ISeq n} {t : Fin n × Fin n × Fin n} (hok : rotOKF e t)
    (h12 : t.1 < t.2.1) (h23 : t.2.1 < t.2.2)
    (hab : (e t.2.1).val < (e t.2.2).val) (hbc : (e t.2.2).val < (e t.1).val) :
    Mval e < Mval (rotL e t) := by
  have n12 : t.1 ≠ t.2.1 := Fin.ne_of_lt h12
  have n13 : t.1 ≠ t.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have n23 : t.2.1 ≠ t.2.2 := Fin.ne_of_lt h23
  have a1 : (rotL e t t.1).val = (e t.2.1).val := rotL_v1 hok
  have a2 : (rotL e t t.2.1).val = (e t.2.2).val := rotL_v2 hok n12
  have a3 : (rotL e t t.2.2).val = (e t.1).val := rotL_v3 hok n13 n23
  rw [mval_split3 e n12 n13 n23, mval_split3 (rotL e t) n12 n13 n23,
      a1, a2, a3, sum_erase3_rotL hok]
  have hr := rearrange3 (p1 := t.1.val) (p2 := t.2.1.val) (p3 := t.2.2.val)
    (a := (e t.2.1).val) (b := (e t.2.2).val) (c := (e t.1).val)
    (Fin.lt_def.mp h12) (Fin.lt_def.mp h23) hab hbc
  omega

lemma mval_rotR_lt {e : ISeq n} {t : Fin n × Fin n × Fin n} (hok : rotOKG e t)
    (h12 : t.1 < t.2.1) (h23 : t.2.1 < t.2.2)
    (hab : (e t.1).val < (e t.2.1).val) (hbc : (e t.2.1).val < (e t.2.2).val) :
    Mval (rotR e t) < Mval e := by
  have n12 : t.1 ≠ t.2.1 := Fin.ne_of_lt h12
  have n13 : t.1 ≠ t.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have n23 : t.2.1 ≠ t.2.2 := Fin.ne_of_lt h23
  have a1 : (rotR e t t.1).val = (e t.2.2).val := rotR_v1 hok
  have a2 : (rotR e t t.2.1).val = (e t.1).val := rotR_v2 hok n12
  have a3 : (rotR e t t.2.2).val = (e t.2.1).val := rotR_v3 hok n13 n23
  rw [mval_split3 (rotR e t) n12 n13 n23, mval_split3 e n12 n13 n23,
      a1, a2, a3, sum_erase3_rotR hok]
  have hr := rearrange3 (p1 := t.1.val) (p2 := t.2.1.val) (p3 := t.2.2.val)
    (a := (e t.1).val) (b := (e t.2.1).val) (c := (e t.2.2).val)
    (Fin.lt_def.mp h12) (Fin.lt_def.mp h23) hab hbc
  omega

lemma stepF_mval {e : ISeq n} (h : (Bpairs e).Nonempty) : Mval e < Mval (stepF e) := by
  rw [stepF, dif_pos h]
  have hmem := (selBF_spec e h).1
  rw [Bpairs, Finset.mem_filter] at hmem
  have htail := hmem.2
  have hok := rotOKF_of_Btail htail
  obtain ⟨i0, h01, h12, h23, hiso⟩ := htail
  rw [isoB_iff] at hiso
  exact mval_rotL_gt hok h12 h23 hiso.1 hiso.2.1

lemma stepG_mval {e : ISeq n} (h : (Apairs e).Nonempty) : Mval (stepG e) < Mval e := by
  rw [stepG, dif_pos h]
  have hmem := (selGA_spec e h).1
  rw [Apairs, Finset.mem_filter] at hmem
  have htail := hmem.2
  have hok := rotOKG_of_Atail htail
  obtain ⟨i0, h01, h12, h23, hiso⟩ := htail
  rw [isoA_iff] at hiso
  exact mval_rotR_lt hok h12 h23 hiso.1 hiso.2.1

-- ═══ stabilization helpers ═══
lemma iterF_of_bfree {e : ISeq n} (h : Bpairs e = ∅) : ∀ k, iterF k e = e := by
  intro k
  cases k with
  | zero => rfl
  | succ k => rw [iterF, if_neg (by rw [h]; exact Finset.not_nonempty_empty)]

lemma iterG_of_afree {e : ISeq n} (h : Apairs e = ∅) : ∀ k, iterG k e = e := by
  intro k
  cases k with
  | zero => rfl
  | succ k => rw [iterG, if_neg (by rw [h]; exact Finset.not_nonempty_empty)]

lemma iterF_succ_of_nonempty {e : ISeq n} (h : (Bpairs e).Nonempty) (k : ℕ) :
    iterF (k+1) e = iterF k (stepF e) := by rw [iterF, if_pos h]
lemma iterG_succ_of_nonempty {e : ISeq n} (h : (Apairs e).Nonempty) (k : ℕ) :
    iterG (k+1) e = iterG k (stepG e) := by rw [iterG, if_pos h]

lemma iterF_bfree_of_ge {k : ℕ} : ∀ {e : ISeq n}, fuel n ≤ Mval e + k →
    Bpairs (iterF k e) = ∅ := by
  induction k with
  | zero => intro e hk; exact absurd (mval_lt_fuel e) (by omega)
  | succ k ih =>
      intro e hk
      by_cases h : (Bpairs e).Nonempty
      · rw [iterF_succ_of_nonempty h]; exact ih (by have := stepF_mval h; omega)
      · rw [iterF, if_neg h]; exact Finset.not_nonempty_iff_eq_empty.mp h

lemma iterG_afree_of_lt {k : ℕ} : ∀ {e : ISeq n}, Mval e < k → Apairs (iterG k e) = ∅ := by
  induction k with
  | zero => intro e hk; omega
  | succ k ih =>
      intro e hk
      by_cases h : (Apairs e).Nonempty
      · rw [iterG_succ_of_nonempty h]; exact ih (by have := stepG_mval h; omega)
      · rw [iterG, if_neg h]; exact Finset.not_nonempty_iff_eq_empty.mp h

lemma Fmap_bfree (e : ISeq n) : Bpairs (Fmap e) = ∅ := iterF_bfree_of_ge (by omega)
lemma Gmap_afree (e : ISeq n) : Apairs (Gmap e) = ∅ := iterG_afree_of_lt (mval_lt_fuel e)

lemma bpairs_nonempty_iff (e : ISeq n) : (Bpairs e).Nonempty ↔ Contains 3 2 0 1 e := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Bpairs, Finset.mem_filter] at ht
    obtain ⟨-, i0, h01, h12, h23, hiso⟩ := ht
    exact ⟨i0, t.1, t.2.1, t.2.2, h01, h12, h23, hiso⟩
  · rintro ⟨i0, i1, i2, i3, h01, h12, h23, hiso⟩
    exact ⟨(i1, i2, i3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i0, h01, h12, h23, hiso⟩⟩

lemma apairs_nonempty_iff (e : ISeq n) : (Apairs e).Nonempty ↔ Contains 3 0 1 2 e := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Apairs, Finset.mem_filter] at ht
    obtain ⟨-, i0, h01, h12, h23, hiso⟩ := ht
    exact ⟨i0, t.1, t.2.1, t.2.2, h01, h12, h23, hiso⟩
  · rintro ⟨i0, i1, i2, i3, h01, h12, h23, hiso⟩
    exact ⟨(i1, i2, i3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i0, h01, h12, h23, hiso⟩⟩

-- ═══ code order + occurrence builders (surgeon helpers) ═══
lemma fst_le_of_code_le {t s : Fin n × Fin n × Fin n} (h : code t ≤ code s) :
    t.1.val ≤ s.1.val := by
  have h2 : code t / n / n ≤ code s / n / n :=
    Nat.div_le_div_right (Nat.div_le_div_right h)
  rwa [code_div_div, code_div_div] at h2

lemma snd_le_of_code_le {t s : Fin n × Fin n × Fin n} (h1 : t.1 = s.1)
    (h : code t ≤ code s) : t.2.1.val ≤ s.2.1.val := by
  have h2 : code t / n ≤ code s / n := Nat.div_le_div_right h
  rw [code_div, code_div, h1] at h2
  exact Nat.le_of_add_le_add_left h2

lemma thd_le_of_code_le {t s : Fin n × Fin n × Fin n} (h1 : t.1 = s.1)
    (h2 : t.2.1 = s.2.1) (h : code t ≤ code s) : t.2.2.val ≤ s.2.2.val := by
  have h3 : (t.1.val * n + t.2.1.val) * n + t.2.2.val
      ≤ (s.1.val * n + s.2.1.val) * n + s.2.2.val := h
  rw [h1, h2] at h3
  exact Nat.le_of_add_le_add_left h3

lemma code_lt_fst {t s : Fin n × Fin n × Fin n} (h : t.1.val < s.1.val) :
    code t < code s := by
  rcases Nat.lt_or_ge (code t) (code s) with h' | h'
  · exact h'
  · exact absurd (fst_le_of_code_le h') (by omega)

lemma code_lt_snd {t s : Fin n × Fin n × Fin n} (h1 : t.1 = s.1)
    (h2 : t.2.1.val < s.2.1.val) : code t < code s := by
  rcases Nat.lt_or_ge (code t) (code s) with h' | h'
  · exact h'
  · exact absurd (snd_le_of_code_le h1.symm h') (by omega)

lemma code_lt_thd {t s : Fin n × Fin n × Fin n} (h1 : t.1 = s.1)
    (h2 : t.2.1 = s.2.1) (h3 : t.2.2.val < s.2.2.val) : code t < code s := by
  rcases Nat.lt_or_ge (code t) (code s) with h' | h'
  · exact h'
  · exact absurd (thd_le_of_code_le h1.symm h2.symm h') (by omega)

lemma mk_Btail (e : ISeq n) {f x y z : Fin n} (hfx : f < x) (hxy : x < y) (hyz : y < z)
    (v1 : (e y).val < (e z).val) (v2 : (e z).val < (e x).val)
    (v3 : (e x).val < (e f).val) : (x, y, z) ∈ Bpairs e := by
  rw [Bpairs, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, f, hfx, hxy, hyz, (isoB_iff _ _ _ _).mpr ⟨v1, v2, v3⟩⟩

lemma mk_Atail (e : ISeq n) {f x y z : Fin n} (hfx : f < x) (hxy : x < y) (hyz : y < z)
    (v1 : (e x).val < (e y).val) (v2 : (e y).val < (e z).val)
    (v3 : (e z).val < (e f).val) : (x, y, z) ∈ Apairs e := by
  rw [Apairs, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, f, hfx, hxy, hyz, (isoA_iff _ _ _ _).mpr ⟨v1, v2, v3⟩⟩

-- ═══ THE INVARIANT + CRUX (case-bash pending) ═══
def INV (e : ISeq n) : Prop := ∀ p ∈ Apairs e, ∀ q ∈ Bpairs e, code p < code q

section CruxStages
variable {e : ISeq n} {m : Fin n × Fin n × Fin n} {i0 : Fin n}

lemma crux_stage2 (h01 : i0 < m.1) (h12 : m.1 < m.2.1) (h23 : m.2.1 < m.2.2)
    (hab : (e m.2.1).val < (e m.2.2).val) (hbc : (e m.2.2).val < (e m.1).val)
    (hcd : (e m.1).val < (e i0).val) (hok : rotOKF e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q)
    (hINVm : ∀ p ∈ Apairs e, code p < code m) :
    ∀ p ∈ Apairs (rotL e m), code p ≤ code m := by
  intro p hp
  rw [Apairs, Finset.mem_filter] at hp
  obtain ⟨-, j0, hj1, hp12, hp23, hiso⟩ := hp
  rw [isoA_iff] at hiso
  obtain ⟨u1, u2, u3⟩ := hiso
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have H01 : i0.val < m.1.val := h01
  have H12 : m.1.val < m.2.1.val := h12
  have H23 : m.2.1.val < m.2.2.val := h23
  have Hj : j0.val < p.1.val := hj1
  have Hp12 : p.1.val < p.2.1.val := hp12
  have Hp23 : p.2.1.val < p.2.2.val := hp23
  rcases Nat.lt_trichotomy p.1.val m.1.val with hc | hc | hc
  · exact le_of_lt (code_lt_fst hc)
  · -- p.1 = m.1 : slot value a
    have hp1 : p.1 = m.1 := Fin.ext hc
    have hv1 : (rotL e m p.1).val = (e m.2.1).val := by rw [hp1]; exact rotL_v1 hok
    rw [hv1] at u1
    rcases Nat.lt_trichotomy p.2.1.val m.2.1.val with hc2 | hc2 | hc2
    · exact le_of_lt (code_lt_snd hp1 hc2)
    · have hp2 : p.2.1 = m.2.1 := Fin.ext hc2
      have hv2 : (rotL e m p.2.1).val = (e m.2.2).val := by
        rw [hp2]; exact rotL_v2 hok hn12
      rw [hv2] at u2
      rcases Nat.lt_trichotomy p.2.2.val m.2.2.val with hc3 | hc3 | hc3
      · exact le_of_lt (code_lt_thd hp1 hp2 hc3)
      · exact le_of_eq (congrArg code (Prod.ext hp1 (Prod.ext hp2 (Fin.ext hc3))))
      · -- p.2.2 above m.2.2 : A-occurrence (m.2.1, m.2.2, p.2.2) of e, flank j0
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0a hj0b hj0c
        rw [hv0] at u3
        have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
        have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
        have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
          hf h23 hz hab u2 u3
        exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst (by omega))))
    · -- p.2.1 above m.2.1
      by_cases hp2C : p.2.1 = m.2.2
      · have hv2 : (rotL e m p.2.1).val = (e m.1).val := by
          rw [hp2C]; exact rotL_v3 hok hn13 hn23
        rw [hv2] at u2
        have Hp2m : p.2.1.val = m.2.2.val := by rw [hp2C]
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0a hj0b hj0c
        rw [hv0] at u3
        have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
        have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
        have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
          hf h23 hz hab (by omega) u3
        exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst (by omega))))
      · have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp2B : p.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotL e m p.2.1).val = (e p.2.1).val := rotL_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        by_cases hp3C : p.2.2 = m.2.2
        · rw [hp3C, rotL_v3 hok hn13 hn23] at u2
          have Hp3m : p.2.2.val = m.2.2.val := by rw [hp3C]
          have hz : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.1)
            h01 h12 hz u1 u2 hcd
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_thd rfl rfl (show p.2.1.val < m.2.2.val by omega)))
        · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hp3B : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3A hp3B hp3C
          rw [hv3] at u2 u3
          have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
          have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0a hj0b hj0c
          rw [hv0] at u3
          have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hy : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := p.2.1) (z := p.2.2)
            hf hy hp23 u1 u2 u3
          exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst (by omega))))
  · -- p.1 above m.1 : impossible
    by_cases hp1B : p.1 = m.2.1
    · have hv1 : (rotL e m p.1).val = (e m.2.2).val := by
        rw [hp1B]; exact rotL_v2 hok hn12
      rw [hv1] at u1
      have Hp1m : p.1.val = m.2.1.val := by rw [hp1B]
      by_cases hp2C : p.2.1 = m.2.2
      · have hv2 : (rotL e m p.2.1).val = (e m.1).val := by
          rw [hp2C]; exact rotL_v3 hok hn13 hn23
        rw [hv2] at u1 u2
        have Hp2m : p.2.1.val = m.2.2.val := by rw [hp2C]
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        by_cases hj0A : j0 = m.1
        · rw [hj0A, rotL_v1 hok] at u3
          omega
        · have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
          have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0A hj0b hj0c
          rw [hv0] at u3
          have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
            hf h23 hz hab (by omega) u3
          exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst (by omega))))
      · have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp2B : p.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotL e m p.2.1).val = (e p.2.1).val := rotL_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        by_cases hp3C : p.2.2 = m.2.2
        · rw [hp3C, rotL_v3 hok hn13 hn23] at u2
          have Hp3m : p.2.2.val = m.2.2.val := by rw [hp3C]
          have hz : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.1)
            h01 h12 hz (by omega) u2 hcd
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_thd rfl rfl (show p.2.1.val < m.2.2.val by omega)))
        · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hp3B : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3A hp3B hp3C
          rw [hv3] at u2 u3
          by_cases hj0A : j0 = m.1
          · rw [hj0A, rotL_v1 hok] at u3
            omega
          · have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
            have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0A hj0b hj0c
            rw [hv0] at u3
            have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
            have hy : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := p.2.1) (z := p.2.2)
              hf hy hp23 (by omega) u2 u3
            exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst (by omega))))
    · by_cases hp1C : p.1 = m.2.2
      · have hv1 : (rotL e m p.1).val = (e m.1).val := by
          rw [hp1C]; exact rotL_v3 hok hn13 hn23
        rw [hv1] at u1
        have Hp1m : p.1.val = m.2.2.val := by rw [hp1C]
        have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp2B : p.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp2C : p.2.1 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotL e m p.2.1).val = (e p.2.1).val := rotL_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        by_cases hj0A : j0 = m.1
        · rw [hj0A, rotL_v1 hok] at u3
          omega
        · by_cases hj0B : j0 = m.2.1
          · rw [hj0B, rotL_v2 hok hn12] at u3
            omega
          · have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0A hj0B hj0c
            rw [hv0] at u3
            have hf : j0 < m.2.2 := Fin.lt_def.mpr (by omega)
            have hy : m.2.2 < p.2.1 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := j0) (x := m.2.2) (y := p.2.1) (z := p.2.2)
              hf hy hp23 (by omega) u2 u3
            exact absurd (hINVm _ hmem)
              (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < m.2.2.val by omega))))
      · -- p.1 unrotated above m.1
        have hp1A : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hv1 : (rotL e m p.1).val = (e p.1).val := rotL_vo hok hp1A hp1B hp1C
        rw [hv1] at u1
        by_cases hp2B : p.2.1 = m.2.1
        · -- p.1 sits between m.1 and m.2.1
          have hv2 : (rotL e m p.2.1).val = (e m.2.2).val := by
            rw [hp2B]; exact rotL_v2 hok hn12
          rw [hv2] at u1
          have Hp2m : p.2.1.val = m.2.1.val := by rw [hp2B]
          have hx : m.1 < p.1 := Fin.lt_def.mpr hc
          have hz : p.1 < m.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := i0) (x := m.1) (y := p.1) (z := m.2.2)
            h01 hx hz u1 hbc hcd
          exact absurd (hmin _ hmem)
            (Nat.not_le.mpr (code_lt_snd rfl (show p.1.val < m.2.1.val by omega)))
        · by_cases hp2C : p.2.1 = m.2.2
          · have hv2 : (rotL e m p.2.1).val = (e m.1).val := by
              rw [hp2C]; exact rotL_v3 hok hn13 hn23
            rw [hv2] at u1 u2
            have Hp2m : p.2.1.val = m.2.2.val := by rw [hp2C]
            have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
            have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3a hp3b hp3c
            rw [hv3] at u2 u3
            by_cases hj0A : j0 = m.1
            · rw [hj0A, rotL_v1 hok] at u3
              omega
            · by_cases hj0B : j0 = m.2.1
              · rw [hj0B, rotL_v2 hok hn12] at u3
                omega
              · have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
                have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0A hj0B hj0c
                rw [hv0] at u3
                rcases Nat.lt_trichotomy p.1.val m.2.1.val with hcc | hcc | hcc
                · have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
                  have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
                  have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
                    hf h23 hz hab (by omega) u3
                  exact absurd (hINVm _ hmem)
                    (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < m.2.1.val from H12))))
                · exact absurd (Fin.ext hcc) hp1B
                · rcases Nat.lt_or_ge (e p.1).val (e m.2.2).val with hv | hv
                  · have hy : p.1 < m.2.2 := Fin.lt_def.mpr (by omega)
                    have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
                    have hmem := mk_Atail e (f := j0) (x := p.1) (y := m.2.2) (z := p.2.2)
                      hj1 hy hz hv (by omega) u3
                    exact absurd (hINVm _ hmem)
                      (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))
                  · have hz : m.2.1 < p.1 := Fin.lt_def.mpr (by omega)
                    have hmem := mk_Btail e (f := i0) (x := m.1) (y := m.2.1) (z := p.1)
                      h01 h12 hz (by omega) u1 hcd
                    exact absurd (hmin _ hmem)
                      (Nat.not_le.mpr (code_lt_thd rfl rfl (show p.1.val < m.2.2.val by omega)))
          · -- p.2.1 unrotated as well
            have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hv2 : (rotL e m p.2.1).val = (e p.2.1).val := rotL_vo hok hp2A hp2B hp2C
            rw [hv2] at u1 u2
            by_cases hp3B : p.2.2 = m.2.1
            · rw [hp3B, rotL_v2 hok hn12] at u2
              have Hp3m : p.2.2.val = m.2.1.val := by rw [hp3B]
              have hx : m.1 < p.1 := Fin.lt_def.mpr hc
              have hmem := mk_Btail e (f := i0) (x := m.1) (y := p.1) (z := p.2.1)
                h01 hx hp12 u1 (by omega) hcd
              exact absurd (hmin _ hmem)
                (Nat.not_le.mpr (code_lt_snd rfl (show p.1.val < m.2.1.val by omega)))
            · by_cases hp3C : p.2.2 = m.2.2
              · rw [hp3C, rotL_v3 hok hn13 hn23] at u2
                have Hp3m : p.2.2.val = m.2.2.val := by rw [hp3C]
                rcases Nat.lt_trichotomy p.1.val m.2.1.val with hcc | hcc | hcc
                · have hx : m.1 < p.1 := Fin.lt_def.mpr hc
                  have hmem := mk_Btail e (f := i0) (x := m.1) (y := p.1) (z := p.2.1)
                    h01 hx hp12 u1 u2 hcd
                  exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_snd rfl hcc))
                · exact absurd (Fin.ext hcc) hp1B
                · rcases Nat.lt_or_ge (e m.2.1).val (e p.2.1).val with hv | hv
                  · have hz : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
                    have hmem := mk_Btail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.1)
                      h01 h12 hz hv u2 hcd
                    exact absurd (hmin _ hmem)
                      (Nat.not_le.mpr (code_lt_thd rfl rfl (show p.2.1.val < m.2.2.val by omega)))
                  · rw [hp3C] at u3
                    rw [rotL_v3 hok hn13 hn23] at u3
                    by_cases hj0A : j0 = m.1
                    · rw [hj0A, rotL_v1 hok] at u3
                      omega
                    · by_cases hj0B : j0 = m.2.1
                      · rw [hj0B, rotL_v2 hok hn12] at u3
                        omega
                      · have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
                        have hv0 : (rotL e m j0).val = (e j0).val :=
                          rotL_vo hok hj0A hj0B hj0c
                        rw [hv0] at u3
                        have hz : p.2.1 < m.2.2 := Fin.lt_def.mpr (by omega)
                        have hmem := mk_Atail e (f := j0) (x := p.1) (y := p.2.1) (z := m.2.2)
                          hj1 hp12 hz u1 (by omega) (by omega)
                        exact absurd (hINVm _ hmem)
                          (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))
              · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
                have hv3 : (rotL e m p.2.2).val = (e p.2.2).val := rotL_vo hok hp3A hp3B hp3C
                rw [hv3] at u2 u3
                have hxi : i0 < p.1 := Fin.lt_def.mpr (by omega)
                by_cases hj0A : j0 = m.1
                · rw [hj0A, rotL_v1 hok] at u3
                  have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                    hxi hp12 hp23 u1 u2 (by omega)
                  exact absurd (hINVm _ hmem)
                    (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))
                · by_cases hj0B : j0 = m.2.1
                  · rw [hj0B, rotL_v2 hok hn12] at u3
                    have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                      hxi hp12 hp23 u1 u2 (by omega)
                    exact absurd (hINVm _ hmem)
                      (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))
                  · by_cases hj0C : j0 = m.2.2
                    · rw [hj0C, rotL_v3 hok hn13 hn23] at u3
                      have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                        hxi hp12 hp23 u1 u2 (by omega)
                      exact absurd (hINVm _ hmem)
                        (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))
                    · have hv0 : (rotL e m j0).val = (e j0).val :=
                        rotL_vo hok hj0A hj0B hj0C
                      rw [hv0] at u3
                      have hmem := mk_Atail e (f := j0) (x := p.1) (y := p.2.1) (z := p.2.2)
                        hj1 hp12 hp23 u1 u2 u3
                      exact absurd (hINVm _ hmem)
                        (Nat.not_lt.mpr (le_of_lt (code_lt_fst (show m.1.val < p.1.val from hc))))

lemma crux_stage3 (h01 : i0 < m.1) (h12 : m.1 < m.2.1) (h23 : m.2.1 < m.2.2)
    (hab : (e m.2.1).val < (e m.2.2).val) (hbc : (e m.2.2).val < (e m.1).val)
    (hcd : (e m.1).val < (e i0).val) (hok : rotOKF e m)
    (hmin : ∀ q ∈ Bpairs e, code m ≤ code q) :
    ∀ q ∈ Bpairs (rotL e m), code m < code q := by
  intro q hq
  rw [Bpairs, Finset.mem_filter] at hq
  obtain ⟨-, j0, hj1, hq12, hq23, hiso⟩ := hq
  rw [isoB_iff] at hiso
  obtain ⟨u1, u2, u3⟩ := hiso
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have H01 : i0.val < m.1.val := h01
  have H12 : m.1.val < m.2.1.val := h12
  have H23 : m.2.1.val < m.2.2.val := h23
  have Hj : j0.val < q.1.val := hj1
  have Hq12 : q.1.val < q.2.1.val := hq12
  have Hq23 : q.2.1.val < q.2.2.val := hq23
  rcases Nat.lt_trichotomy m.1.val q.1.val with hc | hc | hc
  · exact code_lt_fst hc
  · -- q.1 = m.1 : slot value a; tail slots must be unrotated
    have hq1 : q.1 = m.1 := Fin.ext hc.symm
    have hv1 : (rotL e m q.1).val = (e m.2.1).val := by rw [hq1]; exact rotL_v1 hok
    rw [hv1] at u2 u3
    have hq2a : q.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq3a : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    by_cases hq2b : q.2.1 = m.2.1
    · rw [hq2b, rotL_v2 hok hn12] at u1
      omega
    · by_cases hq2c : q.2.1 = m.2.2
      · rw [hq2c, rotL_v3 hok hn13 hn23] at u1
        omega
      · have hv2 : (rotL e m q.2.1).val = (e q.2.1).val := rotL_vo hok hq2a hq2b hq2c
        rw [hv2] at u1
        by_cases hq3b : q.2.2 = m.2.1
        · rw [hq3b, rotL_v2 hok hn12] at u2
          omega
        · by_cases hq3c : q.2.2 = m.2.2
          · rw [hq3c, rotL_v3 hok hn13 hn23] at u2
            omega
          · have hv3 : (rotL e m q.2.2).val = (e q.2.2).val := rotL_vo hok hq3a hq3b hq3c
            rw [hv3] at u1 u2
            rcases Nat.lt_trichotomy q.2.1.val m.2.1.val with hc2 | hc2 | hc2
            · have hx : m.1 < q.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Btail e (f := i0) (x := m.1) (y := q.2.1) (z := q.2.2)
                h01 hx hq23 u1 (by omega) hcd
              exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_snd rfl hc2))
            · exact absurd (Fin.ext hc2) hq2b
            · exact code_lt_snd hq1.symm hc2
  · -- q.1 below m.1 : impossible, contradict minimality of m
    have hq1a : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq1b : q.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
    have hq1c : q.1 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
    have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
    have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
    have hv0 : (rotL e m j0).val = (e j0).val := rotL_vo hok hj0a hj0b hj0c
    have hv1 : (rotL e m q.1).val = (e q.1).val := rotL_vo hok hq1a hq1b hq1c
    rw [hv1] at u2 u3
    rw [hv0] at u3
    by_cases hq2A : q.2.1 = m.1
    · have hv2 : (rotL e m q.2.1).val = (e m.2.1).val := by rw [hq2A]; exact rotL_v1 hok
      rw [hv2] at u1
      have Hq2m : q.2.1.val = m.1.val := by rw [hq2A]
      by_cases hq3B : q.2.2 = m.2.1
      · rw [hq3B, rotL_v2 hok hn12] at u1 u2
        have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
        have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
          hj1 hy h23 hab u2 u3
        exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
      · by_cases hq3C : q.2.2 = m.2.2
        · rw [hq3C, rotL_v3 hok hn13 hn23] at u2
          have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
            hj1 hy h23 hab (by omega) u3
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
        · have hq3A : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotL e m q.2.2).val = (e q.2.2).val := rotL_vo hok hq3A hq3B hq3C
          rw [hv3] at u1 u2
          rcases Nat.lt_trichotomy q.2.2.val m.2.1.val with hc3 | hc3 | hc3
          · rcases Nat.lt_or_ge (e q.2.2).val (e m.2.2).val with hv | hv
            · have hx : m.1 < q.2.2 := Fin.lt_def.mpr (by omega)
              have hz : q.2.2 < m.2.2 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Btail e (f := i0) (x := m.1) (y := q.2.2) (z := m.2.2)
                h01 hx hz hv hbc hcd
              exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_snd rfl hc3))
            · have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
                hj1 hy h23 hab (by omega) u3
              exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
          · exact absurd (Fin.ext hc3) hq3B
          · have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
            have hz : m.2.1 < q.2.2 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := q.2.2)
              hj1 hy hz (by omega) u2 u3
            exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
    · by_cases hq2B : q.2.1 = m.2.1
      · have hv2 : (rotL e m q.2.1).val = (e m.2.2).val := by
          rw [hq2B]; exact rotL_v2 hok hn12
        rw [hv2] at u1
        have Hq2m : q.2.1.val = m.2.1.val := by rw [hq2B]
        by_cases hq3C : q.2.2 = m.2.2
        · rw [hq3C, rotL_v3 hok hn13 hn23] at u2
          have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
            hj1 hy h23 hab (by omega) u3
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
        · have hq3A : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hq3B : q.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotL e m q.2.2).val = (e q.2.2).val := rotL_vo hok hq3A hq3B hq3C
          rw [hv3] at u1 u2
          have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hz : m.2.1 < q.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := q.2.2)
            hj1 hy hz (by omega) u2 u3
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
      · by_cases hq2C : q.2.1 = m.2.2
        · have hv2 : (rotL e m q.2.1).val = (e m.1).val := by
            rw [hq2C]; exact rotL_v3 hok hn13 hn23
          rw [hv2] at u1
          have Hq2m : q.2.1.val = m.2.2.val := by rw [hq2C]
          have hq3A : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hq3B : q.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hq3C : q.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotL e m q.2.2).val = (e q.2.2).val := rotL_vo hok hq3A hq3B hq3C
          rw [hv3] at u1 u2
          have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hz : m.2.1 < q.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := q.2.2)
            hj1 hy hz (by omega) u2 u3
          exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
        · have hv2 : (rotL e m q.2.1).val = (e q.2.1).val := rotL_vo hok hq2A hq2B hq2C
          rw [hv2] at u1
          by_cases hq3A : q.2.2 = m.1
          · have hv3 : (rotL e m q.2.2).val = (e m.2.1).val := by
              rw [hq3A]; exact rotL_v1 hok
            rw [hv3] at u1 u2
            have Hq3m : q.2.2.val = m.1.val := by rw [hq3A]
            have hz : q.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Btail e (f := j0) (x := q.1) (y := q.2.1) (z := m.2.1)
              hj1 hq12 hz u1 u2 u3
            exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
          · by_cases hq3B : q.2.2 = m.2.1
            · rw [hq3B, rotL_v2 hok hn12] at u2
              have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
                hj1 hy h23 hab u2 u3
              exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
            · by_cases hq3C : q.2.2 = m.2.2
              · rw [hq3C, rotL_v3 hok hn13 hn23] at u2
                have hy : q.1 < m.2.1 := Fin.lt_def.mpr (by omega)
                have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.2.1) (z := m.2.2)
                  hj1 hy h23 hab (by omega) u3
                exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))
              · have hv3 : (rotL e m q.2.2).val = (e q.2.2).val :=
                  rotL_vo hok hq3A hq3B hq3C
                rw [hv3] at u1 u2
                have hmem := mk_Btail e (f := j0) (x := q.1) (y := q.2.1) (z := q.2.2)
                  hj1 hq12 hq23 u1 u2 u3
                exact absurd (hmin _ hmem) (Nat.not_le.mpr (code_lt_fst (by omega)))

lemma crux_stage2m (h01 : i0 < m.1) (h12 : m.1 < m.2.1) (h23 : m.2.1 < m.2.2)
    (hab : (e m.1).val < (e m.2.1).val) (hbc : (e m.2.1).val < (e m.2.2).val)
    (hcd : (e m.2.2).val < (e i0).val) (hok : rotOKG e m)
    (hmax : ∀ p ∈ Apairs e, code p ≤ code m)
    (hINVm : ∀ q ∈ Bpairs e, code m < code q) :
    ∀ q ∈ Bpairs (rotR e m), code m ≤ code q := by
  intro q hq
  rw [Bpairs, Finset.mem_filter] at hq
  obtain ⟨-, j0, hj1, hq12, hq23, hiso⟩ := hq
  rw [isoB_iff] at hiso
  obtain ⟨u1, u2, u3⟩ := hiso
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have H01 : i0.val < m.1.val := h01
  have H12 : m.1.val < m.2.1.val := h12
  have H23 : m.2.1.val < m.2.2.val := h23
  have Hj : j0.val < q.1.val := hj1
  have Hq12 : q.1.val < q.2.1.val := hq12
  have Hq23 : q.2.1.val < q.2.2.val := hq23
  rcases Nat.lt_trichotomy m.1.val q.1.val with hc | hc | hc
  · exact le_of_lt (code_lt_fst hc)
  · -- q.1 = m.1 : slot value c
    have hq1 : q.1 = m.1 := Fin.ext hc.symm
    have hv1 : (rotR e m q.1).val = (e m.2.2).val := by rw [hq1]; exact rotR_v1 hok
    rw [hv1] at u2
    rcases Nat.lt_trichotomy m.2.1.val q.2.1.val with hc2 | hc2 | hc2
    · exact le_of_lt (code_lt_snd hq1.symm hc2)
    · have hq2 : q.2.1 = m.2.1 := Fin.ext hc2.symm
      have hv2 : (rotR e m q.2.1).val = (e m.1).val := by
        rw [hq2]; exact rotR_v2 hok hn12
      rw [hv2] at u1
      rcases Nat.lt_trichotomy m.2.2.val q.2.2.val with hc3 | hc3 | hc3
      · exact le_of_lt (code_lt_thd hq1.symm hq2.symm hc3)
      · exact le_of_eq (congrArg code (Prod.ext hq1.symm (Prod.ext hq2.symm (Fin.ext hc3))))
      · -- q.2.2 strictly inside (m.2.1, m.2.2)
        have hq3a : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hq3b : q.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hq3c : q.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotR e m q.2.2).val = (e q.2.2).val := rotR_vo hok hq3a hq3b hq3c
        rw [hv3] at u1 u2
        have hy : m.1 < q.2.2 := Fin.lt_def.mpr (by omega)
        have hz : q.2.2 < m.2.2 := Fin.lt_def.mpr (by omega)
        have hmem := mk_Atail e (f := i0) (x := m.1) (y := q.2.2) (z := m.2.2)
          h01 hy hz u1 u2 hcd
        exact absurd (hmax _ hmem)
          (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < q.2.2.val by omega)))
    · -- q.2.1 strictly inside (m.1, m.2.1)
      have hq2a : q.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
      have hq2b : q.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
      have hq2c : q.2.1 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
      have hv2 : (rotR e m q.2.1).val = (e q.2.1).val := rotR_vo hok hq2a hq2b hq2c
      rw [hv2] at u1
      have hx : i0 < q.2.1 := Fin.lt_def.mpr (by omega)
      by_cases hq3B : q.2.2 = m.2.1
      · rw [hq3B, rotR_v2 hok hn12] at u1
        have hy : q.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
        have hmem := mk_Atail e (f := i0) (x := q.2.1) (y := m.2.1) (z := m.2.2)
          hx hy h23 (by omega) hbc hcd
        exact absurd (hmax _ hmem)
          (Nat.not_le.mpr (code_lt_fst (show m.1.val < q.2.1.val by omega)))
      · by_cases hq3C : q.2.2 = m.2.2
        · rw [hq3C, rotR_v3 hok hn13 hn23] at u1
          have hy : q.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := i0) (x := q.2.1) (y := m.2.1) (z := m.2.2)
            hx hy h23 u1 hbc hcd
          exact absurd (hmax _ hmem)
            (Nat.not_le.mpr (code_lt_fst (show m.1.val < q.2.1.val by omega)))
        · have hq3a : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotR e m q.2.2).val = (e q.2.2).val := rotR_vo hok hq3a hq3B hq3C
          rw [hv3] at u1 u2
          rcases Nat.lt_trichotomy q.2.2.val m.2.2.val with hc3 | hc3 | hc3
          · have hz : q.2.2 < m.2.2 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := i0) (x := q.2.1) (y := q.2.2) (z := m.2.2)
              hx hq23 hz u1 u2 hcd
            exact absurd (hmax _ hmem)
              (Nat.not_le.mpr (code_lt_fst (show m.1.val < q.2.1.val by omega)))
          · exact absurd (Fin.ext hc3) hq3C
          · rcases Nat.lt_or_ge (e q.2.1).val (e m.2.1).val with hv | hv
            · have hy : q.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := i0) (x := q.2.1) (y := m.2.1) (z := m.2.2)
                hx hy h23 hv hbc hcd
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_fst (show m.1.val < q.2.1.val by omega)))
            · have hz : m.2.1 < q.2.2 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := q.2.2)
                h01 h12 hz hab (by omega) (by omega)
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < q.2.2.val from hc3)))
  · -- q.1 below m.1 : impossible, e would carry a Q-triple at or below m
    have hq1a : q.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hq1b : q.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
    have hq1c : q.1 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
    have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
    have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
    have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
    have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0a hj0b hj0c
    have hv1 : (rotR e m q.1).val = (e q.1).val := rotR_vo hok hq1a hq1b hq1c
    rw [hv1] at u2 u3
    rw [hv0] at u3
    have hy : q.1 < m.1 := Fin.lt_def.mpr hc
    by_cases hq2A : q.2.1 = m.1
    · have hv2 : (rotR e m q.2.1).val = (e m.2.2).val := by rw [hq2A]; exact rotR_v1 hok
      rw [hv2] at u1
      have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := m.2.1)
        hj1 hy h12 hab (by omega) u3
      exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
    · by_cases hq2B : q.2.1 = m.2.1
      · have hv2 : (rotR e m q.2.1).val = (e m.1).val := by
          rw [hq2B]; exact rotR_v2 hok hn12
        rw [hv2] at u1
        have Hq2m : q.2.1.val = m.2.1.val := by rw [hq2B]
        by_cases hq3C : q.2.2 = m.2.2
        · rw [hq3C, rotR_v3 hok hn13 hn23] at u2
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := m.2.1)
            hj1 hy h12 hab u2 u3
          exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
        · have hq3a : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hq3b : q.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotR e m q.2.2).val = (e q.2.2).val := rotR_vo hok hq3a hq3b hq3C
          rw [hv3] at u1 u2
          have hz : m.1 < q.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := q.2.2)
            hj1 hy hz u1 u2 u3
          exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
      · by_cases hq2C : q.2.1 = m.2.2
        · have hv2 : (rotR e m q.2.1).val = (e m.2.1).val := by
            rw [hq2C]; exact rotR_v3 hok hn13 hn23
          rw [hv2] at u1
          have Hq2m : q.2.1.val = m.2.2.val := by rw [hq2C]
          have hq3a : q.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hq3b : q.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hq3c : q.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotR e m q.2.2).val = (e q.2.2).val := rotR_vo hok hq3a hq3b hq3c
          rw [hv3] at u1 u2
          have hz : m.1 < q.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := q.2.2)
            hj1 hy hz (by omega) u2 u3
          exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
        · have hv2 : (rotR e m q.2.1).val = (e q.2.1).val := rotR_vo hok hq2A hq2B hq2C
          rw [hv2] at u1
          by_cases hq3A : q.2.2 = m.1
          · rw [hq3A, rotR_v1 hok] at u1 u2
            have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := m.2.1)
              hj1 hy h12 hab (by omega) u3
            exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
          · by_cases hq3B : q.2.2 = m.2.1
            · rw [hq3B, rotR_v2 hok hn12] at u1 u2
              rcases Nat.lt_trichotomy q.2.1.val m.1.val with hcc | hcc | hcc
              · have hz : q.2.1 < m.1 := Fin.lt_def.mpr hcc
                have hmem := mk_Btail e (f := j0) (x := q.1) (y := q.2.1) (z := m.1)
                  hj1 hq12 hz u1 u2 u3
                exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
              · exact absurd (Fin.ext hcc) hq2A
              · have hx : i0 < q.2.1 := Fin.lt_def.mpr (by omega)
                have hyy : q.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
                have hmem := mk_Atail e (f := i0) (x := q.2.1) (y := m.2.1) (z := m.2.2)
                  hx hyy h23 (by omega) hbc hcd
                exact absurd (hmax _ hmem)
                  (Nat.not_le.mpr (code_lt_fst (show m.1.val < q.2.1.val from hcc)))
            · by_cases hq3C : q.2.2 = m.2.2
              · rw [hq3C, rotR_v3 hok hn13 hn23] at u2
                have hmem := mk_Btail e (f := j0) (x := q.1) (y := m.1) (z := m.2.1)
                  hj1 hy h12 hab u2 u3
                exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))
              · have hv3 : (rotR e m q.2.2).val = (e q.2.2).val :=
                  rotR_vo hok hq3A hq3B hq3C
                rw [hv3] at u1 u2
                have hmem := mk_Btail e (f := j0) (x := q.1) (y := q.2.1) (z := q.2.2)
                  hj1 hq12 hq23 u1 u2 u3
                exact absurd (hINVm _ hmem) (Nat.not_lt.mpr (le_of_lt (code_lt_fst hc)))

lemma crux_stage3m (h01 : i0 < m.1) (h12 : m.1 < m.2.1) (h23 : m.2.1 < m.2.2)
    (hab : (e m.1).val < (e m.2.1).val) (hbc : (e m.2.1).val < (e m.2.2).val)
    (hcd : (e m.2.2).val < (e i0).val) (hok : rotOKG e m)
    (hmax : ∀ p ∈ Apairs e, code p ≤ code m)
    (hINVm : ∀ q ∈ Bpairs e, code m < code q) :
    ∀ p ∈ Apairs (rotR e m), code p < code m := by
  intro p hp
  rw [Apairs, Finset.mem_filter] at hp
  obtain ⟨-, j0, hj1, hp12, hp23, hiso⟩ := hp
  rw [isoA_iff] at hiso
  obtain ⟨u1, u2, u3⟩ := hiso
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have H01 : i0.val < m.1.val := h01
  have H12 : m.1.val < m.2.1.val := h12
  have H23 : m.2.1.val < m.2.2.val := h23
  have Hj : j0.val < p.1.val := hj1
  have Hp12 : p.1.val < p.2.1.val := hp12
  have Hp23 : p.2.1.val < p.2.2.val := hp23
  rcases Nat.lt_trichotomy p.1.val m.1.val with hc | hc | hc
  · exact code_lt_fst hc
  · -- p.1 = m.1 : slot value c, everything after must be unrotated and large
    have hp1 : p.1 = m.1 := Fin.ext hc
    have hv1 : (rotR e m p.1).val = (e m.2.2).val := by rw [hp1]; exact rotR_v1 hok
    rw [hv1] at u1
    by_cases hp2B : p.2.1 = m.2.1
    · rw [hp2B, rotR_v2 hok hn12] at u1
      omega
    · by_cases hp2C : p.2.1 = m.2.2
      · rw [hp2C, rotR_v3 hok hn13 hn23] at u1
        omega
      · have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotR e m p.2.1).val = (e p.2.1).val := rotR_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        by_cases hp3B : p.2.2 = m.2.1
        · rw [hp3B, rotR_v2 hok hn12] at u2
          omega
        · by_cases hp3C : p.2.2 = m.2.2
          · rw [hp3C, rotR_v3 hok hn13 hn23] at u2
            omega
          · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3A hp3B hp3C
            rw [hv3] at u2 u3
            have hj0a : j0 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
            have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0a hj0b hj0c
            rw [hv0] at u3
            rcases Nat.lt_trichotomy p.2.1.val m.2.1.val with hc2 | hc2 | hc2
            · exact code_lt_snd hp1 hc2
            · exact absurd (Fin.ext hc2) hp2B
            · have hf : j0 < m.1 := Fin.lt_def.mpr (by omega)
              have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := j0) (x := m.1) (y := p.2.1) (z := p.2.2)
                hf hyy hp23 (by omega) u2 u3
              exact absurd (hmax _ hmem) (Nat.not_le.mpr (code_lt_snd rfl hc2))
  · -- p.1 above m.1 : impossible
    by_cases hp1B : p.1 = m.2.1
    · have hv1 : (rotR e m p.1).val = (e m.1).val := by
        rw [hp1B]; exact rotR_v2 hok hn12
      rw [hv1] at u1
      have Hp1m : p.1.val = m.2.1.val := by rw [hp1B]
      by_cases hp2C : p.2.1 = m.2.2
      · have hv2 : (rotR e m p.2.1).val = (e m.2.1).val := by
          rw [hp2C]; exact rotR_v3 hok hn13 hn23
        rw [hv2] at u2
        have Hp2m : p.2.1.val = m.2.2.val := by rw [hp2C]
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        by_cases hj0A : j0 = m.1
        · rw [hj0A, rotR_v1 hok] at u3
          have hz : m.2.1 < p.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.2)
            h01 h12 hz hab u2 (by omega)
          exact absurd (hmax _ hmem)
            (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < p.2.2.val by omega)))
        · have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
          have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0A hj0b hj0c
          rw [hv0] at u3
          rcases Nat.lt_or_ge (e m.2.2).val (e p.2.2).val with hv | hv
          · have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
            have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
              hf h23 hz hbc hv u3
            exact absurd (hmax _ hmem)
              (Nat.not_le.mpr (code_lt_fst (show m.1.val < m.2.1.val from H12)))
          · have hz : m.2.1 < p.2.2 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.2)
              h01 h12 hz hab u2 (by omega)
            exact absurd (hmax _ hmem)
              (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < p.2.2.val by omega)))
      · -- p.2.1 unrotated above m.2.1
        have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp2B : p.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotR e m p.2.1).val = (e p.2.1).val := rotR_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        by_cases hp3C : p.2.2 = m.2.2
        · rw [hp3C, rotR_v3 hok hn13 hn23] at u2
          have Hp3m : p.2.2.val = m.2.2.val := by rw [hp3C]
          have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (by omega)
          have hz : p.2.1 < m.2.2 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := i0) (x := m.1) (y := p.2.1) (z := m.2.2)
            h01 hyy hz u1 (by omega) hcd
          exact absurd (hmax _ hmem)
            (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < p.2.1.val by omega)))
        · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
          have hp3B : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
          have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3A hp3B hp3C
          rw [hv3] at u2 u3
          by_cases hj0A : j0 = m.1
          · rw [hj0A, rotR_v1 hok] at u3
            have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (by omega)
            have hmem := mk_Atail e (f := i0) (x := m.1) (y := p.2.1) (z := p.2.2)
              h01 hyy hp23 u1 u2 (by omega)
            exact absurd (hmax _ hmem)
              (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < p.2.1.val by omega)))
          · have hj0b : j0 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
            have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0A hj0b hj0c
            rw [hv0] at u3
            rcases Nat.lt_or_ge (e m.2.2).val (e p.2.2).val with hv | hv
            · rcases Nat.lt_trichotomy p.2.2.val m.2.2.val with hd | hd | hd
              · -- both tail slots inside (m.2.1, m.2.2)
                rcases Nat.lt_or_ge (e p.2.1).val (e m.2.2).val with hw | hw
                · have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (by omega)
                  have hz : p.2.1 < m.2.2 := Fin.lt_def.mpr (by omega)
                  have hmem := mk_Atail e (f := i0) (x := m.1) (y := p.2.1) (z := m.2.2)
                    h01 hyy hz u1 hw hcd
                  exact absurd (hmax _ hmem)
                    (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < p.2.1.val by omega)))
                · have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
                  have hyy : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
                  have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := p.2.1) (z := p.2.2)
                    hf hyy hp23 (by omega) u2 u3
                  exact absurd (hmax _ hmem)
                    (Nat.not_le.mpr (code_lt_fst (show m.1.val < m.2.1.val from H12)))
              · exact absurd (Fin.ext hd) hp3C
              · have hf : j0 < m.2.1 := Fin.lt_def.mpr (by omega)
                have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
                have hmem := mk_Atail e (f := j0) (x := m.2.1) (y := m.2.2) (z := p.2.2)
                  hf h23 hz hbc hv u3
                exact absurd (hmax _ hmem)
                  (Nat.not_le.mpr (code_lt_fst (show m.1.val < m.2.1.val from H12)))
            · have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (show m.1.val < p.2.1.val by omega)
              have hmem := mk_Atail e (f := i0) (x := m.1) (y := p.2.1) (z := p.2.2)
                h01 hyy hp23 u1 u2 (show (e p.2.2).val < (e i0).val by omega)
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < p.2.1.val by omega)))
    · by_cases hp1C : p.1 = m.2.2
      · have hv1 : (rotR e m p.1).val = (e m.2.1).val := by
          rw [hp1C]; exact rotR_v3 hok hn13 hn23
        rw [hv1] at u1
        have Hp1m : p.1.val = m.2.2.val := by rw [hp1C]
        have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp2B : p.2.1 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp2C : p.2.1 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv2 : (rotR e m p.2.1).val = (e p.2.1).val := rotR_vo hok hp2A hp2B hp2C
        rw [hv2] at u1 u2
        have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
        have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
        have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3a hp3b hp3c
        rw [hv3] at u2 u3
        by_cases hj0A : j0 = m.1
        · rw [hj0A, rotR_v1 hok] at u3
          have hyy : m.1 < p.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := i0) (x := m.1) (y := p.2.1) (z := p.2.2)
            h01 hyy hp23 (by omega) u2 (by omega)
          exact absurd (hmax _ hmem)
            (Nat.not_le.mpr (code_lt_snd rfl (show m.2.1.val < p.2.1.val by omega)))
        · by_cases hj0B : j0 = m.2.1
          · rw [hj0B, rotR_v2 hok hn12] at u3
            omega
          · have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0A hj0B hj0c
            rw [hv0] at u3
            rcases Nat.lt_or_ge (e m.2.2).val (e p.2.1).val with hv | hv
            · have hf : j0 < m.2.2 := Fin.lt_def.mpr (by omega)
              have hyy : m.2.2 < p.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := j0) (x := m.2.2) (y := p.2.1) (z := p.2.2)
                hf hyy hp23 hv u2 u3
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_fst (show m.1.val < m.2.2.val by omega)))
            · have hz : m.2.1 < p.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.1)
                h01 h12 hz hab (by omega) (by omega)
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < p.2.1.val by omega)))
      · -- p.1 unrotated
        have hp1A : p.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
        have hv1 : (rotR e m p.1).val = (e p.1).val := rotR_vo hok hp1A hp1B hp1C
        rw [hv1] at u1
        have hxi : i0 < p.1 := Fin.lt_def.mpr (by omega)
        by_cases hp2B : p.2.1 = m.2.1
        · rw [hp2B, rotR_v2 hok hn12] at u1
          have hz : p.1 < m.2.1 := Fin.lt_def.mpr (by omega)
          have hmem := mk_Atail e (f := i0) (x := p.1) (y := m.2.1) (z := m.2.2)
            hxi hz h23 (by omega) hbc hcd
          exact absurd (hmax _ hmem)
            (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
        · by_cases hp2C : p.2.1 = m.2.2
          · have hv2 : (rotR e m p.2.1).val = (e m.2.1).val := by
              rw [hp2C]; exact rotR_v3 hok hn13 hn23
            rw [hv2] at u1 u2
            have Hp2m : p.2.1.val = m.2.2.val := by rw [hp2C]
            have hp3a : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hp3b : p.2.2 ≠ m.2.1 := Fin.ne_of_val_ne (by omega)
            have hp3c : p.2.2 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
            have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3a hp3b hp3c
            rw [hv3] at u2 u3
            by_cases hj0A : j0 = m.1
            · rw [hj0A, rotR_v1 hok] at u3
              have hz : m.2.1 < p.2.2 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.2)
                h01 h12 hz hab u2 (by omega)
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < p.2.2.val by omega)))
            · by_cases hj0B : j0 = m.2.1
              · rw [hj0B, rotR_v2 hok hn12] at u3
                omega
              · have hj0c : j0 ≠ m.2.2 := Fin.ne_of_val_ne (by omega)
                have hv0 : (rotR e m j0).val = (e j0).val := rotR_vo hok hj0A hj0B hj0c
                rw [hv0] at u3
                rcases Nat.lt_or_ge (e m.2.2).val (e p.2.2).val with hv | hv
                · have hy : p.1 < m.2.2 := Fin.lt_def.mpr (by omega)
                  have hz : m.2.2 < p.2.2 := Fin.lt_def.mpr (by omega)
                  have hmem := mk_Atail e (f := j0) (x := p.1) (y := m.2.2) (z := p.2.2)
                    hj1 hy hz (by omega) hv u3
                  exact absurd (hmax _ hmem)
                    (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
                · have hz : m.2.1 < p.2.2 := Fin.lt_def.mpr (by omega)
                  have hmem := mk_Atail e (f := i0) (x := m.1) (y := m.2.1) (z := p.2.2)
                    h01 h12 hz hab u2 (by omega)
                  exact absurd (hmax _ hmem)
                    (Nat.not_le.mpr (code_lt_thd rfl rfl (show m.2.2.val < p.2.2.val by omega)))
          · have hp2A : p.2.1 ≠ m.1 := Fin.ne_of_val_ne (by omega)
            have hv2 : (rotR e m p.2.1).val = (e p.2.1).val := rotR_vo hok hp2A hp2B hp2C
            rw [hv2] at u1 u2
            by_cases hp3B : p.2.2 = m.2.1
            · rw [hp3B, rotR_v2 hok hn12] at u2
              have Hp3m : p.2.2.val = m.2.1.val := by rw [hp3B]
              have hz : p.2.1 < m.2.1 := Fin.lt_def.mpr (by omega)
              have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := m.2.1)
                hxi hp12 hz u1 (by omega) (by omega)
              exact absurd (hmax _ hmem)
                (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
            · by_cases hp3C : p.2.2 = m.2.2
              · rw [hp3C, rotR_v3 hok hn13 hn23] at u2
                have Hp3m : p.2.2.val = m.2.2.val := by rw [hp3C]
                have hz : p.2.1 < m.2.2 := Fin.lt_def.mpr (by omega)
                have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := m.2.2)
                  hxi hp12 hz u1 (by omega) hcd
                exact absurd (hmax _ hmem)
                  (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
              · have hp3A : p.2.2 ≠ m.1 := Fin.ne_of_val_ne (by omega)
                have hv3 : (rotR e m p.2.2).val = (e p.2.2).val := rotR_vo hok hp3A hp3B hp3C
                rw [hv3] at u2 u3
                by_cases hj0A : j0 = m.1
                · rw [hj0A, rotR_v1 hok] at u3
                  have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                    hxi hp12 hp23 u1 u2 (by omega)
                  exact absurd (hmax _ hmem)
                    (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
                · by_cases hj0B : j0 = m.2.1
                  · rw [hj0B, rotR_v2 hok hn12] at u3
                    have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                      hxi hp12 hp23 u1 u2 (by omega)
                    exact absurd (hmax _ hmem)
                      (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
                  · by_cases hj0C : j0 = m.2.2
                    · rw [hj0C, rotR_v3 hok hn13 hn23] at u3
                      have hmem := mk_Atail e (f := i0) (x := p.1) (y := p.2.1) (z := p.2.2)
                        hxi hp12 hp23 u1 u2 (by omega)
                      exact absurd (hmax _ hmem)
                        (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))
                    · have hv0 : (rotR e m j0).val = (e j0).val :=
                        rotR_vo hok hj0A hj0B hj0C
                      rw [hv0] at u3
                      have hmem := mk_Atail e (f := j0) (x := p.1) (y := p.2.1) (z := p.2.2)
                        hj1 hp12 hp23 u1 u2 u3
                      exact absurd (hmax _ hmem)
                        (Nat.not_le.mpr (code_lt_fst (show m.1.val < p.1.val from hc)))

end CruxStages

/-- forward crux: from an INV state, rotL at the min Q-triple m makes m the MAX P-triple,
    pushes all remaining Q-triples strictly above m, and stepG undoes the step. -/
lemma crux_step (e : ISeq n) (hB : (Bpairs e).Nonempty) (hI : INV e) :
    (selBF e hB ∈ Apairs (stepF e)) ∧
    (∀ p ∈ Apairs (stepF e), code p ≤ code (selBF e hB)) ∧
    (∀ q ∈ Bpairs (stepF e), code (selBF e hB) < code q) ∧
    stepG (stepF e) = e := by
  obtain ⟨hmB, hmin⟩ := selBF_spec e hB
  set m := selBF e hB with hmdef
  have htail : isBTail e m := (Finset.mem_filter.mp hmB).2
  have hok : rotOKF e m := rotOKF_of_Btail htail
  obtain ⟨i0, h01, h12, h23, hiso⟩ := htail
  rw [isoB_iff] at hiso
  obtain ⟨hab, hbc, hcd⟩ := hiso
  have hstep : stepF e = rotL e m := by rw [stepF, dif_pos hB]
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have hi0a : i0 ≠ m.1 := Fin.ne_of_lt h01
  have hi0b : i0 ≠ m.2.1 := Fin.ne_of_lt (lt_trans h01 h12)
  have hi0c : i0 ≠ m.2.2 := Fin.ne_of_lt (lt_trans (lt_trans h01 h12) h23)
  have s1 : m ∈ Apairs (stepF e) := by
    rw [hstep, Apairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, i0, h01, h12, h23, ?_⟩
    rw [isoA_iff, rotL_vo hok hi0a hi0b hi0c, rotL_v1 hok, rotL_v2 hok hn12,
        rotL_v3 hok hn13 hn23]
    exact ⟨hab, hbc, hcd⟩
  have s2 : ∀ p ∈ Apairs (stepF e), code p ≤ code m := by
    rw [hstep]
    exact crux_stage2 h01 h12 h23 hab hbc hcd hok hmin (fun p hp => hI p hp m hmB)
  have s3 : ∀ q ∈ Bpairs (stepF e), code m < code q := by
    rw [hstep]
    exact crux_stage3 h01 h12 h23 hab hbc hcd hok hmin
  have s4 : stepG (stepF e) = e := by
    rw [hstep] at s1 s2 ⊢
    have hAne : (Apairs (rotL e m)).Nonempty := ⟨m, s1⟩
    rw [stepG, dif_pos hAne]
    have hspec := selGA_spec (rotL e m) hAne
    have hsel : selGA (rotL e m) hAne = m :=
      code_inj (le_antisymm (s2 _ hspec.1) (hspec.2 m s1))
    rw [hsel]
    have hok' : rotOKG (rotL e m) m := rotOKG_of_Atail (Finset.mem_filter.mp s1).2
    exact rotR_rotL hok hok' hn12 hn13 hn23
  exact ⟨s1, s2, s3, s4⟩

/-- mirror crux: from an INV state, rotR at the max P-triple m makes m the MIN Q-triple,
    pushes all remaining P-triples strictly below m, and stepF undoes the step. -/
lemma crux_step_mirror (e : ISeq n) (hA : (Apairs e).Nonempty) (hI : INV e) :
    (selGA e hA ∈ Bpairs (stepG e)) ∧
    (∀ q ∈ Bpairs (stepG e), code (selGA e hA) ≤ code q) ∧
    (∀ p ∈ Apairs (stepG e), code p < code (selGA e hA)) ∧
    stepF (stepG e) = e := by
  obtain ⟨hmA, hmax⟩ := selGA_spec e hA
  set m := selGA e hA with hmdef
  have htail : isATail e m := (Finset.mem_filter.mp hmA).2
  have hok : rotOKG e m := rotOKG_of_Atail htail
  obtain ⟨i0, h01, h12, h23, hiso⟩ := htail
  rw [isoA_iff] at hiso
  obtain ⟨hab, hbc, hcd⟩ := hiso
  have hstep : stepG e = rotR e m := by rw [stepG, dif_pos hA]
  have hn12 : m.1 ≠ m.2.1 := Fin.ne_of_lt h12
  have hn13 : m.1 ≠ m.2.2 := Fin.ne_of_lt (lt_trans h12 h23)
  have hn23 : m.2.1 ≠ m.2.2 := Fin.ne_of_lt h23
  have hi0a : i0 ≠ m.1 := Fin.ne_of_lt h01
  have hi0b : i0 ≠ m.2.1 := Fin.ne_of_lt (lt_trans h01 h12)
  have hi0c : i0 ≠ m.2.2 := Fin.ne_of_lt (lt_trans (lt_trans h01 h12) h23)
  have s1 : m ∈ Bpairs (stepG e) := by
    rw [hstep, Bpairs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, i0, h01, h12, h23, ?_⟩
    rw [isoB_iff, rotR_vo hok hi0a hi0b hi0c, rotR_v1 hok, rotR_v2 hok hn12,
        rotR_v3 hok hn13 hn23]
    exact ⟨hab, hbc, hcd⟩
  have s2 : ∀ q ∈ Bpairs (stepG e), code m ≤ code q := by
    rw [hstep]
    exact crux_stage2m h01 h12 h23 hab hbc hcd hok hmax (fun q hq => hI m hmA q hq)
  have s3 : ∀ p ∈ Apairs (stepG e), code p < code m := by
    rw [hstep]
    exact crux_stage3m h01 h12 h23 hab hbc hcd hok hmax (fun q hq => hI m hmA q hq)
  have s4 : stepF (stepG e) = e := by
    rw [hstep] at s1 s2 ⊢
    have hBne : (Bpairs (rotR e m)).Nonempty := ⟨m, s1⟩
    rw [stepF, dif_pos hBne]
    have hspec := selBF_spec (rotR e m) hBne
    have hsel : selBF (rotR e m) hBne = m :=
      code_inj (le_antisymm (hspec.2 m s1) (s2 _ hspec.1))
    rw [hsel]
    have hok' : rotOKF (rotR e m) m := rotOKF_of_Btail (Finset.mem_filter.mp s1).2
    exact rotL_rotR hok hok' hn12 hn13 hn23
  exact ⟨s1, s2, s3, s4⟩

-- ═══ stabilization / retrace / assembly (uses only the abstract interface) ═══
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
      rw [if_neg h']; rfl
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
      rw [if_neg h']; rfl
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
  have hfree : Bpairs (iterF k (stepF e)) = ∅ := iterF_bfree_of_ge (by omega)
  rw [Fmap, Fmap, hk, iterF_succ_of_nonempty hB]
  exact iterF_stable k hfree

lemma Gmap_stepG {e : ISeq n} (hA : (Apairs e).Nonempty) : Gmap (stepG e) = Gmap e := by
  obtain ⟨k, hk⟩ : ∃ k, fuel n = k + 1 := ⟨fuel n - 1, by have := fuel_pos n; omega⟩
  have hm := stepG_mval hA
  have hml := mval_lt_fuel e
  have hfree : Apairs (iterG k (stepG e)) = ∅ := iterG_afree_of_lt (by omega)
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
        rw [← Fmap_stepF hB, hfe]; exact ⟨_, hc.1⟩

lemma Gmap_bpairs : ∀ (k : ℕ) (e : ISeq n), Mval e ≤ k → INV e →
    (Apairs e).Nonempty → (Bpairs (Gmap e)).Nonempty := by
  intro k
  induction k with
  | zero => intro e hk hI hA; exact absurd (stepG_mval hA) (by omega)
  | succ k ih =>
      intro e hk hI hA
      have hc := crux_step_mirror e hA hI
      have hm := stepG_mval hA
      by_cases hA' : (Apairs (stepG e)).Nonempty
      · have h := ih (stepG e) (by omega) (INV_stepG hA hI) hA'
        rwa [Gmap_stepG hA] at h
      · have hge : Gmap (stepG e) = stepG e := by
          rw [Gmap, iterG_of_afree (Finset.not_nonempty_iff_eq_empty.mp hA')]
        rw [← Gmap_stepG hA, hge]; exact ⟨_, hc.1⟩

lemma G_F_id (e : ISeq n) (hA : Apairs e = ∅) : Gmap (Fmap e) = e := by
  have hI : INV e := by intro p hp q hq; rw [hA] at hp; simp at hp
  have h := retrace_F (fuel n) e (by omega) hI
  rw [h, Gmap, iterG_of_afree hA]

lemma F_G_id (e : ISeq n) (hB : Bpairs e = ∅) : Fmap (Gmap e) = e := by
  have hI : INV e := by intro p hp q hq; rw [hB] at hq; simp at hq
  have h := retrace_G (Mval e) e le_rfl hI
  rw [h, Fmap, iterF_of_bfree hB]

lemma Fmap_mem (e : ISeq n) (hA : Avoids 3 0 1 2 e) (hB : Contains 3 2 0 1 e) :
    Avoids 3 2 0 1 (Fmap e) ∧ Contains 3 0 1 2 (Fmap e) := by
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

lemma Gmap_mem (e : ISeq n) (hB : Avoids 3 2 0 1 e) (hA : Contains 3 0 1 2 e) :
    Avoids 3 0 1 2 (Gmap e) ∧ Contains 3 2 0 1 (Gmap e) := by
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
    {e : ISeq n // Avoids 3 0 1 2 e ∧ Contains 3 2 0 1 e} ≃
    {e : ISeq n // Avoids 3 2 0 1 e ∧ Contains 3 0 1 2 e} where
  toFun x := ⟨Fmap x.1, Fmap_mem x.1 x.2.1 x.2.2⟩
  invFun y := ⟨Gmap y.1, Gmap_mem y.1 y.2.1 y.2.2⟩
  left_inv x := Subtype.ext (G_F_id x.1
    (Finset.not_nonempty_iff_eq_empty.mp (fun h => x.2.1 ((apairs_nonempty_iff x.1).mp h))))
  right_inv y := Subtype.ext (F_G_id y.1
    (Finset.not_nonempty_iff_eq_empty.mp (fun h => y.2.1 ((bpairs_nonempty_iff y.1).mp h))))

end WilfSummit

private theorem split_helper (n : ℕ) (P Q : ISeq n → Prop) [DecidablePred P] [DecidablePred Q] :
    Fintype.card {e : ISeq n // P e} =
      Fintype.card {e : ISeq n // P e ∧ Q e} + Fintype.card {e : ISeq n // P e ∧ ¬ Q e} := by
  classical
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.filter_filter, ← Finset.filter_filter,
      Finset.card_filter_add_card_filter_not]

theorem Wilf_3012_3201 (n : ℕ) :
    Fintype.card {e : ISeq n // Avoids 3 0 1 2 e} = Fintype.card {e : ISeq n // Avoids 3 2 0 1 e} := by
  classical
  have splitA := split_helper n (Avoids 3 0 1 2) (Contains 3 2 0 1)
  have splitB := split_helper n (Avoids 3 2 0 1) (Contains 3 0 1 2)
  have h : Fintype.card {e : ISeq n // Avoids 3 0 1 2 e ∧ Contains 3 2 0 1 e}
         = Fintype.card {e : ISeq n // Avoids 3 2 0 1 e ∧ Contains 3 0 1 2 e} :=
    Fintype.card_congr (WilfSummit.sdEquiv n)
  have hcomm : Fintype.card {e : ISeq n // Avoids 3 0 1 2 e ∧ ¬ Contains 3 2 0 1 e}
             = Fintype.card {e : ISeq n // Avoids 3 2 0 1 e ∧ ¬ Contains 3 0 1 2 e} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun e => by
      constructor
      · rintro ⟨hA, hB⟩; exact ⟨hB, hA⟩
      · rintro ⟨hB, hA⟩; exact ⟨hA, hB⟩))
  rw [splitA, splitB, h, hcomm]

#print axioms Wilf_3012_3201
