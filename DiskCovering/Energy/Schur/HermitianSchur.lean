module

public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Integer Schur lower bounds for Hermitian forms on finitely many planar points.
Each step rounds the Schur complement down using an explicit diagonal correction.
The Boolean check certifies nonnegativity for every placement of the points. -/

namespace DiskCovering.Energy.Schur.Exact.HermitianSchur
open Geometry.Basic (cross dot length sqNorm)

open scoped BigOperators

inductive Atom (n : Nat) where
  | norm (a : Fin n)
  | rod (a b : Fin n)
  | cross (a b : Fin n)
  deriving DecidableEq

abbrev Terms (n : Nat) := List (ℚ × Atom n)

variable {n : Nat}

abbrev HMat (n : Nat) := Fin n → Fin n → Int
abbrev HTable := Array (Array Int)

def hView {n : Nat} (t : HTable) (i j : Fin n) : Int :=
  (t.getD i.val #[]).getD j.val 0

def hOfMatrix {n : Nat} (M : HMat n) : HTable :=
  Array.ofFn (fun i => Array.ofFn (M i))

def hZero (n : Nat) : HTable :=
  Array.replicate n (Array.replicate n 0)

def hAdd {n : Nat} (t : HTable) (a b : Fin n) (v : Int) : HTable :=
  if ha : a.val < t.size then
    let row := t[a.val]
    if hb : b.val < row.size then
      t.set a.val (row.set b.val (row[b.val] + v))
    else t
  else t

def commonDen {n : Nat} : Terms n → Nat
  | [] => 1
  | (q, _) :: rest => Nat.lcm q.den (commonDen rest)

def addAtom {n : Nat} (M : Nat) (st : HTable × HTable) (item : ℚ × Atom n) : HTable × HTable :=
  let (q, k) := item
  let h : Int := q.num * Int.ofNat (M / q.den)
  match k with
  | .norm a => (hAdd st.1 a a (2 * h), st.2)
  | .rod a b =>
      let A1 := hAdd st.1 a a (2 * h)
      let A2 := hAdd A1 b b (2 * h)
      let A3 := hAdd A2 a b (-(2 * h))
      let A4 := hAdd A3 b a (-(2 * h))
      (A4, st.2)
  | .cross a b =>
      let B1 := hAdd st.2 a b h
      let B2 := hAdd B1 b a (-h)
      (st.1, B2)

def buildTablesAux {n : Nat} (M : Nat) : Terms n → HTable × HTable → HTable × HTable
  | [], st => st
  | item :: rest, st => buildTablesAux M rest (addAtom M st item)

def hActive {n : Nat} (A B : HMat n) (k j : Fin n) : Bool :=
  decide (k.val < j.val) && (A k j != 0 || B k j != 0)

def hActiveCount {n : Nat} (A B : HMat n) (k : Fin n) : Nat :=
  ((List.finRange n).filter (hActive A B k)).length

def elimA {n : Nat} (A B : HMat n) (k : Fin n) (p : Int) (cnt : Nat) (i j : Fin n) : Int :=
  if i.val ≤ k.val ∨ j.val ≤ k.val then 0
  else if i = j then
    if hActive A B k i then
      A i i - (A k i * A k i + B k i * B k i + p - 1) / p - 2 * Int.ofNat (cnt - 1)
    else A i i
  else if hActive A B k i && hActive A B k j then
    if i.val < j.val then A i j - (A k i * A k j + B k i * B k j) / p
    else A j i - (A k j * A k i + B k j * B k i) / p
  else A i j

def elimB {n : Nat} (A B : HMat n) (k : Fin n) (p : Int) (i j : Fin n) : Int :=
  if i.val ≤ k.val ∨ j.val ≤ k.val then 0
  else if i = j then 0
  else if hActive A B k i && hActive A B k j then
    if i.val < j.val then B i j - (A k i * B k j - B k i * A k j) / p
    else -(B j i - (A k j * B k i - B k j * A k i) / p)
  else B i j

def runSchur {n : Nat} (k : Nat) (st : HTable × HTable) : Bool :=
  if hk : k < n then
    let A := hView (n := n) st.1
    let B := hView (n := n) st.2
    let kf : Fin n := ⟨k, hk⟩
    let p := A kf kf
    if p == 0 then
      if (List.finRange n).all (fun j =>
          if k < j.val then A kf j == 0 && B kf j == 0 else true) then
        runSchur (n := n) (k + 1) st
      else false
    else if 0 < p then
      let cnt := hActiveCount A B kf
      runSchur (n := n) (k + 1) (hOfMatrix (elimA A B kf p cnt), hOfMatrix (elimB A B kf p))
    else false
  else true
termination_by n - k

def check {n : Nat} (ts : Terms n) : Bool :=
  let M := commonDen ts * (2 ^ 32)
  let st := buildTablesAux M ts (hZero n, hZero n)
  runSchur (n := n) 0 st

/-- Check an integer symmetric form directly, using a zero imaginary part. -/
def checkSymmetricInt {n : Nat} (A : Fin n → Fin n → Int) : Bool :=
  decide (∀ i j, A i j = A j i) && runSchur (n := n) 0 (hOfMatrix A, hZero n)

noncomputable section

def Atom.eval (z : Fin n → Point) : Atom n → ℝ
  | .norm a => sqNorm (z a)
  | .rod a b => sqDist (z a) (z b)
  | .cross a b => Geometry.Basic.cross (z a) (z b)

def eval (z : Fin n → Point) : Terms n → ℝ
  | [] => 0
  | (q,k)::rest => (q:ℝ)*k.eval z+eval z rest

private def ValidShape (n : Nat) (t : HTable) : Prop :=
  t.size = n ∧ ∀ k (hk : k < t.size), t[k].size = n

private theorem hZero_shape (n : Nat) : ValidShape n (hZero n) := by
  refine ⟨by simp [hZero], fun k hk => ?_⟩
  simp [hZero]

private theorem hView_hZero {n : Nat} (i j : Fin n) : hView (hZero n) i j = 0 := by
  simp [hView, hZero, Array.getD, i.isLt, j.isLt]

private theorem hView_hOfMatrix {n : Nat} (M : HMat n) : hView (hOfMatrix M) = M := by
  funext i j
  simp [hView, hOfMatrix, Array.getD, i.isLt, j.isLt]

private theorem hAdd_shape {n : Nat} {t : HTable} (ht : ValidShape n t) (a b : Fin n) (v : Int) :
    ValidShape n (hAdd t a b v) := by
  have ha : a.val < t.size := by rw [ht.1]; exact a.isLt
  have hb : b.val < t[a.val].size := by rw [ht.2 a.val ha]; exact b.isLt
  simp only [hAdd, ha, hb, ↓reduceDIte]
  refine ⟨by simp [ht.1], fun k hk => ?_⟩
  have hk' : k < t.size := by simpa using hk
  by_cases hka : k = a.val
  · subst hka
    simp [ht.2 a.val ha]
  · rw [Array.getElem_set_ne _ _ (by omega)]
    exact ht.2 k hk'

private theorem hView_hAdd {n : Nat} {t : HTable} (ht : ValidShape n t) (a b i j : Fin n) (v : Int) :
    hView (hAdd t a b v) i j = hView t i j + if i = a ∧ j = b then v else 0 := by
  have ha : a.val < t.size := by rw [ht.1]; exact a.isLt
  have hb : b.val < t[a.val].size := by rw [ht.2 a.val ha]; exact b.isLt
  have hi : i.val < t.size := by rw [ht.1]; exact i.isLt
  have hj : j.val < t[i.val].size := by rw [ht.2 i.val hi]; exact j.isLt
  have hget : ∀ (arr : Array Int) (k : Nat) (hk : k < arr.size), arr.getD k 0 = arr[k] := by
    intro arr k hk; simp [Array.getD, hk]
  have hgetRow : ∀ (tab : HTable) (k : Nat) (hk : k < tab.size), tab.getD k #[] = tab[k] := by
    intro tab k hk; simp [Array.getD, hk]
  have hs' := hAdd_shape ht a b v
  have hi' : i.val < (hAdd t a b v).size := by rw [hs'.1]; exact i.isLt
  have hj' : j.val < (hAdd t a b v)[i.val].size := by rw [hs'.2 i.val hi']; exact j.isLt
  unfold hView
  rw [hgetRow _ i.val hi', hget _ j.val hj', hgetRow t i.val hi, hget _ j.val hj]
  simp only [hAdd, ha, hb, ↓reduceDIte]
  by_cases hia : i = a
  · subst hia
    simp only [Array.getElem_set_self]
    by_cases hjb : j = b
    · subst hjb
      simp
    · have hjb' : b.val ≠ j.val := fun h => hjb (Fin.ext h.symm)
      rw [Array.getElem_set_ne _ _ hjb']
      · simp [hjb]
      · exact hj
  · have hia' : a.val ≠ i.val := fun h => hia (Fin.ext h.symm)
    have hrow : (t.set a.val (t[a.val].set b.val (t[a.val][b.val] + v)))[i.val]'(by simpa using hi) = t[i.val] :=
      Array.getElem_set_ne _ _ hia'
    simp only [hrow, hia, false_and, ↓reduceIte, add_zero]

private def Hermitian {n : Nat} (A B : HMat n) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i j, B i j = -B j i) ∧ (∀ i, B i i = 0)

private def ZeroBefore {n : Nat} (k : Nat) (A B : HMat n) : Prop :=
  ∀ i j : Fin n, i.val < k ∨ j.val < k → A i j = 0 ∧ B i j = 0

private def hQuad {n : Nat} (A B : HMat n) (z : Fin n → Point) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    ((A i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
     (B i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1))

private theorem hQuad_add_A {n : Nat} {t : HTable} (ht : ValidShape n t) (B : HMat n)
    (a b : Fin n) (v : Int) (z : Fin n → Point) :
    hQuad (hView (hAdd t a b v)) B z =
      hQuad (hView t) B z + (v : ℝ) * ((z a).1 * (z b).1 + (z a).2 * (z b).2) := by
  unfold hQuad
  have hterm : ∀ i j : Fin n,
      ((hView (hAdd t a b v) i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
       (B i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1)) =
      (((hView t i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
       (B i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1))) +
      (if i = a ∧ j = b then (v : ℝ) * ((z a).1 * (z b).1 + (z a).2 * (z b).2) else 0) := by
    intro i j
    rw [hView_hAdd ht]
    by_cases hij : i = a ∧ j = b
    · rcases hij with ⟨rfl, rfl⟩
      simp [add_mul]
      ring
    · simp [hij]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · simp
  · intro i _ hia; simp [hia]
  · simp

private theorem hQuad_add_B {n : Nat} (A : HMat n) {t : HTable} (ht : ValidShape n t)
    (a b : Fin n) (v : Int) (z : Fin n → Point) :
    hQuad A (hView (hAdd t a b v)) z =
      hQuad A (hView t) z + (v : ℝ) * ((z a).1 * (z b).2 - (z a).2 * (z b).1) := by
  unfold hQuad
  have hterm : ∀ i j : Fin n,
      ((A i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
       (hView (hAdd t a b v) i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1)) =
      (((A i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
       (hView t i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1))) +
      (if i = a ∧ j = b then (v : ℝ) * ((z a).1 * (z b).2 - (z a).2 * (z b).1) else 0) := by
    intro i j
    rw [hView_hAdd ht]
    by_cases hij : i = a ∧ j = b
    · rcases hij with ⟨rfl, rfl⟩
      simp [add_mul]
      ring
    · simp [hij]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · simp
  · intro i _ hia; simp [hia]
  · simp

private theorem commonDen_pos {n : Nat} (ts : Terms n) : 0 < commonDen ts := by
  induction ts with
  | nil => simp [commonDen]
  | cons item rest ih =>
    rcases item with ⟨q, k⟩
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero q.den_nz (Nat.ne_of_gt ih))

private theorem dvd_commonDen {n : Nat} {ts : Terms n} {item : ℚ × Atom n} (hm : item ∈ ts) :
    item.1.den ∣ commonDen ts := by
  induction ts with
  | nil => cases hm
  | cons hd rest ih =>
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hrest) (Nat.dvd_lcm_right _ _)

private theorem rat_mul_scale_eq {q : ℚ} {M : Nat} (hdvd : q.den ∣ M) :
    ((q.num * Int.ofNat (M / q.den) : Int) : ℝ) = (M : ℝ) * (q : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hmul : q.den * (M / q.den) = M := Nat.mul_div_cancel' hdvd
  have hmulR : (q.den : ℝ) * ((M / q.den : Nat) : ℝ) = (M : ℝ) := by exact_mod_cast hmul
  rw [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Rat.cast_def]
  field_simp [hd]
  rw [← hmulR]; ring

private theorem addAtom_spec {n : Nat} (M : Nat) (st : HTable × HTable) (item : ℚ × Atom n)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (hH : Hermitian (hView (n := n) st.1) (hView (n := n) st.2))
    (hdvd : item.1.den ∣ M) (z : Fin n → Point) :
    let st' := addAtom M st item
    ValidShape n st'.1 ∧ ValidShape n st'.2 ∧
      Hermitian (hView (n := n) st'.1) (hView (n := n) st'.2) ∧
      hQuad (hView (n := n) st'.1) (hView (n := n) st'.2) z =
        hQuad (hView (n := n) st.1) (hView (n := n) st.2) z +
          2 * (M : ℝ) * ((item.1 : ℝ) * item.2.eval z) := by
  rcases item with ⟨q, k⟩
  have hq : ((q.num * Int.ofNat (M / q.den) : Int) : ℝ) = (M : ℝ) * (q : ℝ) := rat_mul_scale_eq hdvd
  cases k with
  | norm a =>
    refine ⟨hAdd_shape hs1 a a _, hs2, ?_, ?_⟩
    · refine ⟨fun i j => ?_, hH.2.1, hH.2.2⟩
      simp only [addAtom, hView_hAdd hs1, hH.1 i j]
      have hcomm : (j = a ∧ i = a) ↔ (i = a ∧ j = a) := and_comm
      simp only [hcomm]
    · simp only [addAtom]
      rw [hQuad_add_A hs1, Int.cast_mul, Int.cast_ofNat, hq]
      simp only [Atom.eval, sqNorm]; ring
  | rod a b =>
    have s1 := hAdd_shape hs1 a a (2 * (q.num * Int.ofNat (M / q.den)))
    have s2 := hAdd_shape s1 b b (2 * (q.num * Int.ofNat (M / q.den)))
    have s3 := hAdd_shape s2 a b (-(2 * (q.num * Int.ofNat (M / q.den))))
    have s4 := hAdd_shape s3 b a (-(2 * (q.num * Int.ofNat (M / q.den))))
    refine ⟨s4, hs2, ?_, ?_⟩
    · refine ⟨fun i j => ?_, hH.2.1, hH.2.2⟩
      simp only [addAtom, hView_hAdd s3, hView_hAdd s2, hView_hAdd s1, hView_hAdd hs1, hH.1 i j]
      have hcomm1 : (j = a ∧ i = a) ↔ (i = a ∧ j = a) := and_comm
      have hcomm2 : (j = b ∧ i = b) ↔ (i = b ∧ j = b) := and_comm
      have hcomm3 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
      have hcomm4 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
      simp only [hcomm1, hcomm2, hcomm3, hcomm4]
      ring
    · simp only [addAtom]
      rw [hQuad_add_A s3, hQuad_add_A s2, hQuad_add_A s1, hQuad_add_A hs1]
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat, hq, Atom.eval, sqDist]
      ring
  | cross a b =>
    have s1 := hAdd_shape hs2 a b (q.num * Int.ofNat (M / q.den))
    have s2 := hAdd_shape s1 b a (-(q.num * Int.ofNat (M / q.den)))
    refine ⟨hs1, s2, ?_, ?_⟩
    · refine ⟨hH.1, fun i j => ?_, fun i => ?_⟩
      · simp only [addAtom, hView_hAdd s1, hView_hAdd hs2, hH.2.1 i j]
        have hcomm1 : (j = a ∧ i = b) ↔ (i = b ∧ j = a) := and_comm
        have hcomm2 : (j = b ∧ i = a) ↔ (i = a ∧ j = b) := and_comm
        simp only [hcomm1, hcomm2]
        split_ifs <;> ring
      · simp only [addAtom, hView_hAdd s1, hView_hAdd hs2, hH.2.2 i]
        have hcomm : (i = b ∧ i = a) ↔ (i = a ∧ i = b) := and_comm
        simp only [hcomm]
        split_ifs <;> ring
    · simp only [addAtom]
      rw [hQuad_add_B _ s1, hQuad_add_B _ hs2]
      simp only [Int.cast_neg, hq, Atom.eval, Geometry.Basic.cross]
      ring

private theorem buildTablesAux_spec {n : Nat} (M : Nat) (ts : Terms n) (st : HTable × HTable)
    (hs1 : ValidShape n st.1) (hs2 : ValidShape n st.2)
    (hH : Hermitian (hView (n := n) st.1) (hView (n := n) st.2))
    (hdvd : ∀ item ∈ ts, item.1.den ∣ M) (z : Fin n → Point) :
    let st' := buildTablesAux M ts st
    Hermitian (hView (n := n) st'.1) (hView (n := n) st'.2) ∧
      hQuad (hView (n := n) st'.1) (hView (n := n) st'.2) z =
        hQuad (hView (n := n) st.1) (hView (n := n) st.2) z + 2 * (M : ℝ) * eval z ts := by
  induction ts generalizing st with
  | nil =>
    exact ⟨hH, by simp [buildTablesAux, eval]⟩
  | cons item rest ih =>
    have h1 := addAtom_spec M st item hs1 hs2 hH (hdvd item (by simp)) z
    have h2 := ih (addAtom M st item) h1.1 h1.2.1 h1.2.2.1
      (fun x hx => hdvd x (List.mem_cons_of_mem _ hx))
    refine ⟨h2.1, ?_⟩
    rcases item with ⟨q, k⟩
    simp only [buildTablesAux, eval]
    linarith only [h1.2.2.2, h2.2]

private theorem elim_hermitian {n : Nat} (A B : HMat n) (k : Fin n) (p : Int) (cnt : Nat)
    (hH : Hermitian A B) : Hermitian (elimA A B k p cnt) (elimB A B k p) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · unfold elimA
    by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
    · have h0' : j.val ≤ k.val ∨ i.val ≤ k.val := h0.symm
      simp only [h0, h0', ↓reduceIte]
    · have h0' : ¬(j.val ≤ k.val ∨ i.val ≤ k.val) := fun h => h0 h.symm
      simp only [h0, h0', ↓reduceIte]
      by_cases hij : i = j
      · subst hij; rfl
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, Bool.and_comm (hActive A B k i)]
        by_cases ha : hActive A B k j && hActive A B k i
        · simp only [ha, ↓reduceIte]
          by_cases hlt : i.val < j.val
          · have hgt : ¬(j.val < i.val) := by omega
            simp only [hlt, hgt, ↓reduceIte]
          · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne hij; omega
            simp only [hlt, hgt, ↓reduceIte]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, hH.1 i j]
  · unfold elimB
    by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
    · have h0' : j.val ≤ k.val ∨ i.val ≤ k.val := h0.symm
      simp only [h0, h0', ↓reduceIte, neg_zero]
    · have h0' : ¬(j.val ≤ k.val ∨ i.val ≤ k.val) := fun h => h0 h.symm
      simp only [h0, h0', ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, Bool.and_comm (hActive A B k i)]
        by_cases ha : hActive A B k j && hActive A B k i
        · simp only [ha, ↓reduceIte]
          by_cases hlt : i.val < j.val
          · have hgt : ¬(j.val < i.val) := by omega
            simp only [hlt, hgt, ↓reduceIte, neg_neg]
          · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne hij; omega
            simp only [hlt, hgt, ↓reduceIte]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte, hH.2.1 i j]
  · unfold elimB
    by_cases h0 : i.val ≤ k.val ∨ i.val ≤ k.val <;> simp only [h0, ↓reduceIte]

private theorem elim_zeroBefore {n : Nat} (A B : HMat n) (k : Fin n) (p : Int) (cnt : Nat) :
    ZeroBefore (k.val + 1) (elimA A B k p cnt) (elimB A B k p) := by
  intro i j hij
  have hle : i.val ≤ k.val ∨ j.val ≤ k.val := by omega
  simp only [elimA, elimB, hle, ↓reduceIte, and_self]

private theorem pair_err_nonneg {a b xi yi xj yj : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    0 ≤ (xi^2 + yi^2 + xj^2 + yj^2) + a * (xi * xj + yi * yj) + b * (xi * yj - yi * xj) := by
  rcases abs_le.mp ha with ⟨ha1, ha2⟩
  rcases abs_le.mp hb with ⟨hb1, hb2⟩
  have h1 : 0 ≤ (xi^2 + xj^2)/2 + a * (xi * xj) := by
    nlinarith [sq_nonneg (xi + xj), sq_nonneg (xi - xj), mul_nonneg (show 0 ≤ 1 - a by linarith) (sq_nonneg (xi + xj)),
      mul_nonneg (show 0 ≤ 1 + a by linarith) (sq_nonneg (xi - xj))]
  have h2 : 0 ≤ (yi^2 + yj^2)/2 + a * (yi * yj) := by
    nlinarith [sq_nonneg (yi + yj), sq_nonneg (yi - yj), mul_nonneg (show 0 ≤ 1 - a by linarith) (sq_nonneg (yi + yj)),
      mul_nonneg (show 0 ≤ 1 + a by linarith) (sq_nonneg (yi - yj))]
  have h3 : 0 ≤ (xi^2 + yj^2)/2 + b * (xi * yj) := by
    nlinarith [sq_nonneg (xi + yj), sq_nonneg (xi - yj), mul_nonneg (show 0 ≤ 1 - b by linarith) (sq_nonneg (xi + yj)),
      mul_nonneg (show 0 ≤ 1 + b by linarith) (sq_nonneg (xi - yj))]
  have h4 : 0 ≤ (yi^2 + xj^2)/2 - b * (yi * xj) := by
    nlinarith [sq_nonneg (yi + xj), sq_nonneg (yi - xj), mul_nonneg (show 0 ≤ 1 - b by linarith) (sq_nonneg (yi - xj)),
      mul_nonneg (show 0 ≤ 1 + b by linarith) (sq_nonneg (yi + xj))]
  linarith only [h1, h2, h3, h4]

private theorem ediv_err_abs_le_one {a p : Int} (hp : 0 < p) :
    |((a / p : Int) : ℝ) - (a : ℝ) / (p : ℝ)| ≤ 1 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hmod0 : (0 : Int) ≤ a % p := Int.emod_nonneg a (ne_of_gt hp)
  have hmodlt : a % p < p := Int.emod_lt_of_pos a hp
  have hdiv : p * (a / p) + a % p = a := Int.mul_ediv_add_emod a p
  have hdivR : (p : ℝ) * ((a / p : Int) : ℝ) + ((a % p : Int) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hmod0R : (0 : ℝ) ≤ ((a % p : Int) : ℝ) := by exact_mod_cast hmod0
  have hmodltR : ((a % p : Int) : ℝ) < (p : ℝ) := by exact_mod_cast hmodlt
  have heq : ((a / p : Int) : ℝ) - (a : ℝ) / (p : ℝ) = -(((a % p : Int) : ℝ) / (p : ℝ)) := by
    field_simp [ne_of_gt hpR]
    linarith only [hdivR]
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hmod0R hpR.le)]
  exact (div_le_one hpR).mpr hmodltR.le

private theorem ceil_ediv_ge {a p : Int} (hp : 0 < p) :
    (a : ℝ) / (p : ℝ) ≤ (((a + p - 1) / p : Int) : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hle : a ≤ p * ((a + p - 1) / p) := by
    have h1 := Int.mul_ediv_add_emod (a + p - 1) p
    have h2 := Int.emod_lt_of_pos (a + p - 1) hp
    omega
  have hleR : (a : ℝ) ≤ (p : ℝ) * (((a + p - 1) / p : Int) : ℝ) := by exact_mod_cast hle
  exact (div_le_iff₀ hpR).mpr (by linarith only [hleR])

private theorem hActiveCount_eq {n : Nat} (A B : HMat n) (k : Fin n) :
    hActiveCount A B k = (Finset.univ.filter (fun j : Fin n => hActive A B k j = true)).card := by
  unfold hActiveCount
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext j
  simp

private theorem elim_quad_le {n : Nat} (A B : HMat n) (k : Fin n)
    (hH : Hermitian A B) (hZ : ZeroBefore k.val A B) (hp : 0 < A k k) (z : Fin n → Point) :
    hQuad (elimA A B k (A k k) (hActiveCount A B k)) (elimB A B k (A k k)) z ≤ hQuad A B z := by
  set p := A k k
  set pR : ℝ := (p : ℝ)
  have hpR : 0 < pR := Int.cast_pos.mpr hp
  set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => hActive A B k j = true)
  have hcnt : hActiveCount A B k = S.card := hActiveCount_eq A B k
  let dot (i j : Fin n) : ℝ := (z i).1 * (z j).1 + (z i).2 * (z j).2
  let crs (i j : Fin n) : ℝ := (z i).1 * (z j).2 - (z i).2 * (z j).1
  let term (M N : HMat n) (i j : Fin n) : ℝ := (M i j : ℝ) * dot i j + (N i j : ℝ) * crs i j
  -- Step 1: Split hQuad A B z into pivot k and remaining indices (> k)
  let u : ℝ := ∑ i : Fin n, if k.val < i.val then (A k i : ℝ) * (z i).1 + (B k i : ℝ) * (z i).2 else 0
  let v : ℝ := ∑ i : Fin n, if k.val < i.val then (A k i : ℝ) * (z i).2 - (B k i : ℝ) * (z i).1 else 0
  have hsplit : hQuad A B z =
      pR * ((z k).1^2 + (z k).2^2) + 2 * ((z k).1 * u + (z k).2 * v) +
      ∑ i : Fin n, ∑ j : Fin n, if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, term A B i j) =
        (if i = k then pR * ((z k).1^2 + (z k).2^2) +
          ∑ j : Fin n, if k.val < j.val then term A B k j else 0
         else if k.val < i.val then term A B i k +
          ∑ j : Fin n, if k.val < j.val then term A B i j else 0
         else 0) := by
      intro i
      by_cases hil : i.val < k.val
      · have hik : i ≠ k := fun h => by subst h; omega
        have hgt : ¬(k.val < i.val) := by omega
        simp only [hik, hgt, ↓reduceIte]
        exact Finset.sum_eq_zero (fun j _ => by
          have hz := hZ i j (Or.inl hil)
          simp [term, hz.1, hz.2])
      · by_cases hik : i = k
        · subst i
          simp only [↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hkk : term A B k k = pR * ((z k).1^2 + (z k).2^2) := by
            simp only [term, dot, crs, hH.2.2 k, p, pR, Int.cast_zero, zero_mul, add_zero]; ring
          rw [hkk]
          congr 1
          rw [← Finset.sum_filter]
          apply Finset.sum_bij_ne_zero (fun j _ _ => j)
          · intro j hj hne
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            have hnotlt : ¬(j.val < k.val) := fun hlt => by
              have hz := hZ k j (Or.inr hlt)
              exact hne (by simp [term, hz.1, hz.2])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Fin.val_ne_of_ne hjk; omega⟩
          · intro _ _ _ _ _ _ h; exact h
          · intro j hj hne
            have hlt : k.val < j.val := (Finset.mem_filter.mp hj).2
            exact ⟨j, Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩, hne, rfl⟩
          · intro _ _ _; rfl
        · have hgt : k.val < i.val := by have := Fin.val_ne_of_ne hik; omega
          simp only [hik, hgt, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          congr 1
          rw [← Finset.sum_filter]
          apply Finset.sum_bij_ne_zero (fun j _ _ => j)
          · intro j hj hne
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            have hnotlt : ¬(j.val < k.val) := fun hlt => by
              have hz := hZ i j (Or.inr hlt)
              exact hne (by simp [term, hz.1, hz.2])
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Fin.val_ne_of_ne hjk; omega⟩
          · intro _ _ _ _ _ _ h; exact h
          · intro j hj hne
            have hlt : k.val < j.val := (Finset.mem_filter.mp hj).2
            exact ⟨j, Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩, hne, rfl⟩
          · intro _ _ _; rfl
    have hsym_k : ∀ i : Fin n, term A B i k = term A B k i := by
      intro i
      simp only [term, dot, crs, hH.1 i k, hH.2.1 i k, Int.cast_neg]
      ring
    have hkuv : (∑ j : Fin n, if k.val < j.val then term A B k j else 0) = (z k).1 * u + (z k).2 * v := by
      simp only [u, v, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hkj : k.val < j.val
      · simp only [hkj, ↓reduceIte, term, dot, crs]; ring
      · simp [hkj]
    have hrem : (∑ i : Fin n, ∑ j : Fin n, if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) =
        ∑ i : Fin n, if k.val < i.val then (∑ j : Fin n, if k.val < j.val then term A B i j else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hki : k.val < i.val
      · simp only [hki, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hkj : k.val < j.val
        · have hnot : ¬(i.val ≤ k.val ∨ j.val ≤ k.val) := by omega
          simp only [hkj, hnot, ↓reduceIte]
        · have hyes : i.val ≤ k.val ∨ j.val ≤ k.val := by omega
          simp only [hkj, hyes, ↓reduceIte]
      · simp only [hki, ↓reduceIte]
        exact Finset.sum_eq_zero (fun j _ => by
          have hle : i.val ≤ k.val ∨ j.val ≤ k.val := by omega
          simp only [hle, ↓reduceIte])
    unfold hQuad
    simp_rw [show ∀ i j, ((A i j : ℝ) * ((z i).1 * (z j).1 + (z i).2 * (z j).2) +
        (B i j : ℝ) * ((z i).1 * (z j).2 - (z i).2 * (z j).1)) = term A B i j from fun _ _ => rfl]
    simp_rw [hrow]
    rw [hrem, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have herase : (∑ i ∈ Finset.univ.erase k,
        if i = k then pR * ((z k).1^2 + (z k).2^2) + ∑ j : Fin n, if k.val < j.val then term A B k j else 0
        else if k.val < i.val then term A B i k + ∑ j : Fin n, if k.val < j.val then term A B i j else 0
        else 0) =
      (∑ i : Fin n, if k.val < i.val then term A B k i else 0) +
      (∑ i : Fin n, if k.val < i.val then ∑ j : Fin n, if k.val < j.val then term A B i j else 0 else 0) := by
      symm
      rw [← Finset.sum_add_distrib]
      have hk0 : (if k.val < k.val then term A B k k else 0) +
          (if k.val < k.val then ∑ j : Fin n, if k.val < j.val then term A B k j else 0 else 0) = 0 := by simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk0, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      by_cases hki : k.val < i.val
      · simp [hik, hki, hsym_k]
      · simp [hik, hki]
    rw [herase, hkuv]
    ring
  -- Step 2: Complete the square on pivot k
  have hcs : -(u^2 + v^2) / pR ≤ pR * ((z k).1^2 + (z k).2^2) + 2 * ((z k).1 * u + (z k).2 * v) := by
    have hsq : 0 ≤ ((pR * (z k).1 + u)^2 + (pR * (z k).2 + v)^2) / pR := by positivity
    have hid : ((pR * (z k).1 + u)^2 + (pR * (z k).2 + v)^2) / pR =
        pR * ((z k).1^2 + (z k).2^2) + 2 * ((z k).1 * u + (z k).2 * v) + (u^2 + v^2) / pR := by
      field_simp [ne_of_gt hpR]; ring
    rw [neg_div]
    linarith only [hsq, hid]
  -- Step 3: Expand (u^2 + v^2) / pR over active pairs
  have huv_expand : (u^2 + v^2) / pR =
      ∑ i : Fin n, ∑ j : Fin n,
        if i.val ≤ k.val ∨ j.val ≤ k.val then 0
        else if hActive A B k i && hActive A B k j then
          (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
           ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
        else 0 := by
    have hu2 : u^2 = ∑ i : Fin n, ∑ j : Fin n,
        (if k.val < i.val then (A k i : ℝ) * (z i).1 + (B k i : ℝ) * (z i).2 else 0) *
        (if k.val < j.val then (A k j : ℝ) * (z j).1 + (B k j : ℝ) * (z j).2 else 0) := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    have hv2 : v^2 = ∑ i : Fin n, ∑ j : Fin n,
        (if k.val < i.val then (A k i : ℝ) * (z i).2 - (B k i : ℝ) * (z i).1 else 0) *
        (if k.val < j.val then (A k j : ℝ) * (z j).2 - (B k j : ℝ) * (z j).1 else 0) := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    rw [hu2, hv2, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
    · rcases h0 with hi | hj
      · have h1 : ¬(k.val < i.val) := by omega
        simp [h1, hi]
      · have h1 : ¬(k.val < j.val) := by omega
        simp [h1, hj]
    · have hi : k.val < i.val := by omega
      have hj : k.val < j.val := by omega
      simp only [h0, hi, hj, ↓reduceIte]
      by_cases ha : hActive A B k i && hActive A B k j
      · simp only [ha, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_mul, dot, crs]
        field_simp [ne_of_gt hpR]; ring
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        have hzero : (A k i = 0 ∧ B k i = 0) ∨ (A k j = 0 ∧ B k j = 0) := by
          simp only [hActive, hi, hj, decide_true, Bool.true_and, Bool.and_eq_true,
            Bool.or_eq_true, bne_iff_ne, ne_eq, not_and_or, not_or, not_not] at ha
          exact ha
        rcases hzero with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  -- Step 4: Exact Schur minus rounded Schur is nonnegative!
  have hdiff_nonneg :
      0 ≤ (∑ i : Fin n, ∑ j : Fin n,
            ((if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
             (if i.val ≤ k.val ∨ j.val ≤ k.val then 0
              else if hActive A B k i && hActive A B k j then
                (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
                 ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
              else 0))) -
          hQuad (elimA A B k p (hActiveCount A B k)) (elimB A B k p) z := by
    have hq_elim : hQuad (elimA A B k p (hActiveCount A B k)) (elimB A B k p) z =
        ∑ i : Fin n, ∑ j : Fin n, term (elimA A B k p (hActiveCount A B k)) (elimB A B k p) i j := rfl
    rw [hq_elim, ← Finset.sum_sub_distrib]
    have hsub_in : ∀ i : Fin n,
        (∑ j : Fin n, ((if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
          (if i.val ≤ k.val ∨ j.val ≤ k.val then 0
           else if hActive A B k i && hActive A B k j then
             (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
              ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
           else 0))) -
        (∑ j : Fin n, term (elimA A B k p (hActiveCount A B k)) (elimB A B k p) i j) =
        ∑ j : Fin n,
          ((if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
           (if i.val ≤ k.val ∨ j.val ≤ k.val then 0
            else if hActive A B k i && hActive A B k j then
              (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
               ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
            else 0) -
           term (elimA A B k p (hActiveCount A B k)) (elimB A B k p) i j) :=
      fun _ => (Finset.sum_sub_distrib _ _).symm
    rw [Finset.sum_congr rfl (fun i _ => hsub_in i)]
    -- Compare against the manifestly nonnegative sum of pair errors over active ordered pairs i ≠ j
    let pairTerm (i j : Fin n) : ℝ :=
      if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
        let a := if i.val < j.val then
          (((A k i * A k j + B k i * B k j) / p : Int) : ℝ) -
            ((A k i * A k j + B k i * B k j : Int) : ℝ) / pR
        else
          (((A k j * A k i + B k j * B k i) / p : Int) : ℝ) -
            ((A k j * A k i + B k j * B k i : Int) : ℝ) / pR
        let b := if i.val < j.val then
          (((A k i * B k j - B k i * A k j) / p : Int) : ℝ) -
            ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR
        else
          -((((A k j * B k i - B k j * A k i) / p : Int) : ℝ) -
            ((A k j * B k i - B k j * A k i : Int) : ℝ) / pR)
        ((z i).1^2 + (z i).2^2 + (z j).1^2 + (z j).2^2) + a * dot i j + b * crs i j
      else 0
    have hpair_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, pairTerm i j := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      dsimp only [pairTerm]
      split_ifs with hcond hlt
      · exact pair_err_nonneg (ediv_err_abs_le_one hp) (ediv_err_abs_le_one hp)
      · exact pair_err_nonneg (ediv_err_abs_le_one hp) (by rw [abs_neg]; exact ediv_err_abs_le_one hp)
      · exact le_rfl
    -- Rewrite the diagonal debit sum as sum over active off-diagonal pairs
    have hdebit_sum :
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
            ((z i).1^2 + (z i).2^2 + (z j).1^2 + (z j).2^2) else 0) =
        ∑ i : Fin n, if hActive A B k i = true then
          2 * ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0 := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
              ((z i).1^2 + (z i).2^2) else 0) =
          ∑ i : Fin n, if hActive A B k i = true then
            ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hi : hActive A B k i = true
        · simp only [hi, ↓reduceIte, true_and]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; norm_cast
          have heq : Finset.univ.filter (fun j : Fin n => i ≠ j ∧ hActive A B k j = true) = S.erase i := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
            exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [heq, Finset.card_erase_of_mem hiS, hcnt]
        · simp [hi]
      have h2 : (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
              ((z j).1^2 + (z j).2^2) else 0) =
          ∑ i : Fin n, if hActive A B k i = true then
            ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0 := by
        rw [← h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          by_cases hi : hActive A B k i = true <;> by_cases hj : hActive A B k j = true <;>
            simp [hji, hij, hi, hj]
      have hsplit2 : (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
              ((z i).1^2 + (z i).2^2 + (z j).1^2 + (z j).2^2) else 0) =
          (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then ((z i).1^2 + (z i).2^2) else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then ((z j).1^2 + (z j).2^2) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        split_ifs <;> ring
      rw [hsplit2, h1, h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
    -- Split actual LHS into off-diagonal error + diagonal excess
    have hlhs_ge :
        (∑ i : Fin n, ∑ j : Fin n, pairTerm i j) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          ((if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
           (if i.val ≤ k.val ∨ j.val ≤ k.val then 0
            else if hActive A B k i && hActive A B k j then
              (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
               ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
            else 0) -
           term (elimA A B k p (hActiveCount A B k)) (elimB A B k p) i j) := by
      -- Express pairTerm as (norm-debit) + (off-diag error)
      have hpair_eq : (∑ i : Fin n, ∑ j : Fin n, pairTerm i j) =
          (∑ i : Fin n, if hActive A B k i = true then
            2 * ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true then
              (if i.val < j.val then
                ((((A k i * A k j + B k i * B k j) / p : Int) : ℝ) -
                  ((A k i * A k j + B k i * B k j : Int) : ℝ) / pR) * dot i j +
                ((((A k i * B k j - B k i * A k j) / p : Int) : ℝ) -
                  ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR) * crs i j
               else
                ((((A k j * A k i + B k j * B k i) / p : Int) : ℝ) -
                  ((A k j * A k i + B k j * B k i : Int) : ℝ) / pR) * dot i j -
                ((((A k j * B k i - B k j * A k i) / p : Int) : ℝ) -
                  ((A k j * B k i - B k j * A k i : Int) : ℝ) / pR) * crs i j)
            else 0) := by
        rw [← hdebit_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        dsimp only [pairTerm]
        split_ifs <;> ring
      rw [hpair_eq]
      -- Put diagonal sum inside the double sum via (if i = j then ... else 0)
      have hdiag_double : (∑ i : Fin n, if hActive A B k i = true then
            2 * ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            if i = j ∧ hActive A B k i = true then
              2 * ((hActiveCount A B k - 1 : Nat) : ℝ) * ((z i).1^2 + (z i).2^2) else 0 := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      rw [hdiag_double, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro j _
      by_cases h0 : i.val ≤ k.val ∨ j.val ≤ k.val
      · have hact : ¬(hActive A B k i = true ∧ hActive A B k j = true) := by
          intro ⟨ha, hb⟩
          simp only [hActive, Bool.and_eq_true, decide_eq_true_eq] at ha hb
          omega
        have hdiag0 : ¬(i = j ∧ hActive A B k i = true) := by
          intro ⟨heq, ha⟩
          subst heq
          simp only [hActive, Bool.and_eq_true, decide_eq_true_eq] at ha
          omega
        have hne_act : ¬(i ≠ j ∧ hActive A B k i = true ∧ hActive A B k j = true) :=
          fun hc => hact hc.2
        simp only [h0, hdiag0, hne_act, ↓reduceIte, term, elimA, elimB, Int.cast_zero, zero_mul, add_zero, sub_self, le_refl]
      · have hki : k.val < i.val := by omega
        have hkj : k.val < j.val := by omega
        by_cases hij : i = j
        · subst hij
          simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero, Bool.and_self]
          by_cases ha : hActive A B k i = true
          · simp only [ha, true_and, ↓reduceIte, term, elimA, elimB, h0, hH.2.2 i,
              Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast,
              Int.cast_zero, zero_mul, add_zero]
            have hceil := ceil_ediv_ge (a := A k i * A k i + B k i * B k i) hp
            have hdot : dot i i = (z i).1^2 + (z i).2^2 := by simp [dot]; ring
            have hcrs : crs i i = 0 := by simp [crs]; ring
            rw [hcrs, mul_zero, add_zero, hdot]
            have hmul := mul_le_mul_of_nonneg_right hceil (show 0 ≤ (z i).1^2 + (z i).2^2 by positivity)
            simp only [Int.cast_add, Int.cast_mul] at hmul ⊢
            linarith only [hmul]
          · simp only [ha, and_false, Bool.false_eq_true, ↓reduceIte, term, elimA, elimB, h0,
              hH.2.2 i, Int.cast_zero, zero_mul, add_zero, sub_zero, sub_self, le_refl]
        · simp only [hij, false_and, ↓reduceIte, zero_add, h0]
          by_cases ha : hActive A B k i = true ∧ hActive A B k j = true
          · simp only [hij, ne_eq, not_false_eq_true, ha.1, ha.2, and_self, Bool.true_and, ↓reduceIte,
              term, elimA, elimB, h0]
            by_cases hlt : i.val < j.val
            · simp only [hlt, ↓reduceIte, Int.cast_sub]
              ring_nf; exact le_rfl
            · simp only [hlt, ↓reduceIte, Int.cast_neg, Int.cast_sub, hH.1 j i, hH.2.1 j i]
              have hAeq : ((A k j * A k i + B k j * B k i : Int) : ℝ) =
                  ((A k i * A k j + B k i * B k j : Int) : ℝ) := by push_cast; ring
              have hBeq : ((A k j * B k i - B k j * A k i : Int) : ℝ) =
                  -((A k i * B k j - B k i * A k j : Int) : ℝ) := by push_cast; ring
              have hBeq' : (↑(A k j * B k i) - ↑(B k j * A k i) : ℝ) =
                  -(↑(A k i * B k j) - ↑(B k i * A k j) : ℝ) := by push_cast; ring
              rw [hAeq, hBeq']
              ring_nf; exact le_rfl
          · have hab : (hActive A B k i && hActive A B k j) = false := by
              cases h1 : hActive A B k i
              · rfl
              · cases h2 : hActive A B k j
                · rfl
                · exact False.elim (ha ⟨h1, h2⟩)
            simp only [hij, ne_eq, not_false_eq_true, ha, and_false, hab, Bool.false_eq_true,
              ↓reduceIte, term, elimA, elimB, h0, sub_zero, sub_self, le_refl]
    linarith only [hpair_nonneg, hlhs_ge]
  -- Combine Steps 1-4
  rw [hsplit]
  have hcomb : (∑ i : Fin n, ∑ j : Fin n, if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
      (u^2 + v^2) / pR =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i.val ≤ k.val ∨ j.val ≤ k.val then 0 else term A B i j) -
         (if i.val ≤ k.val ∨ j.val ≤ k.val then 0
          else if hActive A B k i && hActive A B k j then
            (((A k i * A k j + B k i * B k j : Int) : ℝ) / pR * dot i j +
             ((A k i * B k j - B k i * A k j : Int) : ℝ) / pR * crs i j)
          else 0)) := by
    rw [huv_expand, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_sub_distrib]
  have hcs' : -((u^2 + v^2) / pR) ≤ pR * ((z k).1^2 + (z k).2^2) + 2 * ((z k).1 * u + (z k).2 * v) := by
    rwa [← neg_div]
  linarith only [hcs', hdiff_nonneg, hcomb]

private theorem runSchur_sound {n : Nat} (k : Nat) (st : HTable × HTable)
    (hH : Hermitian (hView (n := n) st.1) (hView (n := n) st.2))
    (hZ : ZeroBefore k (hView (n := n) st.1) (hView (n := n) st.2))
    (hrun : runSchur (n := n) k st = true) (z : Fin n → Point) :
    0 ≤ hQuad (hView (n := n) st.1) (hView (n := n) st.2) z := by
  unfold runSchur at hrun
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte] at hrun
    let A := hView (n := n) st.1
    let B := hView (n := n) st.2
    let kf : Fin n := ⟨k, hk⟩
    change (if (A kf kf == 0) = true then
      if ((List.finRange n).all fun j => if k < j.val then A kf j == 0 && B kf j == 0 else true) = true then
        runSchur (n := n) (k + 1) st else false
      else if 0 < A kf kf then
        runSchur (n := n) (k + 1) (hOfMatrix (elimA A B kf (A kf kf) (hActiveCount A B kf)),
          hOfMatrix (elimB A B kf (A kf kf)))
      else false) = true at hrun
    by_cases hp0 : A kf kf = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte] at hrun
      by_cases hzero : ((List.finRange n).all fun j => if k < j.val then A kf j == 0 && B kf j == 0 else true) = true
      · simp only [hzero, ↓reduceIte] at hrun
        have hZ' : ZeroBefore (k + 1) A B := by
          have hall : ∀ j : Fin n, k < j.val → A kf j = 0 ∧ B kf j = 0 := by
            intro j hkj
            have h1 := List.all_eq_true.mp hzero j (List.mem_finRange j)
            simpa [hkj] using h1
          have hrowk : ∀ j : Fin n, A kf j = 0 ∧ B kf j = 0 := by
            intro j
            by_cases hlt : j.val < k
            · exact hZ kf j (Or.inr hlt)
            · by_cases heq : j.val = k
              · have hjeq : j = kf := Fin.ext heq
                subst hjeq
                exact ⟨hp0, hH.2.2 kf⟩
              · exact hall j (by omega)
          intro i j hij
          rcases hij with hi | hj
          · by_cases hi' : i.val < k
            · exact hZ i j (Or.inl hi')
            · have hieq : i = kf := Fin.ext (show i.val = k by omega)
              subst hieq; exact hrowk j
          · by_cases hj' : j.val < k
            · exact hZ i j (Or.inr hj')
            · have hjeq : j = kf := Fin.ext (show j.val = k by omega)
              subst hjeq
              have hr := hrowk i
              exact ⟨(hH.1 i kf).trans hr.1, by
                change hView st.2 i kf = 0
                rw [hH.2.1 i kf]
                change -B kf i = 0
                rw [hr.2, neg_zero]⟩
        exact runSchur_sound (k + 1) st hH hZ' hrun z
      · simp only [hzero, ↓reduceIte, Bool.false_eq_true] at hrun
    · have hp0b : (A kf kf == 0) = false := beq_false_of_ne hp0
      simp only [hp0b, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hppos : 0 < A kf kf
      · simp only [hppos, ↓reduceIte] at hrun
        let nextSt := (hOfMatrix (elimA A B kf (A kf kf) (hActiveCount A B kf)),
                       hOfMatrix (elimB A B kf (A kf kf)))
        have hH' : Hermitian (hView (n := n) nextSt.1) (hView (n := n) nextSt.2) := by
          simpa only [nextSt, hView_hOfMatrix] using elim_hermitian A B kf (A kf kf) (hActiveCount A B kf) hH
        have hZ' : ZeroBefore (k + 1) (hView (n := n) nextSt.1) (hView (n := n) nextSt.2) := by
          simpa only [nextSt, hView_hOfMatrix] using elim_zeroBefore A B kf (A kf kf) (hActiveCount A B kf)
        have hih := runSchur_sound (k + 1) nextSt hH' hZ' hrun z
        have hle := elim_quad_le A B kf hH hZ hppos z
        have hih' : 0 ≤ hQuad (elimA A B kf (A kf kf) (hActiveCount A B kf)) (elimB A B kf (A kf kf)) z := by
          simpa only [nextSt, hView_hOfMatrix] using hih
        exact hih'.trans hle
      · simp only [hppos, ↓reduceIte, Bool.false_eq_true] at hrun
  · have hzero_all : hQuad (hView (n := n) st.1) (hView (n := n) st.2) z = 0 := by
      unfold hQuad
      exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by
        have hz := hZ i j (Or.inl (by omega))
        simp [hz.1, hz.2]))
    linarith only [hzero_all]
termination_by n - k

theorem check_sound (ts : Terms n) (h : check ts = true)
    (z : Fin n → Point) : 0 ≤ eval z ts := by
  unfold check at h
  set M := commonDen ts * (2 ^ 32)
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by
    have : 0 < M := Nat.mul_pos (commonDen_pos ts) (by positivity)
    have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast this
    linarith
  have hH0 : Hermitian (hView (n := n) (hZero n)) (hView (n := n) (hZero n)) :=
    ⟨fun i j => by simp [hView_hZero], fun i j => by simp [hView_hZero], fun i => by simp [hView_hZero]⟩
  have hspec := buildTablesAux_spec M ts (hZero n, hZero n) (hZero_shape n) (hZero_shape n) hH0
    (fun item hm => dvd_mul_of_dvd_left (dvd_commonDen hm) _) z
  have hZ0 : ZeroBefore 0 (hView (n := n) (buildTablesAux M ts (hZero n, hZero n)).1)
      (hView (n := n) (buildTablesAux M ts (hZero n, hZero n)).2) := by
    intro i j hij; omega
  have hnonneg := runSchur_sound 0 (buildTablesAux M ts (hZero n, hZero n)) hspec.1 hZ0 h z
  have hq0 : hQuad (hView (n := n) (hZero n)) (hView (n := n) (hZero n)) z = 0 := by
    unfold hQuad
    exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => by simp [hView_hZero]))
  rw [hspec.2, hq0, zero_add] at hnonneg
  nlinarith only [hnonneg, hMpos]

theorem checkSymmetricInt_sound (A : Fin n → Fin n → Int) (h : checkSymmetricInt A = true)
    (v : Fin n → ℝ) : 0 ≤ ∑ i, ∑ j, (A i j : ℝ) * v i * v j := by
  obtain ⟨symm, checked⟩ := Bool.and_eq_true_iff.mp h
  have hs : ∀ i j, A i j = A j i := of_decide_eq_true symm
  have hermitian : Hermitian (hView (n := n) (hOfMatrix A)) (hView (hZero n)) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hView_hOfMatrix] using hs
    · intro i j
      simp only [hView_hZero, neg_zero]
    · exact fun i => hView_hZero i i
  have initial : ZeroBefore 0 (hView (n := n) (hOfMatrix A)) (hView (hZero n)) := by
    intro i j tooSmall
    omega
  have nonneg := runSchur_sound 0 (hOfMatrix A, hZero n) hermitian initial checked
    (fun i => (v i, 0))
  simpa only [hQuad, hView_hOfMatrix, hView_hZero, Int.cast_zero, mul_zero, zero_mul,
    add_zero, sub_zero, mul_assoc] using nonneg

end
end DiskCovering.Energy.Schur.Exact.HermitianSchur
