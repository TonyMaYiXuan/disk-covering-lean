module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaConsumer
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaConsumer
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
open Bridge.Receiver.BridgeLeaf (Slot rest)
open DiskCovering.N29.Lower.Residual.Receiver (edges outer prices)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast

private def lcmDenF {v : ℕ} : Terms v → ℕ
  | [] => 1
  | t :: rest => Nat.lcm t.1.den (lcmDenF rest)

private theorem lcmDenF_pos {v : ℕ} (L : Terms v) : 0 < lcmDenF L := by
  induction L with
  | nil => simp [lcmDenF]
  | cons t rest ih => exact Nat.lcm_pos t.1.den_pos ih

private theorem lcmDenF_dvd {v : ℕ} (L : Terms v) : ∀ t ∈ L, t.1.den ∣ lcmDenF L := by
  induction L with
  | nil => intro t ht; cases ht
  | cons t rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih x hrest) (Nat.dvd_lcm_right _ _)

private def scaleCoeffF (den : ℕ) (q : ℚ) : ℤ :=
  q.num * ((den / q.den : ℕ) : ℤ)

private theorem scaleCoeffF_eq (den : ℕ) (q : ℚ) (hdvd : q.den ∣ den) :
    ((scaleCoeffF den q : ℤ) : ℚ) = (den : ℚ) * q := by
  unfold scaleCoeffF
  have hmul : den / q.den * q.den = den := Nat.div_mul_cancel hdvd
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : ((den / q.den : ℕ) : ℚ) * (q.den : ℚ) = (den : ℚ) := by exact_mod_cast hmul
  conv_rhs => rw [hq]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]
  rw [← hcast]; ring

private def addEntryF (M : Array (Array Int)) (r c : Nat) (d : Int) : Array (Array Int) :=
  let row := M.getD r #[]
  M.set! r (row.set! c (row.getD c 0 + d))

private theorem addEntryF_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) : (addEntryF M r c d).size = n := by
  unfold addEntryF; rw [Array.size_set!, hM]

private theorem addEntryF_row_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) :
    ∀ i < n, ((addEntryF M r c d).getD i #[]).size = n := by
  intro i hi
  unfold addEntryF
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hir : i = r
  · subst hir
    have h1 : i < M.size := by omega
    rw [ite_eq_left rfl, ite_eq_left h1, Option.getD_some, Array.size_set!]
    exact hR i hi
  · rw [ite_eq_right (Ne.symm hir), ← Array.getD_eq_getD_getElem?]
    exact hR i hi

private theorem addEntryF_getD {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) (hc : c < n)
    (i j : Fin n) :
    ((addEntryF M r c d).getD i.val #[]).getD j.val 0 =
      (M.getD i.val #[]).getD j.val 0 + (if i.val = r ∧ j.val = c then d else 0) := by
  unfold addEntryF
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds]
  by_cases hir : i.val = r
  · have h1 : r < M.size := by omega
    rw [ite_eq_left hir.symm, ite_eq_left h1, Option.getD_some,
        Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hjc : j.val = c
    · have h2 : c < (M.getD r #[]).size := by rw [hR r hr]; exact hc
      rw [ite_eq_left hjc.symm, ite_eq_left h2, Option.getD_some, ite_eq_left ⟨hir, hjc⟩, ← hir, ← hjc]
    · rw [ite_eq_right (Ne.symm hjc), ← Array.getD_eq_getD_getElem?,
        ite_eq_right (fun h => hjc h.2), add_zero, ← hir]
  · rw [ite_eq_right (fun h => hir h.symm), ← Array.getD_eq_getD_getElem?,
      ← Array.getD_eq_getD_getElem?, ite_eq_right (fun h => hir h.1), add_zero]

private def addAtomF (v : ℕ) (M : Array (Array Int)) (k : Int) : Atom v → Array (Array Int)
  | .sq a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let k2 := 2 * k
    let M := addEntryF M ax ax k2
    let M := addEntryF M bx bx k2
    let M := addEntryF M ax bx (-k2)
    let M := addEntryF M bx ax (-k2)
    let M := addEntryF M ay ay k2
    let M := addEntryF M by_ by_ k2
    let M := addEntryF M ay by_ (-k2)
    addEntryF M by_ ay (-k2)
  | .scalar a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntryF M ax bx k
    let M := addEntryF M bx ax k
    let M := addEntryF M ay by_ k
    addEntryF M by_ ay k
  | .determinant a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntryF M ax by_ k
    let M := addEntryF M by_ ax k
    let M := addEntryF M ay bx (-k)
    addEntryF M bx ay (-k)

private theorem addAtomF_size (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) :
    (addAtomF v M k a).size = v + v ∧ ∀ i < v + v, ((addAtomF v M k a).getD i #[]).size = v + v := by
  have step : ∀ {A : Array (Array Int)} (r c : Nat) (d : Int),
      A.size = v + v ∧ (∀ i < v + v, (A.getD i #[]).size = v + v) → r < v + v →
      (addEntryF A r c d).size = v + v ∧ ∀ i < v + v, ((addEntryF A r c d).getD i #[]).size = v + v :=
    fun r c d h hr => ⟨addEntryF_size r c d h.1, addEntryF_row_size r c d h.1 h.2 hr⟩
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp1) hq1) hp2) hq2) hp2) hq2
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp2) hq2
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq2) hp2) hq1

private theorem sq_part_eqF {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
    (if i.val = r1 ∧ j.val = r1 then 2 * k else 0) +
    (if i.val = r2 ∧ j.val = r2 then 2 * k else 0) +
    (if i.val = r1 ∧ j.val = r2 then -(2 * k) else 0) +
    (if i.val = r2 ∧ j.val = r1 then -(2 * k) else 0) =
    2 * k * (((if i.val = r1 then (1 : ℚ) else 0) - (if i.val = r2 then 1 else 0)) *
             ((if j.val = r1 then (1 : ℚ) else 0) - (if j.val = r2 then 1 else 0))) := by
  have h : ∀ (p1 p2 q1 q2 : Prop) [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2],
      (if p1 ∧ q1 then 2 * k else 0) + (if p2 ∧ q2 then 2 * k else 0) +
      (if p1 ∧ q2 then -(2 * k) else 0) + (if p2 ∧ q1 then -(2 * k) else 0) =
      2 * k * (((if p1 then (1 : ℚ) else 0) - (if p2 then 1 else 0)) *
               ((if q1 then (1 : ℚ) else 0) - (if q2 then 1 else 0))) := by
    intro p1 p2 q1 q2 _ _ _ _
    by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
      simp [hp1, hp2, hq1, hq2]
  exact h _ _ _ _

private theorem sym_part_eqF {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
    (if i.val = r1 ∧ j.val = r2 then k else 0) +
    (if i.val = r2 ∧ j.val = r1 then k else 0) =
    2 * k * (((if i.val = r1 then (1 : ℚ) else 0) * (if j.val = r2 then 1 else 0) +
              (if i.val = r2 then (1 : ℚ) else 0) * (if j.val = r1 then 1 else 0)) / 2) := by
  have h : ∀ (p1 p2 q1 q2 : Prop) [Decidable p1] [Decidable p2] [Decidable q1] [Decidable q2],
      (if p1 ∧ q2 then k else 0) + (if p2 ∧ q1 then k else 0) =
      2 * k * (((if p1 then (1 : ℚ) else 0) * (if q2 then 1 else 0) +
                (if p2 then (1 : ℚ) else 0) * (if q1 then 1 else 0)) / 2) := by
    intro p1 p2 q1 q2 _ _ _ _
    by_cases hp1 : p1 <;> by_cases hp2 : p2 <;> by_cases hq1 : q1 <;> by_cases hq2 : q2 <;>
      simp [hp1, hp2, hq1, hq2] <;> ring
  exact h _ _ _ _

private theorem basis_val_eqF {v : ℕ} (b : Bool) (p : Fin v) (i : Fin (v + v)) :
    basis b p i = if i.val = (if b then v + p.val else p.val) then 1 else 0 := by
  unfold basis ix
  cases b <;> simp [Fin.ext_iff]

private theorem addAtomF_getD (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) (i j : Fin (v + v)) :
    (((addAtomF v M k a).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + 2 * (k : ℚ) * a.mat i j := by
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    have s1 := addEntryF_size p.val p.val (2 * k) hM
    have r1 := addEntryF_row_size p.val p.val (2 * k) hM hR hp1
    have s2 := addEntryF_size q.val q.val (2 * k) s1
    have r2 := addEntryF_row_size q.val q.val (2 * k) s1 r1 hq1
    have s3 := addEntryF_size p.val q.val (-(2 * k)) s2
    have r3 := addEntryF_row_size p.val q.val (-(2 * k)) s2 r2 hp1
    have s4 := addEntryF_size q.val p.val (-(2 * k)) s3
    have r4 := addEntryF_row_size q.val p.val (-(2 * k)) s3 r3 hq1
    have s5 := addEntryF_size (v + p.val) (v + p.val) (2 * k) s4
    have r5 := addEntryF_row_size (v + p.val) (v + p.val) (2 * k) s4 r4 hp2
    have s6 := addEntryF_size (v + q.val) (v + q.val) (2 * k) s5
    have r6 := addEntryF_row_size (v + q.val) (v + q.val) (2 * k) s5 r5 hq2
    have s7 := addEntryF_size (v + p.val) (v + q.val) (-(2 * k)) s6
    have r7 := addEntryF_row_size (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2
    rw [addEntryF_getD (v + q.val) (v + p.val) (-(2 * k)) s7 r7 hq2 hp2,
        addEntryF_getD (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2 hq2,
        addEntryF_getD (v + q.val) (v + q.val) (2 * k) s5 r5 hq2 hq2,
        addEntryF_getD (v + p.val) (v + p.val) (2 * k) s4 r4 hp2 hp2,
        addEntryF_getD q.val p.val (-(2 * k)) s3 r3 hq1 hp1,
        addEntryF_getD p.val q.val (-(2 * k)) s2 r2 hp1 hq1,
        addEntryF_getD q.val q.val (2 * k) s1 r1 hq1 hq1,
        addEntryF_getD p.val p.val (2 * k) hM hR hp1 hp1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
    have hx := sq_part_eqF p.val q.val (k : ℚ) i j
    have hy := sq_part_eqF (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.outer, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
    linarith
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    have s1 := addEntryF_size p.val q.val k hM
    have r1 := addEntryF_row_size p.val q.val k hM hR hp1
    have s2 := addEntryF_size q.val p.val k s1
    have r2 := addEntryF_row_size q.val p.val k s1 r1 hq1
    have s3 := addEntryF_size (v + p.val) (v + q.val) k s2
    have r3 := addEntryF_row_size (v + p.val) (v + q.val) k s2 r2 hp2
    rw [addEntryF_getD (v + q.val) (v + p.val) k s3 r3 hq2 hp2,
        addEntryF_getD (v + p.val) (v + q.val) k s2 r2 hp2 hq2,
        addEntryF_getD q.val p.val k s1 r1 hq1 hp1,
        addEntryF_getD p.val q.val k hM hR hp1 hq1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero]
    have hx := sym_part_eqF p.val q.val (k : ℚ) i j
    have hy := sym_part_eqF (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
    linarith
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtomF; dsimp only
    have s1 := addEntryF_size p.val (v + q.val) k hM
    have r1 := addEntryF_row_size p.val (v + q.val) k hM hR hp1
    have s2 := addEntryF_size (v + q.val) p.val k s1
    have r2 := addEntryF_row_size (v + q.val) p.val k s1 r1 hq2
    have s3 := addEntryF_size (v + p.val) q.val (-k) s2
    have r3 := addEntryF_row_size (v + p.val) q.val (-k) s2 r2 hp2
    rw [addEntryF_getD q.val (v + p.val) (-k) s3 r3 hq1 hp2,
        addEntryF_getD (v + p.val) q.val (-k) s2 r2 hp2 hq1,
        addEntryF_getD (v + q.val) p.val k s1 r1 hq2 hp1,
        addEntryF_getD p.val (v + q.val) k hM hR hp1 hq2]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
    have h1 := sym_part_eqF p.val (v + q.val) (k : ℚ) i j
    have h2 := sym_part_eqF (v + p.val) q.val (-(k : ℚ)) i j
    simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
    linarith

private def buildIntMatrixAuxF (v : ℕ) (den : ℕ) (M : Array (Array Int)) :
    Terms v → Array (Array Int)
  | [] => M
  | (c, a) :: rest => buildIntMatrixAuxF v den (addAtomF v M (scaleCoeffF den c) a) rest

private theorem buildIntMatrixAuxF_getD (v : ℕ) (den : ℕ) (M : Array (Array Int))
    (hM : M.size = v + v) (hR : ∀ i < v + v, (M.getD i #[]).size = v + v)
    (L : Terms v) (hdvd : ∀ t ∈ L, t.1.den ∣ den) (i j : Fin (v + v)) :
    (((buildIntMatrixAuxF v den M L).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + (2 * (den : ℤ) : ℚ) * matrix L i j := by
  induction L generalizing M with
  | nil => simp [buildIntMatrixAuxF, matrix]
  | cons t rest ih =>
    rcases t with ⟨c, a⟩
    have hsz := addAtomF_size v hM hR (scaleCoeffF den c) a
    have hrest : ∀ x ∈ rest, x.1.den ∣ den := fun x hx => hdvd x (List.mem_cons_of_mem _ hx)
    have hc : c.den ∣ den := hdvd (c, a) (List.mem_cons_self ..)
    unfold buildIntMatrixAuxF
    rw [ih _ hsz.1 hsz.2 hrest, addAtomF_getD v hM hR (scaleCoeffF den c) a i j,
      scaleCoeffF_eq den c hc]
    simp only [matrix, List.map_cons, List.sum_cons, Int.cast_natCast]
    ring

@[no_expose] private def buildIntMatrixF (v : ℕ) (L : Terms v) : Int × Array (Array Int) :=
  let den := lcmDenF L
  let zero := Array.replicate (v + v) (Array.replicate (v + v) 0)
  (2 * (den : Int), buildIntMatrixAuxF v den zero L)

private theorem buildIntMatrixF_pos (v : ℕ) (L : Terms v) :
    0 < (buildIntMatrixF v L).1 := by
  unfold buildIntMatrixF; dsimp only
  have := lcmDenF_pos L; omega

private theorem buildIntMatrixF_getD (v : ℕ) (L : Terms v) (i j : Fin (v + v)) :
    ((((buildIntMatrixF v L).2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
      ((buildIntMatrixF v L).1 : ℚ) * matrix L i j := by
  unfold buildIntMatrixF
  dsimp only
  have hM : (Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).size = v + v := by simp
  have hR : ∀ k < v + v, ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD k #[]).size = v + v := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hk, Option.getD_some, Array.size_replicate]
  have h0 : ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD i.val #[]).getD j.val 0 = 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, j.isLt, ite_true, Option.getD_some]
  rw [buildIntMatrixAuxF_getD v (lcmDenF L) _ hM hR L (lcmDenF_dvd L) i j,
    h0, Int.cast_zero, zero_add]
  push_cast; rfl

private def encodeTermF {v : ℕ} (t : ℚ × Atom v) : Int × Nat × Nat × Nat × Nat :=
  match t.2 with
  | .sq a b => (t.1.num, t.1.den, 0, a.val, b.val)
  | .scalar a b => (t.1.num, t.1.den, 1, a.val, b.val)
  | .determinant a b => (t.1.num, t.1.den, 2, a.val, b.val)

private theorem encodeTermF_num_den {v : ℕ} (t : ℚ × Atom v) :
    (encodeTermF t).1 = t.1.num ∧ (encodeTermF t).2.1 = t.1.den := by
  rcases t with ⟨c, a⟩; cases a <;> exact ⟨rfl, rfl⟩

private theorem lcmDenFlatAux_eq {v : ℕ} (L : Terms v) :
    ∀ (i : Nat) (acc : Nat), i ≤ L.length →
      Lower.NativeKernel.MatrixExt.lcmDenFlatAux (L.map encodeTermF).toArray i acc =
        Nat.lcm (lcmDenF (L.drop i)) acc := by
  intro i acc hi
  induction hd : L.length - i generalizing i acc with
  | zero =>
    have hge : ¬ i < (L.map encodeTermF).toArray.size := by simp; omega
    unfold Lower.NativeKernel.MatrixExt.lcmDenFlatAux
    rw [ite_eq_right hge]
    have hdrop : L.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop, lcmDenF, Nat.lcm_one_left]
  | succ d ih =>
    have hlt : i < L.length := by omega
    have hlt' : i < (L.map encodeTermF).toArray.size := by simp [hlt]
    unfold Lower.NativeKernel.MatrixExt.lcmDenFlatAux
    rw [ite_eq_left hlt']
    have hget : ((L.map encodeTermF).toArray.getD i (0, 1, 0, 0, 0)).2.1 = (L[i]'hlt).1.den := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      exact (encodeTermF_num_den (L[i]'hlt)).2
    rw [show (L.map encodeTermF).toArray.getD i (0, 1, 0, 0, 0) = encodeTermF (L[i]'hlt) by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]]
    rw [(encodeTermF_num_den (L[i]'hlt)).2, ih (i + 1) _ (by omega) (by omega)]
    have hdrop : L.drop i = (L[i]'hlt) :: L.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, lcmDenF, ← Nat.lcm_assoc, Nat.lcm_comm (lcmDenF (L.drop (i + 1)))]

private theorem addAtomM_eq {v : ℕ} (M : Array (Array Int)) (k : Int) (t : ℚ × Atom v) :
    let e := encodeTermF t
    Lower.NativeKernel.MatrixExt.addAtomM v M k e.2.2.1 e.2.2.2.1 e.2.2.2.2 = addAtomF v M k t.2 := by
  have hE : Lower.NativeKernel.MatrixExt.addEntryM = addEntryF := rfl
  rcases t with ⟨c, a⟩
  cases a <;> simp only [encodeTermF, Lower.NativeKernel.MatrixExt.addAtomM, addAtomF, hE,
    beq_self_eq_true, ite_true, show (1 == 0) = false by decide, show (2 == 0) = false by decide,
    show (2 == 1) = false by decide, Bool.false_eq_true, ite_false]

private theorem buildIntMatrixFlatLoop_eq {v : ℕ} (den : Nat) (L : Terms v) :
    ∀ (i : Nat) (M : Array (Array Int)), i ≤ L.length →
      Lower.NativeKernel.MatrixExt.buildIntMatrixFlatLoop v den (L.map encodeTermF).toArray i M =
        buildIntMatrixAuxF v den M (L.drop i) := by
  intro i M hi
  induction hd : L.length - i generalizing i M with
  | zero =>
    have hge : ¬ i < (L.map encodeTermF).toArray.size := by simp; omega
    unfold Lower.NativeKernel.MatrixExt.buildIntMatrixFlatLoop
    rw [ite_eq_right hge]
    have hdrop : L.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop, buildIntMatrixAuxF]
  | succ d ih =>
    have hlt : i < L.length := by omega
    have hlt' : i < (L.map encodeTermF).toArray.size := by simp [hlt]
    unfold Lower.NativeKernel.MatrixExt.buildIntMatrixFlatLoop
    rw [ite_eq_left hlt']
    have hget : (L.map encodeTermF).toArray.getD i (0, 1, 0, 0, 0) = encodeTermF (L[i]'hlt) := by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    rw [hget]
    have hnd := encodeTermF_num_den (L[i]'hlt)
    have hatom := addAtomM_eq M ((L[i]'hlt).1.num * ((den / (L[i]'hlt).1.den : Nat) : Int)) (L[i]'hlt)
    have hdrop : L.drop i = (L[i]'hlt) :: L.drop (i + 1) := List.drop_eq_getElem_cons hlt
    rw [hdrop, buildIntMatrixAuxF]
    dsimp only at hatom ⊢
    rw [hnd.1, hnd.2, ih (i + 1) _ (by omega) (by omega), hatom]; rfl

@[no_expose] private def buildIntMatrixNative (v : ℕ) (L : Terms v) : Int × Array (Array Int) :=
  Lower.NativeKernel.MatrixExt.buildIntMatrixFlat v (L.map encodeTermF).toArray

private theorem buildIntMatrixNative_eq (v : ℕ) (L : Terms v) :
    buildIntMatrixNative v L = buildIntMatrixF v L := by
  unfold buildIntMatrixF buildIntMatrixNative Lower.NativeKernel.MatrixExt.buildIntMatrixFlat
  dsimp only
  have hlcm : Lower.NativeKernel.MatrixExt.lcmDenFlatAux (L.map encodeTermF).toArray 0 1 = lcmDenF L := by
    rw [lcmDenFlatAux_eq L 0 1 (Nat.zero_le _), List.drop_zero, Nat.lcm_one_right]
  rw [hlcm, buildIntMatrixFlatLoop_eq (lcmDenF L) L 0 _ (Nat.zero_le _), List.drop_zero]

private def lowerTri (n : Nat) (C : Array (Array Int)) : Array (Array Int) :=
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun k : Fin n =>
      if k.val ≤ i.val then (C.getD i.val #[]).getD k.val 0 else 0

private theorem lowerTri_getD (n : Nat) (C : Array (Array Int)) (i k : Nat) (hi : i < n) (hk : k < n) :
    ((lowerTri n C).getD i #[]).getD k 0 = if k ≤ i then (C.getD i #[]).getD k 0 else 0 := by
  unfold lowerTri
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, hk, dite_true, Option.getD_some]

private theorem dotLowerAux_eq (ci cj : Array Int) :
    ∀ (m : Nat) (acc : Int),
      Lower.NativeKernel.MatrixExt.dotLowerAux ci cj m acc =
        acc + Lower.NativeKernel.Matrix.sumIntRange m (fun k => ci.getD k 0 * cj.getD k 0)
  | 0, acc => by simp [Lower.NativeKernel.MatrixExt.dotLowerAux, Lower.NativeKernel.Matrix.sumIntRange]
  | k + 1, acc => by
    unfold Lower.NativeKernel.MatrixExt.dotLowerAux Lower.NativeKernel.Matrix.sumIntRange
    rw [dotLowerAux_eq ci cj k]
    by_cases hz : ci.getD k 0 = 0
    · simp [hz]
    · have hb : (ci.getD k 0 == 0) = false := beq_false_of_ne hz
      simp only [hb, Bool.false_eq_true, ite_false]; omega

private theorem sumIntRange_eq_trunc (f : Nat → Int) (m n : Nat) (hmn : m ≤ n)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    Lower.NativeKernel.Matrix.sumIntRange n f = Lower.NativeKernel.Matrix.sumIntRange m f := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hlt : m ≤ n
    · rw [Lower.NativeKernel.Matrix.sumIntRange, hzero n hlt (by omega), add_zero]
      exact ih hlt (fun k hk1 hk2 => hzero k hk1 (by omega))
    · have : m = n + 1 := by omega
      subst this; rfl

private theorem dotLower_eq_lowerTri (n : Nat) (C : Array (Array Int)) (i j : Nat) (hi : i < n) (hj : j < n) :
    Lower.NativeKernel.MatrixExt.dotLowerAux (C.getD i #[]) (C.getD j #[]) (if i ≤ j then i + 1 else j + 1) 0 =
      Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
        ((lowerTri n C).getD i #[]).getD k 0 * ((lowerTri n C).getD j #[]).getD k 0) := by
  set m := if i ≤ j then i + 1 else j + 1
  have hmn : m ≤ n := by dsimp [m]; split_ifs <;> omega
  rw [dotLowerAux_eq, zero_add]
  symm
  rw [sumIntRange_eq_trunc _ m n hmn]
  · rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum, Lower.Classification.NativeBridge.sumIntRange_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_m : k.val < m := k.isLt
    have hk_lt : k.val < n := lt_of_lt_of_le hk_m hmn
    have hki : k.val ≤ i := by dsimp [m] at hk_m; split_ifs at hk_m <;> omega
    have hkj : k.val ≤ j := by dsimp [m] at hk_m; split_ifs at hk_m <;> omega
    rw [lowerTri_getD n C i k.val hi hk_lt, lowerTri_getD n C j k.val hj hk_lt, ite_eq_left hki, ite_eq_left hkj]
  · intro k hkm hkn
    rw [lowerTri_getD n C i k hi hkn, lowerTri_getD n C j k hj hkn]
    by_cases hki : k ≤ i
    · have hkj : ¬ k ≤ j := by dsimp [m] at hkm; split_ifs at hkm <;> omega
      simp [hki, hkj]
    · simp [hki]

private theorem certifyIntPDLower_to_full (n : Nat) (S : Int) (B C : Array (Array Int))
    (h : Lower.NativeKernel.MatrixExt.certifyIntPDLower n S B C = true) :
    Lower.NativeKernel.Matrix.certifyIntPD n S B (lowerTri n C) = true := by
  unfold Lower.NativeKernel.MatrixExt.certifyIntPDLower at h
  unfold Lower.NativeKernel.Matrix.certifyIntPD
  obtain ⟨hsym, hdiag⟩ := Bool.and_eq_true_iff.mp h
  rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at hsym hdiag
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro i _ hi
    rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro j _ hj
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have := hsym i (Nat.zero_le _) hi
      rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at this
      exact this j (Nat.zero_le _) (by omega)
    · simp
    · have := hsym j (Nat.zero_le _) hj
      rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at this
      have heq := beq_iff_eq.mp (this i (Nat.zero_le _) (by omega))
      exact beq_iff_eq.mpr heq.symm
  · rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro i _ hi
    have hi' : i < n := by omega
    have hrow := hdiag i (Nat.zero_le _) hi
    dsimp only at hrow ⊢
    have hdiag_dot : Lower.NativeKernel.MatrixExt.dotLowerAux (C.getD i #[]) (C.getD i #[]) (i + 1) 0 =
        Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
          ((lowerTri n C).getD i #[]).getD k 0 * ((lowerTri n C).getD i #[]).getD k 0) := by
      simpa using dotLower_eq_lowerTri n C i i hi' hi'
    have hoff_eq :
        Lower.NativeKernel.Matrix.sumIntRange n (fun j =>
          if j == i then 0
          else
            let cj := C.getD j #[]
            let m := if i ≤ j then i + 1 else j + 1
            let eij := S * S * (B.getD i #[]).getD j 0 - Lower.NativeKernel.MatrixExt.dotLowerAux (C.getD i #[]) cj m 0
            Int.ofNat eij.natAbs) =
        Lower.NativeKernel.Matrix.sumIntRange n (fun j =>
          if j == i then 0
          else
            let cj := (lowerTri n C).getD j #[]
            let eij := S * S * (B.getD i #[]).getD j 0 -
              Lower.NativeKernel.Matrix.sumIntRange n (fun k => ((lowerTri n C).getD i #[]).getD k 0 * cj.getD k 0)
            Int.ofNat eij.natAbs) := by
      rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum, Lower.Classification.NativeBridge.sumIntRange_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : (j.val == i) = true
      · simp [hji]
      · simp only [hji]
        rw [dotLower_eq_lowerTri n C i j.val hi' j.isLt]
    rw [← hdiag_dot, ← hoff_eq]
    exact hrow

private theorem pdLoopInt_sound (n : Nat) (S : Int) (hS : 0 < S) (B : Array (Array Int))
    (k : Nat) (eps : Int) (h : Lower.NativeKernel.MatrixExt.pdLoopInt n S B k eps = true) :
    (∀ i j : Fin n, (B.getD i.val #[]).getD j.val 0 = (B.getD j.val #[]).getD i.val 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
  induction k generalizing eps with
  | zero => simp [Lower.NativeKernel.MatrixExt.pdLoopInt] at h
  | succ k ih =>
    unfold Lower.NativeKernel.MatrixExt.pdLoopInt at h
    split at h
    · contradiction
    · cases hC : Lower.NativeKernel.MatrixExt.tryCholInt n S eps B with
      | none =>
        simp only [hC] at h
        exact ih (eps / 8) h
      | some C =>
        simp only [hC] at h
        exact Lower.Classification.NativeBridge.certifyIntPD_sound n S hS B (lowerTri n C)
          (certifyIntPDLower_to_full n S B C h)

/-- Fast rounded integer-Cholesky + Gershgorin PD verifier for `Form.Terms v` (compiled `N29Native`). -/
@[no_expose] def pdFastN (v : ℕ) (L : Terms v) : Bool :=
  let (qden, B) := buildIntMatrixNative v L
  Lower.NativeKernel.MatrixExt.pdFastInt (v + v) qden B

/-- Soundness bridge from `pdFastN` to `Form.pd`. -/
theorem pdFastN_sound {v : ℕ} (L : Terms v) (h : pdFastN v L = true) : pd L = true := by
  unfold pdFastN Lower.NativeKernel.MatrixExt.pdFastInt at h
  rw [buildIntMatrixNative_eq v L] at h
  dsimp only at h
  set M := buildIntMatrixF v L
  have hQ : (0 : Int) < M.1 := buildIntMatrixF_pos v L
  have hB := buildIntMatrixF_getD v L
  have hPD : (∀ i j : Fin (v + v), (M.2.getD i.val #[]).getD j.val 0 = (M.2.getD j.val #[]).getD i.val 0) ∧
      (∀ x : Fin (v + v) → ℚ, x ≠ 0 →
        0 < ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
    split at h
    · exact pdLoopInt_sound (v + v) 1000000 (by decide) M.2 18 _ ‹_›
    · split at h
      · exact pdLoopInt_sound (v + v) 1024 (by decide) M.2 18 _ ‹_›
      · exact pdLoopInt_sound (v + v) 1000000000000 (by decide) M.2 25 _ h
  obtain ⟨hSymB, hPDB⟩ := hPD
  have hQpos : (0 : ℚ) < (M.1 : ℚ) := by exact_mod_cast hQ
  have hSymA : ∀ i j : Fin (v + v), matrix L i j = matrix L j i := by
    intro i j
    have h1 := hB i j
    have h2 := hB j i
    have h3 : (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
        (((M.2.getD j.val #[]).getD i.val 0 : Int) : ℚ) := by exact_mod_cast hSymB i j
    nlinarith
  have hPDA : ∀ x : Fin (v + v) → ℚ, x ≠ 0 → 0 < ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
    intro x hx
    have hpos := hPDB x hx
    have hEq : ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j =
        (M.1 : ℚ) * ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB i j]; ring
    rw [hEq] at hpos
    nlinarith
  have hLDL := Lower.Classification.NativeBridge.ldl_check_of_posDef (matrix L) hSymA hPDA
  unfold pd
  rwa [Exact.Certificate.FiniteTable.materialize_get (matrix L)]

/-! ### Fast `EarArea` flat sparse PD, `Int` builder, and exact numeric checker bridges -/

@[no_expose] def unflatMatrix (n : ℕ) (A : Array ℤ) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => A.getD (i.val * n + j.val) 0

private theorem unflatMatrix_getD (n : ℕ) (A : Array ℤ) (i j : Fin n) :
    ((unflatMatrix n A).getD i.val #[]).getD j.val 0 = A.getD (i.val * n + j.val) 0 := by
  unfold unflatMatrix
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt, j.isLt, dite_true, Option.getD_some]

private theorem flat_idx_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : i * n + j < n * n := by
  calc i * n + j < i * n + n := by omega
    _ = (i + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n hi

private theorem flat_idx_inj {n r c i j : ℕ} (hc : c < n) (hj : j < n)
    (h : r * n + c = i * n + j) : r = i ∧ c = j := by
  by_cases hri : r = i
  · subst hri; exact ⟨rfl, by omega⟩
  · cases lt_or_gt_of_ne hri with
    | inl hlt =>
      have : r * n + c < i * n := by
        calc r * n + c < (r + 1) * n := by nlinarith
          _ ≤ i * n := Nat.mul_le_mul_right n hlt
      omega
    | inr hgt =>
      have : i * n + j < r * n := by
        calc i * n + j < (i + 1) * n := by nlinarith
          _ ≤ r * n := Nat.mul_le_mul_right n hgt
      omega

private theorem sum_Ico_succ_left {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (h : a < b) : (∑ x ∈ Finset.Ico a b, f x) = f a + ∑ x ∈ Finset.Ico (a + 1) b, f x :=
  Finset.sum_eq_sum_Ico_succ_bot h f

private theorem sum_fin_eq_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ i : Fin n, f i.val) = ∑ x ∈ Finset.range n, f x := by
  rw [Fin.sum_univ_eq_sum_range]

private theorem sum_fin_arr_congr {α : Type*} [AddCommMonoid α] {β : Type*}
    {a b : Array β} (h : a = b) (eval : β → α) :
    (∑ t : Fin a.size, eval a[t.val]) = ∑ t : Fin b.size, eval b[t.val] := by
  subst h; rfl

private theorem sum_fin_push {α : Type*} [AddCommMonoid α] {β : Type*}
    (acc : Array β) (x : β) (eval : β → α) :
    (∑ t : Fin (acc.push x).size, eval (acc.push x)[t.val]) =
      (∑ t : Fin acc.size, eval acc[t.val]) + eval x := by
  have h : (acc.push x).size = acc.size + 1 := by simp
  have h1 : (∑ t : Fin (acc.push x).size, eval (acc.push x)[t.val]) =
      ∑ i : Fin (acc.size + 1), eval (GetElem.getElem (acc.push x) i.val (by omega)) :=
    Fintype.sum_equiv (finCongr h) _ _ (fun _ => by simp)
  rw [h1, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [Array.getElem_push_lt t.isLt]
  · simp

private theorem collectRowNzFlat_sum (C : Array ℤ) (rowBase col endCol : ℕ)
    (acc : Array (ℕ × ℤ)) (hcol : col ≤ endCol)
    (eval : ℕ × ℤ → ℤ) (heval0 : ∀ c, eval (c, 0) = 0) :
    let res := Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc
    (∑ t : Fin res.size, eval res[t.val]) =
      (∑ t : Fin acc.size, eval acc[t.val]) +
        ∑ c ∈ Finset.Ico col endCol, eval (c, C.getD (rowBase + c) 0) := by
  dsimp only
  induction hd : endCol - col generalizing col acc with
  | zero =>
    have hge : ¬ col < endCol := by omega
    have hres : Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc = acc := by
      unfold Lower.NativeKernel.EarArea.collectRowNzFlat
      rw [dite_eq_right hge]
    rw [sum_fin_arr_congr hres eval]
    have hco : Finset.Ico col endCol = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : col < endCol := by omega
    by_cases hv : C.getD (rowBase + col) 0 = 0
    · have hres' : Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc =
          Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol acc := by
        conv_lhs => unfold Lower.NativeKernel.EarArea.collectRowNzFlat; rw [dite_eq_left hlt]
        rw [ite_eq_left (beq_iff_eq.mpr hv)]
      calc ∑ t : Fin (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc).size,
            eval (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc)[t.val]
          = ∑ t : Fin (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol acc).size,
              eval (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol acc)[t.val] :=
              sum_fin_arr_congr hres' eval
        _ = (∑ t : Fin acc.size, eval acc[t.val]) +
              ∑ c ∈ Finset.Ico (col + 1) endCol, eval (c, C.getD (rowBase + c) 0) :=
              ih (col + 1) acc (by omega) (by omega)
        _ = (∑ t : Fin acc.size, eval acc[t.val]) +
              ∑ c ∈ Finset.Ico col endCol, eval (c, C.getD (rowBase + c) 0) := by
              rw [sum_Ico_succ_left _ hlt, hv, heval0, zero_add]
    · have hres' : Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc =
          Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol
            (acc.push (col, C.getD (rowBase + col) 0)) := by
        conv_lhs => unfold Lower.NativeKernel.EarArea.collectRowNzFlat; rw [dite_eq_left hlt]
        rw [ite_eq_right (mt beq_iff_eq.mp hv)]
      calc ∑ t : Fin (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc).size,
            eval (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase col endCol acc)[t.val]
          = ∑ t : Fin (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol
                (acc.push (col, C.getD (rowBase + col) 0))).size,
              eval (Lower.NativeKernel.EarArea.collectRowNzFlat C rowBase (col + 1) endCol
                (acc.push (col, C.getD (rowBase + col) 0)))[t.val] :=
              sum_fin_arr_congr hres' eval
        _ = (∑ t : Fin (acc.push (col, C.getD (rowBase + col) 0)).size,
                eval (acc.push (col, C.getD (rowBase + col) 0))[t.val]) +
              ∑ c ∈ Finset.Ico (col + 1) endCol, eval (c, C.getD (rowBase + c) 0) :=
              ih (col + 1) (acc.push (col, C.getD (rowBase + col) 0)) (by omega) (by omega)
        _ = (∑ t : Fin acc.size, eval acc[t.val]) +
              ∑ c ∈ Finset.Ico col endCol, eval (c, C.getD (rowBase + c) 0) := by
              rw [sum_Ico_succ_left _ hlt, sum_fin_push]; ring

private theorem dotSparseAt_eq (C : Array ℤ) (rowBase : ℕ) (nz : Array (ℕ × ℤ)) :
    ∀ (k : ℕ) (acc : ℤ), k ≤ nz.size →
      Lower.NativeKernel.EarArea.dotSparseAt C rowBase nz k acc =
        acc + ∑ t ∈ Finset.Ico k nz.size,
          (if h : t < nz.size then C.getD (rowBase + (nz[t]'h).1) 0 * (nz[t]'h).2 else 0) := by
  intro k acc hk
  induction hd : nz.size - k generalizing k acc with
  | zero =>
    have hge : ¬ k < nz.size := by omega
    unfold Lower.NativeKernel.EarArea.dotSparseAt
    rw [dite_eq_right hge]
    have hco : Finset.Ico k nz.size = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : k < nz.size := by omega
    unfold Lower.NativeKernel.EarArea.dotSparseAt
    rw [dite_eq_left hlt]
    dsimp only
    have hstep : (if (C.getD (rowBase + nz[k].1) 0 == 0) = true then acc
        else acc + C.getD (rowBase + nz[k].1) 0 * nz[k].2) =
        acc + C.getD (rowBase + nz[k].1) 0 * nz[k].2 := by
      by_cases hz : C.getD (rowBase + nz[k].1) 0 = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hz), hz, zero_mul, add_zero]
      · rw [ite_eq_right (mt beq_iff_eq.mp hz)]
    rw [hstep, ih (k + 1) _ (by omega) (by omega), sum_Ico_succ_left _ hlt, dite_eq_left hlt]
    ring

private theorem dotSelfSq_eq (nz : Array (ℕ × ℤ)) :
    ∀ (k : ℕ) (acc : ℤ), k ≤ nz.size →
      Lower.NativeKernel.EarArea.dotSelfSq nz k acc =
        acc + ∑ t ∈ Finset.Ico k nz.size,
          (if h : t < nz.size then (nz[t]'h).2 * (nz[t]'h).2 else 0) := by
  intro k acc hk
  induction hd : nz.size - k generalizing k acc with
  | zero =>
    have hge : ¬ k < nz.size := by omega
    unfold Lower.NativeKernel.EarArea.dotSelfSq
    rw [dite_eq_right hge]
    have hco : Finset.Ico k nz.size = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : k < nz.size := by omega
    unfold Lower.NativeKernel.EarArea.dotSelfSq
    rw [dite_eq_left hlt]
    dsimp only
    rw [ih (k + 1) _ (by omega) (by omega), sum_Ico_succ_left _ hlt, dite_eq_left hlt]
    ring

private theorem buildNzRowsFlat_spec (n : ℕ) (C : Array ℤ) :
    ∀ (i : ℕ) (acc : Array (Array (ℕ × ℤ))), i ≤ n → ∀ (hsz : acc.size = i),
      (∀ r (hr : r < i), acc[r]' (by omega) =
        Lower.NativeKernel.EarArea.collectRowNzFlat C (r * n) 0 n #[]) →
      let res := Lower.NativeKernel.EarArea.buildNzRowsFlat n C i acc
      res.size = n ∧ ∀ r (_hr : r < n), res.getD r #[] =
        Lower.NativeKernel.EarArea.collectRowNzFlat C (r * n) 0 n #[] := by
  intro i acc hi hsz hacc
  dsimp only
  induction hd : n - i generalizing i acc with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold Lower.NativeKernel.EarArea.buildNzRowsFlat
    rw [dite_eq_right hge]
    refine ⟨by omega, fun r hr => ?_⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hacc r (by omega)
  | succ d ih =>
    have hlt : i < n := by omega
    unfold Lower.NativeKernel.EarArea.buildNzRowsFlat
    rw [dite_eq_left hlt]
    dsimp only
    refine ih (i + 1) _ (by omega) (by simp [hsz]) (fun r hr => ?_) (by omega)
    by_cases hri : r < i
    · rw [Array.getElem_push_lt (by omega)]
      exact hacc r hri
    · have hreq : r = i := by omega
      subst hreq
      rw [← Option.some_inj, ← Array.getElem?_eq_getElem (by simp [hsz]), Array.getElem?_push]
      simp only [hsz, ↓reduceIte]
      have hEmp : (Array.mkEmpty 32 : Array (ℕ × ℤ)) = #[] := by apply Array.ext <;> simp
      rw [hEmp]

private theorem checkSymFlatJ_spec (n : ℕ) (B : Array ℤ) (i : ℕ) :
    ∀ j : ℕ, j ≤ i →
      (Lower.NativeKernel.EarArea.checkSymFlatJ n B i (i * n) j = true ↔
        ∀ k, j ≤ k → k < i → B.getD (i * n + k) 0 = B.getD (k * n + i) 0) := by
  intro j hj
  induction hd : i - j generalizing j with
  | zero =>
    have hge : ¬ j < i := by omega
    unfold Lower.NativeKernel.EarArea.checkSymFlatJ
    rw [dite_eq_right hge]
    constructor
    · intro _ k hk1 hk2; omega
    · intro _; rfl
  | succ d ih =>
    have hlt : j < i := by omega
    unfold Lower.NativeKernel.EarArea.checkSymFlatJ
    rw [dite_eq_left hlt]
    by_cases heq : B.getD (i * n + j) 0 = B.getD (j * n + i) 0
    · rw [ite_eq_left (beq_iff_eq.mpr heq), ih (j + 1) (by omega) (by omega)]
      constructor
      · intro h k hk1 hk2
        by_cases hkj : k = j
        · subst hkj; exact heq
        · exact h k (by omega) hk2
      · intro h k hk1 hk2; exact h k (by omega) hk2
    · rw [ite_eq_right (mt beq_iff_eq.mp heq)]
      constructor
      · intro h; simp at h
      · intro h; exact absurd (h j (le_refl _) hlt) heq

private theorem checkSymFlatI_spec (n : ℕ) (B : Array ℤ) :
    ∀ i : ℕ, i ≤ n →
      (Lower.NativeKernel.EarArea.checkSymFlatI n B i = true ↔
        ∀ r k, i ≤ r → r < n → k < r → B.getD (r * n + k) 0 = B.getD (k * n + r) 0) := by
  intro i hi
  induction hd : n - i generalizing i with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold Lower.NativeKernel.EarArea.checkSymFlatI
    rw [dite_eq_right hge]
    constructor
    · intro _ r k hr1 hr2 _; omega
    · intro _; rfl
  | succ d ih =>
    have hlt : i < n := by omega
    unfold Lower.NativeKernel.EarArea.checkSymFlatI
    rw [dite_eq_left hlt]
    by_cases hrow : Lower.NativeKernel.EarArea.checkSymFlatJ n B i (i * n) 0 = true
    · rw [ite_eq_left hrow, ih (i + 1) (by omega) (by omega)]
      have hrow' := (checkSymFlatJ_spec n B i 0 (Nat.zero_le _)).mp hrow
      constructor
      · intro hrest r k hr1 hr2 hkr
        by_cases hri : r = i
        · subst hri; exact hrow' k (Nat.zero_le _) hkr
        · exact hrest r k (by omega) hr2 hkr
      · intro h r k hr1 hr2 hkr; exact h r k (by omega) hr2 hkr
    · rw [ite_eq_right hrow]
      constructor
      · intro h; simp at h
      · intro h
        exfalso
        exact hrow ((checkSymFlatJ_spec n B i 0 (Nat.zero_le _)).mpr fun k _ hk => h i k (le_refl _) hlt hk)

private theorem dotSparseAt_collect_eq (n : ℕ) (C : Array ℤ) (i j : ℕ) :
    Lower.NativeKernel.EarArea.dotSparseAt C (i * n)
      (Lower.NativeKernel.EarArea.collectRowNzFlat C (j * n) 0 n #[]) 0 0 =
      Lower.NativeKernel.Matrix.sumIntRange n (fun k => C.getD (i * n + k) 0 * C.getD (j * n + k) 0) := by
  set nz := Lower.NativeKernel.EarArea.collectRowNzFlat C (j * n) 0 n #[]
  rw [dotSparseAt_eq C (i * n) nz 0 0 (Nat.zero_le _), zero_add, Nat.Ico_zero_eq_range,
    ← sum_fin_eq_range nz.size (fun t => if h : t < nz.size then C.getD (i * n + (nz[t]'h).1) 0 * (nz[t]'h).2 else 0)]
  have hterm : (∑ t : Fin nz.size,
      if h : t.val < nz.size then C.getD (i * n + (nz[t.val]'h).1) 0 * (nz[t.val]'h).2 else 0) =
      ∑ t : Fin nz.size, C.getD (i * n + nz[t.val].1) 0 * nz[t.val].2 := by
    refine Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
  rw [hterm]
  have hcol := collectRowNzFlat_sum C (j * n) 0 n #[] (Nat.zero_le _)
    (fun (c, v) => C.getD (i * n + c) 0 * v) (fun c => by simp)
  dsimp only at hcol
  rw [hcol]
  simp only [Array.size_empty, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.Ico_zero_eq_range]
  rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum,
      sum_fin_eq_range n (fun k => C.getD (i * n + k) 0 * C.getD (j * n + k) 0)]

private theorem dotSelfSq_collect_eq (n : ℕ) (C : Array ℤ) (i : ℕ) :
    Lower.NativeKernel.EarArea.dotSelfSq
      (Lower.NativeKernel.EarArea.collectRowNzFlat C (i * n) 0 n #[]) 0 0 =
      Lower.NativeKernel.Matrix.sumIntRange n (fun k => C.getD (i * n + k) 0 * C.getD (i * n + k) 0) := by
  set nz := Lower.NativeKernel.EarArea.collectRowNzFlat C (i * n) 0 n #[]
  rw [dotSelfSq_eq nz 0 0 (Nat.zero_le _), zero_add, Nat.Ico_zero_eq_range,
    ← sum_fin_eq_range nz.size (fun t => if h : t < nz.size then (nz[t]'h).2 * (nz[t]'h).2 else 0)]
  have hterm : (∑ t : Fin nz.size,
      if h : t.val < nz.size then (nz[t.val]'h).2 * (nz[t.val]'h).2 else 0) =
      ∑ t : Fin nz.size, nz[t.val].2 * nz[t.val].2 := by
    refine Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
  rw [hterm]
  have hcol := collectRowNzFlat_sum C (i * n) 0 n #[] (Nat.zero_le _)
    (fun (_, v) => v * v) (fun c => by simp)
  dsimp only at hcol
  rw [hcol]
  simp only [Array.size_empty, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.Ico_zero_eq_range]
  rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum,
      sum_fin_eq_range n (fun k => C.getD (i * n + k) 0 * C.getD (i * n + k) 0)]

private def fillVal (n : ℕ) (S2 : ℤ) (B C : Array ℤ) (r c : ℕ) : ℤ :=
  let (a, b) := if c < r then (r, c) else (c, r)
  Int.ofNat (S2 * B.getD (a * n + b) 0 -
    Lower.NativeKernel.Matrix.sumIntRange n (fun k => C.getD (a * n + k) 0 * C.getD (b * n + k) 0)).natAbs

private theorem certifyFillJ_spec (n : ℕ) (S2 : ℤ) (B C : Array ℤ)
    (nzRows : Array (Array (ℕ × ℤ))) (hnz : ∀ r < n, nzRows.getD r #[] =
      Lower.NativeKernel.EarArea.collectRowNzFlat C (r * n) 0 n #[])
    (i : ℕ) (hi : i < n) :
    ∀ (j : ℕ) (Eflat : Array ℤ), j ≤ i → Eflat.size = n * n →
      (∀ r c, r < n → c < n → ((r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i)) →
        Eflat.getD (r * n + c) 0 = 0) →
      let res := Lower.NativeKernel.EarArea.certifyFillJ n S2 B C nzRows i (i * n) j Eflat
      res.size = n * n ∧ ∀ r c, r < n → c < n →
        res.getD (r * n + c) 0 =
          if (r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i)
          then fillVal n S2 B C r c
          else Eflat.getD (r * n + c) 0 := by
  intro j Eflat hj hsz hzero
  dsimp only
  induction hd : i - j generalizing j Eflat with
  | zero =>
    have hge : ¬ j < i := by omega
    unfold Lower.NativeKernel.EarArea.certifyFillJ
    rw [dite_eq_right hge]
    refine ⟨hsz, fun r c hr hc => ?_⟩
    have hfalse : ¬ ((r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i)) := by omega
    rw [ite_eq_right hfalse]
  | succ d ih =>
    have hlt : j < i := by omega
    unfold Lower.NativeKernel.EarArea.certifyFillJ
    rw [dite_eq_left hlt]
    dsimp only
    set dotIJ := Lower.NativeKernel.EarArea.dotSparseAt C (i * n) (nzRows.getD j #[]) 0 0
    set absE : ℤ := Int.ofNat (S2 * B.getD (i * n + j) 0 - dotIJ).natAbs
    have hdot : dotIJ = Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
        C.getD (i * n + k) 0 * C.getD (j * n + k) 0) := by
      dsimp [dotIJ]; rw [hnz j (by omega)]; exact dotSparseAt_collect_eq n C i j
    set E1 := if absE == 0 then Eflat else Eflat.set! (i * n + j) absE
    set E2 := if absE == 0 then E1 else E1.set! (j * n + i) absE
    have hsz1 : E1.size = n * n := by
      dsimp [E1]; split_ifs <;> simp [hsz]
    have hsz2 : E2.size = n * n := by
      dsimp [E2]; split_ifs <;> simp [hsz1]
    have hE2get : ∀ r c, r < n → c < n →
        E2.getD (r * n + c) 0 =
          if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then absE else Eflat.getD (r * n + c) 0 := by
      intro r c hr hc
      have hset : ∀ (A : Array ℤ) (a b : ℕ), A.size = n * n → a < n → b < n →
          A.getD (a * n + b) 0 = 0 →
          (if absE == 0 then A else A.set! (a * n + b) absE).getD (r * n + c) 0 =
            if r = a ∧ c = b then absE else A.getD (r * n + c) 0 := by
        intro A a b hA ha hb hAz
        by_cases hz : absE = 0
        · rw [ite_eq_left (beq_iff_eq.mpr hz)]
          split_ifs with hrc
          · have : r * n + c = a * n + b := by rw [hrc.1, hrc.2]
            rw [this, hAz, hz]
          · rfl
        · rw [ite_eq_right (mt beq_iff_eq.mp hz)]
          rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
          have hltRC : r * n + c < A.size := by rw [hA]; exact flat_idx_lt hr hc
          by_cases hrc : r = a ∧ c = b
          · rw [hrc.1, hrc.2] at hltRC ⊢
            simp only [hltRC, ↓reduceIte, Option.getD_some, and_self]
          · have hIdxNe : a * n + b ≠ r * n + c := fun h => hrc (flat_idx_inj hc hb h.symm)
            rw [ite_eq_right hIdxNe]
            rw [← Array.getD_eq_getD_getElem?, ite_eq_right hrc]
      have hA1z : Eflat.getD (i * n + j) 0 = 0 :=
        hzero i j hi (by omega) (Or.inl ⟨rfl, le_refl _, hlt⟩)
      have hE1 := hset Eflat i j hsz hi (by omega) hA1z
      have hA2z : E1.getD (j * n + i) 0 = 0 := by
        dsimp [E1]
        by_cases hz : absE = 0
        · rw [ite_eq_left (beq_iff_eq.mpr hz)]
          exact hzero j i (by omega) hi (Or.inr ⟨rfl, le_refl _, hlt⟩)
        · rw [ite_eq_right (mt beq_iff_eq.mp hz)]
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
          have hIdxNe : i * n + j ≠ j * n + i := fun h => by
            have := flat_idx_inj (by omega : j < n) hi h
            omega
          rw [ite_eq_right hIdxNe]
          rw [← Array.getD_eq_getD_getElem?]
          exact hzero j i (by omega) hi (Or.inr ⟨rfl, le_refl _, hlt⟩)
      have hE2 := hset E1 j i hsz1 (by omega) hi hA2z
      dsimp [E2] at hE2 ⊢
      rw [hE2]
      dsimp [E1] at hE1 ⊢
      rw [hE1]
      by_cases hr1 : r = i ∧ c = j
      · have hne : ¬ (r = j ∧ c = i) := fun h => by omega
        rw [ite_eq_right hne, ite_eq_left hr1, ite_eq_left (Or.inl hr1)]
      · by_cases hr2 : r = j ∧ c = i
        · rw [ite_eq_left hr2, ite_eq_left (Or.inr hr2)]
        · have hnot : ¬ ((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := fun h => h.elim hr1 hr2
          rw [ite_eq_right hr2, ite_eq_right hr1, ite_eq_right hnot]
    have hzero2 : ∀ r c, r < n → c < n →
        ((r = i ∧ j + 1 ≤ c ∧ c < i) ∨ (c = i ∧ j + 1 ≤ r ∧ r < i)) →
        E2.getD (r * n + c) 0 = 0 := by
      intro r c hr hc hcond
      rw [hE2get r c hr hc]
      have hnot : ¬ ((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := by omega
      rw [ite_eq_right hnot]
      apply hzero r c hr hc
      rcases hcond with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact Or.inl ⟨rfl, by omega, h2⟩
      · exact Or.inr ⟨rfl, by omega, h2⟩
    have hrest := ih (j + 1) E2 (by omega) hsz2 hzero2 (by omega)
    refine ⟨hrest.1, fun r c hr hc => ?_⟩
    rw [hrest.2 r c hr hc]
    by_cases hnext : (r = i ∧ j + 1 ≤ c ∧ c < i) ∨ (c = i ∧ j + 1 ≤ r ∧ r < i)
    · have hcur : (r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i) := by omega
      rw [ite_eq_left hnext, ite_eq_left hcur]
    · rw [ite_eq_right hnext, hE2get r c hr hc]
      by_cases hij : (r = i ∧ c = j) ∨ (r = j ∧ c = i)
      · have hcur : (r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i) := by omega
        have hji : ¬ i < j := by omega
        rw [ite_eq_left hij, ite_eq_left hcur]
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [fillVal, hlt, absE, hdot]
        · simp [fillVal, hji, absE, hdot]
      · have hcur : ¬ ((r = i ∧ j ≤ c ∧ c < i) ∨ (c = i ∧ j ≤ r ∧ r < i)) := by omega
        rw [ite_eq_right hij, ite_eq_right hcur]

private theorem certifyFillI_spec (n : ℕ) (S2 : ℤ) (B C : Array ℤ)
    (nzRows : Array (Array (ℕ × ℤ))) (hnz : ∀ r < n, nzRows.getD r #[] =
      Lower.NativeKernel.EarArea.collectRowNzFlat C (r * n) 0 n #[]) :
    ∀ (i : ℕ) (Eflat : Array ℤ), i ≤ n → Eflat.size = n * n →
      (∀ r c, r < n → c < n →
        Eflat.getD (r * n + c) 0 =
          if r < i ∧ c < i ∧ r ≠ c then fillVal n S2 B C r c else 0) →
      let res := Lower.NativeKernel.EarArea.certifyFillI n S2 B C nzRows i Eflat
      res.size = n * n ∧ ∀ r c, r < n → c < n →
        res.getD (r * n + c) 0 = if r ≠ c then fillVal n S2 B C r c else 0 := by
  intro i Eflat hi hsz hE
  dsimp only
  induction hd : n - i generalizing i Eflat with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold Lower.NativeKernel.EarArea.certifyFillI
    rw [dite_eq_right hge]
    refine ⟨hsz, fun r c hr hc => ?_⟩
    rw [hE r c hr hc]
    have hieq : i = n := by omega
    subst hieq
    simp only [hr, hc, true_and]
  | succ d ih =>
    have hlt : i < n := by omega
    unfold Lower.NativeKernel.EarArea.certifyFillI
    rw [dite_eq_left hlt]
    dsimp only
    have hzero : ∀ r c, r < n → c < n → ((r = i ∧ 0 ≤ c ∧ c < i) ∨ (c = i ∧ 0 ≤ r ∧ r < i)) →
        Eflat.getD (r * n + c) 0 = 0 := by
      intro r c hr hc hcond
      rw [hE r c hr hc]
      have hfalse : ¬ (r < i ∧ c < i ∧ r ≠ c) := by omega
      rw [ite_eq_right hfalse]
    have hJ := certifyFillJ_spec n S2 B C nzRows hnz i hlt 0 Eflat (Nat.zero_le _) hsz hzero
    refine ih (i + 1) _ (by omega) hJ.1 (fun r c hr hc => ?_) (by omega)
    rw [hJ.2 r c hr hc]
    by_cases hstep : (r = i ∧ 0 ≤ c ∧ c < i) ∨ (c = i ∧ 0 ≤ r ∧ r < i)
    · have hlt' : r < i + 1 ∧ c < i + 1 ∧ r ≠ c := by omega
      rw [ite_eq_left hstep, ite_eq_left hlt']
    · rw [ite_eq_right hstep, hE r c hr hc]
      have heqv : (r < i ∧ c < i ∧ r ≠ c) ↔ (r < i + 1 ∧ c < i + 1 ∧ r ≠ c) := by omega
      simp only [heqv]

private theorem sumRowFlat_eq (Eflat : Array ℤ) (rowBase endCol : ℕ) :
    ∀ (col : ℕ) (acc : ℤ), col ≤ endCol →
      Lower.NativeKernel.EarArea.sumRowFlat Eflat rowBase endCol col acc =
        acc + ∑ c ∈ Finset.Ico col endCol, Eflat.getD (rowBase + c) 0 := by
  intro col acc hcol
  induction hd : endCol - col generalizing col acc with
  | zero =>
    have hge : ¬ col < endCol := by omega
    unfold Lower.NativeKernel.EarArea.sumRowFlat
    rw [ite_eq_right hge]
    have hco : Finset.Ico col endCol = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : col < endCol := by omega
    unfold Lower.NativeKernel.EarArea.sumRowFlat
    rw [ite_eq_left hlt, ih (col + 1) _ (by omega) (by omega), sum_Ico_succ_left _ hlt]
    ring

private theorem checkDomFlat_spec (n : ℕ) (S2 : ℤ) (B Eflat : Array ℤ)
    (nzRows : Array (Array (ℕ × ℤ))) :
    ∀ i : ℕ, i ≤ n →
      (Lower.NativeKernel.EarArea.checkDomFlat n S2 B Eflat nzRows i = true ↔
        ∀ r, i ≤ r → r < n →
          Lower.NativeKernel.EarArea.sumRowFlat Eflat (r * n) n 0 0 <
            S2 * B.getD (r * n + r) 0 -
              Lower.NativeKernel.EarArea.dotSelfSq (nzRows.getD r #[]) 0 0) := by
  intro i hi
  induction hd : n - i generalizing i with
  | zero =>
    have hge : ¬ i < n := by omega
    unfold Lower.NativeKernel.EarArea.checkDomFlat
    rw [dite_eq_right hge]
    constructor
    · intro _ r hr1 hr2; omega
    · intro _; rfl
  | succ d ih =>
    have hlt : i < n := by omega
    unfold Lower.NativeKernel.EarArea.checkDomFlat
    rw [dite_eq_left hlt]
    dsimp only
    by_cases hdom :
        Lower.NativeKernel.EarArea.sumRowFlat Eflat (i * n) n 0 0 <
          S2 * B.getD (i * n + i) 0 -
            Lower.NativeKernel.EarArea.dotSelfSq (nzRows.getD i #[]) 0 0
    · rw [ite_eq_left hdom, ih (i + 1) (by omega) (by omega)]
      constructor
      · intro h r hr1 hr2
        by_cases hri : r = i
        · subst hri; exact hdom
        · exact h r (by omega) hr2
      · intro h r hr1 hr2; exact h r (by omega) hr2
    · rw [ite_eq_right hdom]
      constructor
      · intro h; simp at h
      · intro h; exact absurd (h i (le_refl _) hlt) hdom

private theorem certifyIntPDFlat_to_certifyIntPD (n : ℕ) (S : ℤ) (B C : Array ℤ)
    (h : Lower.NativeKernel.EarArea.certifyIntPDFlat n S B C = true) :
    Lower.NativeKernel.Matrix.certifyIntPD n S (unflatMatrix n B) (unflatMatrix n C) = true := by
  unfold Lower.NativeKernel.EarArea.certifyIntPDFlat at h
  dsimp only at h
  by_cases hsym : Lower.NativeKernel.EarArea.checkSymFlatI n B 0 = true
  · simp only [hsym, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    set nzRows := Lower.NativeKernel.EarArea.buildNzRowsFlat n C 0 (Array.mkEmpty n)
    have hnzSpec : nzRows.size = n ∧ ∀ r, r < n → nzRows.getD r #[] =
        Lower.NativeKernel.EarArea.collectRowNzFlat C (r * n) 0 n #[] :=
      buildNzRowsFlat_spec n C 0 (Array.mkEmpty n) (Nat.zero_le _) rfl (fun _ hr => by omega)
    by_cases hdiag : Lower.NativeKernel.EarArea.checkDiagPosFlat n (S * S) B nzRows 0 = true
    · simp only [hdiag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hsym' : ∀ r k, r < n → k < r → B.getD (r * n + k) 0 = B.getD (k * n + r) 0 :=
        fun r k hr hkr => (checkSymFlatI_spec n B 0 (Nat.zero_le _)).mp hsym r k (Nat.zero_le _) hr hkr
      have hsymFull : ∀ r k, r < n → k < n → B.getD (r * n + k) 0 = B.getD (k * n + r) 0 := by
        intro r k hr hk
        rcases lt_trichotomy k r with hlt | rfl | hgt
        · exact hsym' r k hr hlt
        · rfl
        · exact (hsym' k r hk hgt).symm
      have hEinit : ∀ r c, r < n → c < n →
          (Array.replicate (n * n) (0 : ℤ)).getD (r * n + c) 0 =
            if r < 0 ∧ c < 0 ∧ r ≠ c then fillVal n (S * S) B C r c else 0 := by
        intro r c hr hc
        simp only [Nat.not_lt_zero, false_and, ↓reduceIte, Array.getD_eq_getD_getElem?,
          Array.getElem?_replicate, flat_idx_lt hr hc, Option.getD_some]
      have hFill := certifyFillI_spec n (S * S) B C nzRows hnzSpec.2 0
        (Array.replicate (n * n) 0) (Nat.zero_le _) (Array.size_replicate ..) hEinit
      have hDom := (checkDomFlat_spec n (S * S) B _ nzRows 0 (Nat.zero_le _)).mp h
      unfold Lower.NativeKernel.Matrix.certifyIntPD
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
        intro i _ hi
        rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
        intro j _ hj
        rw [unflatMatrix_getD n B ⟨i, by omega⟩ ⟨j, by omega⟩,
            unflatMatrix_getD n B ⟨j, by omega⟩ ⟨i, by omega⟩]
        exact beq_iff_eq.mpr (hsymFull i j (by omega) (by omega))
      · rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
        intro i _ hi
        have hi' : i < n := by omega
        have hrow := hDom i (Nat.zero_le _) hi'
        dsimp only at hrow ⊢
        rw [hnzSpec.2 i hi', dotSelfSq_collect_eq n C i,
            sumRowFlat_eq _ (i * n) n 0 0 (Nat.zero_le _), zero_add,
            Nat.Ico_zero_eq_range, ← sum_fin_eq_range n,
            Lower.Classification.NativeBridge.sumIntRange_eq_sum] at hrow
        rw [decide_eq_true_eq, unflatMatrix_getD n B ⟨i, hi'⟩ ⟨i, hi'⟩]
        have hselfSum : Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
            ((unflatMatrix n C).getD i #[]).getD k 0 * ((unflatMatrix n C).getD i #[]).getD k 0) =
            Lower.NativeKernel.Matrix.sumIntRange n (fun k => C.getD (i * n + k) 0 * C.getD (i * n + k) 0) := by
          rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum,
              Lower.Classification.NativeBridge.sumIntRange_eq_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [unflatMatrix_getD n C ⟨i, hi'⟩ k]
        have hoffSum : Lower.NativeKernel.Matrix.sumIntRange n (fun j =>
            if j == i then 0
            else Int.ofNat (S * S * ((unflatMatrix n B).getD i #[]).getD j 0 -
              Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
                ((unflatMatrix n C).getD i #[]).getD k 0 * ((unflatMatrix n C).getD j #[]).getD k 0)).natAbs) =
            ∑ c : Fin n, (Lower.NativeKernel.EarArea.certifyFillI n (S * S) B C nzRows 0
              (Array.replicate (n * n) 0)).getD (i * n + c.val) 0 := by
          rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hFill.2 i j.val hi' j.isLt]
          by_cases hji : j.val = i
          · simp [hji]
          · rw [ite_eq_right (mt beq_iff_eq.mp hji), ite_eq_left (Ne.symm hji)]
            rw [unflatMatrix_getD n B ⟨i, hi'⟩ j]
            have hcross : Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
                ((unflatMatrix n C).getD i #[]).getD k 0 * ((unflatMatrix n C).getD j.val #[]).getD k 0) =
                Lower.NativeKernel.Matrix.sumIntRange n (fun k => C.getD (i * n + k) 0 * C.getD (j.val * n + k) 0) := by
              rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum,
                  Lower.Classification.NativeBridge.sumIntRange_eq_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [unflatMatrix_getD n C ⟨i, hi'⟩ k, unflatMatrix_getD n C j k]
            rw [hcross]
            dsimp [fillVal]
            by_cases hlt : j.val < i
            · simp [hlt]
            · simp only [hlt, ↓reduceIte]
              rw [hsymFull i j.val hi' j.isLt]
              have hcomm : Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
                  C.getD (i * n + k) 0 * C.getD (j.val * n + k) 0) =
                  Lower.NativeKernel.Matrix.sumIntRange n (fun k =>
                    C.getD (j.val * n + k) 0 * C.getD (i * n + k) 0) := by
                rw [Lower.Classification.NativeBridge.sumIntRange_eq_sum,
                    Lower.Classification.NativeBridge.sumIntRange_eq_sum]
                refine Finset.sum_congr rfl fun k _ => mul_comm _ _
              rw [hcomm]
        rw [hselfSum, hoffSum, Lower.Classification.NativeBridge.sumIntRange_eq_sum]
        exact hrow
    · have hbf := Bool.eq_false_iff.mpr hdiag
      simp only [hbf, Bool.not_false, ↓reduceIte] at h
      contradiction
  · have hbf := Bool.eq_false_iff.mpr hsym
    simp only [hbf, Bool.not_false, ↓reduceIte] at h
    contradiction

private theorem pdLoopFlat_sound (n : ℕ) (S : ℤ) (hS : 0 < S) (B : Array ℤ)
    (k : ℕ) (eps : ℤ) (h : Lower.NativeKernel.EarArea.pdLoopFlat n S B k eps = true) :
    (∀ i j : Fin n, B.getD (i.val * n + j.val) 0 = B.getD (j.val * n + i.val) 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, x i * ((B.getD (i.val * n + j.val) 0 : ℤ) : ℚ) * x j) := by
  induction k generalizing eps with
  | zero => simp [Lower.NativeKernel.EarArea.pdLoopFlat] at h
  | succ k ih =>
    unfold Lower.NativeKernel.EarArea.pdLoopFlat at h
    split_ifs at h <;> try contradiction
    cases hC : Lower.NativeKernel.EarArea.tryCholFlat n S eps B with
    | none =>
      simp only [hC] at h
      exact ih (eps / 8) h
    | some C =>
      simp only [hC] at h
      by_cases hcert : Lower.NativeKernel.EarArea.certifyIntPDFlat n S B C = true
      · have hSound := Lower.Classification.NativeBridge.certifyIntPD_sound n S hS
          (unflatMatrix n B) (unflatMatrix n C) (certifyIntPDFlat_to_certifyIntPD n S B C hcert)
        refine ⟨fun i j => ?_, fun x hx => ?_⟩
        · have h1 := hSound.1 i j
          rwa [unflatMatrix_getD n B i j, unflatMatrix_getD n B j i] at h1
        · have h1 := hSound.2 x hx
          have hEq : ∑ i : Fin n, ∑ j : Fin n,
              x i * ((((unflatMatrix n B).getD i.val #[]).getD j.val 0 : ℤ) : ℚ) * x j =
              ∑ i : Fin n, ∑ j : Fin n, x i * ((B.getD (i.val * n + j.val) 0 : ℤ) : ℚ) * x j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [unflatMatrix_getD n B i j]
          rwa [hEq] at h1
      · rw [ite_eq_right hcert] at h
        exact ih (eps / 8) h

/-- Soundness bridge from `EarArea.pdFastIntFlat` to `Form.pd`. -/
theorem pdFastIntFlat_sound {v : ℕ} (L : Terms v) (qden : ℤ) (hq : 0 < qden)
    (Bflat : Array ℤ)
    (hB : ∀ i j : Fin (v + v), ((Bflat.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) =
      (qden : ℚ) * matrix L i j)
    (h : Lower.NativeKernel.EarArea.pdFastIntFlat (v + v) qden Bflat = true) : pd L = true := by
  unfold Lower.NativeKernel.EarArea.pdFastIntFlat at h
  dsimp only at h
  have hPD : (∀ i j : Fin (v + v), Bflat.getD (i.val * (v + v) + j.val) 0 = Bflat.getD (j.val * (v + v) + i.val) 0) ∧
      (∀ x : Fin (v + v) → ℚ, x ≠ 0 →
        0 < ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * ((Bflat.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) * x j) := by
    split at h
    · exact pdLoopFlat_sound (v + v) 1000000 (by decide) Bflat 18 _ ‹_›
    · split at h
      · exact pdLoopFlat_sound (v + v) 1024 (by decide) Bflat 18 _ ‹_›
      · exact pdLoopFlat_sound (v + v) 1000000000000 (by decide) Bflat 25 _ h
  obtain ⟨hSymB, hPDB⟩ := hPD
  have hQpos : (0 : ℚ) < (qden : ℚ) := by exact_mod_cast hq
  have hSymA : ∀ i j : Fin (v + v), matrix L i j = matrix L j i := by
    intro i j
    have h1 := hB i j
    have h2 := hB j i
    have h3 : ((Bflat.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) =
        ((Bflat.getD (j.val * (v + v) + i.val) 0 : ℤ) : ℚ) := by
      exact_mod_cast hSymB i j
    nlinarith
  have hPDA : ∀ x : Fin (v + v) → ℚ, x ≠ 0 →
      0 < ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
    intro x hx
    have hpos := hPDB x hx
    have hEq : ∑ i : Fin (v + v), ∑ j : Fin (v + v),
          x i * ((Bflat.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) * x j =
        (qden : ℚ) * ∑ i : Fin (v + v), ∑ j : Fin (v + v), x i * matrix L i j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB i j]; ring
    rw [hEq] at hpos
    nlinarith
  have hLDL := Lower.Classification.NativeBridge.ldl_check_of_posDef (matrix L) hSymA hPDA
  unfold pd
  rwa [Exact.Certificate.FiniteTable.materialize_get (matrix L)]

/-! ### Exact integer `checkNumericCommon` / `checkNumericBase` bridges -/

private theorem q_lt_iff {a b : Lower.NativeKernel.Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    Lower.NativeKernel.Q.lt a b = true ↔
      Lower.Classification.NativeBridge.toRat a < Lower.Classification.NativeBridge.toRat b := by
  unfold Lower.NativeKernel.Q.lt Lower.Classification.NativeBridge.toRat
  have ha' : (0 : ℚ) < (a.den : ℚ) := by exact_mod_cast ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast hb
  rw [decide_eq_true_eq, div_lt_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem sumWeightedC_eq (c : Array ℤ) (stop : ℕ) (w : ℤ) :
    ∀ (i : ℕ) (acc : ℤ), i ≤ stop →
      Lower.NativeKernel.EarArea.sumWeightedC c i stop w acc =
        acc + ∑ k ∈ Finset.Ico i stop, w * c.getD k 0 := by
  intro i acc hi
  induction hd : stop - i generalizing i acc with
  | zero =>
    have hge : ¬ i < stop := by omega
    unfold Lower.NativeKernel.EarArea.sumWeightedC
    rw [ite_eq_right hge]
    have hco : Finset.Ico i stop = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : i < stop := by omega
    unfold Lower.NativeKernel.EarArea.sumWeightedC
    rw [ite_eq_left hlt, ih (i + 1) _ (by omega) (by omega), sum_Ico_succ_left _ hlt]
    ring

private theorem sumPhFee_spec (c : Array ℤ) (phInt : Array Lower.NativeKernel.Q)
    (hph : ∀ j : Fin 136, 0 < (phInt.getD j.val Lower.NativeKernel.Q.zero).den) :
    ∀ (k : ℕ) (fee12 : ℤ) (feeExtra : Lower.NativeKernel.Q), k ≤ 136 → 0 < feeExtra.den →
      let res := Lower.NativeKernel.EarArea.sumPhFee c phInt k fee12 feeExtra
      0 < res.2.den ∧
      ((res.1 : ℚ) / (1000000000000 : ℚ) + Lower.Classification.NativeBridge.toRat res.2 =
        (fee12 : ℚ) / (1000000000000 : ℚ) + Lower.Classification.NativeBridge.toRat feeExtra +
          ∑ j ∈ Finset.Ico k 136,
            (c.getD (49 + j) 0 : ℚ) *
              Lower.Classification.NativeBridge.toRat (phInt.getD j Lower.NativeKernel.Q.zero)) := by
  intro k fee12 feeExtra hk hfe
  dsimp only
  induction hd : 136 - k generalizing k fee12 feeExtra with
  | zero =>
    have hge : ¬ k < 136 := by omega
    unfold Lower.NativeKernel.EarArea.sumPhFee
    rw [ite_eq_right hge]
    refine ⟨hfe, ?_⟩
    have hco : Finset.Ico k 136 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hco, Finset.sum_empty, add_zero]
  | succ d ih =>
    have hlt : k < 136 := by omega
    unfold Lower.NativeKernel.EarArea.sumPhFee
    rw [ite_eq_left hlt]
    dsimp only
    have hpk := hph ⟨k, hlt⟩
    by_cases hcz : c.getD (49 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) fee12 feeExtra (by omega) hfe (by omega)
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, sum_Ico_succ_left _ hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      set pk := phInt.getD k Lower.NativeKernel.Q.zero
      by_cases hdvd : (1000000000000 : ℕ) % pk.den = 0
      · rw [ite_eq_left (beq_iff_eq.mpr hdvd)]
        have hrec := ih (k + 1) (fee12 + c.getD (49 + k) 0 * (pk.num * ((1000000000000 / pk.den : ℕ) : ℤ)))
          feeExtra (by omega) hfe (by omega)
        refine ⟨hrec.1, ?_⟩
        rw [hrec.2, sum_Ico_succ_left _ hlt]
        have hdvd' : pk.den ∣ 1000000000000 := Nat.dvd_of_mod_eq_zero hdvd
        have hmul : (1000000000000 / pk.den) * pk.den = 1000000000000 := Nat.div_mul_cancel hdvd'
        have hpk0 : (pk.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpk
        have hcast : ((1000000000000 / pk.den : ℕ) : ℚ) * (pk.den : ℚ) = (1000000000000 : ℚ) := by
          exact_mod_cast hmul
        have hpart : ((c.getD (49 + k) 0 * (pk.num * ((1000000000000 / pk.den : ℕ) : ℤ)) : ℤ) : ℚ) / 1000000000000 =
            (c.getD (49 + k) 0 : ℚ) * Lower.Classification.NativeBridge.toRat pk := by
          unfold Lower.Classification.NativeBridge.toRat
          rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_div_assoc,
              div_eq_div_iff (by norm_num) hpk0]
          calc (c.getD (49 + k) 0 : ℚ) * ((pk.num : ℚ) * ((1000000000000 / pk.den : ℕ) : ℚ)) * (pk.den : ℚ)
              = (c.getD (49 + k) 0 : ℚ) * (pk.num : ℚ) * (((1000000000000 / pk.den : ℕ) : ℚ) * (pk.den : ℚ)) := by ring
            _ = (c.getD (49 + k) 0 : ℚ) * (pk.num : ℚ) * 1000000000000 := by rw [hcast]
            _ = (c.getD (49 + k) 0 : ℚ) * (pk.num : ℚ) * 1000000000000 := rfl
        rw [Int.cast_add, add_div, hpart]; ring
      · rw [ite_eq_right (mt beq_iff_eq.mp hdvd)]
        have hpos' : 0 < (Lower.NativeKernel.Q.add feeExtra
            (Lower.NativeKernel.Q.mul ⟨c.getD (49 + k) 0, 1⟩ pk)).den :=
          Lower.Classification.NativeBridge.add_den_pos _ _
        have hrec := ih (k + 1) fee12 _ (by omega) hpos' (by omega)
        refine ⟨hrec.1, ?_⟩
        rw [hrec.2, sum_Ico_succ_left _ hlt,
          Lower.Classification.NativeBridge.toRat_add hfe (Lower.Classification.NativeBridge.mul_den_pos _ _),
          Lower.Classification.NativeBridge.toRat_mul (Nat.zero_lt_one) hpk]
        have hq : Lower.Classification.NativeBridge.toRat ⟨c.getD (49 + k) 0, 1⟩ = (c.getD (49 + k) 0 : ℚ) := by
          simp [Lower.Classification.NativeBridge.toRat]
        rw [hq]; ring

theorem sum_fin_blocks_271 {α : Type*} [AddCommMonoid α] (f : Fin 271 → α) :
    (∑ e : Fin 271, f e) =
      (∑ i : Fin 17, f ⟨i.val, by omega⟩) +
      (∑ j : Fin 26, f ⟨17 + j.val, by omega⟩) +
      (f ⟨43, by omega⟩ + f ⟨44, by omega⟩ + f ⟨45, by omega⟩ + f ⟨46, by omega⟩ + f ⟨47, by omega⟩ + f ⟨48, by omega⟩) +
      (∑ k : Fin 136, f ⟨49 + k.val, by omega⟩) +
      (∑ m : Fin 52, f ⟨185 + m.val, by omega⟩) +
      (∑ i : Fin 17, f ⟨237 + i.val, by omega⟩) +
      (∑ i : Fin 17, f ⟨254 + i.val, by omega⟩) := by
  have hs : ∀ (N a b : ℕ) (g : ℕ → α), N = a + b →
      ∑ x ∈ Finset.range N, g x = (∑ x ∈ Finset.range a, g x) + ∑ x ∈ Finset.range b, g (a + x) := by
    intro N a b g hN; subst hN; exact Finset.sum_range_add g a b
  set G : ℕ → α := fun x => if h : x < 271 then f ⟨x, h⟩ else 0
  have h0 : (∑ e : Fin 271, f e) = ∑ x ∈ Finset.range 271, G x := by
    rw [← sum_fin_eq_range 271 G]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [G]; rw [dite_eq_left e.isLt]
  rw [h0, hs 271 17 254 G (by omega),
      hs 254 26 228 (fun x => G (17 + x)) (by omega),
      hs 228 6 222 (fun x => G (17 + (26 + x))) (by omega),
      hs 222 136 86 (fun x => G (17 + (26 + (6 + x)))) (by omega),
      hs 86 52 34 (fun x => G (17 + (26 + (6 + (136 + x))))) (by omega),
      hs 34 17 17 (fun x => G (17 + (26 + (6 + (136 + (52 + x)))))) (by omega)]
  have h6 : ∑ x ∈ Finset.range 6, G (17 + (26 + x)) =
      f ⟨43, by omega⟩ + f ⟨44, by omega⟩ + f ⟨45, by omega⟩ + f ⟨46, by omega⟩ + f ⟨47, by omega⟩ + f ⟨48, by omega⟩ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hg : ∀ k (hk : k < 271), G k = f ⟨k, hk⟩ := fun k hk => by
      dsimp only [G]; rw [dite_eq_left hk]
    rw [show 17 + (26 + 0) = 43 from rfl, hg 43 (by decide),
        show 17 + (26 + 1) = 44 from rfl, hg 44 (by decide),
        show 17 + (26 + 2) = 45 from rfl, hg 45 (by decide),
        show 17 + (26 + 3) = 46 from rfl, hg 46 (by decide),
        show 17 + (26 + 4) = 47 from rfl, hg 47 (by decide),
        show 17 + (26 + 5) = 48 from rfl, hg 48 (by decide)]
  have ha : ∑ x ∈ Finset.range 17, G x = ∑ i : Fin 17, f ⟨i.val, by omega⟩ := by
    rw [← sum_fin_eq_range 17 G]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have hb : ∑ x ∈ Finset.range 26, G (17 + x) = ∑ j : Fin 26, f ⟨17 + j.val, by omega⟩ := by
    rw [← sum_fin_eq_range 26 (fun x => G (17 + x))]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have hc : ∑ x ∈ Finset.range 136, G (17 + (26 + (6 + x))) = ∑ k : Fin 136, f ⟨49 + k.val, by omega⟩ := by
    rw [← sum_fin_eq_range 136 (fun x => G (17 + (26 + (6 + x))))]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [G]; rw [show 17 + (26 + (6 + k.val)) = 49 + k.val by omega, dite_eq_left (by omega)]
  have hd : ∑ x ∈ Finset.range 52, G (17 + (26 + (6 + (136 + x)))) = ∑ m : Fin 52, f ⟨185 + m.val, by omega⟩ := by
    rw [← sum_fin_eq_range 52 (fun x => G (17 + (26 + (6 + (136 + x)))))]; refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [G]; rw [show 17 + (26 + (6 + (136 + m.val))) = 185 + m.val by omega, dite_eq_left (by omega)]
  have he : ∑ x ∈ Finset.range 17, G (17 + (26 + (6 + (136 + (52 + x))))) =
      ∑ i : Fin 17, f ⟨237 + i.val, by omega⟩ := by
    rw [← sum_fin_eq_range 17 (fun x => G (17 + (26 + (6 + (136 + (52 + x))))))]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [show 17 + (26 + (6 + (136 + (52 + i.val)))) = 237 + i.val by omega, dite_eq_left (by omega)]
  have hf : ∑ x ∈ Finset.range 17, G (17 + (26 + (6 + (136 + (52 + (17 + x)))))) =
      ∑ i : Fin 17, f ⟨254 + i.val, by omega⟩ := by
    rw [← sum_fin_eq_range 17 (fun x => G (17 + (26 + (6 + (136 + (52 + (17 + x)))))))]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [show 17 + (26 + (6 + (136 + (52 + (17 + i.val))))) = 254 + i.val by omega, dite_eq_left (by omega)]
  rw [h6, ha, hb, hc, hd, he, hf]; abel

theorem checkNumericCommon_iff (c : Array ℤ) (isPlain : Bool)
    (cap2 limit loss r43 r44 r45 lFace : Lower.NativeKernel.Q)
    (phInt : Array Lower.NativeKernel.Q) (extraRadInt : ℤ) (extraRadQ : Lower.NativeKernel.Q)
    (hcap2 : 0 < cap2.den) (hlimit : 0 < limit.den) (hloss : 0 < loss.den)
    (hr43 : 0 < r43.den) (hr44 : 0 < r44.den) (hr45 : 0 < r45.den) (hlFace : 0 < lFace.den)
    (hex : 0 < extraRadQ.den)
    (hph : ∀ j : Fin 136, 0 < (phInt.getD j.val Lower.NativeKernel.Q.zero).den) :
    Lower.NativeKernel.EarArea.checkNumericCommon c isPlain cap2 limit loss r43 r44 r45 lFace
        phInt extraRadInt extraRadQ = true ↔
      let rad : ℚ := (extraRadInt : ℚ) + Lower.Classification.NativeBridge.toRat extraRadQ +
        (∑ i : Fin 17, 2 * (c.getD i.val 0 : ℚ)) +
        (∑ j : Fin 26, 3 * (c.getD (17 + j.val) 0 : ℚ)) +
        (c.getD 43 0 : ℚ) * Lower.Classification.NativeBridge.toRat r43 +
        (c.getD 44 0 : ℚ) * Lower.Classification.NativeBridge.toRat r44 +
        (c.getD 45 0 : ℚ) * Lower.Classification.NativeBridge.toRat r45 +
        (if isPlain then 0
         else (c.getD 46 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
                22 * Lower.Classification.NativeBridge.toRat lFace) +
              (c.getD 47 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
                13 * Lower.Classification.NativeBridge.toRat lFace) +
              (c.getD 48 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
                9 * Lower.Classification.NativeBridge.toRat lFace))
      let fee : ℚ := (∑ i : Fin 17, (c.getD (254 + i.val) 0 : ℚ)) +
        (∑ k : Fin 136, (c.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero))
      0 ≤ rad ∧ rad * Lower.Classification.NativeBridge.toRat cap2 + fee <
        Lower.Classification.NativeBridge.toRat limit := by
  unfold Lower.NativeKernel.EarArea.checkNumericCommon
  dsimp only
  set radInt := Lower.NativeKernel.EarArea.sumWeightedC c 0 17 2
    (Lower.NativeKernel.EarArea.sumWeightedC c 17 43 3 extraRadInt)
  set radQ0 := Lower.NativeKernel.Q.mkNorm radInt 1
  set radBase := Lower.NativeKernel.Q.add
    (Lower.NativeKernel.Q.add (Lower.NativeKernel.Q.add radQ0 extraRadQ)
      (Lower.NativeKernel.Q.mul ⟨c.getD 43 0, 1⟩ r43))
    (Lower.NativeKernel.Q.add (Lower.NativeKernel.Q.mul ⟨c.getD 44 0, 1⟩ r44)
      (Lower.NativeKernel.Q.mul ⟨c.getD 45 0, 1⟩ r45))
  set lossQ := Lower.NativeKernel.Q.add
    (Lower.NativeKernel.Q.mul ⟨c.getD 46 0, 1⟩
      (Lower.NativeKernel.Q.sub loss (Lower.NativeKernel.Q.mul ⟨22, 1⟩ lFace)))
    (Lower.NativeKernel.Q.add
      (Lower.NativeKernel.Q.mul ⟨c.getD 47 0, 1⟩
        (Lower.NativeKernel.Q.sub loss (Lower.NativeKernel.Q.mul ⟨13, 1⟩ lFace)))
      (Lower.NativeKernel.Q.mul ⟨c.getD 48 0, 1⟩
        (Lower.NativeKernel.Q.sub loss (Lower.NativeKernel.Q.mul ⟨9, 1⟩ lFace))))
  set radQ := if isPlain then radBase else Lower.NativeKernel.Q.add radBase lossQ
  have hrad0pos : 0 < radQ0.den := Lower.Classification.NativeBridge.mkNorm_den_pos _ _
  have hradBasePos : 0 < radBase.den := Lower.Classification.NativeBridge.add_den_pos _ _
  have hlossQpos : 0 < lossQ.den := Lower.Classification.NativeBridge.add_den_pos _ _
  have hradpos : 0 < radQ.den := by
    dsimp [radQ]; split_ifs
    · exact hradBasePos
    · exact Lower.Classification.NativeBridge.add_den_pos _ _
  have hradInt_eq : (radInt : ℚ) = (extraRadInt : ℚ) +
      (∑ i : Fin 17, 2 * (c.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (c.getD (17 + j.val) 0 : ℚ)) := by
    dsimp [radInt]
    rw [sumWeightedC_eq c 17 2 0 _ (Nat.zero_le _),
        sumWeightedC_eq c 43 3 17 _ (by omega)]
    have h0 : ∑ k ∈ Finset.Ico 0 17, (2 : ℤ) * c.getD k 0 = ∑ i : Fin 17, 2 * c.getD i.val 0 := by
      rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ k ∈ Finset.Ico 17 43, (3 : ℤ) * c.getD k 0 = ∑ j : Fin 26, 3 * c.getD (17 + j.val) 0 := by
      rw [show Finset.Ico 17 43 = (Finset.range 26).image (17 + ·) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx; exact ⟨x - 17, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega]
      rw [Finset.sum_image (fun a _ b _ hab => by omega), ← Fin.sum_univ_eq_sum_range]
    rw [h0, h1]; push_cast; ring
  have hradBaseEq : Lower.Classification.NativeBridge.toRat radBase =
      (extraRadInt : ℚ) + Lower.Classification.NativeBridge.toRat extraRadQ +
      (∑ i : Fin 17, 2 * (c.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (c.getD (17 + j.val) 0 : ℚ)) +
      (c.getD 43 0 : ℚ) * Lower.Classification.NativeBridge.toRat r43 +
      (c.getD 44 0 : ℚ) * Lower.Classification.NativeBridge.toRat r44 +
      (c.getD 45 0 : ℚ) * Lower.Classification.NativeBridge.toRat r45 := by
    dsimp [radBase]
    have hd1 : 0 < (Lower.NativeKernel.Q.add radQ0 extraRadQ).den :=
      Lower.Classification.NativeBridge.add_den_pos _ _
    have hd2 : 0 < (Lower.NativeKernel.Q.mul ⟨c.getD 43 0, 1⟩ r43).den :=
      Lower.Classification.NativeBridge.mul_den_pos _ _
    have hd3 : 0 < (Lower.NativeKernel.Q.mul ⟨c.getD 44 0, 1⟩ r44).den :=
      Lower.Classification.NativeBridge.mul_den_pos _ _
    have hd4 : 0 < (Lower.NativeKernel.Q.mul ⟨c.getD 45 0, 1⟩ r45).den :=
      Lower.Classification.NativeBridge.mul_den_pos _ _
    rw [Lower.Classification.NativeBridge.toRat_add
          (Lower.Classification.NativeBridge.add_den_pos _ _)
          (Lower.Classification.NativeBridge.add_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_add hd1 hd2,
        Lower.Classification.NativeBridge.toRat_add hrad0pos hex,
        Lower.Classification.NativeBridge.toRat_add hd3 hd4,
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one hr43,
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one hr44,
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one hr45]
    have hrad0eq : Lower.Classification.NativeBridge.toRat radQ0 = (radInt : ℚ) := by
      dsimp [radQ0]; rw [Lower.Classification.NativeBridge.toRat_mkNorm _ _ (by decide)]; simp
    have hzint : ∀ z : ℤ, Lower.Classification.NativeBridge.toRat ⟨z, 1⟩ = (z : ℚ) := fun z => by
      simp [Lower.Classification.NativeBridge.toRat]
    rw [hrad0eq, hradInt_eq, hzint, hzint, hzint]; ring
  have hlossQeq : Lower.Classification.NativeBridge.toRat lossQ =
      (c.getD 46 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
        22 * Lower.Classification.NativeBridge.toRat lFace) +
      (c.getD 47 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
        13 * Lower.Classification.NativeBridge.toRat lFace) +
      (c.getD 48 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
        9 * Lower.Classification.NativeBridge.toRat lFace) := by
    dsimp [lossQ]
    have hsd := fun k : ℤ => Lower.Classification.NativeBridge.sub_den_pos loss
      (Lower.NativeKernel.Q.mul ⟨k, 1⟩ lFace)
    rw [Lower.Classification.NativeBridge.toRat_add
          (Lower.Classification.NativeBridge.mul_den_pos _ _)
          (Lower.Classification.NativeBridge.add_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_add
          (Lower.Classification.NativeBridge.mul_den_pos _ _)
          (Lower.NativeKernel.Q.mul ⟨c.getD 48 0, 1⟩ (Lower.NativeKernel.Q.sub loss (Lower.NativeKernel.Q.mul ⟨9, 1⟩ lFace)) |> fun _ => Lower.Classification.NativeBridge.mul_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one (hsd 22),
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one (hsd 13),
        Lower.Classification.NativeBridge.toRat_mul Nat.zero_lt_one (hsd 9),
        Lower.Classification.NativeBridge.toRat_sub hloss (Lower.Classification.NativeBridge.mul_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_sub hloss (Lower.Classification.NativeBridge.mul_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_sub hloss (Lower.Classification.NativeBridge.mul_den_pos _ _),
        Lower.Classification.NativeBridge.toRat_mul (by decide) hlFace,
        Lower.Classification.NativeBridge.toRat_mul (by decide) hlFace,
        Lower.Classification.NativeBridge.toRat_mul (by decide) hlFace]
    have hzint : ∀ z : ℤ, Lower.Classification.NativeBridge.toRat ⟨z, 1⟩ = (z : ℚ) := fun z => by
      simp [Lower.Classification.NativeBridge.toRat]
    simp only [hzint]; ring
  have hradQ_eq : Lower.Classification.NativeBridge.toRat radQ =
      (extraRadInt : ℚ) + Lower.Classification.NativeBridge.toRat extraRadQ +
      (∑ i : Fin 17, 2 * (c.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (c.getD (17 + j.val) 0 : ℚ)) +
      (c.getD 43 0 : ℚ) * Lower.Classification.NativeBridge.toRat r43 +
      (c.getD 44 0 : ℚ) * Lower.Classification.NativeBridge.toRat r44 +
      (c.getD 45 0 : ℚ) * Lower.Classification.NativeBridge.toRat r45 +
      (if isPlain then 0
       else (c.getD 46 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              22 * Lower.Classification.NativeBridge.toRat lFace) +
            (c.getD 47 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              13 * Lower.Classification.NativeBridge.toRat lFace) +
            (c.getD 48 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              9 * Lower.Classification.NativeBridge.toRat lFace)) := by
    dsimp [radQ]
    cases isPlain
    · simp [Lower.Classification.NativeBridge.toRat_add hradBasePos hlossQpos, hradBaseEq, hlossQeq]
    · simp [hradBaseEq]
  by_cases hnonneg : Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero radQ = true
  · simp only [hnonneg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrad_ge : 0 ≤ Lower.Classification.NativeBridge.toRat radQ := by
      have h1 := (Lower.Classification.NativeBridge.q_le_iff
        (by decide : 0 < Lower.NativeKernel.Q.zero.den) hradpos).mp hnonneg
      rwa [Lower.Classification.NativeBridge.toRat_zero] at h1
    set feeUnit := Lower.NativeKernel.EarArea.sumWeightedC c 254 271 1 0
    set feePair := Lower.NativeKernel.EarArea.sumPhFee c phInt 0
      (feeUnit * Lower.NativeKernel.EarArea.prec12Int) Lower.NativeKernel.Q.zero
    set feeQ := Lower.NativeKernel.Q.add
      (Lower.NativeKernel.Q.mkNorm feePair.1 1000000000000) feePair.2
    have hpf := sumPhFee_spec c phInt hph 0 (feeUnit * Lower.NativeKernel.EarArea.prec12Int)
      Lower.NativeKernel.Q.zero (Nat.zero_le _) (by decide)
    have hfeeUnit : (feeUnit : ℚ) = ∑ i : Fin 17, (c.getD (254 + i.val) 0 : ℚ) := by
      dsimp [feeUnit]
      rw [sumWeightedC_eq c 271 1 254 0 (by omega), zero_add]
      have h254 : ∑ k ∈ Finset.Ico 254 271, (1 : ℤ) * c.getD k 0 = ∑ i : Fin 17, c.getD (254 + i.val) 0 := by
        rw [show Finset.Ico 254 271 = (Finset.range 17).image (254 + ·) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx; exact ⟨x - 254, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega]
        rw [Finset.sum_image (fun a _ b _ hab => by omega), ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => one_mul _
      rw [h254, Int.cast_sum]
    have hfeeQpos : 0 < feeQ.den := Lower.Classification.NativeBridge.add_den_pos _ _
    have hfeeQeq : Lower.Classification.NativeBridge.toRat feeQ =
        (∑ i : Fin 17, (c.getD (254 + i.val) 0 : ℚ)) +
        (∑ k : Fin 136, (c.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero)) := by
      dsimp [feeQ]
      rw [Lower.Classification.NativeBridge.toRat_add
            (Lower.Classification.NativeBridge.mkNorm_den_pos _ _) hpf.1,
          Lower.Classification.NativeBridge.toRat_mkNorm _ _ (by decide)]
      change (feePair.1 : ℚ) / (1000000000000 : ℚ) + Lower.Classification.NativeBridge.toRat feePair.2 = _
      rw [hpf.2, Lower.Classification.NativeBridge.toRat_zero, add_zero, Nat.Ico_zero_eq_range,
          ← Fin.sum_univ_eq_sum_range]
      have hmuldiv : ((feeUnit * Lower.NativeKernel.EarArea.prec12Int : ℤ) : ℚ) / (1000000000000 : ℚ) =
          (feeUnit : ℚ) := by
        unfold Lower.NativeKernel.EarArea.prec12Int; push_cast; ring
      rw [hmuldiv, hfeeUnit]
    rw [q_lt_iff (Lower.Classification.NativeBridge.add_den_pos _ _) hlimit,
        Lower.Classification.NativeBridge.toRat_add (Lower.Classification.NativeBridge.mul_den_pos _ _) hfeeQpos,
        Lower.Classification.NativeBridge.toRat_mul hradpos hcap2, hradQ_eq, hfeeQeq]
    rw [hradQ_eq] at hrad_ge
    exact ⟨fun h => ⟨hrad_ge, h⟩, fun h => h.2⟩
  · have hbf : Lower.NativeKernel.Q.le Lower.NativeKernel.Q.zero radQ = false := Bool.eq_false_iff.mpr hnonneg
    simp only [hbf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hrad_ge _
    apply hnonneg
    rw [Lower.Classification.NativeBridge.q_le_iff (by decide : 0 < Lower.NativeKernel.Q.zero.den) hradpos,
        Lower.Classification.NativeBridge.toRat_zero, hradQ_eq]
    exact hrad_ge

theorem checkNumericCommon_spec (c : Array ℤ) (isPlain : Bool)
    (cap2 limit loss r43 r44 r45 lFace : Lower.NativeKernel.Q)
    (phInt : Array Lower.NativeKernel.Q) (extraRadInt : ℤ) (extraRadQ : Lower.NativeKernel.Q)
    (hcap2 : 0 < cap2.den) (hlimit : 0 < limit.den) (hloss : 0 < loss.den)
    (hr43 : 0 < r43.den) (hr44 : 0 < r44.den) (hr45 : 0 < r45.den) (hlFace : 0 < lFace.den)
    (hex : 0 < extraRadQ.den)
    (hph : ∀ j : Fin 136, 0 < (phInt.getD j.val Lower.NativeKernel.Q.zero).den)
    (h : Lower.NativeKernel.EarArea.checkNumericCommon c isPlain cap2 limit loss r43 r44 r45 lFace
        phInt extraRadInt extraRadQ = true) :
    let rad : ℚ := (extraRadInt : ℚ) + Lower.Classification.NativeBridge.toRat extraRadQ +
      (∑ i : Fin 17, 2 * (c.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (c.getD (17 + j.val) 0 : ℚ)) +
      (c.getD 43 0 : ℚ) * Lower.Classification.NativeBridge.toRat r43 +
      (c.getD 44 0 : ℚ) * Lower.Classification.NativeBridge.toRat r44 +
      (c.getD 45 0 : ℚ) * Lower.Classification.NativeBridge.toRat r45 +
      (if isPlain then 0
       else (c.getD 46 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              22 * Lower.Classification.NativeBridge.toRat lFace) +
            (c.getD 47 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              13 * Lower.Classification.NativeBridge.toRat lFace) +
            (c.getD 48 0 : ℚ) * (Lower.Classification.NativeBridge.toRat loss -
              9 * Lower.Classification.NativeBridge.toRat lFace))
    let fee : ℚ := (∑ i : Fin 17, (c.getD (254 + i.val) 0 : ℚ)) +
      (∑ k : Fin 136, (c.getD (49 + k.val) 0 : ℚ) *
        Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero))
    0 ≤ rad ∧ rad * Lower.Classification.NativeBridge.toRat cap2 + fee <
      Lower.Classification.NativeBridge.toRat limit :=
  (checkNumericCommon_iff c isPlain cap2 limit loss r43 r44 r45 lFace phInt extraRadInt extraRadQ
    hcap2 hlimit hloss hr43 hr44 hr45 hlFace hex hph).mp h

/-! ### `EarArea` flat matrix builder soundness (`buildBaseMatrix2Flat` & `Local`/`Core` extra loops) -/

private theorem addEntryFlat_size (n : ℕ) (M : Array ℤ) (r c : ℕ) (d : ℤ) :
    (Lower.NativeKernel.EarArea.addEntryFlat n M r c d).size = M.size := by
  unfold Lower.NativeKernel.EarArea.addEntryFlat
  rw [Array.size_set!]

private theorem addAtomFlat_size (v : ℕ) (M : Array ℤ) (k : ℤ) (tag a b : ℕ) :
    (Lower.NativeKernel.EarArea.addAtomFlat v M k tag a b).size = M.size := by
  unfold Lower.NativeKernel.EarArea.addAtomFlat
  split_ifs <;> simp only [addEntryFlat_size]

private theorem addDetTriFlat_size (v : ℕ) (M : Array ℤ) (sc : ℤ) (a b c : ℕ) :
    (Lower.NativeKernel.EarArea.addDetTriFlat v M sc a b c).size = M.size := by
  unfold Lower.NativeKernel.EarArea.addDetTriFlat
  simp only [addAtomFlat_size]

private theorem addEntryFlat_getD (n : ℕ) {M : Array ℤ} (hM : M.size = n * n)
    (r c : ℕ) (_hr : r < n) (hc : c < n) (d : ℤ) (i j : Fin n) :
    (Lower.NativeKernel.EarArea.addEntryFlat n M r c d).getD (i.val * n + j.val) 0 =
      M.getD (i.val * n + j.val) 0 + (if i.val = r ∧ j.val = c then d else 0) := by
  unfold Lower.NativeKernel.EarArea.addEntryFlat
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  have hlt : i.val * n + j.val < M.size := by rw [hM]; exact flat_idx_lt i.isLt j.isLt
  by_cases hir : i.val = r ∧ j.val = c
  · rw [hir.1, hir.2] at hlt ⊢
    simp only [hlt, ↓reduceIte, Option.getD_some, and_self]
  · have hIdxNe : r * n + c ≠ i.val * n + j.val := fun h => hir (flat_idx_inj j.isLt hc h.symm)
    rw [ite_eq_right hIdxNe]
    rw [ite_eq_right hir, add_zero, ← Array.getD_eq_getD_getElem?]

private theorem addAtomFlat_sq_getD (v : ℕ) {M : Array ℤ} (hM : M.size = (v + v) * (v + v))
    (k : ℤ) (a b : Fin v) (i j : Fin (v + v)) :
    ((Lower.NativeKernel.EarArea.addAtomFlat v M k 0 a.val b.val).getD (i.val * (v + v) + j.val) 0 : ℚ) =
      (M.getD (i.val * (v + v) + j.val) 0 : ℚ) + 2 * (k : ℚ) * (Atom.sq a b).mat i j := by
  unfold Lower.NativeKernel.EarArea.addAtomFlat
  simp only [beq_self_eq_true, ite_true]
  have ha1 : a.val < v + v := by omega
  have hb1 : b.val < v + v := by omega
  have ha2 : v + a.val < v + v := by omega
  have hb2 : v + b.val < v + v := by omega
  have s1 := (addEntryFlat_size (v + v) M a.val a.val (2 * k)).trans hM
  have s2 := (addEntryFlat_size (v + v) _ b.val b.val (2 * k)).trans s1
  have s3 := (addEntryFlat_size (v + v) _ a.val b.val (-(2 * k))).trans s2
  have s4 := (addEntryFlat_size (v + v) _ b.val a.val (-(2 * k))).trans s3
  have s5 := (addEntryFlat_size (v + v) _ (v + a.val) (v + a.val) (2 * k)).trans s4
  have s6 := (addEntryFlat_size (v + v) _ (v + b.val) (v + b.val) (2 * k)).trans s5
  have s7 := (addEntryFlat_size (v + v) _ (v + a.val) (v + b.val) (-(2 * k))).trans s6
  rw [addEntryFlat_getD (v + v) s7 (v + b.val) (v + a.val) hb2 ha2 _ i j,
      addEntryFlat_getD (v + v) s6 (v + a.val) (v + b.val) ha2 hb2 _ i j,
      addEntryFlat_getD (v + v) s5 (v + b.val) (v + b.val) hb2 hb2 _ i j,
      addEntryFlat_getD (v + v) s4 (v + a.val) (v + a.val) ha2 ha2 _ i j,
      addEntryFlat_getD (v + v) s3 b.val a.val hb1 ha1 _ i j,
      addEntryFlat_getD (v + v) s2 a.val b.val ha1 hb1 _ i j,
      addEntryFlat_getD (v + v) s1 b.val b.val hb1 hb1 _ i j,
      addEntryFlat_getD (v + v) hM a.val a.val ha1 ha1 _ i j]
  simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
  have hx := sq_part_eqF a.val b.val (k : ℚ) i j
  have hy := sq_part_eqF (v + a.val) (v + b.val) (k : ℚ) i j
  simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.outer, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
  linarith

private theorem addAtomFlat_scalar_getD (v : ℕ) {M : Array ℤ} (hM : M.size = (v + v) * (v + v))
    (k : ℤ) (a b : Fin v) (i j : Fin (v + v)) :
    ((Lower.NativeKernel.EarArea.addAtomFlat v M k 1 a.val b.val).getD (i.val * (v + v) + j.val) 0 : ℚ) =
      (M.getD (i.val * (v + v) + j.val) 0 : ℚ) + 2 * (k : ℚ) * (Atom.scalar a b).mat i j := by
  unfold Lower.NativeKernel.EarArea.addAtomFlat
  simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
  have ha1 : a.val < v + v := by omega
  have hb1 : b.val < v + v := by omega
  have ha2 : v + a.val < v + v := by omega
  have hb2 : v + b.val < v + v := by omega
  have s1 := (addEntryFlat_size (v + v) M a.val b.val k).trans hM
  have s2 := (addEntryFlat_size (v + v) _ b.val a.val k).trans s1
  have s3 := (addEntryFlat_size (v + v) _ (v + a.val) (v + b.val) k).trans s2
  rw [addEntryFlat_getD (v + v) s3 (v + b.val) (v + a.val) hb2 ha2 k i j,
      addEntryFlat_getD (v + v) s2 (v + a.val) (v + b.val) ha2 hb2 k i j,
      addEntryFlat_getD (v + v) s1 b.val a.val hb1 ha1 k i j,
      addEntryFlat_getD (v + v) hM a.val b.val ha1 hb1 k i j]
  simp only [Int.cast_add, Int.cast_ite, Int.cast_zero]
  have hx := sym_part_eqF a.val b.val (k : ℚ) i j
  have hy := sym_part_eqF (v + a.val) (v + b.val) (k : ℚ) i j
  simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
  linarith

private theorem addAtomFlat_det_getD (v : ℕ) {M : Array ℤ} (hM : M.size = (v + v) * (v + v))
    (k : ℤ) (a b : Fin v) (i j : Fin (v + v)) :
    ((Lower.NativeKernel.EarArea.addAtomFlat v M k 2 a.val b.val).getD (i.val * (v + v) + j.val) 0 : ℚ) =
      (M.getD (i.val * (v + v) + j.val) 0 : ℚ) + 2 * (k : ℚ) * (Atom.determinant a b).mat i j := by
  unfold Lower.NativeKernel.EarArea.addAtomFlat
  simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ite_false]
  have ha1 : a.val < v + v := by omega
  have hb1 : b.val < v + v := by omega
  have ha2 : v + a.val < v + v := by omega
  have hb2 : v + b.val < v + v := by omega
  have s1 := (addEntryFlat_size (v + v) M a.val (v + b.val) k).trans hM
  have s2 := (addEntryFlat_size (v + v) _ (v + b.val) a.val k).trans s1
  have s3 := (addEntryFlat_size (v + v) _ (v + a.val) b.val (-k)).trans s2
  rw [addEntryFlat_getD (v + v) s3 b.val (v + a.val) hb1 ha2 (-k) i j,
      addEntryFlat_getD (v + v) s2 (v + a.val) b.val ha2 hb1 (-k) i j,
      addEntryFlat_getD (v + v) s1 (v + b.val) a.val hb2 ha1 k i j,
      addEntryFlat_getD (v + v) hM a.val (v + b.val) ha1 hb2 k i j]
  simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
  have hx := sym_part_eqF a.val (v + b.val) (k : ℚ) i j
  have hy := sym_part_eqF (v + a.val) b.val (-(k : ℚ)) i j
  simp only [Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eqF, Bool.false_eq_true, ite_false, ite_true]
  linarith

private theorem addDetTriFlat_getD (v : ℕ) {M : Array ℤ} (hM : M.size = (v + v) * (v + v))
    (sc : ℤ) (a b c : Fin v) (i j : Fin (v + v)) :
    ((Lower.NativeKernel.EarArea.addDetTriFlat v M sc a.val b.val c.val).getD (i.val * (v + v) + j.val) 0 : ℚ) =
      (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
        2 * (sc : ℚ) * ((Atom.determinant a b).mat i j + (Atom.determinant b c).mat i j + (Atom.determinant c a).mat i j) := by
  unfold Lower.NativeKernel.EarArea.addDetTriFlat
  dsimp only
  have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M sc 2 a.val b.val).size = (v + v) * (v + v) := by
    rw [addAtomFlat_size, hM]
  have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v
      (Lower.NativeKernel.EarArea.addAtomFlat v M sc 2 a.val b.val) sc 2 b.val c.val).size = (v + v) * (v + v) := by
    rw [addAtomFlat_size, s1]
  rw [addAtomFlat_det_getD v s2 sc c a i j, addAtomFlat_det_getD v s1 sc b c i j,
      addAtomFlat_det_getD v hM sc a b i j]
  ring

theorem matrix_nil {v : ℕ} (i j : Fin (v + v)) : matrix ([] : Terms v) i j = 0 := rfl

theorem matrix_atom {v : ℕ} (a : Atom v) (i j : Fin (v + v)) : matrix (atom a) i j = a.mat i j := by
  simp [matrix, atom]

theorem matrix_append {v : ℕ} (L₁ L₂ : Terms v) (i j : Fin (v + v)) :
    matrix (L₁ ++ L₂) i j = matrix L₁ i j + matrix L₂ i j := by
  simp [matrix, List.sum_append]

theorem matrix_weight {v : ℕ} (c : ℚ) (L : Terms v) (i j : Fin (v + v)) :
    matrix (weight c L) i j = c * matrix L i j := by
  induction L with
  | nil => simp [weight, matrix]
  | cons t rest ih =>
    change c * t.1 * t.2.mat i j + matrix (weight c rest) i j = c * (t.1 * t.2.mat i j + matrix rest i j)
    rw [ih]; ring

theorem matrix_flatten {v : ℕ} (l : List (Terms v)) (i j : Fin (v + v)) :
    matrix l.flatten i j = (l.map (fun t => matrix t i j)).sum := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp [matrix_append, ih]

theorem matrix_all {v m : ℕ} (f : Fin m → Terms v) (i j : Fin (v + v)) :
    matrix (all f) i j = ∑ k : Fin m, matrix (f k) i j := by
  rw [all, matrix_flatten, List.map_ofFn, List.sum_ofFn]; rfl

theorem matrix_lift_append {v : ℕ} (emb : Node → Fin v) (L₁ L₂ : Expr) :
    lift emb (L₁ ++ L₂) = lift emb L₁ ++ lift emb L₂ := List.map_append ..

theorem matrix_lift_weight {v : ℕ} (emb : Node → Fin v) (c : ℚ) (L : Expr) :
    lift emb (weight c L) = weight c (lift emb L) := by
  simp [lift, weight, List.map_map, Function.comp_def]

theorem matrix_lift_all {v m : ℕ} (emb : Node → Fin v) (f : Fin m → Expr) :
    lift emb (all f) = all (fun k => lift emb (f k)) := by
  simp only [lift, all, List.map_flatten, List.map_ofFn]; rfl

theorem matrix_lift_atom {v : ℕ} (emb : Node → Fin v) (a : Atom 69) (i j : Fin (v + v)) :
    matrix (lift emb (atom a)) i j = (a.lift emb).mat i j := by
  simp [lift, atom, matrix]

private theorem fin17_succ_val (i : Slot) : (i + 1).val = (i.val + 1) % 17 := by
  rw [Fin.val_add]; rfl

private theorem fin9_cast_val (k : ℕ) : ((k : S) : Fin 9).val = k % 9 := by
  rw [Fin.val_natCast]

private theorem fin9_cast_succ_val (k : ℕ) : (((k : S) + 1) : Fin 9).val = (k % 9 + 1) % 9 := by
  rw [Fin.val_add, Fin.val_natCast]; rfl

private theorem fin2_succ_val (m : ℕ) : (((m : Fin 2).succ) : Fin 3).val = if m % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have h : (m : Fin 2) = 0 := by apply Fin.ext; simp [Fin.val_natCast, hm]
    simp [hm, h]
  · have h : (m : Fin 2) = 1 := by apply Fin.ext; simp [Fin.val_natCast, hm]
    simp [hm, h]

private theorem addObjLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addObjLoopFlat v k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 17,
              (if hm : m < 17 then
                let s : Slot := ⟨m, hm⟩
                (-D * (1/2)) * (Atom.determinant (emb (q s)) (emb (q (s + 1)))).mat i j +
                (-D * (1/8)) * (Atom.sq (emb (q s)) (emb (q (s + 1)))).mat i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 17 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addObjLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addObjLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    let s : Slot := ⟨k, hlt⟩
    have hq1 : (emb (q s)).val = k := by rw [hemb]; rfl
    have hq2 : (emb (q (s + 1))).val = (k + 1) % 17 := by rw [hemb]; exact fin17_succ_val s
    set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M (-5000000000000000) 2 k ((k + 1) % 17)
    have s1 : M1.size = (v + v) * (v + v) := by
      dsimp [M1]; rw [addAtomFlat_size, hM]
    have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (-1250000000000000) 0 k ((k + 1) % 17)).size = (v + v) * (v + v) := by
      rw [addAtomFlat_size, s1]
    have hrec := ih (k + 1) _ (by omega) s2 (by omega)
    refine ⟨hrec.1, fun i j => ?_⟩
    rw [hrec.2 i j]
    have hA2 := addAtomFlat_sq_getD v s1 (-1250000000000000) (emb (q s)) (emb (q (s + 1))) i j
    have hA1 := addAtomFlat_det_getD v hM (-5000000000000000) (emb (q s)) (emb (q (s + 1))) i j
    rw [hq1, hq2] at hA1 hA2
    rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
    have hD : D = 10000000000 := by unfold D; norm_num
    rw [hD]; ring

private theorem addHandLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (c : Array ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addHandLoopFlat v c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 17,
              (if hm : m < 17 then
                let s : Slot := ⟨m, hm⟩
                (c.getD m 0 : ℚ) * matrix (lift emb (hand s).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 17 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addHandLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addHandLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD k 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let s : Slot := ⟨k, hlt⟩
      have hq : (emb (q s)).val = k := by rw [hemb]; rfl
      have hO1 : (emb (O s)).val = 17 + k := by rw [hemb]; rfl
      have hO2 : (emb (O (s + 1))).val = 17 + (k + 1) % 17 := by rw [hemb]; change 17 + (s + 1).val = _; rw [fin17_succ_val]
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M (c.getD k 0 * Lower.NativeKernel.EarArea.scale1M) 0 k (17 + k)
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (c.getD k 0 * Lower.NativeKernel.EarArea.scale1M) 0 k (17 + (k + 1) % 17)).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s1]
      have hrec := ih (k + 1) _ (by omega) s2 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA2 := addAtomFlat_sq_getD v s1 (c.getD k 0 * Lower.NativeKernel.EarArea.scale1M) (emb (q s)) (emb (O (s + 1))) i j
      have hA1 := addAtomFlat_sq_getD v hM (c.getD k 0 * Lower.NativeKernel.EarArea.scale1M) (emb (q s)) (emb (O s)) i j
      rw [hq, hO1] at hA1
      rw [hq, hO2] at hA2
      rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (hand s).form) i j =
          (Atom.sq (emb (q s)) (emb (O s))).mat i j + (Atom.sq (emb (q s)) (emb (O (s + 1)))).mat i j := by
        rw [hand, matrix_lift_append, matrix_append]
        dsimp only [sq]
        rw [matrix_lift_atom, matrix_lift_atom]; rfl
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hmat, Int.cast_mul, hsc]; ring

private theorem addFacialLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (tbl : Vector Triple 26)
    (tblArr : Array (ℕ × ℕ × ℕ))
    (htbl : ∀ m : Face, tblArr.getD m.val (0, 0, 0) = ((tbl.get m).1.val, (tbl.get m).2.1.val, (tbl.get m).2.2.val))
    (c : Array ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 26 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addFacialLoopFlat v tblArr c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 26,
              (if hm : m < 26 then
                let f : Face := ⟨m, hm⟩
                (c.getD (17 + m) 0 : ℚ) * matrix (lift emb (facial tbl f).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 26 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 26 := by omega
    unfold Lower.NativeKernel.EarArea.addFacialLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 26 := by omega
    unfold Lower.NativeKernel.EarArea.addFacialLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (17 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let f : Face := ⟨k, hlt⟩
      have htk := htbl ⟨k, hlt⟩
      dsimp only [Array.getD] at htk
      have hw : (emb (witness f)).val = 43 + k := by rw [hemb]; rfl
      have h1 : (emb (center (atSite (tbl.get f) 0))).val = 17 + (tbl.get f).1.val := by rw [hemb]; rfl
      have h2 : (emb (center (atSite (tbl.get f) 1))).val = 17 + (tbl.get f).2.1.val := by rw [hemb]; rfl
      have h3 : (emb (center (atSite (tbl.get f) 2))).val = 17 + (tbl.get f).2.2.val := by rw [hemb]; rfl
      rw [htk]
      dsimp only
      set sc := c.getD (17 + k) 0 * Lower.NativeKernel.EarArea.scale1M
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M sc 0 (43 + k) (17 + (tbl.get f).1.val)
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      set M2 := Lower.NativeKernel.EarArea.addAtomFlat v M1 sc 0 (43 + k) (17 + (tbl.get f).2.1.val)
      have s2 : M2.size = (v + v) * (v + v) := by
        dsimp [M2]; rw [addAtomFlat_size, s1]
      have s3 : (Lower.NativeKernel.EarArea.addAtomFlat v M2 sc 0 (43 + k) (17 + (tbl.get f).2.2.val)).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s2]
      have hrec := ih (k + 1) _ (by omega) s3 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA3 := addAtomFlat_sq_getD v s2 sc (emb (witness f)) (emb (center (atSite (tbl.get f) 2))) i j
      have hA2 := addAtomFlat_sq_getD v s1 sc (emb (witness f)) (emb (center (atSite (tbl.get f) 1))) i j
      have hA1 := addAtomFlat_sq_getD v hM sc (emb (witness f)) (emb (center (atSite (tbl.get f) 0))) i j
      rw [hw, h1] at hA1
      rw [hw, h2] at hA2
      rw [hw, h3] at hA3
      rw [hA3, hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (facial tbl f).form) i j =
          (Atom.sq (emb (witness f)) (emb (center (atSite (tbl.get f) 0)))).mat i j +
          (Atom.sq (emb (witness f)) (emb (center (atSite (tbl.get f) 1)))).mat i j +
          (Atom.sq (emb (witness f)) (emb (center (atSite (tbl.get f) 2)))).mat i j := by
        rw [facial, matrix_lift_all, matrix_all, Fin.sum_univ_three]
        dsimp only [rod, sq]
        rw [matrix_lift_atom, matrix_lift_atom, matrix_lift_atom]; rfl
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hmat, show (sc : ℚ) = (c.getD (17 + k) 0 : ℚ) * 1000000 by dsimp [sc]; push_cast; rw [hsc]]
      ring

private theorem addArea17LoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (kO : ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addArea17LoopFlat v kO k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            2 * (kO : ℚ) * ∑ m ∈ Finset.Ico k 17,
              (if hm : m < 17 then
                let s : Slot := ⟨m, hm⟩
                (Atom.determinant (emb (O s)) (emb (O (s + 1)))).mat i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 17 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addArea17LoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addArea17LoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    let s : Slot := ⟨k, hlt⟩
    have hO1 : (emb (O s)).val = 17 + k := by rw [hemb]; rfl
    have hO2 : (emb (O (s + 1))).val = 17 + (k + 1) % 17 := by
      rw [hemb]; change 17 + (s + 1).val = _; rw [fin17_succ_val]
    have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M kO 2 (17 + k) (17 + (k + 1) % 17)).size = (v + v) * (v + v) := by
      rw [addAtomFlat_size, hM]
    have hrec := ih (k + 1) _ (by omega) s1 (by omega)
    refine ⟨hrec.1, fun i j => ?_⟩
    rw [hrec.2 i j]
    have hA1 := addAtomFlat_det_getD v hM kO (emb (O s)) (emb (O (s + 1))) i j
    rw [hO1, hO2] at hA1
    rw [hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
    ring

theorem addShellLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (kh : ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 9 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addShellLoopFlat v kh k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            2 * (kh : ℚ) * ∑ m ∈ Finset.Ico k 9,
              (if hm : m < 9 then
                let s : S := ⟨m, hm⟩
                (Atom.determinant (emb (Snode s)) (emb (Snode (s + 1)))).mat i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 9 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 9 := by omega
    unfold Lower.NativeKernel.EarArea.addShellLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 9 := by omega
    unfold Lower.NativeKernel.EarArea.addShellLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    let s : S := ⟨k, hlt⟩
    have hS1 : (emb (Snode s)).val = 34 + k := by
      rw [hemb, Snode, center, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V]; dsimp only [s]; omega
    have hS2 : (emb (Snode (s + 1))).val = 34 + (k + 1) % 9 := by
      rw [hemb, Snode, center, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V]; dsimp only
      rw [Fin.val_add]; change 17 + (17 + (s.val + 1) % 9) = 34 + (k + 1) % 9; dsimp only [s]; omega
    have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M kh 2 (34 + k) (34 + (k + 1) % 9)).size = (v + v) * (v + v) := by
      rw [addAtomFlat_size, hM]
    have hrec := ih (k + 1) _ (by omega) s1 (by omega)
    refine ⟨hrec.1, fun i j => ?_⟩
    rw [hrec.2 i j]
    have hA1 := addAtomFlat_det_getD v hM kh (emb (Snode s)) (emb (Snode (s + 1))) i j
    rw [hS1, hS2] at hA1
    rw [hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
    ring

private theorem addFanInnerLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (sc : ℤ) (w : Slot → ℕ) (m : ℕ) (hm : m < 17) :
    let si : Slot := ⟨m, hm⟩
    ∀ (j : ℕ) (M : Array ℤ), j ≤ w si - 1 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addFanInnerLoopFlat v sc m (cursor w m) (w si - 1) j M
      res.size = (v + v) * (v + v) ∧ ∀ r c : Fin (v + v),
        (res.getD (r.val * (v + v) + c.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + c.val) 0 : ℚ) +
            4 * (sc : ℚ) * ∑ t ∈ Finset.Ico j (w si - 1), matrix (lift emb (tri (ss w si t))) r c := by
  intro si j M hj hM
  dsimp only
  induction hd : (w si - 1) - j generalizing j M with
  | zero =>
    have hge : ¬ j < w si - 1 := by omega
    unfold Lower.NativeKernel.EarArea.addFanInnerLoopFlat
    rw [dite_eq_right hge]
    refine ⟨hM, fun r c => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : j < w si - 1 := by omega
    unfold Lower.NativeKernel.EarArea.addFanInnerLoopFlat
    rw [dite_eq_left hlt]
    dsimp only
    let eS : S := ((cursor w m + j : ℕ) : S)
    have he1 : (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1)))).val = 34 + ((cursor w m + j) % 9 + 1) % 9 := by
      rw [hemb]; change 17 + (17 + (eS + 1).val) = _; rw [fin9_cast_succ_val]; omega
    have he2 : (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS))).val = 34 + (cursor w m + j) % 9 := by
      rw [hemb]; change 17 + (17 + eS.val) = _; rw [fin9_cast_val]; omega
    have he3 : (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si))).val = 17 + m := by
      rw [hemb]; rfl
    have s1 : (Lower.NativeKernel.EarArea.addDetTriFlat v M sc
        (34 + ((cursor w m + j) % 9 + 1) % 9) (34 + (cursor w m + j) % 9) (17 + m)).size = (v + v) * (v + v) := by
      rw [addDetTriFlat_size, hM]
    have hrec := ih (j + 1) _ (by omega) s1 (by omega)
    refine ⟨hrec.1, fun r c => ?_⟩
    rw [hrec.2 r c]
    have hDT := addDetTriFlat_getD v hM sc
      (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1)))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si))) r c
    rw [he1, he2, he3] at hDT
    rw [hDT, sum_Ico_succ_left _ hlt]
    have hmat : 2 * matrix (lift emb (tri (ss w si j))) r c =
        (Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1)))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS)))).mat r c +
        (Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si)))).mat r c +
        (Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1))))).mat r c := by
      dsimp only [tri, ss, eS]
      rw [matrix_lift_weight, matrix_weight, matrix_lift_append, matrix_append,
          matrix_lift_append, matrix_append]
      simp only [det, matrix_lift_atom, Form.Atom.lift]
      have hmval : si.val = m := rfl
      rw [hmval]; ring
    have hhalf : matrix (lift emb (tri (ss w si j))) r c =
        (1 / 2 : ℚ) * ((Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1)))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS)))).mat r c +
          (Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V eS))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si)))).mat r c +
          (Atom.determinant (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O si))) (emb (center (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (eS + 1))))).mat r c) := by
      rw [← hmat]; ring
    rw [hhalf]
    ring

private theorem cursor_succ (w : Slot → ℕ) (m : ℕ) :
    cursor w (m + 1) = cursor w m + (w (m : Slot) - 1) := by
  unfold cursor; rw [Finset.sum_range_succ]

private theorem addFanLoopFlat_spec {v : ℕ} (hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (sc : ℤ) (w : Slot → ℕ) (wArr : Array ℕ)
    (hw : ∀ s : Slot, wArr.getD s.val 0 = w s) :
    ∀ (m : ℕ) (M : Array ℤ), m ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addFanLoopFlat v sc wArr 17 m (cursor w m) M
      res.size = (v + v) * (v + v) ∧ ∀ r c : Fin (v + v),
        (res.getD (r.val * (v + v) + c.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + c.val) 0 : ℚ) +
            4 * (sc : ℚ) * ∑ k ∈ Finset.Ico m 17,
              (if hk : k < 17 then
                let s : Slot := ⟨k, hk⟩
                ∑ t ∈ Finset.range (w s - 1), matrix (lift emb (tri (ss w s t))) r c
              else 0) := by
  intro m M hm hM
  dsimp only
  induction hd : 17 - m generalizing m M with
  | zero =>
    have hge : ¬ m < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addFanLoopFlat
    rw [dite_eq_right hge]
    refine ⟨hM, fun r c => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : m < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addFanLoopFlat
    rw [dite_eq_left hlt]
    dsimp only
    let s : Slot := ⟨m, hlt⟩
    have hwi : wArr.getD m 0 = w s := hw s
    have hmcast : (m : Slot) = s := by apply Fin.ext; simp [s, Fin.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcur : cursor w m + (wArr.getD m 0 - 1) = cursor w (m + 1) := by
      rw [cursor_succ, hmcast, hwi]
    rw [hwi] at hcur ⊢
    rw [hcur]
    have hIn := addFanInnerLoopFlat_spec hv emb hemb sc w m hlt 0 M (Nat.zero_le _) hM
    have hrec := ih (m + 1) _ (by omega) hIn.1 (by omega)
    refine ⟨hrec.1, fun r c => ?_⟩
    rw [hrec.2 r c, hIn.2 r c, sum_Ico_succ_left _ hlt, dite_eq_left hlt, Nat.Ico_zero_eq_range]
    ring

private theorem addIntervalLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (ph : Vector Phase 136) (phCos phSin c : Array ℤ)
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 136 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addIntervalLoopFlat v phCos phSin c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 136,
              (if hm : m < 136 then
                let km : Fin 136 := ⟨m, hm⟩
                (c.getD (49 + m) 0 : ℚ) *
                  matrix (lift emb (interval (pair km).1 (pair km).2 (ph.get km)).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 136 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 136 := by omega
    unfold Lower.NativeKernel.EarArea.addIntervalLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 136 := by omega
    unfold Lower.NativeKernel.EarArea.addIntervalLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (49 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let km : Fin 136 := ⟨k, hlt⟩
      have hp1 : (emb (q (pair km).1)).val = k / 8 := by
        rw [hemb]; change ((k / 8 : ℕ) : Slot).val = k / 8
        rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hp2 : (emb (q (pair km).2)).val = (k / 8 + (k % 8 + 1)) % 17 := by
        rw [hemb]; change (((k / 8 : ℕ) : Slot) + ((k % 8 + 1 : ℕ) : Slot)).val = _
        have ha : ((k / 8 : ℕ) : Slot).val = k / 8 := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hb : ((k % 8 + 1 : ℕ) : Slot).val = k % 8 + 1 := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, ha, hb]
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M (-c.getD (49 + k) 0 * phCos.getD k 0) 1 (k / 8)
          ((k / 8 + (k % 8 + 1)) % 17)
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (-c.getD (49 + k) 0 * phSin.getD k 0) 2 (k / 8)
          ((k / 8 + (k % 8 + 1)) % 17)).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s1]
      have hrec := ih (k + 1) _ (by omega) s2 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA2 := addAtomFlat_det_getD v s1 (-c.getD (49 + k) 0 * phSin.getD k 0)
        (emb (q (pair km).1)) (emb (q (pair km).2)) i j
      have hA1 := addAtomFlat_scalar_getD v hM (-c.getD (49 + k) 0 * phCos.getD k 0)
        (emb (q (pair km).1)) (emb (q (pair km).2)) i j
      rw [hp1, hp2] at hA1 hA2
      rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (interval (pair km).1 (pair km).2 (ph.get km)).form) i j =
          -(ph.get km).c * (Atom.scalar (emb (q (pair km).1)) (emb (q (pair km).2))).mat i j +
          -(ph.get km).s * (Atom.determinant (emb (q (pair km).1)) (emb (q (pair km).2))).mat i j := by
        rw [interval, sc, det, matrix_lift_append, matrix_append, matrix_lift_weight, matrix_weight,
            matrix_lift_weight, matrix_weight, matrix_lift_atom, matrix_lift_atom]; rfl
      rw [hmat, hcos km, hsin km]
      have hcs : (ph.get km).c = ((ph.get km).cosine : ℚ) / 1000000 := by
        unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase.c; norm_num
      have hsn : (ph.get km).s = ((ph.get km).sine : ℚ) / 1000000 := by
        unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Phase.s; norm_num
      rw [hcs, hsn]; push_cast; ring

private theorem addEqualFaceLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (tbl : Vector Triple 26)
    (tblArr : Array (ℕ × ℕ × ℕ))
    (htbl : ∀ m : Face, tblArr.getD m.val (0, 0, 0) = ((tbl.get m).1.val, (tbl.get m).2.1.val, (tbl.get m).2.2.val))
    (c : Array ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 52 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addEqualFaceLoopFlat v tblArr c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 52,
              (if hm : m < 52 then
                let f : Face := ⟨m / 2, by omega⟩
                let p : Fin 2 := (m : Fin 2)
                (c.getD (185 + m) 0 : ℚ) * matrix (lift emb (equalFace tbl f p).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 52 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 52 := by omega
    unfold Lower.NativeKernel.EarArea.addEqualFaceLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 52 := by omega
    unfold Lower.NativeKernel.EarArea.addEqualFaceLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (185 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let f : Face := ⟨k / 2, by omega⟩
      let p : Fin 2 := (k : Fin 2)
      have htk := htbl ⟨k / 2, by omega⟩
      dsimp only [Array.getD] at htk
      rw [htk]
      dsimp only
      set sc := c.getD (185 + k) 0 * Lower.NativeKernel.EarArea.scale1M
      set tSucc := if k % 2 == 0 then (tbl.get f).2.1.val else (tbl.get f).2.2.val
      have hw : (emb (witness f)).val = 43 + k / 2 := by rw [hemb]; rfl
      have hs0 : (emb (center (atSite (tbl.get f) 0))).val = 17 + (tbl.get f).1.val := by rw [hemb]; rfl
      have hsp : (emb (center (atSite (tbl.get f) p.succ))).val = 17 + tSucc := by
        rw [hemb]
        change 17 + (atSite (tbl.get f) p.succ).val = 17 + tSucc
        dsimp [tSucc]
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · have hp0 : p = 0 := by apply Fin.ext; simp [p, Fin.val_natCast, hm]
          simp [hp0, hm, atSite]
        · have hp1 : p = 1 := by apply Fin.ext; simp [p, Fin.val_natCast, hm]
          simp [hp1, hm, atSite]
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M sc 0 (43 + k / 2) (17 + tSucc)
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (-sc) 0 (43 + k / 2) (17 + (tbl.get f).1.val)).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s1]
      have hrec := ih (k + 1) _ (by omega) s2 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA2 := addAtomFlat_sq_getD v s1 (-sc) (emb (witness f)) (emb (center (atSite (tbl.get f) 0))) i j
      have hA1 := addAtomFlat_sq_getD v hM sc (emb (witness f)) (emb (center (atSite (tbl.get f) p.succ))) i j
      rw [hw, hsp] at hA1
      rw [hw, hs0] at hA2
      rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (equalFace tbl f p).form) i j =
          (Atom.sq (emb (witness f)) (emb (center (atSite (tbl.get f) p.succ)))).mat i j +
          -(Atom.sq (emb (witness f)) (emb (center (atSite (tbl.get f) 0)))).mat i j := by
        rw [equalFace, matrix_lift_append, matrix_append, matrix_lift_weight, matrix_weight]
        dsimp only [rod, sq]
        rw [matrix_lift_atom, matrix_lift_atom]
        dsimp only [Form.Atom.lift]; ring
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hmat, Int.cast_neg, show (sc : ℚ) = (c.getD (185 + k) 0 : ℚ) * 1000000 by dsimp [sc]; push_cast; rw [hsc]]
      ring

private theorem addEqualHandLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (c : Array ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addEqualHandLoopFlat v c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 17,
              (if hm : m < 17 then
                let s : Slot := ⟨m, hm⟩
                (c.getD (237 + m) 0 : ℚ) * matrix (lift emb (equalHand s).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 17 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addEqualHandLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addEqualHandLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (237 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let s : Slot := ⟨k, hlt⟩
      have hq : (emb (q s)).val = k := by rw [hemb]; rfl
      have hO1 : (emb (O s)).val = 17 + k := by rw [hemb]; rfl
      have hO2 : (emb (O (s + 1))).val = 17 + (k + 1) % 17 := by
        rw [hemb]; change 17 + (s + 1).val = _; rw [fin17_succ_val]
      set sc := c.getD (237 + k) 0 * Lower.NativeKernel.EarArea.scale1M
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M sc 0 k (17 + k)
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (-sc) 0 k (17 + (k + 1) % 17)).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s1]
      have hrec := ih (k + 1) _ (by omega) s2 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA2 := addAtomFlat_sq_getD v s1 (-sc) (emb (q s)) (emb (O (s + 1))) i j
      have hA1 := addAtomFlat_sq_getD v hM sc (emb (q s)) (emb (O s)) i j
      rw [hq, hO1] at hA1
      rw [hq, hO2] at hA2
      rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (equalHand s).form) i j =
          (Atom.sq (emb (q s)) (emb (O s))).mat i j + -(Atom.sq (emb (q s)) (emb (O (s + 1)))).mat i j := by
        rw [equalHand, matrix_lift_append, matrix_append, matrix_lift_weight, matrix_weight]
        dsimp only [sq]
        rw [matrix_lift_atom, matrix_lift_atom]
        dsimp only [Form.Atom.lift]; ring
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hmat, Int.cast_neg, show (sc : ℚ) = (c.getD (237 + k) 0 : ℚ) * 1000000 by dsimp [sc]; push_cast; rw [hsc]]
      ring

private theorem addUnitLoopFlat_spec {v : ℕ} (_hv : 69 ≤ v) (emb : Node → Fin v)
    (hemb : ∀ x : Node, (emb x).val = x.val) (c : Array ℤ) :
    ∀ (k : ℕ) (M : Array ℤ), k ≤ 17 → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addUnitLoopFlat v c k M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico k 17,
              (if hm : m < 17 then
                let s : Slot := ⟨m, hm⟩
                (c.getD (254 + m) 0 : ℚ) * matrix (lift emb (unit s).form) i j
              else 0) := by
  intro k M hk hM
  dsimp only
  induction hd : 17 - k generalizing k M with
  | zero =>
    have hge : ¬ k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addUnitLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : k < 17 := by omega
    unfold Lower.NativeKernel.EarArea.addUnitLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (254 + k) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (k + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      let s : Slot := ⟨k, hlt⟩
      have hq : (emb (q s)).val = k := by rw [hemb]; rfl
      have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M (c.getD (254 + k) 0 * Lower.NativeKernel.EarArea.scale1M) 1 k k).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, hM]
      have hrec := ih (k + 1) _ (by omega) s1 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA1 := addAtomFlat_scalar_getD v hM (c.getD (254 + k) 0 * Lower.NativeKernel.EarArea.scale1M)
        (emb (q s)) (emb (q s)) i j
      rw [hq] at hA1
      rw [hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hmat : matrix (lift emb (unit s).form) i j =
          (Atom.scalar (emb (q s)) (emb (q s))).mat i j := by
        rw [unit, Price.norm, sc, matrix_lift_atom]; rfl
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hmat, Int.cast_mul, hsc]; ring

theorem buildBaseMatrix2Flat_eq {v : ℕ} (hv : 69 ≤ v) (addObj : Bool)
    (w : Slot → ℕ) (wArr : Array ℕ) (hw : ∀ i : Slot, wArr.getD i.val 0 = w i)
    (tbl : Vector Triple 26) (tblArr : Array (ℕ × ℕ × ℕ))
    (htbl : ∀ j : Face, tblArr.getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val))
    (ph : Vector Phase 136) (phCos phSin : Array ℤ)
    (hcos : ∀ k : Fin 136, phCos.getD k.val 0 = (ph.get k).cosine)
    (hsin : ∀ k : Fin 136, phSin.getD k.val 0 = (ph.get k).sine)
    (cArr : Array ℤ) (b : Fin 271 → Cell)
    (hb : ∀ e : Fin 271, (b e).form = (rows w tbl ph e).form)
    (emb : Node → Fin v) (hemb : ∀ x : Node, (emb x).val = x.val) :
    let B := Lower.NativeKernel.EarArea.buildBaseMatrix2Flat v addObj wArr tblArr phCos phSin cArr
    let objTerm : Terms v := if addObj then weight (-D) (lift emb objective) else []
    let bodyTerms : Terms v := all fun e : Fin 271 => weight (cArr.getD e.val 0 : ℚ) (lift emb (b e).form)
    B.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
      ((B.getD (i.val * (v + v) + j.val) 0 : ℤ) : ℚ) =
        (2000000 : ℚ) * matrix (objTerm ++ bodyTerms) i j := by
  unfold Lower.NativeKernel.EarArea.buildBaseMatrix2Flat
  dsimp only
  set n := v + v
  set M0 : Array ℤ := Array.replicate (n * n) 0
  have hM0sz : M0.size = n * n := Array.size_replicate ..
  have hM0get : ∀ i j : Fin n, (M0.getD (i.val * n + j.val) 0 : ℚ) = 0 := by
    intro i j
    simp [M0, Array.getD_eq_getD_getElem?, flat_idx_lt i.isLt j.isLt]
  have hObj := addObjLoopFlat_spec hv emb hemb 0 M0 (Nat.zero_le _) hM0sz
  set M1 := if addObj then Lower.NativeKernel.EarArea.addObjLoopFlat v 0 M0 else M0
  have hM1sz : M1.size = n * n := by dsimp [M1]; cases addObj <;> [exact hM0sz; exact hObj.1]
  have hM1get : ∀ i j : Fin n, (M1.getD (i.val * n + j.val) 0 : ℚ) =
      (2000000 : ℚ) * matrix (if addObj then weight (-D) (lift emb objective) else []) i j := by
    intro i j
    dsimp [M1]
    cases addObj
    · simp only [Bool.false_eq_true, ↓reduceIte, hM0get i j, matrix_nil, mul_zero]
    · simp only [↓reduceIte]
      rw [hObj.2 i j, hM0get i j, zero_add]
      congr 1
      have hobj : matrix (weight (-D) (lift emb objective)) i j =
          ∑ m : Slot, ((-D * (1/2)) * (Atom.determinant (emb (q m)) (emb (q (m + 1)))).mat i j +
            (-D * (1/8)) * (Atom.sq (emb (q m)) (emb (q (m + 1)))).mat i j) := by
        rw [objective, area, matrix_weight, matrix_lift_append, matrix_append, matrix_lift_weight,
            matrix_weight, matrix_lift_all, matrix_all, matrix_lift_weight, matrix_weight,
            matrix_lift_all, matrix_all]
        simp only [det, sq, matrix_lift_atom, Form.Atom.lift]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hobj, Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
      refine Finset.sum_congr rfl fun m _ => by rw [dite_eq_left m.isLt]
  have h2 := addHandLoopFlat_spec hv emb hemb cArr 0 M1 (Nat.zero_le _) hM1sz
  have h3 := addFacialLoopFlat_spec hv emb hemb tbl tblArr htbl cArr 0 _ (Nat.zero_le _) h2.1
  set M3 := Lower.NativeKernel.EarArea.addFacialLoopFlat v tblArr cArr 0
    (Lower.NativeKernel.EarArea.addHandLoopFlat v cArr 0 M1)
  set c43 := cArr.getD 43 0
  set c44 := cArr.getD 44 0
  set c45 := cArr.getD 45 0
  set c46 := cArr.getD 46 0
  set c47 := cArr.getD 47 0
  set c48 := cArr.getD 48 0
  have hA43 := addArea17LoopFlat_spec hv emb hemb (c43 * 500000) 0 M3 (Nat.zero_le _) h3.1
  set M4 := if c43 == 0 then M3 else Lower.NativeKernel.EarArea.addArea17LoopFlat v (c43 * 500000) 0 M3
  have hM4sz : M4.size = n * n := by dsimp [M4]; split_ifs <;> [exact h3.1; exact hA43.1]
  have hM4get : ∀ i j : Fin n, (M4.getD (i.val * n + j.val) 0 : ℚ) =
      (M3.getD (i.val * n + j.val) 0 : ℚ) +
        (2000000 : ℚ) * ((c43 : ℚ) * matrix (lift emb (area O)) i j) := by
    intro i j
    have haO : matrix (lift emb (area O)) i j =
        (1/2 : ℚ) * ∑ m : Slot, (Atom.determinant (emb (O m)) (emb (O (m + 1)))).mat i j := by
      rw [area, matrix_lift_weight, matrix_weight, matrix_lift_all, matrix_all]
      simp only [det, matrix_lift_atom, Form.Atom.lift]
    dsimp [M4]
    by_cases hc43 : c43 = 0
    · simp [hc43]
    · rw [ite_eq_right (mt beq_iff_eq.mp hc43), hA43.2 i j, haO, Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
      have heq : (∑ m : Slot, if hm : m.val < 17 then
          (Atom.determinant (emb (O ⟨m.val, hm⟩)) (emb (O (⟨m.val, hm⟩ + 1)))).mat i j else 0) =
          ∑ m : Slot, (Atom.determinant (emb (O m)) (emb (O (m + 1)))).mat i j :=
        Finset.sum_congr rfl fun m _ => by rw [dite_eq_left m.isLt]
      rw [heq]; push_cast; ring
  set ch := c44 + c45 - c46 - c47
  have hSh := addShellLoopFlat_spec hv emb hemb (ch * 500000) 0 M4 (Nat.zero_le _) hM4sz
  set M5 := if ch == 0 then M4 else Lower.NativeKernel.EarArea.addShellLoopFlat v (ch * 500000) 0 M4
  have hM5sz : M5.size = n * n := by dsimp [M5]; split_ifs <;> [exact hM4sz; exact hSh.1]
  have hM5get : ∀ i j : Fin n, (M5.getD (i.val * n + j.val) 0 : ℚ) =
      (M4.getD (i.val * n + j.val) 0 : ℚ) +
        (2000000 : ℚ) * ((ch : ℚ) * matrix (lift emb (area Snode)) i j) := by
    intro i j
    have haS : matrix (lift emb (area Snode)) i j =
        (1/2 : ℚ) * ∑ m : S, (Atom.determinant (emb (Snode m)) (emb (Snode (m + 1)))).mat i j := by
      rw [area, matrix_lift_weight, matrix_weight, matrix_lift_all, matrix_all]
      simp only [det, matrix_lift_atom, Form.Atom.lift]
    dsimp [M5]
    by_cases hchz : ch = 0
    · simp [hchz]
    · rw [ite_eq_right (mt beq_iff_eq.mp hchz), hSh.2 i j, haS, Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
      have heq : (∑ m : S, if hm : m.val < 9 then
          (Atom.determinant (emb (Snode ⟨m.val, hm⟩)) (emb (Snode (⟨m.val, hm⟩ + 1)))).mat i j else 0) =
          ∑ m : S, (Atom.determinant (emb (Snode m)) (emb (Snode (m + 1)))).mat i j :=
        Finset.sum_congr rfl fun m _ => by rw [dite_eq_left m.isLt]
      rw [heq]; push_cast; ring
  set cfan := c45 - c46 - c48
  have hFn := addFanLoopFlat_spec hv emb hemb (cfan * 500000) w wArr hw 0 M5 (Nat.zero_le _) hM5sz
  set M6 := if cfan == 0 then M5 else Lower.NativeKernel.EarArea.addFanLoopFlat v (cfan * 500000) wArr 17 0 0 M5
  have hM6sz : M6.size = n * n := by
    dsimp [M6]; split_ifs
    · exact hM5sz
    · simpa [cursor] using hFn.1
  have hM6get : ∀ i j : Fin n, (M6.getD (i.val * n + j.val) 0 : ℚ) =
      (M5.getD (i.val * n + j.val) 0 : ℚ) +
        (2000000 : ℚ) * ((cfan : ℚ) * matrix (lift emb (fanSum w)) i j) := by
    intro i j
    have hfanMat : matrix (lift emb (fanSum w)) i j =
        ∑ k : Slot, ∑ t ∈ Finset.range (w k - 1), matrix (lift emb (tri (ss w k t))) i j := by
      rw [fanSum, matrix_lift_all, matrix_all]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lift, List.map_flatten, matrix_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have hl : ∀ m, (List.map (fun x => matrix (lift emb (tri (ss w k x))) i j) (List.range m)).sum =
          ∑ t ∈ Finset.range m, matrix (lift emb (tri (ss w k t))) i j := by
        intro m; induction m with
        | zero => simp
        | succ m' ih' => simp [List.range_succ, Finset.sum_range_succ, ih']
      exact hl (w k - 1)
    dsimp [M6]
    by_cases hcfz : cfan = 0
    · simp [hcfz]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcfz)]
      have hcur0 : cursor w 0 = 0 := by simp [cursor]
      have hFn' := hFn.2 i j
      rw [hcur0, Nat.Ico_zero_eq_range, ← sum_fin_eq_range] at hFn'
      rw [hFn', hfanMat]
      have heq : (∑ k : Slot, if hk : k.val < 17 then
          ∑ t ∈ Finset.range (w ⟨k.val, hk⟩ - 1), matrix (lift emb (tri (ss w ⟨k.val, hk⟩ t))) i j else 0) =
          ∑ k : Slot, ∑ t ∈ Finset.range (w k - 1), matrix (lift emb (tri (ss w k t))) i j := by
        refine Finset.sum_congr rfl fun k _ => by rw [dite_eq_left k.isLt]
      rw [heq]; push_cast; ring
  have h7 := addIntervalLoopFlat_spec hv emb hemb ph phCos phSin cArr hcos hsin 0 M6 (Nat.zero_le _) hM6sz
  have h8 := addEqualFaceLoopFlat_spec hv emb hemb tbl tblArr htbl cArr 0 _ (Nat.zero_le _) h7.1
  have h9 := addEqualHandLoopFlat_spec hv emb hemb cArr 0 _ (Nat.zero_le _) h8.1
  have h10 := addUnitLoopFlat_spec hv emb hemb cArr 0 _ (Nat.zero_le _) h9.1
  refine ⟨h10.1, fun i j => ?_⟩
  rw [h10.2 i j, h9.2 i j, h8.2 i j, h7.2 i j, hM6get i j, hM5get i j, hM4get i j,
      h3.2 i j, h2.2 i j, hM1get i j, matrix_append, matrix_all]
  have hsplit := sum_fin_blocks_271 (fun e : Fin 271 => (cArr.getD e.val 0 : ℚ) * matrix (lift emb (b e).form) i j)
  have hbform : ∀ e : Fin 271, matrix (lift emb (b e).form) i j = matrix (lift emb (rows w tbl ph e).form) i j :=
    fun e => by rw [hb e]
  simp_rw [matrix_weight, hbform] at hsplit ⊢
  rw [hsplit]
  have hS1 : (∑ m ∈ Finset.Ico 0 17, if hm : m < 17 then (cArr.getD m 0 : ℚ) * matrix (lift emb (hand ⟨m, hm⟩).form) i j else 0) =
      ∑ s : Fin 17, (cArr.getD s.val 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨s.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left s.isLt]
    have hr : rows w tbl ph ⟨s.val, by omega⟩ = hand s := by unfold rows; rw [dite_eq_left s.isLt]
    rw [hr]
  have hS2 : (∑ m ∈ Finset.Ico 0 26, if hm : m < 26 then (cArr.getD (17 + m) 0 : ℚ) * matrix (lift emb (facial tbl ⟨m, hm⟩).form) i j else 0) =
      ∑ f : Fin 26, (cArr.getD (17 + f.val) 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨17 + f.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [dite_eq_left f.isLt]
    have hr : rows w tbl ph ⟨17 + f.val, by omega⟩ = facial tbl f := by
      unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (facial tbl) (Fin.ext (by simp))
    rw [hr]
  have hB43 : (c43 : ℚ) * matrix (lift emb (area O)) i j + (ch : ℚ) * matrix (lift emb (area Snode)) i j +
      (cfan : ℚ) * matrix (lift emb (fanSum w)) i j =
      (cArr.getD 43 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨43, by omega⟩).form) i j +
      (cArr.getD 44 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨44, by omega⟩).form) i j +
      (cArr.getD 45 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨45, by omega⟩).form) i j +
      (cArr.getD 46 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨46, by omega⟩).form) i j +
      (cArr.getD 47 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨47, by omega⟩).form) i j +
      (cArr.getD 48 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨48, by omega⟩).form) i j := by
    have hr43 : (rows w tbl ph ⟨43, by omega⟩).form = area O := by unfold rows bounds; rfl
    have hr44 : (rows w tbl ph ⟨44, by omega⟩).form = area Snode := by unfold rows bounds; rfl
    have hr45 : (rows w tbl ph ⟨45, by omega⟩).form = area Snode ++ fanSum w := by unfold rows bounds; rfl
    have hr46 : (rows w tbl ph ⟨46, by omega⟩).form = weight (-1) (area Snode ++ fanSum w) := by unfold rows bounds; rfl
    have hr47 : (rows w tbl ph ⟨47, by omega⟩).form = weight (-1) (area Snode) := by unfold rows bounds; rfl
    have hr48 : (rows w tbl ph ⟨48, by omega⟩).form = weight (-1) (fanSum w) := by unfold rows bounds; rfl
    simp only [hr43, hr44, hr45, hr46, hr47, hr48, matrix_lift_weight, matrix_weight,
        matrix_lift_append, matrix_append]
    dsimp [ch, cfan, c43, c44, c45, c46, c47, c48]
    push_cast; ring
  have hS4 : (∑ m ∈ Finset.Ico 0 136, if hm : m < 136 then
      (cArr.getD (49 + m) 0 : ℚ) * matrix (lift emb (interval (pair ⟨m, hm⟩).1 (pair ⟨m, hm⟩).2 (ph.get ⟨m, hm⟩)).form) i j else 0) =
      ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨49 + k.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dite_eq_left k.isLt]
    have hr : rows w tbl ph ⟨49 + k.val, by omega⟩ = interval (pair k).1 (pair k).2 (ph.get k) := by
      unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      have hk' : (⟨49 + k.val - 49, by omega⟩ : Fin 136) = k := Fin.ext (by simp)
      rw [hk']
    rw [hr]
  have hS5 : (∑ m ∈ Finset.Ico 0 52, if hm : m < 52 then
      (cArr.getD (185 + m) 0 : ℚ) * matrix (lift emb (equalFace tbl ⟨m / 2, by omega⟩ (m : Fin 2)).form) i j else 0) =
      ∑ m : Fin 52, (cArr.getD (185 + m.val) 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨185 + m.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dite_eq_left m.isLt]
    have hr : rows w tbl ph ⟨185 + m.val, by omega⟩ = equalFace tbl ⟨m.val / 2, by omega⟩ (m.val : Fin 2) := by
      unfold rows; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel_left]
    rw [hr]
  have hS6 : (∑ m ∈ Finset.Ico 0 17, if hm : m < 17 then
      (cArr.getD (237 + m) 0 : ℚ) * matrix (lift emb (equalHand ⟨m, hm⟩).form) i j else 0) =
      ∑ s : Fin 17, (cArr.getD (237 + s.val) 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨237 + s.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left s.isLt]
    have hr : rows w tbl ph ⟨237 + s.val, by omega⟩ = equalHand s := by
      unfold rows; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg equalHand (Fin.ext (by simp))
    rw [hr]
  have hS7 : (∑ m ∈ Finset.Ico 0 17, if hm : m < 17 then
      (cArr.getD (254 + m) 0 : ℚ) * matrix (lift emb (unit ⟨m, hm⟩).form) i j else 0) =
      ∑ s : Fin 17, (cArr.getD (254 + s.val) 0 : ℚ) * matrix (lift emb (rows w tbl ph ⟨254 + s.val, by omega⟩).form) i j := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dite_eq_left s.isLt]
    have hr : rows w tbl ph ⟨254 + s.val, by omega⟩ = unit s := by
      unfold rows; dsimp only
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg unit (Fin.ext (by simp))
    rw [hr]
  rw [hS1, hS2, hS4, hS5, hS6, hS7, ← hB43]; ring

/-! ### Extra loop specs for `Local` & `Core` matrix builders -/

theorem addLocalEdgeLoopFlat_spec {v : ℕ} (edges : Array (ℕ × ℕ)) (c : Array ℤ)
    (eLen : ℕ) (hedges : ∀ u (_hu : u < eLen), (edges.getD u (0, 0)).1 < v ∧ (edges.getD u (0, 0)).2 < v) :
    ∀ (u : ℕ) (M : Array ℤ), u ≤ eLen → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addLocalEdgeLoopFlat v edges c u eLen M
      res.size = (v + v) * (v + v) ∧ ∀ i j : Fin (v + v),
        (res.getD (i.val * (v + v) + j.val) 0 : ℚ) =
          (M.getD (i.val * (v + v) + j.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico u eLen,
              (if hm : m < eLen then
                let p := edges.getD m (0, 0)
                (c.getD (271 + m) 0 : ℚ) *
                  (Atom.sq ⟨p.1, (hedges m hm).1⟩ ⟨p.2, (hedges m hm).2⟩).mat i j
              else 0) := by
  intro u M hu hM
  dsimp only
  induction hd : eLen - u generalizing u M with
  | zero =>
    have hge : ¬ u < eLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalEdgeLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun i j => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : u < eLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalEdgeLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (271 + u) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (u + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M (c.getD (271 + u) 0 * Lower.NativeKernel.EarArea.scale1M)
          0 (edges.getD u (0, 0)).1 (edges.getD u (0, 0)).2).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, hM]
      have hrec := ih (u + 1) _ (by omega) s1 (by omega)
      refine ⟨hrec.1, fun i j => ?_⟩
      rw [hrec.2 i j]
      have hA1 := addAtomFlat_sq_getD v hM (c.getD (271 + u) 0 * Lower.NativeKernel.EarArea.scale1M)
        ⟨(edges.getD u (0, 0)).1, (hedges u hlt).1⟩ ⟨(edges.getD u (0, 0)).2, (hedges u hlt).2⟩ i j
      rw [hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [Int.cast_mul, hsc]; ring

theorem addLocalFaceLoopFlat_spec {v off cBase hLen : ℕ} (faces : Array (ℕ × ℕ × ℕ)) (c : Array ℤ)
    (hoff : off + hLen ≤ v)
    (hfaces : ∀ j (_hj : j < hLen),
      (faces.getD j (0, 0, 0)).1 < v ∧ (faces.getD j (0, 0, 0)).2.1 < v ∧ (faces.getD j (0, 0, 0)).2.2 < v) :
    ∀ (j : ℕ) (M : Array ℤ), j ≤ hLen → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addLocalFaceLoopFlat v off faces c cBase j hLen M
      res.size = (v + v) * (v + v) ∧ ∀ r col : Fin (v + v),
        (res.getD (r.val * (v + v) + col.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + col.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ m ∈ Finset.Ico j hLen,
              (if hm : m < hLen then
                let p := faces.getD m (0, 0, 0)
                let wj : Fin v := ⟨off + m, by omega⟩
                (c.getD (cBase + m) 0 : ℚ) *
                  ((Atom.sq wj ⟨p.1, (hfaces m hm).1⟩).mat r col +
                   (Atom.sq wj ⟨p.2.1, (hfaces m hm).2.1⟩).mat r col +
                   (Atom.sq wj ⟨p.2.2, (hfaces m hm).2.2⟩).mat r col)
              else 0) := by
  intro j M hj hM
  dsimp only
  induction hd : hLen - j generalizing j M with
  | zero =>
    have hge : ¬ j < hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalFaceLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun r col => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : j < hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalFaceLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (cBase + j) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (j + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun r col => ?_⟩
      rw [hrec.2 r col, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      set sc := c.getD (cBase + j) 0 * Lower.NativeKernel.EarArea.scale1M
      set f := faces.getD j (0, 0, 0)
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M sc 0 (off + j) f.1
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      set M2 := Lower.NativeKernel.EarArea.addAtomFlat v M1 sc 0 (off + j) f.2.1
      have s2 : M2.size = (v + v) * (v + v) := by
        dsimp [M2]; rw [addAtomFlat_size, s1]
      have s3 : (Lower.NativeKernel.EarArea.addAtomFlat v M2 sc 0 (off + j) f.2.2).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s2]
      have hrec := ih (j + 1) _ (by omega) s3 (by omega)
      refine ⟨hrec.1, fun r col => ?_⟩
      rw [hrec.2 r col]
      let wj : Fin v := ⟨off + j, by omega⟩
      have hA3 := addAtomFlat_sq_getD v s2 sc wj ⟨f.2.2, (hfaces j hlt).2.2⟩ r col
      have hA2 := addAtomFlat_sq_getD v s1 sc wj ⟨f.2.1, (hfaces j hlt).2.1⟩ r col
      have hA1 := addAtomFlat_sq_getD v hM sc wj ⟨f.1, (hfaces j hlt).1⟩ r col
      rw [hA3, hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [show (sc : ℚ) = (c.getD (cBase + j) 0 : ℚ) * 1000000 by dsimp [sc]; push_cast; rw [hsc]]
      ring

theorem addLocalCutTriLoopFlat_spec {v hLen : ℕ} (faces : Array (ℕ × ℕ × ℕ)) (negKc : ℤ)
    (hfaces : ∀ j (_hj : j < hLen),
      (faces.getD j (0, 0, 0)).1 < v ∧ (faces.getD j (0, 0, 0)).2.1 < v ∧ (faces.getD j (0, 0, 0)).2.2 < v) :
    ∀ (j : ℕ) (M : Array ℤ), j ≤ hLen → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addLocalCutTriLoopFlat v faces negKc j hLen M
      res.size = (v + v) * (v + v) ∧ ∀ r col : Fin (v + v),
        (res.getD (r.val * (v + v) + col.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + col.val) 0 : ℚ) +
            2 * (negKc : ℚ) * ∑ m ∈ Finset.Ico j hLen,
              (if hm : m < hLen then
                let f := faces.getD m (0, 0, 0)
                (Atom.determinant ⟨f.1, (hfaces m hm).1⟩ ⟨f.2.1, (hfaces m hm).2.1⟩).mat r col +
                (Atom.determinant ⟨f.2.1, (hfaces m hm).2.1⟩ ⟨f.2.2, (hfaces m hm).2.2⟩).mat r col +
                (Atom.determinant ⟨f.2.2, (hfaces m hm).2.2⟩ ⟨f.1, (hfaces m hm).1⟩).mat r col
              else 0) := by
  intro j M hj hM
  dsimp only
  induction hd : hLen - j generalizing j M with
  | zero =>
    have hge : ¬ j < hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalCutTriLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun r col => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : j < hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalCutTriLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    set f := faces.getD j (0, 0, 0)
    have s1 : (Lower.NativeKernel.EarArea.addDetTriFlat v M negKc f.1 f.2.1 f.2.2).size = (v + v) * (v + v) := by
      rw [addDetTriFlat_size, hM]
    have hrec := ih (j + 1) _ (by omega) s1 (by omega)
    refine ⟨hrec.1, fun r col => ?_⟩
    rw [hrec.2 r col, addDetTriFlat_getD v hM negKc ⟨f.1, (hfaces j hlt).1⟩ ⟨f.2.1, (hfaces j hlt).2.1⟩
        ⟨f.2.2, (hfaces j hlt).2.2⟩ r col, sum_Ico_succ_left _ hlt, dite_eq_left hlt]; ring

theorem addLocalEqLoopFlat_spec {v off mBase hLen : ℕ} (faces : Array (ℕ × ℕ × ℕ)) (c : Array ℤ)
    (hoff : off + hLen ≤ v)
    (hfaces : ∀ j (_hj : j < hLen),
      (faces.getD j (0, 0, 0)).1 < v ∧ (faces.getD j (0, 0, 0)).2.1 < v ∧ (faces.getD j (0, 0, 0)).2.2 < v) :
    ∀ (m : ℕ) (M : Array ℤ), m ≤ 2 * hLen → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addLocalEqLoopFlat v off faces c mBase m (2 * hLen) M
      res.size = (v + v) * (v + v) ∧ ∀ r col : Fin (v + v),
        (res.getD (r.val * (v + v) + col.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + col.val) 0 : ℚ) +
            (2000000 : ℚ) * ∑ t ∈ Finset.Ico m (2 * hLen),
              (if ht : t < 2 * hLen then
                let j := t / 2
                let f := faces.getD j (0, 0, 0)
                let wj : Fin v := ⟨off + j, by omega⟩
                let target : Fin v := if t % 2 = 0 then ⟨f.2.1, (hfaces j (by omega)).2.1⟩ else ⟨f.2.2, (hfaces j (by omega)).2.2⟩
                (c.getD (mBase + t) 0 : ℚ) *
                  ((Atom.sq wj target).mat r col - (Atom.sq wj ⟨f.1, (hfaces j (by omega)).1⟩).mat r col)
              else 0) := by
  intro m M hm hM
  dsimp only
  induction hd : 2 * hLen - m generalizing m M with
  | zero =>
    have hge : ¬ m < 2 * hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalEqLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun r col => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : m < 2 * hLen := by omega
    unfold Lower.NativeKernel.EarArea.addLocalEqLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    by_cases hcz : c.getD (mBase + m) 0 = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hcz)]
      have hrec := ih (m + 1) M (by omega) hM (by omega)
      refine ⟨hrec.1, fun r col => ?_⟩
      rw [hrec.2 r col, sum_Ico_succ_left _ hlt, dite_eq_left hlt, hcz, Int.cast_zero, zero_mul, zero_add]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz)]
      set sc := c.getD (mBase + m) 0 * Lower.NativeKernel.EarArea.scale1M
      set j := m / 2
      have hj : j < hLen := by omega
      set f := faces.getD j (0, 0, 0)
      set targetNat := if m % 2 == 0 then f.2.1 else f.2.2
      have hTargetLt : targetNat < v := by
        dsimp [targetNat]; split_ifs
        · exact (hfaces j hj).2.1
        · exact (hfaces j hj).2.2
      set M1 := Lower.NativeKernel.EarArea.addAtomFlat v M sc 0 (off + j) targetNat
      have s1 : M1.size = (v + v) * (v + v) := by
        dsimp [M1]; rw [addAtomFlat_size, hM]
      have s2 : (Lower.NativeKernel.EarArea.addAtomFlat v M1 (-sc) 0 (off + j) f.1).size = (v + v) * (v + v) := by
        rw [addAtomFlat_size, s1]
      have hrec := ih (m + 1) _ (by omega) s2 (by omega)
      refine ⟨hrec.1, fun r col => ?_⟩
      rw [hrec.2 r col]
      let wj : Fin v := ⟨off + j, by omega⟩
      let targetFin : Fin v := ⟨targetNat, hTargetLt⟩
      have hA2 := addAtomFlat_sq_getD v s1 (-sc) wj ⟨f.1, (hfaces j hj).1⟩ r col
      have hA1 := addAtomFlat_sq_getD v hM sc wj targetFin r col
      rw [hA2, hA1, sum_Ico_succ_left _ hlt, dite_eq_left hlt]
      have hTF : targetFin = (if m % 2 = 0 then ⟨f.2.1, (hfaces j hj).2.1⟩ else ⟨f.2.2, (hfaces j hj).2.2⟩) := by
        apply Fin.ext
        by_cases hm2 : m % 2 = 0
        · dsimp only [targetFin, targetNat]; rw [hm2]; simp
        · have hb2 : (m % 2 == 0) = false := beq_false_of_ne hm2
          simp only [targetFin, targetNat, hb2, hm2, Bool.false_eq_true, ↓reduceIte]
      have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
      rw [hTF, Int.cast_neg, show (sc : ℚ) = (c.getD (mBase + m) 0 : ℚ) * 1000000 by dsimp [sc]; push_cast; rw [hsc]]
      dsimp only [wj, f, j]
      ring

theorem addPadDiagLoopFlat_spec {v stop : ℕ} (kp : ℤ) (hstop : stop ≤ v) :
    ∀ (i : ℕ) (M : Array ℤ), i ≤ stop → M.size = (v + v) * (v + v) →
      let res := Lower.NativeKernel.EarArea.addPadDiagLoopFlat v kp i stop M
      res.size = (v + v) * (v + v) ∧ ∀ r col : Fin (v + v),
        (res.getD (r.val * (v + v) + col.val) 0 : ℚ) =
          (M.getD (r.val * (v + v) + col.val) 0 : ℚ) +
            2 * (kp : ℚ) * ∑ m ∈ Finset.Ico i stop,
              (if hm : m < v then (Atom.scalar ⟨m, hm⟩ ⟨m, hm⟩).mat r col else 0) := by
  intro i M hi hM
  dsimp only
  induction hd : stop - i generalizing i M with
  | zero =>
    have hge : ¬ i < stop := by omega
    unfold Lower.NativeKernel.EarArea.addPadDiagLoopFlat
    rw [ite_eq_right hge]
    refine ⟨hM, fun r col => ?_⟩
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero, add_zero]
  | succ d ih =>
    have hlt : i < stop := by omega
    have hltv : i < v := by omega
    unfold Lower.NativeKernel.EarArea.addPadDiagLoopFlat
    rw [ite_eq_left hlt]
    dsimp only
    have s1 : (Lower.NativeKernel.EarArea.addAtomFlat v M kp 1 i i).size = (v + v) * (v + v) := by
      rw [addAtomFlat_size, hM]
    have hrec := ih (i + 1) _ (by omega) s1 (by omega)
    refine ⟨hrec.1, fun r col => ?_⟩
    rw [hrec.2 r col, addAtomFlat_scalar_getD v hM kp ⟨i, hltv⟩ ⟨i, hltv⟩ r col,
        sum_Ico_succ_left _ hlt, dite_eq_left hltv]
    ring

theorem sumWeightedC_shift_eq (c : Array ℤ) (base len : ℕ) (w acc : ℤ) :
    (Lower.NativeKernel.EarArea.sumWeightedC c base (base + len) w acc : ℚ) =
      (acc : ℚ) + ∑ j : Fin len, (w : ℚ) * (c.getD (base + j.val) 0 : ℚ) := by
  rw [sumWeightedC_eq c (base + len) w base acc (by omega)]
  have hsh : ∑ k ∈ Finset.Ico base (base + len), w * c.getD k 0 =
      ∑ j : Fin len, w * c.getD (base + j.val) 0 := by
    rw [show Finset.Ico base (base + len) = (Finset.range len).image (base + ·) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - base, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega]
    rw [Finset.sum_image (fun a _ b _ hab => by omega), ← Fin.sum_univ_eq_sum_range]
  rw [hsh]; push_cast; rfl

theorem sum_fin_blocks_local {α : Type*} [AddCommMonoid α] (eLen hLen : ℕ)
    (f : Fin (271 + (eLen + hLen + 1) + 2 * hLen + 1) → α) :
    (∑ i : Fin (271 + (eLen + hLen + 1) + 2 * hLen + 1), f i) =
      (∑ i : Fin 271, f ⟨i.val, by omega⟩) +
      (∑ u : Fin eLen, f ⟨271 + u.val, by omega⟩) +
      (∑ j : Fin hLen, f ⟨271 + eLen + j.val, by omega⟩) +
      f ⟨271 + eLen + hLen, by omega⟩ +
      (∑ t : Fin (2 * hLen), f ⟨271 + eLen + hLen + 1 + t.val, by omega⟩) +
      f ⟨271 + eLen + hLen + 1 + 2 * hLen, by omega⟩ := by
  let N := 271 + (eLen + hLen + 1) + 2 * hLen + 1
  let G : ℕ → α := fun k => if hk : k < N then f ⟨k, hk⟩ else 0
  have hAll : (∑ i : Fin N, f i) = ∑ x ∈ Finset.range N, G x := by
    rw [← Fin.sum_univ_eq_sum_range G N]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [dite_eq_left i.isLt]
  have h0 : (∑ x ∈ Finset.range 271, G x) = ∑ i : Fin 271, f ⟨i.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range G 271]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have h1 : (∑ x ∈ Finset.range eLen, G (271 + x)) = ∑ u : Fin eLen, f ⟨271 + u.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G (271 + x)) eLen]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
  have h2 : (∑ x ∈ Finset.range hLen, G (271 + (eLen + x))) =
      ∑ j : Fin hLen, f ⟨271 + eLen + j.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G (271 + (eLen + x))) hLen]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
    exact congrArg f (Fin.ext (by dsimp only; omega))
  have h3 : (∑ x ∈ Finset.range 1, G (271 + (eLen + hLen + x))) = f ⟨271 + eLen + hLen, by omega⟩ := by
    rw [Finset.sum_range_one]
    dsimp only [G]; rw [dite_eq_left (by omega)]
    exact congrArg f (Fin.ext (by dsimp only; omega))
  have h4 : (∑ x ∈ Finset.range (2 * hLen), G (271 + (eLen + hLen + 1) + x)) =
      ∑ t : Fin (2 * hLen), f ⟨271 + eLen + hLen + 1 + t.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => G (271 + (eLen + hLen + 1) + x)) (2 * hLen)]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [G]; rw [dite_eq_left (by omega)]
    exact congrArg f (Fin.ext (by dsimp only; omega))
  have h5 : (∑ x ∈ Finset.range 1, G (271 + (eLen + hLen + 1) + 2 * hLen + x)) =
      f ⟨271 + eLen + hLen + 1 + 2 * hLen, by omega⟩ := by
    rw [Finset.sum_range_one]
    dsimp only [G]; rw [dite_eq_left (by omega)]
    exact congrArg f (Fin.ext (by dsimp only; omega))
  have hAdd0 : (∑ x ∈ Finset.range (eLen + hLen + 1), G (271 + x)) =
      ((∑ x ∈ Finset.range eLen, G (271 + x)) + ∑ x ∈ Finset.range hLen, G (271 + (eLen + x))) +
        ∑ x ∈ Finset.range 1, G (271 + (eLen + hLen + x)) := by
    rw [Finset.sum_range_add (fun x => G (271 + x)) (eLen + hLen) 1,
        Finset.sum_range_add (fun x => G (271 + x)) eLen hLen]
  have hAdd1 : (∑ x ∈ Finset.range (271 + (eLen + hLen + 1)), G x) =
      (∑ x ∈ Finset.range 271, G x) +
      ((∑ x ∈ Finset.range eLen, G (271 + x)) +
       ∑ x ∈ Finset.range hLen, G (271 + (eLen + x))) +
      ∑ x ∈ Finset.range 1, G (271 + (eLen + hLen + x)) := by
    rw [Finset.sum_range_add, hAdd0, ← add_assoc]
  rw [hAll]
  change (∑ x ∈ Finset.range ((271 + (eLen + hLen + 1) + 2 * hLen) + 1), G x) = _
  rw [Finset.sum_range_add, Finset.sum_range_add, hAdd1, h0, h1, h2, h3, h4, h5]
  ac_rfl

theorem addLocalExtraFlat_spec {off : ℕ} (edges : Array (ℕ × ℕ)) (faces : Array (ℕ × ℕ × ℕ))
    (M₀ c : Array ℤ) (hoff : off + faces.size ≤ 74)
    (hedges : ∀ u (_hu : u < edges.size), (edges.getD u (0, 0)).1 < 74 ∧ (edges.getD u (0, 0)).2 < 74)
    (hfaces : ∀ j (_hj : j < faces.size),
      (faces.getD j (0, 0, 0)).1 < 74 ∧ (faces.getD j (0, 0, 0)).2.1 < 74 ∧ (faces.getD j (0, 0, 0)).2.2 < 74)
    (hM0 : M₀.size = (74 + 74) * (74 + 74))
    (emb : Node → Fin 74) (hemb : ∀ x : Node, (emb x).val = x.val) :
    let eLen := edges.size
    let hLen := faces.size
    let res := Lower.NativeKernel.EarArea.addLocalExtraFlat 74 off edges faces M₀ c
    res.size = (74 + 74) * (74 + 74) ∧ ∀ r col : Fin (74 + 74),
      (res.getD (r.val * (74 + 74) + col.val) 0 : ℚ) =
        (M₀.getD (r.val * (74 + 74) + col.val) 0 : ℚ) +
          (2000000 : ℚ) * (
            (∑ u : Fin eLen, (c.getD (271 + u.val) 0 : ℚ) *
              (Atom.sq ⟨(edges.getD u.val (0, 0)).1, (hedges u.val u.isLt).1⟩
                       ⟨(edges.getD u.val (0, 0)).2, (hedges u.val u.isLt).2⟩).mat r col) +
            (∑ j : Fin hLen, (c.getD (271 + eLen + j.val) 0 : ℚ) *
              ((Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩).mat r col +
               (Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩).mat r col +
               (Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩).mat r col)) +
            (c.getD (271 + eLen + hLen) 0 : ℚ) * (
              (1 / 2 : ℚ) * (∑ s : S, (Atom.determinant (emb (Snode s)) (emb (Snode (s + 1)))).mat r col) -
              (∑ j : Fin hLen, (1 / 2 : ℚ) * (
                (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩
                                  ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩).mat r col +
                (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩
                                  ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩).mat r col +
                (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩
                                  ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩).mat r col))) +
            (∑ t : Fin (2 * hLen),
              let j := t.val / 2
              let f := faces.getD j (0, 0, 0)
              let wj : Fin 74 := ⟨off + j, by omega⟩
              let target : Fin 74 := if t.val % 2 = 0 then ⟨f.2.1, (hfaces j (by omega)).2.1⟩
                                     else ⟨f.2.2, (hfaces j (by omega)).2.2⟩
              (c.getD (271 + eLen + hLen + 1 + t.val) 0 : ℚ) *
                ((Atom.sq wj target).mat r col - (Atom.sq wj ⟨f.1, (hfaces j (by omega)).1⟩).mat r col)) +
            (c.getD (271 + eLen + hLen + 1 + 2 * hLen) 0 : ℚ) *
              (∑ i : Fin 74, if off + hLen ≤ i.val then (Atom.scalar i i).mat r col else 0)) := by
  unfold Lower.NativeKernel.EarArea.addLocalExtraFlat
  dsimp only
  set eLen := edges.size
  set hLen := faces.size
  have h1 := addLocalEdgeLoopFlat_spec edges c eLen hedges 0 M₀ (Nat.zero_le _) hM0
  set M1 := Lower.NativeKernel.EarArea.addLocalEdgeLoopFlat 74 edges c 0 eLen M₀
  have h2 := addLocalFaceLoopFlat_spec (v := 74) (off := off) (cBase := 271 + eLen) (hLen := hLen)
    faces c hoff hfaces 0 M1 (Nat.zero_le _) h1.1
  set M2 := Lower.NativeKernel.EarArea.addLocalFaceLoopFlat 74 off faces c (271 + eLen) 0 hLen M1
  set cCut := c.getD (271 + eLen + hLen) 0
  set kc := cCut * 500000
  have hSh := addShellLoopFlat_spec (by decide : 69 ≤ 74) emb hemb kc 0 M2 (Nat.zero_le _) h2.1
  have hCt := addLocalCutTriLoopFlat_spec (v := 74) (hLen := hLen) faces (-kc) hfaces 0
    (Lower.NativeKernel.EarArea.addShellLoopFlat 74 kc 0 M2) (Nat.zero_le _) hSh.1
  set M3 := if cCut == 0 then M2
    else Lower.NativeKernel.EarArea.addLocalCutTriLoopFlat 74 faces (-kc) 0 hLen
      (Lower.NativeKernel.EarArea.addShellLoopFlat 74 kc 0 M2)
  have hM3sz : M3.size = (74 + 74) * (74 + 74) := by
    dsimp [M3]; split_ifs <;> [exact h2.1; exact hCt.1]
  have hM3get : ∀ r col : Fin (74 + 74),
      (M3.getD (r.val * (74 + 74) + col.val) 0 : ℚ) =
        (M2.getD (r.val * (74 + 74) + col.val) 0 : ℚ) +
          (2000000 : ℚ) * ((cCut : ℚ) * (
            (1 / 2 : ℚ) * (∑ s : S, (Atom.determinant (emb (Snode s)) (emb (Snode (s + 1)))).mat r col) -
            (∑ j : Fin hLen, (1 / 2 : ℚ) * (
              (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩
                                ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩).mat r col +
              (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩
                                ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩).mat r col +
              (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩
                                ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩).mat r col)))) := by
    intro r col
    dsimp [M3]
    by_cases hcz : cCut = 0
    · simp [hcz]
    · rw [ite_eq_right (mt beq_iff_eq.mp hcz), hCt.2 r col, hSh.2 r col,
          Nat.Ico_zero_eq_range, ← sum_fin_eq_range, Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
      have hShEq : (∑ s : S, if hm : s.val < 9 then
            (Atom.determinant (emb (Snode ⟨s.val, hm⟩)) (emb (Snode (⟨s.val, hm⟩ + 1)))).mat r col else 0) =
          ∑ s : S, (Atom.determinant (emb (Snode s)) (emb (Snode (s + 1)))).mat r col :=
        Finset.sum_congr rfl fun s _ => by rw [dite_eq_left s.isLt]
      have hCtEq : (∑ j : Fin hLen, if hj : j.val < hLen then
            let f := faces.getD j.val (0, 0, 0)
            (Atom.determinant ⟨f.1, (hfaces j.val hj).1⟩ ⟨f.2.1, (hfaces j.val hj).2.1⟩).mat r col +
            (Atom.determinant ⟨f.2.1, (hfaces j.val hj).2.1⟩ ⟨f.2.2, (hfaces j.val hj).2.2⟩).mat r col +
            (Atom.determinant ⟨f.2.2, (hfaces j.val hj).2.2⟩ ⟨f.1, (hfaces j.val hj).1⟩).mat r col
          else 0) =
          ∑ j : Fin hLen,
            ((Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩
                               ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩).mat r col +
             (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩
                               ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩).mat r col +
             (Atom.determinant ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩
                               ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩).mat r col) :=
        Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
      rw [hShEq, hCtEq, ← Finset.mul_sum]
      dsimp [kc]; push_cast; ring
  set mBase := 271 + eLen + hLen + 1
  have h4 := addLocalEqLoopFlat_spec (v := 74) (off := off) (mBase := mBase) (hLen := hLen)
    faces c hoff hfaces 0 M3 (Nat.zero_le _) hM3sz
  set M4 := Lower.NativeKernel.EarArea.addLocalEqLoopFlat 74 off faces c mBase 0 (2 * hLen) M3
  set cPad := c.getD (mBase + 2 * hLen) 0
  have h5 := addPadDiagLoopFlat_spec (v := 74) (stop := 74)
    (cPad * Lower.NativeKernel.EarArea.scale1M) (le_refl 74) (off + hLen) M4 hoff h4.1
  refine ⟨by split_ifs <;> [exact h4.1; exact h5.1], fun r col => ?_⟩
  have hEdgeEq : (∑ m ∈ Finset.Ico 0 eLen, if hm : m < eLen then
        (c.getD (271 + m) 0 : ℚ) *
          (Atom.sq ⟨(edges.getD m (0, 0)).1, (hedges m hm).1⟩
                   ⟨(edges.getD m (0, 0)).2, (hedges m hm).2⟩).mat r col else 0) =
      ∑ u : Fin eLen, (c.getD (271 + u.val) 0 : ℚ) *
        (Atom.sq ⟨(edges.getD u.val (0, 0)).1, (hedges u.val u.isLt).1⟩
                 ⟨(edges.getD u.val (0, 0)).2, (hedges u.val u.isLt).2⟩).mat r col := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    exact Finset.sum_congr rfl fun u _ => by rw [dite_eq_left u.isLt]
  have hFaceEq : (∑ m ∈ Finset.Ico 0 hLen, if hm : m < hLen then
        (c.getD (271 + eLen + m) 0 : ℚ) *
          ((Atom.sq ⟨off + m, by omega⟩ ⟨(faces.getD m (0, 0, 0)).1, (hfaces m hm).1⟩).mat r col +
           (Atom.sq ⟨off + m, by omega⟩ ⟨(faces.getD m (0, 0, 0)).2.1, (hfaces m hm).2.1⟩).mat r col +
           (Atom.sq ⟨off + m, by omega⟩ ⟨(faces.getD m (0, 0, 0)).2.2, (hfaces m hm).2.2⟩).mat r col)
        else 0) =
      ∑ j : Fin hLen, (c.getD (271 + eLen + j.val) 0 : ℚ) *
        ((Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).1, (hfaces j.val j.isLt).1⟩).mat r col +
         (Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).2.1, (hfaces j.val j.isLt).2.1⟩).mat r col +
         (Atom.sq ⟨off + j.val, by omega⟩ ⟨(faces.getD j.val (0, 0, 0)).2.2, (hfaces j.val j.isLt).2.2⟩).mat r col) := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.isLt]
  have hEqEq : (∑ t ∈ Finset.Ico 0 (2 * hLen), if ht : t < 2 * hLen then
        let j := t / 2
        let f := faces.getD j (0, 0, 0)
        let wj : Fin 74 := ⟨off + j, by omega⟩
        let target : Fin 74 := if t % 2 = 0 then ⟨f.2.1, (hfaces j (by omega)).2.1⟩
                               else ⟨f.2.2, (hfaces j (by omega)).2.2⟩
        (c.getD (mBase + t) 0 : ℚ) * ((Atom.sq wj target).mat r col - (Atom.sq wj ⟨f.1, (hfaces j (by omega)).1⟩).mat r col)
        else 0) =
      ∑ t : Fin (2 * hLen),
        let j := t.val / 2
        let f := faces.getD j (0, 0, 0)
        let wj : Fin 74 := ⟨off + j, by omega⟩
        let target : Fin 74 := if t.val % 2 = 0 then ⟨f.2.1, (hfaces j (by omega)).2.1⟩
                               else ⟨f.2.2, (hfaces j (by omega)).2.2⟩
        (c.getD (271 + eLen + hLen + 1 + t.val) 0 : ℚ) *
          ((Atom.sq wj target).mat r col - (Atom.sq wj ⟨f.1, (hfaces j (by omega)).1⟩).mat r col) := by
    rw [Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    exact Finset.sum_congr rfl fun t _ => by rw [dite_eq_left t.isLt]
  have hPadEq : (∑ m ∈ Finset.Ico (off + hLen) 74, if hm : m < 74 then (Atom.scalar ⟨m, hm⟩ ⟨m, hm⟩).mat r col else 0) =
      ∑ i : Fin 74, if off + hLen ≤ i.val then (Atom.scalar i i).mat r col else 0 := by
    rw [show Finset.Ico (off + hLen) 74 = (Finset.Ico 0 74).filter (fun m => off + hLen ≤ m) by
      ext m; simp only [Finset.mem_Ico, Finset.mem_filter]; omega]
    rw [Finset.sum_filter, Nat.Ico_zero_eq_range, ← sum_fin_eq_range]
    refine Finset.sum_congr rfl fun i _ => by by_cases h : off + hLen ≤ i.val <;> simp [h, i.isLt]
  have hsc : (Lower.NativeKernel.EarArea.scale1M : ℚ) = 1000000 := rfl
  by_cases hpz : cPad = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hpz), h4.2 r col, hM3get r col, h2.2 r col, h1.2 r col,
        hEdgeEq, hFaceEq, hEqEq]
    dsimp [cPad, mBase] at hpz ⊢
    rw [hpz, Int.cast_zero, zero_mul]
    ring
  · rw [ite_eq_right (mt beq_iff_eq.mp hpz), h5.2 r col, h4.2 r col, hM3get r col, h2.2 r col, h1.2 r col,
        hEdgeEq, hFaceEq, hEqEq, hPadEq, Int.cast_mul, hsc]
    dsimp [cPad, mBase]
    ring

/-! ### Shared constant `Q` encodings and cached `pricesFast` -/

@[no_expose] def cap2Q : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (Root.cap ^ 2)

theorem cap2Q_den_pos : 0 < cap2Q.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem cap2Q_toRat : Lower.Classification.NativeBridge.toRat cap2Q = Root.cap ^ 2 :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def limitQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (D * floorCharge)

theorem limitQ_den_pos : 0 < limitQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem limitQ_toRat : Lower.Classification.NativeBridge.toRat limitQ = D * floorCharge :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def fCapQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat faceCap

theorem fCapQ_den_pos : 0 < fCapQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem fCapQ_toRat : Lower.Classification.NativeBridge.toRat fCapQ = faceCap :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r43PlainQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (39 * faceCap - 27 / 100)

theorem r43PlainQ_den_pos : 0 < r43PlainQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r43PlainQ_toRat : Lower.Classification.NativeBridge.toRat r43PlainQ = 39 * faceCap - 27 / 100 :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r44PlainQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (13 * faceCap - 27 / 100)

theorem r44PlainQ_den_pos : 0 < r44PlainQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r44PlainQ_toRat : Lower.Classification.NativeBridge.toRat r44PlainQ = 13 * faceCap - 27 / 100 :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r45PlainQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (22 * faceCap - 27 / 100)

theorem r45PlainQ_den_pos : 0 < r45PlainQ.den :=
  Lower.Classification.NativeBridge.ofRat_den_pos _

theorem r45PlainQ_toRat : Lower.Classification.NativeBridge.toRat r45PlainQ = 22 * faceCap - 27 / 100 :=
  Lower.Classification.NativeBridge.toRat_ofRat _

@[no_expose] def r43AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (39 * faceCap)

@[no_expose] def r44AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (13 * faceCap)

@[no_expose] def r45AreaQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat (22 * faceCap)

@[no_expose] def toWArr (w : Slot → ℕ) : Array ℕ :=
  Array.ofFn fun i : Slot => w i

theorem toWArr_getD (w : Slot → ℕ) (i : Slot) : (toWArr w).getD i.val 0 = w i := by
  unfold toWArr
  simp [Array.getD_eq_getD_getElem?, i.isLt]

@[no_expose] def toTblArr (tbl : Vector Triple 26) : Array (ℕ × ℕ × ℕ) :=
  Array.ofFn fun j : Face => ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val)

theorem toTblArr_getD (tbl : Vector Triple 26) (j : Face) :
    (toTblArr tbl).getD j.val (0, 0, 0) = ((tbl.get j).1.val, (tbl.get j).2.1.val, (tbl.get j).2.2.val) := by
  unfold toTblArr
  simp [Array.getD_eq_getD_getElem?, j.isLt]

@[no_expose] def toPhCos (p : Vector Phase 136) : Array ℤ :=
  Array.ofFn fun k : Fin 136 => (p.get k).cosine

theorem toPhCos_getD (p : Vector Phase 136) (k : Fin 136) : (toPhCos p).getD k.val 0 = (p.get k).cosine := by
  unfold toPhCos
  simp [Array.getD_eq_getD_getElem?, k.isLt]

@[no_expose] def toPhSin (p : Vector Phase 136) : Array ℤ :=
  Array.ofFn fun k : Fin 136 => (p.get k).sine

theorem toPhSin_getD (p : Vector Phase 136) (k : Fin 136) : (toPhSin p).getD k.val 0 = (p.get k).sine := by
  unfold toPhSin
  simp [Array.getD_eq_getD_getElem?, k.isLt]

@[no_expose] def toPhInt (p : Vector Phase 136) : Array Lower.NativeKernel.Q :=
  Array.ofFn fun k : Fin 136 => Lower.Classification.NativeBridge.ofRat (p.get k).intercept

theorem toPhInt_den_pos (p : Vector Phase 136) (k : Fin 136) :
    0 < ((toPhInt p).getD k.val Lower.NativeKernel.Q.zero).den := by
  unfold toPhInt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, k.isLt, dite_true, Option.getD_some]
  exact Lower.Classification.NativeBridge.ofRat_den_pos _

theorem toPhInt_toRat (p : Vector Phase 136) (k : Fin 136) :
    Lower.Classification.NativeBridge.toRat ((toPhInt p).getD k.val Lower.NativeKernel.Q.zero) =
      (p.get k).intercept := by
  unfold toPhInt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, k.isLt, dite_true, Option.getD_some]
  exact Lower.Classification.NativeBridge.toRat_ofRat _

noncomputable section

@[no_expose] private def decodedBlocksFast : Array (Array ℤ) :=
  Array.ofFn fun b : Fin 26 => ((blocks[b.val]?).bind Exact.Certificate.PackedData.decode).getD #[]

@[no_expose] def pricesFast (j : Fin 416) : Array ℤ :=
  let b := decodedBlocksFast.getD (j.val / 16) #[]
  let o := start (16 * (j.val / 16))
  b.extract (start j.val - o) (start (j.val + 1) - o)

theorem pricesFast_eq (j : Fin 416) : pricesFast j = prices j := by
  unfold pricesFast prices decodedBlocksFast
  have hb : j.val / 16 < 26 := by omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hb, dite_true, Option.getD_some]

private theorem checkNumericBase_plain_sound (cArr : Array ℤ) (w : Slot → ℕ)
    (tbl : Vector Triple 26) (ph : Vector Phase 136) (phInt : Array Lower.NativeKernel.Q)
    (hphDen : ∀ k : Fin 136, 0 < (phInt.getD k.val Lower.NativeKernel.Q.zero).den)
    (hphRat : ∀ k : Fin 136,
      Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) = (ph.get k).intercept)
    (h : Lower.NativeKernel.EarArea.checkNumericBase cArr true cap2Q limitQ Lower.NativeKernel.Q.zero
        r43PlainQ r44PlainQ r45PlainQ fCapQ phInt = true) :
    numeric (fun e : Tags => cArr.getD e.val 0) (rows w tbl ph) = true := by
  unfold Lower.NativeKernel.EarArea.checkNumericBase at h
  obtain ⟨hneg, hcom⟩ := Bool.and_eq_true_iff.mp h
  have hneg' : ∀ e, 0 ≤ e → e < 185 → 0 ≤ cArr.getD e 0 := by
    intro e h1 h2
    exact of_decide_eq_true ((Lower.Classification.NativeBridge.allRangeFrom_eq_true 0 185 _).mp hneg e h1 h2)
  have hspec := checkNumericCommon_spec cArr true cap2Q limitQ Lower.NativeKernel.Q.zero
    r43PlainQ r44PlainQ r45PlainQ fCapQ phInt 0 Lower.NativeKernel.Q.zero
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (by decide)
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (Lower.Classification.NativeBridge.ofRat_den_pos _)
    (by decide) hphDen hcom
  dsimp only at hspec
  simp only [Int.cast_zero, Lower.Classification.NativeBridge.toRat_zero, add_zero, zero_add,
    ite_true, cap2Q, limitQ, r43PlainQ, r44PlainQ, r45PlainQ,
    Lower.Classification.NativeBridge.toRat_ofRat] at hspec
  set c := fun e : Tags => cArr.getD e.val 0
  set b := rows w tbl ph
  have hSign : ∀ e : Tags, (b e).signed = false → 0 ≤ c e := by
    intro e hs
    by_cases hlt : e.val < 185
    · exact hneg' e.val (Nat.zero_le _) hlt
    · exfalso
      have hsTrue : (b e).signed = true := by
        dsimp [b]; unfold rows; dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hlt]
        split_ifs <;> rfl
      rw [hs] at hsTrue; contradiction
  have hRate : rate c b =
      (∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ)) +
      (∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ)) +
      (cArr.getD 43 0 : ℚ) * (39 * faceCap - 27 / 100) +
      (cArr.getD 44 0 : ℚ) * (13 * faceCap - 27 / 100) +
      (cArr.getD 45 0 : ℚ) * (22 * faceCap - 27 / 100) := by
    unfold rate
    rw [sum_fin_blocks_271 (fun e : Fin 271 => (c e : ℚ) * (b e).radius)]
    have ha : ∑ i : Fin 17, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).radius =
        ∑ i : Fin 17, 2 * (cArr.getD i.val 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (b ⟨i.val, by omega⟩).radius = 2 := by dsimp [b]; unfold rows; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr]; dsimp [c]; ring
    have hb' : ∑ j : Fin 26, (c ⟨17 + j.val, by omega⟩ : ℚ) * (b ⟨17 + j.val, by omega⟩).radius =
        ∑ j : Fin 26, 3 * (cArr.getD (17 + j.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hr : (b ⟨17 + j.val, by omega⟩).radius = 3 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr]; dsimp [c]; ring
    have h43 : (b ⟨43, by omega⟩).radius = 39 * faceCap - 27 / 100 := by dsimp [b]; unfold rows bounds; rfl
    have h44 : (b ⟨44, by omega⟩).radius = 13 * faceCap - 27 / 100 := by dsimp [b]; unfold rows bounds; rfl
    have h45 : (b ⟨45, by omega⟩).radius = 22 * faceCap - 27 / 100 := by dsimp [b]; unfold rows bounds; rfl
    have h46 : (b ⟨46, by omega⟩).radius = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h47 : (b ⟨47, by omega⟩).radius = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h48 : (b ⟨48, by omega⟩).radius = 0 := by dsimp [b]; unfold rows bounds; rfl
    have hc : ∑ k : Fin 136, (c ⟨49 + k.val, by omega⟩ : ℚ) * (b ⟨49 + k.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hr : (b ⟨49 + k.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hd : ∑ m : Fin 52, (c ⟨185 + m.val, by omega⟩ : ℚ) * (b ⟨185 + m.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (b ⟨185 + m.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (c ⟨237 + i.val, by omega⟩ : ℚ) * (b ⟨237 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨237 + i.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (c ⟨254 + i.val, by omega⟩ : ℚ) * (b ⟨254 + i.val, by omega⟩).radius = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨254 + i.val, by omega⟩).radius = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_zero]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf]
    dsimp [c]; ring
  have hFee : fee c b =
      (∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ)) +
      (∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
        Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero)) := by
    unfold fee
    rw [sum_fin_blocks_271 (fun e : Fin 271 => (c e : ℚ) * (b e).constant)]
    have ha : ∑ i : Fin 17, (c ⟨i.val, by omega⟩ : ℚ) * (b ⟨i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨i.val, by omega⟩).constant = 0 := by dsimp [b]; unfold rows; dsimp only; rw [dite_eq_left i.isLt]; rfl
      rw [hr, mul_zero]
    have hb' : ∑ j : Fin 26, (c ⟨17 + j.val, by omega⟩ : ℚ) * (b ⟨17 + j.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hr : (b ⟨17 + j.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have h43 : (b ⟨43, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h44 : (b ⟨44, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h45 : (b ⟨45, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h46 : (b ⟨46, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h47 : (b ⟨47, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have h48 : (b ⟨48, by omega⟩).constant = 0 := by dsimp [b]; unfold rows bounds; rfl
    have hc : ∑ k : Fin 136, (c ⟨49 + k.val, by omega⟩ : ℚ) * (b ⟨49 + k.val, by omega⟩).constant =
        ∑ k : Fin 136, (cArr.getD (49 + k.val) 0 : ℚ) *
          Lower.Classification.NativeBridge.toRat (phInt.getD k.val Lower.NativeKernel.Q.zero) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hr : (b ⟨49 + k.val, by omega⟩).constant = (ph.get k).intercept := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg (fun idx => (ph.get idx).intercept) (Fin.ext (by simp))
      rw [hr, hphRat k]
    have hd : ∑ m : Fin 52, (c ⟨185 + m.val, by omega⟩ : ℚ) * (b ⟨185 + m.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hr : (b ⟨185 + m.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have he : ∑ i : Fin 17, (c ⟨237 + i.val, by omega⟩ : ℚ) * (b ⟨237 + i.val, by omega⟩).constant = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr : (b ⟨237 + i.val, by omega⟩).constant = 0 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]; rfl
      rw [hr, mul_zero]
    have hf : ∑ i : Fin 17, (c ⟨254 + i.val, by omega⟩ : ℚ) * (b ⟨254 + i.val, by omega⟩).constant =
        ∑ i : Fin 17, (cArr.getD (254 + i.val) 0 : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr : (b ⟨254 + i.val, by omega⟩).constant = 1 := by
        dsimp [b]; unfold rows; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
      rw [hr, mul_one]
    rw [ha, hb', h43, h44, h45, h46, h47, h48, hc, hd, he, hf]
    simp only [mul_zero, add_zero, zero_add]
    rw [add_comm]
  unfold numeric
  rw [← hRate, ← hFee] at hspec
  exact decide_eq_true ⟨hSign, hspec⟩

@[no_expose] private def plainCheckFast (id : Id) : Bool :=
  let ref := index id
  if h : 0 ≤ ref ∧ ref < 134 then
    let j : Fin 416 := ⟨ref.toNat, by omega⟩
    let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
    let t := faceTable w
    let p := phaseTable id
    let pArr := pricesFast j
    let wArr := toWArr w
    let tblArr := toTblArr t
    let phCos := toPhCos p
    let phSin := toPhSin p
    let phInt := toPhInt p
    decide (pArr.size = 271 ∧ realRows w t) &&
      (phaseValid id p &&
       (Lower.NativeKernel.EarArea.checkNumericBase pArr true cap2Q limitQ Lower.NativeKernel.Q.zero
          r43PlainQ r44PlainQ r45PlainQ fCapQ phInt &&
        Lower.NativeKernel.EarArea.pdFastIntFlat 138 2000000
          (Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 69 true wArr tblArr phCos phSin pArr)))
  else false

private theorem plainCheck_of_fast (id : Id) (h : plainCheckFast id = true) : plainCheck id = true := by
  unfold plainCheckFast at h
  unfold plainCheck
  dsimp only at h ⊢
  split at h
  next href =>
    rw [dite_eq_left href]
    set j : Fin 416 := ⟨(index id).toNat, by omega⟩
    set w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id
    set t := faceTable w
    set p := phaseTable id
    rw [pricesFast_eq j] at h
    have hc : (fun e : Tags => (prices j).getD e.val 0) = coins j := rfl
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨hnum, hpd⟩ := Bool.and_eq_true_iff.mp h2b
    have hnum' := checkNumericBase_plain_sound (prices j) w t p (toPhInt p)
      (toPhInt_den_pos p) (toPhInt_toRat p) hnum
    rw [hc] at hnum'
    have hB := buildBaseMatrix2Flat_eq (le_refl 69) true w (toWArr w) (toWArr_getD w)
      t (toTblArr t) (toTblArr_getD t) p (toPhCos p) (toPhSin p) (toPhCos_getD p) (toPhSin_getD p)
      (prices j) (rows w t p) (fun _ => rfl) (_root_.id : Node → Fin 69) (fun _ => rfl)
    have hAtomId : ∀ a : Atom 69, a.lift (_root_.id : Node → Fin 69) = a := fun a => by cases a <;> rfl
    have hLiftId : ∀ L : Expr, lift (_root_.id : Node → Fin 69) L = L := fun L => by
      simp [lift, hAtomId]
    have hlift : (fun e : Tags => weight ((prices j).getD e.val 0 : ℚ) (lift (_root_.id : Node → Fin 69) (rows w t p e).form)) =
        fun e : Tags => weight (coins j e : ℚ) (rows w t p e).form := by
      funext e; rw [hLiftId]; rfl
    have hobj : weight (-D) (lift (_root_.id : Node → Fin 69) objective) = weight (-D) objective := by
      rw [hLiftId]
    have hmatEq : ∀ i j' : Fin 138,
        ((Lower.NativeKernel.EarArea.buildBaseMatrix2Flat 69 true (toWArr w) (toTblArr t)
          (toPhCos p) (toPhSin p) (prices j)).getD (i.val * 138 + j'.val) 0 : ℚ) =
          (2000000 : ℚ) * matrix (total (coins j) (rows w t p)) i j' := by
      intro i j'
      have hb := hB.2 i j'
      rw [ite_eq_left (rfl : true = true), hobj, hlift] at hb
      exact hb
    have hpd' : pd (total (coins j) (rows w t p)) = true :=
      pdFastIntFlat_sound (total (coins j) (rows w t p)) 2000000 (by decide) _ hmatEq hpd
    exact Bool.and_eq_true_iff.mpr ⟨h1, Bool.and_eq_true_iff.mpr ⟨h2a, Bool.and_eq_true_iff.mpr ⟨hnum', hpd'⟩⟩⟩
  next => contradiction

def plainAll : Bool := (List.finRange 700).all (fun i => if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=4 then plainCheck i else true)

@[no_expose] private def plainAllFast : Bool :=
  (List.finRange 700).all (fun i => if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i = 4 then plainCheckFast i else true)

private theorem verified_plain_fast : plainAllFast = true := by native_decide

theorem verified_plain : plainAll=true := by
  rw [plainAll, List.all_eq_true]
  intro i hi
  have h := List.all_eq_true.mp verified_plain_fast i hi
  by_cases hk : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i = 4
  · simp only [hk, ite_true] at h ⊢
    exact plainCheck_of_fast i h
  · simp only [hk, ite_false]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def Remaining (Y : Worded A Q hb P hs) : Prop := ∃ K : CanonicalAnnulus Y,∃ i : Id,K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i ∧
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=5 ∧ ∃ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PatchId,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent j=(i.val:ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K j

theorem remaining (source : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.Remaining Y) (hn : n=29) (dis : Disjoint Q (positiveOwners d))
    (tax : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.StarTax.Budget Y) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Remaining Y := by
  obtain ⟨K,i,id,mode|hit⟩ := source
  · have selected := List.all_eq_true.mp verified_plain i (List.mem_finRange i)
    have ok : plainCheck i=true := by simpa only [ite_eq_left mode] using selected
    exact (exclude_plain ok K id hn dis tax hc hu).elim
  · exact ⟨K,i,id,hit⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
