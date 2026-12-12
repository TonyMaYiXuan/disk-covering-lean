module

public import DiskCovering.Geometry.Basic.Planar
public import DiskCovering.Geometry.Basic.Plane
public import DiskCovering.Energy.Graph.JointQuadraticForm
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Geometry.Basic (cross)
open Energy.Graph.JointQuadraticForm
open scoped BigOperators Matrix

variable {v : ℕ}
abbrev M (v : ℕ) := Matrix (Fin (v+v)) (Fin (v+v)) ℚ
def ix (b : Bool) (i : Fin v) : Fin (v+v) := if b then ⟨v+i.val,by omega⟩ else ⟨i.val,by omega⟩
def basis (b : Bool) (i : Fin v) (k : Fin (v+v)) : ℚ := if k=ix b i then 1 else 0

inductive Atom (v : ℕ)
  | sq (i j : Fin v)
  | scalar (i j : Fin v)
  | determinant (i j : Fin v)
  deriving DecidableEq

def Atom.mat : Atom v→M v
  | .sq a b =>
    let x := fun i => basis false a i-basis false b i
    let y := fun i => basis true a i-basis true b i
    fun i j => outer x x i j+outer y y i j
  | .scalar a b => fun i j => symOuter (basis false a) (basis false b) i j+symOuter (basis true a) (basis true b) i j
  | .determinant a b => fun i j => symOuter (basis false a) (basis true b) i j-symOuter (basis true a) (basis false b) i j

abbrev Terms (v : ℕ) := List (ℚ×Atom v)
def matrix (L : Terms v) : M v := fun i j => (L.map (fun t => t.1*t.2.mat i j)).sum
def weight (c : ℚ) (L : Terms v) : Terms v := L.map (fun t => (c*t.1,t.2))
def atom (a : Atom v) : Terms v := [(1,a)]
def pd (L : Terms v) := Exact.Matrix.RationalLDL.check ((Exact.Certificate.FiniteTable.materialize (matrix L)).get)

private def addEntry (M : Array (Array Int)) (r c : Nat) (d : Int) : Array (Array Int) :=
  let row := M.getD r #[]
  M.set! r (row.set! c (row.getD c 0 + d))

private theorem addEntry_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) : (addEntry M r c d).size = n := by
  unfold addEntry; rw [Array.size_set!, hM]

private theorem addEntry_row_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) :
    ∀ i < n, ((addEntry M r c d).getD i #[]).size = n := by
  intro i hi
  unfold addEntry
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hir : i = r
  · subst hir
    have h1 : i < M.size := by omega
    rw [ite_eq_left rfl, ite_eq_left h1, Option.getD_some, Array.size_set!]
    exact hR i hi
  · rw [ite_eq_right (Ne.symm hir), ← Array.getD_eq_getD_getElem?]
    exact hR i hi

private theorem addEntry_getD {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) (hc : c < n)
    (i j : Fin n) :
    ((addEntry M r c d).getD i.val #[]).getD j.val 0 =
      (M.getD i.val #[]).getD j.val 0 + (if i.val = r ∧ j.val = c then d else 0) := by
  unfold addEntry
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

private def addAtom (v : ℕ) (M : Array (Array Int)) (k : Int) : Atom v → Array (Array Int)
  | .sq a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let k2 := 2 * k
    let M := addEntry M ax ax k2
    let M := addEntry M bx bx k2
    let M := addEntry M ax bx (-k2)
    let M := addEntry M bx ax (-k2)
    let M := addEntry M ay ay k2
    let M := addEntry M by_ by_ k2
    let M := addEntry M ay by_ (-k2)
    addEntry M by_ ay (-k2)
  | .scalar a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntry M ax bx k
    let M := addEntry M bx ax k
    let M := addEntry M ay by_ k
    addEntry M by_ ay k
  | .determinant a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntry M ax by_ k
    let M := addEntry M by_ ax k
    let M := addEntry M ay bx (-k)
    addEntry M bx ay (-k)

private theorem addAtom_size (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) :
    (addAtom v M k a).size = v + v ∧ ∀ i < v + v, ((addAtom v M k a).getD i #[]).size = v + v := by
  have step : ∀ {A : Array (Array Int)} (r c : Nat) (d : Int),
      A.size = v + v ∧ (∀ i < v + v, (A.getD i #[]).size = v + v) → r < v + v →
      (addEntry A r c d).size = v + v ∧ ∀ i < v + v, ((addEntry A r c d).getD i #[]).size = v + v :=
    fun r c d h hr => ⟨addEntry_size r c d h.1, addEntry_row_size r c d h.1 h.2 hr⟩
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp1) hq1) hp2) hq2) hp2) hq2
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp2) hq2
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq2) hp2) hq1

private theorem sq_part_eq (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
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

private theorem sym_part_eq (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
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

private theorem basis_val_eq (b : Bool) (p : Fin v) (i : Fin (v + v)) :
    basis b p i = if i.val = (if b then v + p.val else p.val) then 1 else 0 := by
  unfold basis ix
  cases b <;> simp [Fin.ext_iff]

private theorem addAtom_getD (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) (i j : Fin (v + v)) :
    (((addAtom v M k a).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + 2 * (k : ℚ) * a.mat i j := by
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    have s1 := addEntry_size p.val p.val (2 * k) hM
    have r1 := addEntry_row_size p.val p.val (2 * k) hM hR hp1
    have s2 := addEntry_size q.val q.val (2 * k) s1
    have r2 := addEntry_row_size q.val q.val (2 * k) s1 r1 hq1
    have s3 := addEntry_size p.val q.val (-(2 * k)) s2
    have r3 := addEntry_row_size p.val q.val (-(2 * k)) s2 r2 hp1
    have s4 := addEntry_size q.val p.val (-(2 * k)) s3
    have r4 := addEntry_row_size q.val p.val (-(2 * k)) s3 r3 hq1
    have s5 := addEntry_size (v + p.val) (v + p.val) (2 * k) s4
    have r5 := addEntry_row_size (v + p.val) (v + p.val) (2 * k) s4 r4 hp2
    have s6 := addEntry_size (v + q.val) (v + q.val) (2 * k) s5
    have r6 := addEntry_row_size (v + q.val) (v + q.val) (2 * k) s5 r5 hq2
    have s7 := addEntry_size (v + p.val) (v + q.val) (-(2 * k)) s6
    have r7 := addEntry_row_size (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2
    rw [addEntry_getD (v + q.val) (v + p.val) (-(2 * k)) s7 r7 hq2 hp2,
        addEntry_getD (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2 hq2,
        addEntry_getD (v + q.val) (v + q.val) (2 * k) s5 r5 hq2 hq2,
        addEntry_getD (v + p.val) (v + p.val) (2 * k) s4 r4 hp2 hp2,
        addEntry_getD q.val p.val (-(2 * k)) s3 r3 hq1 hp1,
        addEntry_getD p.val q.val (-(2 * k)) s2 r2 hp1 hq1,
        addEntry_getD q.val q.val (2 * k) s1 r1 hq1 hq1,
        addEntry_getD p.val p.val (2 * k) hM hR hp1 hp1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
    have hx := sq_part_eq p.val q.val (k : ℚ) i j
    have hy := sq_part_eq (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Atom.mat, outer, basis_val_eq, Bool.false_eq_true, ite_false, ite_true]
    linarith
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    have s1 := addEntry_size p.val q.val k hM
    have r1 := addEntry_row_size p.val q.val k hM hR hp1
    have s2 := addEntry_size q.val p.val k s1
    have r2 := addEntry_row_size q.val p.val k s1 r1 hq1
    have s3 := addEntry_size (v + p.val) (v + q.val) k s2
    have r3 := addEntry_row_size (v + p.val) (v + q.val) k s2 r2 hp2
    rw [addEntry_getD (v + q.val) (v + p.val) k s3 r3 hq2 hp2,
        addEntry_getD (v + p.val) (v + q.val) k s2 r2 hp2 hq2,
        addEntry_getD q.val p.val k s1 r1 hq1 hp1,
        addEntry_getD p.val q.val k hM hR hp1 hq1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero]
    have hx := sym_part_eq p.val q.val (k : ℚ) i j
    have hy := sym_part_eq (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Atom.mat, symOuter, basis_val_eq, Bool.false_eq_true, ite_false, ite_true]
    linarith
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom; dsimp only
    have s1 := addEntry_size p.val (v + q.val) k hM
    have r1 := addEntry_row_size p.val (v + q.val) k hM hR hp1
    have s2 := addEntry_size (v + q.val) p.val k s1
    have r2 := addEntry_row_size (v + q.val) p.val k s1 r1 hq2
    have s3 := addEntry_size (v + p.val) q.val (-k) s2
    have r3 := addEntry_row_size (v + p.val) q.val (-k) s2 r2 hp2
    rw [addEntry_getD q.val (v + p.val) (-k) s3 r3 hq1 hp2,
        addEntry_getD (v + p.val) q.val (-k) s2 r2 hp2 hq1,
        addEntry_getD (v + q.val) p.val k s1 r1 hq2 hp1,
        addEntry_getD p.val (v + q.val) k hM hR hp1 hq2]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
    have h1 := sym_part_eq p.val (v + q.val) (k : ℚ) i j
    have h2 := sym_part_eq (v + p.val) q.val (-(k : ℚ)) i j
    simp only [Atom.mat, symOuter, basis_val_eq, Bool.false_eq_true, ite_false, ite_true]
    linarith

private def lcmDen : Terms v → ℕ
  | [] => 1
  | t :: rest => Nat.lcm t.1.den (lcmDen rest)

private theorem lcmDen_pos (L : Terms v) : 0 < lcmDen L := by
  induction L with
  | nil => simp [lcmDen]
  | cons t rest ih => exact Nat.lcm_pos t.1.den_pos ih

private theorem lcmDen_dvd (L : Terms v) : ∀ t ∈ L, t.1.den ∣ lcmDen L := by
  induction L with
  | nil => intro t ht; cases ht
  | cons t rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih x hrest) (Nat.dvd_lcm_right _ _)

private def scaleCoeff (den : ℕ) (q : ℚ) : ℤ :=
  q.num * ((den / q.den : ℕ) : ℤ)

private theorem scaleCoeff_eq (den : ℕ) (q : ℚ) (hdvd : q.den ∣ den) :
    ((scaleCoeff den q : ℤ) : ℚ) = (den : ℚ) * q := by
  unfold scaleCoeff
  have hmul : den / q.den * q.den = den := Nat.div_mul_cancel hdvd
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : ((den / q.den : ℕ) : ℚ) * (q.den : ℚ) = (den : ℚ) := by exact_mod_cast hmul
  conv_rhs => rw [hq]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]
  rw [← hcast]; ring

private def buildIntMatrixAux (v : ℕ) (den : ℕ) (M : Array (Array Int)) : Terms v → Array (Array Int)
  | [] => M
  | (c, a) :: rest => buildIntMatrixAux v den (addAtom v M (scaleCoeff den c) a) rest

private theorem buildIntMatrixAux_getD (v : ℕ) (den : ℕ) (M : Array (Array Int))
    (hM : M.size = v + v) (hR : ∀ i < v + v, (M.getD i #[]).size = v + v)
    (L : Terms v) (hdvd : ∀ t ∈ L, t.1.den ∣ den) (i j : Fin (v + v)) :
    (((buildIntMatrixAux v den M L).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + (2 * (den : ℤ) : ℚ) * matrix L i j := by
  induction L generalizing M with
  | nil => simp [buildIntMatrixAux, matrix]
  | cons t rest ih =>
    rcases t with ⟨c, a⟩
    have hsz := addAtom_size v hM hR (scaleCoeff den c) a
    have hrest : ∀ x ∈ rest, x.1.den ∣ den := fun x hx => hdvd x (List.mem_cons_of_mem _ hx)
    have hc : c.den ∣ den := hdvd (c, a) (List.mem_cons_self ..)
    unfold buildIntMatrixAux
    rw [ih _ hsz.1 hsz.2 hrest, addAtom_getD v hM hR (scaleCoeff den c) a i j,
      scaleCoeff_eq den c hc]
    simp only [matrix, List.map_cons, List.sum_cons, Int.cast_natCast]
    ring

@[no_expose] def buildIntMatrix (v : ℕ) (L : Terms v) : Int × Array (Array Int) :=
  let den := lcmDen L
  let zero := Array.replicate (v + v) (Array.replicate (v + v) 0)
  (2 * (den : Int), buildIntMatrixAux v den zero L)

theorem buildIntMatrix_den_pos (v : ℕ) (L : Terms v) : 0 < (buildIntMatrix v L).1 := by
  have h := lcmDen_pos L
  unfold buildIntMatrix
  dsimp only
  omega

theorem buildIntMatrix_getD (v : ℕ) (L : Terms v) (i j : Fin (v + v)) :
    ((((buildIntMatrix v L).2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
      ((buildIntMatrix v L).1 : ℚ) * matrix L i j := by
  unfold buildIntMatrix
  dsimp only
  have hM : (Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).size = v + v := by simp
  have hR : ∀ k < v + v, ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD k #[]).size = v + v := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hk, Option.getD_some, Array.size_replicate]
  have h0 : ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD i.val #[]).getD j.val 0 = 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, j.isLt, ite_true, Option.getD_some]
  rw [buildIntMatrixAux_getD v (lcmDen L) _ hM hR L (lcmDen_dvd L) i j, h0, Int.cast_zero, zero_add]
  push_cast; rfl

@[no_expose] def pdNative (L : Terms v) : Bool :=
  let B := (buildIntMatrix v L).2
  if Lower.Classification.NativeBridge.checkIntPD (v + v) (10^18) B ||
     Lower.Classification.NativeBridge.checkIntPD (v + v) (10^24) B then
    true
  else
    Exact.Matrix.RationalLDL.check ((Exact.Certificate.FiniteTable.materialize (matrix L)).get)

@[csimp] theorem pd_eq_native : @pd = @pdNative := by
  funext v L
  unfold pd pdNative
  dsimp only
  have hmat : (Exact.Certificate.FiniteTable.materialize (matrix L)).get = matrix L := Exact.Certificate.FiniteTable.materialize_get (matrix L)
  rw [hmat]
  have hQ : (0 : Int) < (buildIntMatrix v L).1 := by
    unfold buildIntMatrix; dsimp only
    have := lcmDen_pos L; omega
  by_cases h1 : Lower.Classification.NativeBridge.checkIntPD (v + v) (10^18) (buildIntMatrix v L).2 = true
  · simp only [h1, Bool.true_or, ite_true]
    exact Lower.Classification.NativeBridge.ldl_check_of_intPD (matrix L)
      (buildIntMatrix v L).1 (10^18) hQ (by decide) (buildIntMatrix v L).2
      (buildIntMatrix_getD v L) h1
  · by_cases h2 : Lower.Classification.NativeBridge.checkIntPD (v + v) (10^24) (buildIntMatrix v L).2 = true
    · simp only [h1, h2, Bool.or_true, ite_true]
      exact Lower.Classification.NativeBridge.ldl_check_of_intPD (matrix L)
        (buildIntMatrix v L).1 (10^24) hQ (by decide) (buildIntMatrix v L).2
        (buildIntMatrix_getD v L) h2
    · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.or_false,
        Bool.false_eq_true, ite_false]

noncomputable section

def coords (p : Fin v→Point) (k : Fin (v+v)) : ℝ :=
  if h : k.val<v then (p ⟨k.val,h⟩).1 else (p ⟨k.val-v,by omega⟩).2

def Atom.value (z : Fin v→Point) : Atom v→ℝ
  | .sq i j => sqDist (z i) (z j)
  | .scalar i j => Geometry.Basic.dot (z i) (z j)
  | .determinant i j => cross (z i) (z j)

def value (z : Fin v→Point) (L : Terms v) := (L.map (fun t => (t.1:ℝ)*t.2.value z)).sum

private theorem component (k : Fin v) (p : Fin v→Point) :
    Energy.Graph.JointQuadraticForm.dot (basis false k) (coords p)=(p k).1 ∧
      Energy.Graph.JointQuadraticForm.dot (basis true k) (coords p)=(p k).2 := by
  have sample (b : Bool) : Energy.Graph.JointQuadraticForm.dot (basis b k) (coords p) = coords p (ix b k) := by
    simp [Energy.Graph.JointQuadraticForm.dot, basis, apply_ite, ite_mul]
  constructor
  · rw [sample]
    simp [coords, ix, k.isLt]
  · rw [sample]
    have right : ¬v + k.val < v := by omega
    simp [coords, ix, right]

private theorem atom_sound (a : Atom v) (p : Fin v→Point) : qEval a.mat (coords p)=a.value p := by
  cases a with
  | sq i j =>
    have sub (b : Bool) : Energy.Graph.JointQuadraticForm.dot (fun k => basis b i k-basis b j k) (coords p)=
        Energy.Graph.JointQuadraticForm.dot (basis b i) (coords p)-Energy.Graph.JointQuadraticForm.dot (basis b j) (coords p) := by
      simp only [Energy.Graph.JointQuadraticForm.dot,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [Atom.mat,eval_add,eval_outer,eval_outer,sub,sub,(component i p).1,(component i p).2,
      (component j p).1,(component j p).2]
    dsimp [Atom.value,sqDist];ring
  | scalar i j =>
    rw [Atom.mat,eval_add,eval_symOuter,eval_symOuter,(component i p).1,(component j p).1,
      (component i p).2,(component j p).2];rfl
  | determinant i j =>
    rw [Atom.mat,eval_sub,eval_symOuter,eval_symOuter,(component i p).1,(component j p).2,
      (component i p).2,(component j p).1];rfl

theorem value_eq (L : Terms v) (p : Fin v→Point) : qEval (matrix L) (coords p)=value p L := by
  induction L with
  | nil => simp [matrix,value,qEval]
  | cons t L ih =>
    let A : M v := fun i j => t.1 * t.2.mat i j
    change qEval (fun i j => A i j + matrix L i j) (coords p) = _
    rw [eval_add A (matrix L) (coords p), ih]
    change qEval (fun i j => t.1 * t.2.mat i j) (coords p) + value p L = _
    rw [eval_smul t.1 t.2.mat (coords p), atom_sound]
    rfl

@[simp] theorem value_nil (p : Fin v→Point) : value p []=0 := rfl
@[simp] theorem value_one (p : Fin v→Point) (a : Atom v) : value p (atom a)=a.value p := by simp [value,atom]
@[simp] theorem value_append (p : Fin v→Point) (u w : Terms v) : value p (u++w)=value p u+value p w := by
  simp [value,List.sum_append]
@[simp] theorem value_weight (p : Fin v→Point) (c : ℚ) (L : Terms v) : value p (weight c L)=(c:ℝ)*value p L := by
  induction L with
  | nil => simp [weight,value]
  | cons t L ih =>
    change ((c*t.1:ℚ):ℝ)*t.2.value p+value p (weight c L)=(c:ℝ)*((t.1:ℝ)*t.2.value p+value p L)
    rw [Rat.cast_mul,ih];ring

def all {m : ℕ} (t : Fin m→Terms v) : Terms v := (List.ofFn t).flatten
@[simp] theorem value_all {m : ℕ} (p : Fin v→Point) (t : Fin m→Terms v) : value p (all t)=∑ i,value p (t i) := by
  have run (l : List (Terms v)) : value p l.flatten=(l.map (value p)).sum := by
    induction l with
    | nil => rfl
    | cons t l ih => simp [ih]
  rw [all,run,List.map_ofFn,List.sum_ofFn]
  rfl

def Atom.lift {m : ℕ} (f : Fin v→Fin m) : Atom v→Atom m
  | .sq a b => .sq (f a) (f b)
  | .scalar a b => .scalar (f a) (f b)
  | .determinant a b => .determinant (f a) (f b)
def lift {m : ℕ} (f : Fin v→Fin m) (L : Terms v) : Terms m := L.map (fun (c,a) => (c,a.lift f))
@[simp] theorem eval_lift {m : ℕ} (f : Fin v→Fin m) (p : Fin m→Point) (L : Terms v) :
    value p (lift f L)=value (p∘f) L := by
  have same (a : Atom v) : (a.lift f).value p=a.value (p∘f) := by cases a <;> rfl
  simp [value,lift,List.map_map,Function.comp_def,same]

theorem nonnegative {L : Terms v} (ok : pd L=true) (z : Fin v→Point) : 0≤value z L := by
  have table : ((Exact.Certificate.FiniteTable.materialize (matrix L)).get : M v) = matrix L :=
    Exact.Certificate.FiniteTable.materialize_get (matrix L)
  have check : Exact.Matrix.RationalLDL.check (matrix L) = true := by
    simpa only [pd, table] using ok
  have hp := (Exact.Matrix.RationalLDL.check_sound (matrix L) check).posSemidef.dotProduct_mulVec_nonneg (coords z)
  rw [←value_eq]
  simpa [qEval,Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] using hp

end
theorem cancel {ι : Type*} [Fintype ι] {k : ι→ι→ℝ} (rows : ∀ i, (∑ j,k i j)=0) (cols : ∀ j, (∑ i,k i j)=0)
    (u v : ι→ℝ) (a : ℝ) : ∑ i,∑ j,k i j*(u i+v j+a)=0 := by
  simp only [mul_add,Finset.sum_add_distrib]
  have left : (∑ i,∑ j,k i j*u i)=0 := by simp only [←Finset.sum_mul,rows,zero_mul,Finset.sum_const_zero]
  have right : (∑ i,∑ j,k i j*v j)=0 := by
    rw [Finset.sum_comm];simp only [←Finset.sum_mul,cols,zero_mul,Finset.sum_const_zero]
  rw [left,right];simp only [←Finset.sum_mul,rows,zero_mul,Finset.sum_const_zero,add_zero]

end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
