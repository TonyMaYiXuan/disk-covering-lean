module

public import DiskCovering.N29.Lower.B16.K9.PlainFirst
public import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.B16.K9.PlainFirst
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaForm
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form (Terms Atom matrix atom pd)
open scoped Classical BigOperators
noncomputable section

def otherPure := (List.finRange 7).all fun i => if i=0 then true else checked i
def otherJoint := (List.finRange 64).all fun i => if i=0 then true else Exact.Matrix.RationalLDL.check (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.matrix (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.tickets.get i))

private def polyTerms {m : ℕ} [NeZero m] (v : Fin m → DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node) : Terms 66 :=
  Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all fun j : Fin m => atom (.determinant (v j) (v (j + 1)))

private def detSumTerms (t : Fin 71) (i : O) : Terms 66 :=
  [(1, .determinant (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i + 1))),
   (1, .determinant (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner (i + 1)) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector t i))),
   (1, .determinant (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector t i)) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner i))]

private def rowTerms (t : Fin 71) : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row → Terms 66
  | .rod l => atom (.sq (ends t l).1 (ends t l).2)
  | .unit i => atom (.scalar (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i))
  | .whole => Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (1 / 2) (polyTerms DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner)
  | .rest => Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (1 / 2) (polyTerms DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner ++ Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (-1) (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all fun i => detSumTerms t i))
  | .central => Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (1 / 2) (polyTerms DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell)
  | .winding => Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all fun i : O =>
      [(DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal, .scalar (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i)),
       (2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart, .scalar (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (i + 2))),
       (-(2 * DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart), .determinant (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (i + 2)))]

private def ticketTerms (t : DiskCovering.N29.Lower.B16.Classification.SixteenPrice.Ticket) : Terms 66 :=
  Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all fun a : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Index => Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.money t (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.atIndex a)) (rowTerms t.index (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.atIndex a))

private theorem matrix_append (L₁ L₂ : Terms 66) (i j : Fin 132) :
    matrix (L₁ ++ L₂) i j = matrix L₁ i j + matrix L₂ i j := by
  simp [matrix, List.map_append, List.sum_append]

private theorem matrix_weight (c : ℚ) (L : Terms 66) (i j : Fin 132) :
    matrix (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight c L) i j = c * matrix L i j := by
  induction L with
  | nil => simp [matrix, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight]
  | cons x xs ih =>
    simp only [matrix, Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.weight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

private theorem matrix_all {m : ℕ} (f : Fin m → Terms 66) (i j : Fin 132) :
    matrix (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all f) i j = ∑ k : Fin m, matrix (f k) i j := by
  have hflat : ∀ (l : List (Terms 66)), matrix l.flatten i j = (l.map fun L => matrix L i j).sum := by
    intro l
    induction l with
    | nil => simp [matrix]
    | cons x xs ih => simp [matrix_append, ih]
  rw [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.all, hflat, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem norm_eq_scalar (a : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node) (i j : Fin 132) :
    DiskCovering.N29.Lower.B16.Classification.SixteenJoint.norm a i j = (Atom.scalar a a).mat i j := by
  unfold DiskCovering.N29.Lower.B16.Classification.SixteenJoint.norm Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat DiskCovering.Energy.Graph.JointQuadraticForm.outer DiskCovering.Energy.Graph.JointQuadraticForm.symOuter
  change (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a j + Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a j) =
    ((Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a j + Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis false a j) / 2 +
     (Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a j + Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a i * Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis true a j) / 2)
  ring

private theorem polyTerms_eq {m : ℕ} [NeZero m] (v : Fin m → DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node) (i j : Fin 132) :
    matrix (polyTerms v) i j = DiskCovering.N29.Lower.B16.Classification.SixteenJoint.polygon (fun a b => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det a b i j) v := by
  rw [polyTerms, matrix_all]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [matrix, atom]; rfl

private theorem rowTerms_eq (t : Fin 71) (r : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Row) (i j : Fin 132) :
    matrix (rowTerms t r) i j = DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry t r i j := by
  cases r with
  | rod l => simp [rowTerms, matrix, atom, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value]; rfl
  | unit a => simp [rowTerms, matrix, atom, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value, norm_eq_scalar]
  | whole =>
    simp only [rowTerms, matrix_weight, polyTerms_eq, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value, id]
  | rest =>
    simp only [rowTerms, matrix_weight, matrix_append, polyTerms_eq, matrix_all,
      DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value, id]
    have hdet : ∀ a : O, matrix (detSumTerms t a) i j = DiskCovering.N29.Lower.B16.Classification.SixteenPrice.detSum (fun u v => DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det u v i j) t a := by
      intro a
      simp only [detSumTerms, matrix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        one_mul, add_zero, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.detSum]
      rw [← add_assoc]; rfl
    simp_rw [hdet]; ring
  | central =>
    simp only [rowTerms, matrix_weight, polyTerms_eq, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value, id]
  | winding =>
    simp only [rowTerms, matrix_all, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.entry, DiskCovering.N29.Lower.B16.Classification.SixteenPrice.value, id]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [matrix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hgram : (Atom.scalar (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor a) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (a + 2))).mat i j =
        DiskCovering.N29.Lower.B16.Classification.SixteenJoint.gram (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor a) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (a + 2)) i j := rfl
    have hdet : (Atom.determinant (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor a) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (a + 2))).mat i j =
        DiskCovering.N29.Lower.B16.Classification.SixteenJoint.det (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor a) (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (a + 2)) i j := rfl
    rw [← norm_eq_scalar, hgram, hdet]
    ring

private theorem ticketTerms_matrix (t : DiskCovering.N29.Lower.B16.Classification.SixteenPrice.Ticket) :
    matrix (ticketTerms t) = DiskCovering.N29.Lower.B16.Classification.SixteenPrice.matrix t := by
  funext i j
  rw [ticketTerms, matrix_all]
  unfold DiskCovering.N29.Lower.B16.Classification.SixteenPrice.matrix
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [matrix_weight, rowTerms_eq]

private def addEntry66 (M : Array (Array Int)) (r c : Nat) (d : Int) : Array (Array Int) :=
  let row := M.getD r #[]
  M.set! r (row.set! c (row.getD c 0 + d))

private theorem addEntry66_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) : (addEntry66 M r c d).size = n := by
  unfold addEntry66; rw [Array.size_set!, hM]

private theorem addEntry66_row_size {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) :
    ∀ i < n, ((addEntry66 M r c d).getD i #[]).size = n := by
  intro i hi
  unfold addEntry66
  rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hir : i = r
  · subst hir
    have h1 : i < M.size := by omega
    rw [ite_eq_left rfl, ite_eq_left h1, Option.getD_some, Array.size_set!]
    exact hR i hi
  · rw [ite_eq_right (Ne.symm hir), ← Array.getD_eq_getD_getElem?]
    exact hR i hi

private theorem addEntry66_getD {M : Array (Array Int)} {n : Nat} (r c : Nat) (d : Int)
    (hM : M.size = n) (hR : ∀ i < n, (M.getD i #[]).size = n) (hr : r < n) (hc : c < n)
    (i j : Fin n) :
    ((addEntry66 M r c d).getD i.val #[]).getD j.val 0 =
      (M.getD i.val #[]).getD j.val 0 + (if i.val = r ∧ j.val = c then d else 0) := by
  unfold addEntry66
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

private def addAtom66 (v : ℕ) (M : Array (Array Int)) (k : Int) : Atom v → Array (Array Int)
  | .sq a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let k2 := 2 * k
    let M := addEntry66 M ax ax k2
    let M := addEntry66 M bx bx k2
    let M := addEntry66 M ax bx (-k2)
    let M := addEntry66 M bx ax (-k2)
    let M := addEntry66 M ay ay k2
    let M := addEntry66 M by_ by_ k2
    let M := addEntry66 M ay by_ (-k2)
    addEntry66 M by_ ay (-k2)
  | .scalar a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntry66 M ax bx k
    let M := addEntry66 M bx ax k
    let M := addEntry66 M ay by_ k
    addEntry66 M by_ ay k
  | .determinant a b =>
    let ax := a.val; let ay := v + a.val
    let bx := b.val; let by_ := v + b.val
    let M := addEntry66 M ax by_ k
    let M := addEntry66 M by_ ax k
    let M := addEntry66 M ay bx (-k)
    addEntry66 M bx ay (-k)

private theorem addAtom66_size (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) :
    (addAtom66 v M k a).size = v + v ∧ ∀ i < v + v, ((addAtom66 v M k a).getD i #[]).size = v + v := by
  have step : ∀ {A : Array (Array Int)} (r c : Nat) (d : Int),
      A.size = v + v ∧ (∀ i < v + v, (A.getD i #[]).size = v + v) → r < v + v →
      (addEntry66 A r c d).size = v + v ∧ ∀ i < v + v, ((addEntry66 A r c d).getD i #[]).size = v + v :=
    fun r c d h hr => ⟨addEntry66_size r c d h.1, addEntry66_row_size r c d h.1 h.2 hr⟩
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp1) hq1) hp2) hq2) hp2) hq2
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq1) hp2) hq2
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ ⟨hM, hR⟩ hp1) hq2) hp2) hq1

private theorem sq_part_eq66 {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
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

private theorem sym_part_eq66 {v : ℕ} (r1 r2 : Nat) (k : ℚ) (i j : Fin (v + v)) :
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

private theorem basis_val_eq66 {v : ℕ} (b : Bool) (p : Fin v) (i : Fin (v + v)) :
    Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis b p i = if i.val = (if b then v + p.val else p.val) then 1 else 0 := by
  unfold Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.basis Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.ix
  cases b <;> simp [Fin.ext_iff]

private theorem addAtom66_getD (v : ℕ) {M : Array (Array Int)} (hM : M.size = v + v)
    (hR : ∀ i < v + v, (M.getD i #[]).size = v + v) (k : Int) (a : Atom v) (i j : Fin (v + v)) :
    (((addAtom66 v M k a).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + 2 * (k : ℚ) * a.mat i j := by
  cases a with
  | sq p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    have s1 := addEntry66_size p.val p.val (2 * k) hM
    have r1 := addEntry66_row_size p.val p.val (2 * k) hM hR hp1
    have s2 := addEntry66_size q.val q.val (2 * k) s1
    have r2 := addEntry66_row_size q.val q.val (2 * k) s1 r1 hq1
    have s3 := addEntry66_size p.val q.val (-(2 * k)) s2
    have r3 := addEntry66_row_size p.val q.val (-(2 * k)) s2 r2 hp1
    have s4 := addEntry66_size q.val p.val (-(2 * k)) s3
    have r4 := addEntry66_row_size q.val p.val (-(2 * k)) s3 r3 hq1
    have s5 := addEntry66_size (v + p.val) (v + p.val) (2 * k) s4
    have r5 := addEntry66_row_size (v + p.val) (v + p.val) (2 * k) s4 r4 hp2
    have s6 := addEntry66_size (v + q.val) (v + q.val) (2 * k) s5
    have r6 := addEntry66_row_size (v + q.val) (v + q.val) (2 * k) s5 r5 hq2
    have s7 := addEntry66_size (v + p.val) (v + q.val) (-(2 * k)) s6
    have r7 := addEntry66_row_size (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2
    rw [addEntry66_getD (v + q.val) (v + p.val) (-(2 * k)) s7 r7 hq2 hp2,
        addEntry66_getD (v + p.val) (v + q.val) (-(2 * k)) s6 r6 hp2 hq2,
        addEntry66_getD (v + q.val) (v + q.val) (2 * k) s5 r5 hq2 hq2,
        addEntry66_getD (v + p.val) (v + p.val) (2 * k) s4 r4 hp2 hp2,
        addEntry66_getD q.val p.val (-(2 * k)) s3 r3 hq1 hp1,
        addEntry66_getD p.val q.val (-(2 * k)) s2 r2 hp1 hq1,
        addEntry66_getD q.val q.val (2 * k) s1 r1 hq1 hq1,
        addEntry66_getD p.val p.val (2 * k) hM hR hp1 hp1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, Int.cast_zero]
    have hx := sq_part_eq66 p.val q.val (k : ℚ) i j
    have hy := sq_part_eq66 (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.outer, basis_val_eq66,
      Bool.false_eq_true, ite_false, ite_true]
    linarith
  | scalar p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    have s1 := addEntry66_size p.val q.val k hM
    have r1 := addEntry66_row_size p.val q.val k hM hR hp1
    have s2 := addEntry66_size q.val p.val k s1
    have r2 := addEntry66_row_size q.val p.val k s1 r1 hq1
    have s3 := addEntry66_size (v + p.val) (v + q.val) k s2
    have r3 := addEntry66_row_size (v + p.val) (v + q.val) k s2 r2 hp2
    rw [addEntry66_getD (v + q.val) (v + p.val) k s3 r3 hq2 hp2,
        addEntry66_getD (v + p.val) (v + q.val) k s2 r2 hp2 hq2,
        addEntry66_getD q.val p.val k s1 r1 hq1 hp1,
        addEntry66_getD p.val q.val k hM hR hp1 hq1]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_zero]
    have hx := sym_part_eq66 p.val q.val (k : ℚ) i j
    have hy := sym_part_eq66 (v + p.val) (v + q.val) (k : ℚ) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eq66,
      Bool.false_eq_true, ite_false, ite_true]
    linarith
  | determinant p q =>
    have hp1 : p.val < v + v := by omega
    have hq1 : q.val < v + v := by omega
    have hp2 : v + p.val < v + v := by omega
    have hq2 : v + q.val < v + v := by omega
    unfold addAtom66; dsimp only
    have s1 := addEntry66_size p.val (v + q.val) k hM
    have r1 := addEntry66_row_size p.val (v + q.val) k hM hR hp1
    have s2 := addEntry66_size (v + q.val) p.val k s1
    have r2 := addEntry66_row_size (v + q.val) p.val k s1 r1 hq2
    have s3 := addEntry66_size (v + p.val) q.val (-k) s2
    have r3 := addEntry66_row_size (v + p.val) q.val (-k) s2 r2 hp2
    rw [addEntry66_getD q.val (v + p.val) (-k) s3 r3 hq1 hp2,
        addEntry66_getD (v + p.val) q.val (-k) s2 r2 hp2 hq1,
        addEntry66_getD (v + q.val) p.val k s1 r1 hq2 hp1,
        addEntry66_getD p.val (v + q.val) k hM hR hp1 hq2]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_neg, Int.cast_zero]
    have h1 := sym_part_eq66 p.val (v + q.val) (k : ℚ) i j
    have h2 := sym_part_eq66 (v + p.val) q.val (-(k : ℚ)) i j
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.mat, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, basis_val_eq66,
      Bool.false_eq_true, ite_false, ite_true]
    linarith

private def lcmDen66 {v : ℕ} : Terms v → ℕ
  | [] => 1
  | t :: rest => Nat.lcm t.1.den (lcmDen66 rest)

private theorem lcmDen66_pos {v : ℕ} (L : Terms v) : 0 < lcmDen66 L := by
  induction L with
  | nil => simp [lcmDen66]
  | cons t rest ih => exact Nat.lcm_pos t.1.den_pos ih

private theorem lcmDen66_dvd {v : ℕ} (L : Terms v) : ∀ t ∈ L, t.1.den ∣ lcmDen66 L := by
  induction L with
  | nil => intro t ht; cases ht
  | cons t rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih x hrest) (Nat.dvd_lcm_right _ _)

private def scaleCoeff66 (den : ℕ) (q : ℚ) : ℤ :=
  q.num * ((den / q.den : ℕ) : ℤ)

private theorem scaleCoeff66_eq (den : ℕ) (q : ℚ) (hdvd : q.den ∣ den) :
    ((scaleCoeff66 den q : ℤ) : ℚ) = (den : ℚ) * q := by
  unfold scaleCoeff66
  have hmul : den / q.den * q.den = den := Nat.div_mul_cancel hdvd
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcast : ((den / q.den : ℕ) : ℚ) * (q.den : ℚ) = (den : ℚ) := by exact_mod_cast hmul
  conv_rhs => rw [hq]
  rw [Int.cast_mul, Int.cast_natCast]
  field_simp [hden0]
  rw [← hcast]; ring

private def buildIntMatrix66Aux (v : ℕ) (den : ℕ) (M : Array (Array Int)) :
    Terms v → Array (Array Int)
  | [] => M
  | (c, a) :: rest => buildIntMatrix66Aux v den (addAtom66 v M (scaleCoeff66 den c) a) rest

private theorem buildIntMatrix66Aux_getD (v : ℕ) (den : ℕ) (M : Array (Array Int))
    (hM : M.size = v + v) (hR : ∀ i < v + v, (M.getD i #[]).size = v + v)
    (L : Terms v) (hdvd : ∀ t ∈ L, t.1.den ∣ den) (i j : Fin (v + v)) :
    (((buildIntMatrix66Aux v den M L).getD i.val #[]).getD j.val 0 : ℚ) =
      ((M.getD i.val #[]).getD j.val 0 : ℚ) + (2 * (den : ℤ) : ℚ) * matrix L i j := by
  induction L generalizing M with
  | nil => simp [buildIntMatrix66Aux, matrix]
  | cons t rest ih =>
    rcases t with ⟨c, a⟩
    have hsz := addAtom66_size v hM hR (scaleCoeff66 den c) a
    have hrest : ∀ x ∈ rest, x.1.den ∣ den := fun x hx => hdvd x (List.mem_cons_of_mem _ hx)
    have hc : c.den ∣ den := hdvd (c, a) (List.mem_cons_self ..)
    unfold buildIntMatrix66Aux
    rw [ih _ hsz.1 hsz.2 hrest, addAtom66_getD v hM hR (scaleCoeff66 den c) a i j,
      scaleCoeff66_eq den c hc]
    simp only [matrix, List.map_cons, List.sum_cons, Int.cast_natCast]
    ring

@[no_expose] private def buildIntMatrix66 (v : ℕ) (L : Terms v) : Int × Array (Array Int) :=
  let den := lcmDen66 L
  let zero := Array.replicate (v + v) (Array.replicate (v + v) 0)
  (2 * (den : Int), buildIntMatrix66Aux v den zero L)

private theorem buildIntMatrix66_pos (v : ℕ) (L : Terms v) :
    0 < (buildIntMatrix66 v L).1 := by
  unfold buildIntMatrix66; dsimp only
  have := lcmDen66_pos L; omega

private theorem buildIntMatrix66_getD (v : ℕ) (L : Terms v) (i j : Fin (v + v)) :
    ((((buildIntMatrix66 v L).2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
      ((buildIntMatrix66 v L).1 : ℚ) * matrix L i j := by
  unfold buildIntMatrix66
  dsimp only
  have hM : (Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).size = v + v := by simp
  have hR : ∀ k < v + v, ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD k #[]).size = v + v := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left hk, Option.getD_some, Array.size_replicate]
  have h0 : ((Array.replicate (v + v) (Array.replicate (v + v) (0 : Int))).getD i.val #[]).getD j.val 0 = 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, i.isLt, j.isLt, ite_true, Option.getD_some]
  rw [buildIntMatrix66Aux_getD v (lcmDen66 L) _ hM hR L (lcmDen66_dvd L) i j,
    h0, Int.cast_zero, zero_add]
  push_cast; rfl

private def divRound66 (num den : Int) : Int :=
  if num ≥ 0 then (num + den / 2) / den else -((-num + den / 2) / den)

private def tryChol66 (n : Nat) (S eps : Int) (B : Array (Array Int)) : Option (Array (Array Int)) := Id.run do
  let S2 : Int := S * S
  let mut C : Array (Array Int) := Array.replicate n (Array.replicate n 0)
  for j in [0:n] do
    let bj := B.getD j #[]
    let cj := C.getD j #[]
    let mut diag : Int := S2 * bj.getD j 0 - eps
    for k in [0:j] do
      let cjk := cj.getD k 0
      if cjk != 0 then diag := diag - cjk * cjk
    if diag ≤ 0 then return none
    let d : Int := (Nat.sqrt diag.toNat : Int)
    if d ≤ 0 then return none
    C := C.set! j (cj.set! j d)
    let cj := C.getD j #[]
    for i in [j+1:n] do
      let ci := C.getD i #[]
      let mut s : Int := S2 * (B.getD i #[]).getD j 0
      for k in [0:j] do
        let cik := ci.getD k 0
        let cjk := cj.getD k 0
        if cik != 0 && cjk != 0 then s := s - cik * cjk
      if s != 0 then
        C := C.set! i (ci.set! j (divRound66 s d))
  return some C

private def pdJoint66Loop (n : Nat) (S : Int) (B : Array (Array Int)) : Nat → Int → Bool
  | 0, _ => false
  | k + 1, eps =>
    match tryChol66 n S eps B with
    | some C => Lower.NativeKernel.Matrix.certifyIntPD n S B C
    | none => pdJoint66Loop n S B k (eps / 4)

private theorem pdJoint66Loop_sound (n : Nat) (S : Int) (hS : 0 < S) (B : Array (Array Int))
    (k : Nat) (eps : Int) (h : pdJoint66Loop n S B k eps = true) :
    (∀ i j : Fin n, (B.getD i.val #[]).getD j.val 0 = (B.getD j.val #[]).getD i.val 0) ∧
    (∀ x : Fin n → ℚ, x ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, x i * (((B.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
  induction k generalizing eps with
  | zero => simp [pdJoint66Loop] at h
  | succ k ih =>
    unfold pdJoint66Loop at h
    cases hC : tryChol66 n S eps B with
    | none =>
      simp only [hC] at h
      exact ih (eps / 4) h
    | some C =>
      simp only [hC] at h
      exact Lower.Classification.NativeBridge.certifyIntPD_sound n S hS B C h

@[no_expose] private def pdJoint66 (L : Terms 66) : Bool :=
  let (qden, B) := buildIntMatrix66 66 L
  let eps0 := qden / 100000000000
  if pdJoint66Loop 132 1024 B 20 (1024 * 1024 * eps0) then true
  else if pdJoint66Loop 132 1000000 B 30 (1000000 * 1000000 * eps0) then true
  else pdJoint66Loop 132 1000000000000 B 45 (1000000000000 * 1000000000000 * eps0)

private theorem pdJoint66_sound (L : Terms 66) (h : pdJoint66 L = true) : pd L = true := by
  unfold pdJoint66 at h
  dsimp only at h
  set M := buildIntMatrix66 66 L
  have hQ : (0 : Int) < M.1 := buildIntMatrix66_pos 66 L
  have hB := buildIntMatrix66_getD 66 L
  have hPD : (∀ i j : Fin 132, (M.2.getD i.val #[]).getD j.val 0 = (M.2.getD j.val #[]).getD i.val 0) ∧
      (∀ x : Fin 132 → ℚ, x ≠ 0 →
        0 < ∑ i : Fin 132, ∑ j : Fin 132, x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j) := by
    split at h
    · exact pdJoint66Loop_sound 132 1024 (by decide) M.2 20 _ ‹_›
    · split at h
      · exact pdJoint66Loop_sound 132 1000000 (by decide) M.2 30 _ ‹_›
      · exact pdJoint66Loop_sound 132 1000000000000 (by decide) M.2 45 _ h
  obtain ⟨hSymB, hPDB⟩ := hPD
  have hQpos : (0 : ℚ) < (M.1 : ℚ) := by exact_mod_cast hQ
  have hSymA : ∀ i j : Fin 132, matrix L i j = matrix L j i := by
    intro i j
    have h1 := hB i j
    have h2 := hB j i
    have h3 : (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) =
        (((M.2.getD j.val #[]).getD i.val 0 : Int) : ℚ) := by exact_mod_cast hSymB i j
    nlinarith
  have hPDA : ∀ x : Fin 132 → ℚ, x ≠ 0 → 0 < ∑ i : Fin 132, ∑ j : Fin 132, x i * matrix L i j * x j := by
    intro x hx
    have hpos := hPDB x hx
    have hEq : ∑ i : Fin 132, ∑ j : Fin 132, x i * (((M.2.getD i.val #[]).getD j.val 0 : Int) : ℚ) * x j =
        (M.1 : ℚ) * ∑ i : Fin 132, ∑ j : Fin 132, x i * matrix L i j * x j := by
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

private theorem pdFast66_eq (L : Terms 66) :
    (if pdJoint66 L then true else pd L) = pd L := by
  cases h : pdJoint66 L with
  | false => rfl
  | true => exact (pdJoint66_sound L h).symm

@[no_expose] def otherJointFast : Bool :=
  (List.finRange 64).all fun i =>
    if i = 0 then true
    else
      let L := ticketTerms (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.tickets.get i)
      if pdJoint66 L then true else pd L

@[csimp] theorem otherJoint_eq_fast : otherJoint = otherJointFast := by
  unfold otherJoint otherJointFast
  apply congrArg (List.all (List.finRange 64))
  funext i
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ite_false]
    rw [pdFast66_eq, pd]
    apply congrArg Exact.Matrix.RationalLDL.check
    exact ((Exact.Certificate.FiniteTable.materialize_get _).trans (ticketTerms_matrix _)).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem paid : otherPure=true := by native_decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem joint : otherJoint=true := by native_decide

theorem no_annulus {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}
    (B : BoundWord A hb) (Y : Measured A) (H : Physical B.pose.row (z B Y) r)
    (row : DiskCovering.N29.Lower.B16.Classification.SixteenPrice.Remaining B.pose.row) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  rcases row with ⟨i,same⟩|⟨j,nz,_,fail⟩
  · obtain ⟨g,ord⟩ := original_order B Y
    have yes : checked i=true := by
      by_cases zero : i=0
      · simpa only [zero] using first
      · simpa only [zero,ite_false] using List.all_eq_true.mp paid i (List.mem_finRange i)
    have value : Physical (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.scalar.get i) (z B Y) r := by rw [same];exact H
    exact exclude i value ord hr hu yes
  · have yes := List.all_eq_true.mp joint j (List.mem_finRange j)
    simp only [nz,ite_false,fail,Bool.false_eq_true] at yes
end
end DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
