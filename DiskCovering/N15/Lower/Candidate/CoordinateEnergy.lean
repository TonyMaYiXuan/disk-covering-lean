module

public import DiskCovering.N15.Lower.Candidate.StressReplay
public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.N15.Lower.Candidate
open Geometry.Basic (sqNorm vsub)

open scoped BigOperators
open Exact.Matrix.FiniteQuadraticForm

def extendD (d : Fin 76 → ℝ) (i : Nat) : ℝ :=
  if hi : i < 76 then d ⟨i,hi⟩ else 0

def pointDelta (d : Fin 76 → ℝ) (v : Nat) : Point :=
  if v = 0 then (0,0) else (extendD d (2*(v-1)),extendD d (2*(v-1)+1))

def component (p : Point) (a : Fin 2) : ℝ := if a.val = 0 then p.1 else p.2

def nodeBasis (v : Nat) (a : Fin 2) (i : Fin 76) : ℝ :=
  if i.val/2+1 = v ∧ i.val%2 = a.val then 1 else 0

theorem node_selection (d : Fin 76 → ℝ) (v : Nat) (hv : v < 39) (a : Fin 2) :
    (∑ i,nodeBasis v a i*d i) = component (pointDelta d v) a := by
  by_cases hv0 : v = 0
  · subst v
    have hz (i : Fin 76) : nodeBasis 0 a i = 0 := by
      simp [nodeBasis]
    simp [hz,pointDelta,component]
  · have ha : a.val < 2 := a.isLt
    have hind : 2*(v-1)+a.val < 76 := by omega
    let j : Fin 76 := ⟨2*(v-1)+a.val,hind⟩
    have heq (i : Fin 76) : (i.val/2+1 = v ∧ i.val%2 = a.val) ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        dsimp [j]
        omega
      · intro h
        subst i
        dsimp [j]
        constructor <;> omega
    have hsum : (∑ i,nodeBasis v a i*d i) = d j := by
      simp [nodeBasis,heq]
    rw [hsum]
    have h0 : 2*(v-1) < 76 := by omega
    have h1 : 2*(v-1)+1 < 76 := by omega
    fin_cases a <;> simp [component,pointDelta,hv0,extendD,j,h0,h1]

def edgeBasis (e : Fin 61) (a : Fin 2) (i : Fin 76) : ℝ :=
  nodeBasis (rod e).1 a i-nodeBasis (rod e).2 a i

theorem rod_endpoints : ∀ e : Fin 61,(rod e).1 < 39 ∧ (rod e).2 < 39 := by
  decide +kernel

theorem edge_selection (d : Fin 76 → ℝ) (e : Fin 61) (a : Fin 2) :
    (∑ i,edgeBasis e a i*d i) =
      component (vsub (pointDelta d (rod e).1) (pointDelta d (rod e).2)) a := by
  simp only [edgeBasis,sub_mul,Finset.sum_sub_distrib]
  rw [node_selection d _ (rod_endpoints e).1 a,
    node_selection d _ (rod_endpoints e).2 a]
  fin_cases a <;> simp [component,vsub]

theorem edgeBasis_eq (e : Fin 61) (a : Fin 2) (i : Fin 76) :
    edgeBasis e a i = if i.val%2 = a.val then (incidence e i : ℝ) else 0 := by
  by_cases ha : i.val%2 = a.val <;>
    by_cases hu : (rod e).1 = i.val/2+1 <;>
    by_cases hv : (rod e).2 = i.val/2+1 <;>
    simp [edgeBasis,nodeBasis,incidence,ha,hu,hv,
      eq_comm (a := i.val/2+1) (b := (rod e).1),
      eq_comm (a := i.val/2+1) (b := (rod e).2)]

theorem edge_covariance (e : Fin 61) (i j : Fin 76) :
    (∑ a : Fin 2,edgeBasis e a i*edgeBasis e a j) =
      if i.val%2 = j.val%2 then (incidence e i : ℝ)*(incidence e j : ℝ) else 0 := by
  by_cases hi : i.val%2 = 0
  · by_cases hj : j.val%2 = 0
    · simp [Fin.sum_univ_succ,edgeBasis_eq,hi,hj]
    · have hj1 : j.val%2 = 1 := by omega
      simp [Fin.sum_univ_succ,edgeBasis_eq,hi,hj1]
  · have hi1 : i.val%2 = 1 := by omega
    by_cases hj : j.val%2 = 0
    · simp [Fin.sum_univ_succ,edgeBasis_eq,hi1,hj]
    · have hj1 : j.val%2 = 1 := by omega
      simp [Fin.sum_univ_succ,edgeBasis_eq,hi1,hj1]

theorem rootWeight_eq (z : Root.Vector) (e : Fin 61) :
    rootValue z (77+e.val) = Root.weight z e := by
  have hi : 77+e.val < 148 := by omega
  simp [rootValue,Root.extend,Root.weight,hi]

theorem rootMultiplier_eq (z : Root.Vector) (a : Fin 10) :
    rootValue z (138+a.val) = Root.anchorMultiplier z a := by
  have hi : 138+a.val < 148 := by omega
  simp [rootValue,Root.extend,Root.anchorMultiplier,hi]

noncomputable def graphMatrix (z : Root.Vector) (i j : Fin 76) : ℝ :=
  ∑ e : Fin 61,Root.weight z e*
    (if i.val%2 = j.val%2 then (incidence e i : ℝ)*(incidence e j : ℝ) else 0)

theorem quad_graphMatrix (z : Root.Vector) (d : Fin 76 → ℝ) :
    quad (graphMatrix z) d =
      ∑ e : Fin 61,Root.weight z e*
        sqDist (pointDelta d (rod e).1) (pointDelta d (rod e).2) := by
  have hfactor (i j : Fin 76) : graphMatrix z i j =
      ∑ p : Fin 61 × Fin 2,
        Root.weight z p.1*edgeBasis p.1 p.2 i*edgeBasis p.1 p.2 j := by
    simp only [Fintype.sum_prod_type,graphMatrix]
    apply Finset.sum_congr rfl
    intro e _
    rw [← edge_covariance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have h := quad_gram_identity (graphMatrix z)
    (fun p : Fin 61 × Fin 2 => edgeBasis p.1 p.2)
    (fun p : Fin 61 × Fin 2 => Root.weight z p.1) hfactor d
  rw [h,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ a : Fin 2,Root.weight z e*(∑ i,edgeBasis e a i*d i)^2) = _
  simp_rw [edge_selection]
  simp [Fin.sum_univ_succ,component,vsub,sqDist]; ring

theorem quad_add (A B : Fin 76 → Fin 76 → ℝ) (d : Fin 76 → ℝ) :
    quad (fun i j => A i j+B i j) d = quad A d+quad B d := by
  simp only [quad,add_mul,Finset.sum_add_distrib]

theorem quad_scale (s : ℝ) (A : Fin 76 → Fin 76 → ℝ) (d : Fin 76 → ℝ) :
    quad (fun i j => s*A i j) d = s*quad A d := by
  simp only [quad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_diagonal (a : Fin 76 → ℝ) (d : Fin 76 → ℝ) :
    quad (fun i j => if i = j then a i else 0) d = ∑ i,a i*(d i)^2 := by
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,pow_two,mul_assoc]

noncomputable def pinMatrix (z : Root.Vector) (i j : Fin 76) : ℝ :=
  if i = j ∧ i.val<20 then rootValue z (138+i.val/2) else 0

def anchorProjection (i j : Fin 76) : ℝ := if i = j ∧ i.val<20 then 1 else 0

theorem quad_pinMatrix (z : Root.Vector) (d : Fin 76 → ℝ) :
    quad (pinMatrix z) d = ∑ a : Fin 10,
      Root.anchorMultiplier z a*sqNorm (pointDelta d (a.val+1)) := by
  have heq : pinMatrix z = (fun i j : Fin 76 =>
      if i = j then (if i.val<20 then rootValue z (138+i.val/2) else 0) else 0) := by
    funext i j
    by_cases h : i = j <;> simp [pinMatrix,h]
  rw [heq,quad_diagonal]
  norm_num [Fin.sum_univ_succ,Fin.succ,pointDelta,extendD,sqNorm,rootValue,Root.extend,
    Root.anchorMultiplier]; ring

theorem quad_anchorProjection (d : Fin 76 → ℝ) :
    quad anchorProjection d = ∑ a : Fin 10,sqNorm (pointDelta d (a.val+1)) := by
  have heq : anchorProjection = (fun i j : Fin 76 =>
      if i = j then (if i.val<20 then 1 else 0) else 0) := by
    funext i j
    by_cases h : i = j <;> simp [anchorProjection,h]
  rw [heq,quad_diagonal]
  norm_num [Fin.sum_univ_succ,Fin.succ,pointDelta,extendD,sqNorm]; ring

theorem quad_laplacian (z : Root.Vector) (d : Fin 76 → ℝ) :
    quad (laplacian z) d =
      (∑ e : Fin 61,Root.weight z e*
        sqDist (pointDelta d (rod e).1) (pointDelta d (rod e).2)) +
      ∑ a : Fin 10,Root.anchorMultiplier z a*sqNorm (pointDelta d (a.val+1)) := by
  have heq : laplacian z = (fun i j => graphMatrix z i j+pinMatrix z i j) := by
    funext i j
    simp only [laplacian,graphMatrix,pinMatrix,rootWeight_eq]
  rw [heq,quad_add,quad_graphMatrix,quad_pinMatrix]

abbrev rodRow (e : Fin 61) : Fin 71 := Fin.castAdd 10 e
abbrev circleRow (a : Fin 10) : Fin 71 := Fin.natAdd 61 a

noncomputable def rowWork (z : Root.Vector) (d : Fin 76 → ℝ) (k : Fin 71) : ℝ :=
  ∑ i,derivativeRow z k i*d i

theorem derivative_energy_split (z : Root.Vector) (d : Fin 76 → ℝ) :
    (∑ k : Fin 71,diagonalWeight z k*(rowWork z d k)^2) =
      (∑ e : Fin 61,(Root.weight z e*rowWork z d (rodRow e))^2) +
      (1/80 : ℝ)^2*(∑ a : Fin 10,(rowWork z d (circleRow a))^2) := by
  rw [Fin.sum_univ_add (a := 61) (b := 10)]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    have he : e.val < 61 := e.isLt
    simp only [rodRow,Fin.val_castAdd,diagonalWeight,he,ite_eq_left,rootWeight_eq]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have h : ¬ 61+a.val < 61 := by omega
    simp [circleRow,diagonalWeight,h]

/-- Exact meaning of the matrix checked by `actual_stress_positive`. -/
theorem stress_matrix_energy (z : Root.Vector) (d : Fin 76 → ℝ) :
    quad (stressMatrix z) d =
      (∑ e : Fin 61,Root.weight z e*
        sqDist (pointDelta d (rod e).1) (pointDelta d (rod e).2)) +
      (∑ a : Fin 10,Root.anchorMultiplier z a*sqNorm (pointDelta d (a.val+1))) +
      300*((∑ e : Fin 61,(Root.weight z e*rowWork z d (rodRow e))^2) +
        (1/80 : ℝ)^2*(∑ a : Fin 10,(rowWork z d (circleRow a))^2)) -
      (9/5000 : ℝ)*(∑ a : Fin 10,sqNorm (pointDelta d (a.val+1))) := by
  let G : Fin 76 → Fin 76 → ℝ := fun i j =>
    ∑ k : Fin 71,diagonalWeight z k*derivativeRow z k i*derivativeRow z k j
  have heq : stressMatrix z = (fun i j =>
      (laplacian z i j+300*G i j)-(9/5000 : ℝ)*anchorProjection i j) := by
    funext i j
    dsimp [stressMatrix,G,anchorProjection]
    split_ifs <;> ring
  rw [heq,quad_sub,quad_add,quad_scale,quad_scale,quad_laplacian,quad_anchorProjection]
  have hG := quad_gram_identity G (derivativeRow z) (diagonalWeight z)
    (fun _ _ => rfl) d
  change quad G d = (∑ k : Fin 71,diagonalWeight z k*(rowWork z d k)^2) at hG
  rw [hG,derivative_energy_split]

end DiskCovering.N15.Lower.Candidate
