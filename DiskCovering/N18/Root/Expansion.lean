module

public import DiskCovering.N18.Root.KKT
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

namespace DiskCovering.N18.Root
open Geometry.Basic (dot sqNorm vadd vsub)
open scoped BigOperators
noncomputable section

namespace Polynomial

def directional (p : Polynomial) (z d : Vector) : ℝ :=
  ∑ i : Dim, p.derivative z i*d i

def quadraticPart (p : Polynomial) (d : Vector) : ℝ :=
  (p.quadratic.map (fun a => (a.2.2 : ℝ)*d a.1*d a.2.1)).sum

/-- Exact degree-two Taylor identity, with the complete quadratic term. -/
theorem eval_add_vector (p : Polynomial) (z d : Vector) :
    p.eval (z+d) = p.eval z+p.directional z d+p.quadraticPart d := by
  have h := p.difference_identity z (z+d) z
  have hd : (z+d)-z=d := by abel
  rw [p.linearAt_eq_sum_derivative,hd] at h
  have hr : p.remainder z (z+d) z = p.quadraticPart d := by
    simp [remainder,quadraticPart,Pi.add_apply,mul_assoc]
  rw [hr] at h
  change p.eval (z+d)-p.eval z=p.directional z d+p.quadraticPart d at h
  linarith

end Polynomial

/-- The displacement of the fixed anchor q₀ is zero, not (1,0). -/
def displacementNode (d : Vector) (n : Fin 46) : Point :=
  if h : n.val=0 then (0,0)
  else (d ⟨2*(n.val-1),by omega⟩,d ⟨2*(n.val-1)+1,by omega⟩)

theorem node_add_vector (z d : Vector) (n : Fin 46) :
    node (z+d) n = vadd (node z n) (displacementNode d n) := by
  by_cases hn : n.val=0 <;> simp [node,displacementNode,hn,vadd,Pi.add_apply]

theorem displacementNode_eq (z d : Vector) (n : Fin 46) :
    displacementNode d n = vsub (node (z+d) n) (node z n) := by
  rw [node_add_vector]
  ext <;> simp [vsub,vadd]

theorem rod_quadraticPart (u v : Fin 46) (d : Vector) :
    (rodPolynomial u v).quadraticPart d =
      sqDist (displacementNode d u) (displacementNode d v) := by
  by_cases hu : u.val=0 <;> by_cases hv : v.val=0
  all_goals
    simp [Polynomial.quadraticPart,rodPolynomial,Polynomial.add,
      squareAffine,coordinateDifference,coordinate,displacementNode,
      hu,hv,sqDist]
  all_goals ring

theorem anchor_quadraticPart (i : Fin 11) (d : Vector) :
    (anchorPolynomial i).quadraticPart d =
      sqNorm (displacementNode d ⟨i.val+1,by omega⟩) := by
  simp [Polynomial.quadraticPart,anchorPolynomial,Polynomial.add,
    squareAffine,coordinate,displacementNode,sqNorm]
  ring

theorem rod_directional (u v : Fin 46) (z d : Vector) :
    (rodPolynomial u v).directional z d =
      2*dot (vsub (node z u) (node z v))
        (vsub (displacementNode d u) (displacementNode d v))-d radiusIndex := by
  have h := (rodPolynomial u v).eval_add_vector z d
  rw [rodPolynomial_eval,rodPolynomial_eval,node_add_vector,node_add_vector,
    rod_quadraticPart] at h
  simp only [Pi.add_apply] at h
  dsimp [sqDist,dot,vsub,vadd] at h ⊢
  nlinarith only [h]

theorem anchor_directional (i : Fin 11) (z d : Vector) :
    (anchorPolynomial i).directional z d =
      2*dot (node z ⟨i.val+1,by omega⟩)
        (displacementNode d ⟨i.val+1,by omega⟩) := by
  have h := (anchorPolynomial i).eval_add_vector z d
  rw [anchorPolynomial_eval,anchorPolynomial_eval,node_add_vector,
    anchor_quadraticPart] at h
  dsimp [sqNorm,dot,vadd] at h ⊢
  nlinarith only [h]

/-- First-order KKT balance after summing against an arbitrary geometric
displacement. Coordinates 90–173 are kept fixed explicitly. -/
theorem weighted_directional_zero (d : Vector)
    (hd : ∀ j : Dim, 90 ≤ j.val → d j=0) :
    (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
      (constraint i).directional vector d) = 0 := by
  have hsum : (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
      (constraint i).directional vector d) =
      ∑ j : Dim, (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
        (constraint i).derivative vector j)*d j := by
    simp only [Polynomial.directional,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [hsum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val<90
  · have h := geometric_coordinate_stationarity ⟨j.val,hj⟩
    change (∑ i : Fin 83, vector ⟨91+i.val,by omega⟩ *
      (constraint i).derivative vector j)=0 at h
    rw [h,zero_mul]
  · rw [hd j (by omega),mul_zero]

end
end DiskCovering.N18.Root
