module

public import DiskCovering.N23.Lower.Candidate.Reflection
public import DiskCovering.N23.Lower.Candidate.Network
public import DiskCovering.N23.Lower.Candidate.KKTCompletion

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Exact transfer from 38 normalized physical multipliers to the actual
99-rod stress.  The input is an ordinary positive solution of A μ = b.
The omitted rotational coordinate is restored by the torque identity; no
symmetry of μ, numerical stress, or additional balance assumption is used. -/

namespace DiskCovering.N23.Lower.Candidate.RootStress
open Root (boundary faceWitness realization realizationAt_boundary realizationAt_center realizationAt_face)
open Energy.Graph (divergence force_work_identity weightedForce)
open Geometry.Basic (dot vsmul vsub)
open DiskCovering.N23.Lower.Candidate.ContactMechanics DiskCovering.N23.Lower.Candidate.Network
open scoped BigOperators Matrix
noncomputable section

abbrev StarRod := (Fin 23 × Fin 3) ⊕ (Fin 15 × Fin 2)

def encode : StarRod → Rod
  | .inl (f,j) => ⟨3*f.val+j.val,by omega⟩
  | .inr (b,j) => ⟨69+2*b.val+j.val,by omega⟩

def decode (e : Rod) : StarRod :=
  if h : e.val < 69 then .inl (⟨e.val/3,by omega⟩,⟨e.val%3,by omega⟩)
  else .inr (⟨(e.val-69)/2,by omega⟩,⟨(e.val-69)%2,by omega⟩)

def rodEquiv : StarRod ≃ Rod where
  toFun := encode
  invFun := decode
  left_inv := by
    have h : ∀ s : StarRod, decode (encode s) = s := by decide +kernel
    exact h
  right_inv := by
    have h : ∀ e : Rod, encode (decode e) = e := by decide +kernel
    exact h

def faceIndex (f : Fin 23) : Fin 38 := Fin.castAdd 15 f
def outerIndex (b : Fin 15) : Fin 38 := Fin.natAdd 23 b

def starWeight (μ : Fin 38 → ℝ) : StarRod → ℝ
  | .inl (f,j) => μ (faceIndex f)*facePrices centers faceWitness f j
  | .inr (b,j) => μ (outerIndex b)*outerPrices centers boundary b j

def weight (μ : Fin 38 → ℝ) (e : Rod) : ℝ := starWeight μ (rodEquiv.symm e)

theorem face_weight (μ : Fin 38 → ℝ) (f : Fin 23) (j : Fin 3) :
    weight μ (encode (.inl (f,j))) = μ (faceIndex f)*facePrices centers faceWitness f j := by
  exact congrArg (starWeight μ) (rodEquiv.symm_apply_apply (.inl (f,j)))

theorem outer_weight (μ : Fin 38 → ℝ) (b : Fin 15) (j : Fin 2) :
    weight μ (encode (.inr (b,j))) = μ (outerIndex b)*outerPrices centers boundary b j := by
  exact congrArg (starWeight μ) (rodEquiv.symm_apply_apply (.inr (b,j)))

theorem rawEdge_face (f : Fin 23) (j : Fin 3) :
    rawEdge (encode (.inl (f,j))) = (rawCenter (faceOwner f j),rawFace f) := by
  fin_cases f <;> fin_cases j <;> decide +kernel

theorem rawEdge_outer (b : Fin 15) (j : Fin 2) :
    rawEdge (encode (.inr (b,j))) = (rawCenter (boundaryOwner b j),rawAnchor b) := by
  fin_cases b <;> fin_cases j <;> decide +kernel

theorem rawEdge_binding (e : Rod) : rawEdge e = Upper.RawChart.rodEnds e := by
  fin_cases e <;> decide +kernel

theorem point_center (i : Fin 23) : realization (rawCenter i) = centers i :=
  realizationAt_center Root.exactRoot i

theorem point_face (f : Fin 23) : realization (rawFace f) = faceWitness f :=
  realizationAt_face Root.exactRoot f

theorem point_anchor (b : Fin 15) : realization (rawAnchor b) = boundary b :=
  realizationAt_boundary Root.exactRoot b

theorem root_contact (e : Rod) :
    sqDist (realization (rawEdge e).1) (realization (rawEdge e).2) = radius^2 := by
  rw [rawEdge_binding]
  exact Upper.rod_contact_at_root e

theorem sum_rods (F : Rod → ℝ) :
    (∑ e, F e) = (∑ f : Fin 23, ∑ j : Fin 3, F (encode (.inl (f,j))))+
      ∑ b : Fin 15, ∑ j : Fin 2, F (encode (.inr (b,j))) := by
  have h := Equiv.sum_comp rodEquiv F
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  exact h.symm

theorem positive_weights (μ : Fin 38 → ℝ) (hμ : ∀ k, 0 < μ k) (e : Rod) :
    0 < weight μ e := by
  unfold weight
  rcases rodEquiv.symm e with ⟨f,j⟩ | ⟨b,j⟩
  · exact mul_pos (hμ _) (DiskCovering.N23.Lower.Candidate.ContactBounds.facePrice_positive Root.exactRoot Root.exactRoot_isRoot.1 f j)
  · exact mul_pos (hμ _) (DiskCovering.N23.Lower.Candidate.ContactBounds.outerPrice_positive Root.exactRoot Root.exactRoot_isRoot.1 b j)

theorem face_prices_sum (f : Fin 23) : ∑ j, facePrices centers faceWitness f j = 1 :=
  barycentric_sum _ _ _ _

theorem outer_prices_sum (b : Fin 15) : ∑ j, outerPrices centers boundary b j = 1 := by
  simp [outerPrices,Fin.sum_univ_succ]

theorem weights_sum_eq (μ : Fin 38 → ℝ) : (∑ e, weight μ e) = ∑ k, μ k := by
  rw [sum_rods]
  simp_rw [face_weight,outer_weight,← Finset.mul_sum,face_prices_sum,outer_prices_sum,mul_one]
  exact (Fin.sum_univ_add (a := 23) (b := 15) μ).symm

def FullSystem (μ : Fin 38 → ℝ) : Prop :=
  ∀ i : Fin 46, ∑ k, augmented centers faceWitness boundary i k*μ k = DiskCovering.N23.Lower.Candidate.Constraints.target i

theorem weights_sum (μ : Fin 38 → ℝ) (hμ : FullSystem μ) : ∑ e, weight μ e = 1 := by
  rw [weights_sum_eq]
  simpa [augmented,DiskCovering.N23.Lower.Candidate.Constraints.target] using hμ 45

def totalGradient (μ : Fin 38 → ℝ) (i : Fin 23) : Point :=
  (∑ k, μ k*(gradient centers faceWitness boundary k i).1,
   ∑ k, μ k*(gradient centers faceWitness boundary k i).2)

private theorem rigid_rod (a b : Point) :
    dot (vsub a b) (vsub (Energy.Graph.Stationarity.tangent a) (Energy.Graph.Stationarity.tangent b)) = 0 := by
  dsimp [dot,vsub,Energy.Graph.Stationarity.tangent]
  ring

theorem gradient_rotation (k : Fin 38) :
    (∑ i, dot (gradient centers faceWitness boundary k i) (Energy.Graph.Stationarity.tangent (centers i))) = 0 := by
  unfold gradient
  split_ifs with hk
  · let f : Fin 23 := ⟨k.val,hk⟩
    rw [face_gradient_work]
    have h := face_work (centers (faceOwner f 0)) (centers (faceOwner f 1))
      (centers (faceOwner f 2)) (faceWitness f)
      (Energy.Graph.Stationarity.tangent (centers (faceOwner f 0)))
      (Energy.Graph.Stationarity.tangent (centers (faceOwner f 1)))
      (Energy.Graph.Stationarity.tangent (centers (faceOwner f 2))) (Energy.Graph.Stationarity.tangent (faceWitness f))
      (DiskCovering.N23.Lower.Candidate.ContactBounds.face_nonzero Root.exactRoot Root.exactRoot_isRoot.1 f)
      (rigid_rod _ _) (rigid_rod _ _) (rigid_rod _ _)
    have hz : (∑ j : Fin 3, facePrices centers faceWitness f j*
        dot (vsub (centers (faceOwner f j)) (faceWitness f))
          (Energy.Graph.Stationarity.tangent (centers (faceOwner f j)))) = 0 := by
      simpa [facePrices,Fin.sum_univ_succ] using h
    rw [hz,mul_zero]
  · let b : Fin 15 := ⟨k.val-23,by omega⟩
    rw [outer_gradient_work]
    have hu : dot (boundary b) (Energy.Graph.Stationarity.tangent (boundary b)) = 0 := by
      dsimp [dot,Energy.Graph.Stationarity.tangent]; ring
    have h := boundary_work (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1))
      (boundary b) (Energy.Graph.Stationarity.tangent (centers (boundaryOwner b 0)))
      (Energy.Graph.Stationarity.tangent (centers (boundaryOwner b 1))) (Energy.Graph.Stationarity.tangent (boundary b))
      (DiskCovering.N23.Lower.Candidate.ContactBounds.outer_nonzero Root.exactRoot Root.exactRoot_isRoot.1 b)
      (Upper.boundary_unit b) hu (rigid_rod _ _) (rigid_rod _ _)
    have hz : (∑ j : Fin 2, outerPrices centers boundary b j*
        dot (vsub (centers (boundaryOwner b j)) (boundary b))
          (Energy.Graph.Stationarity.tangent (centers (boundaryOwner b j)))) = 0 := by
      simpa [outerPrices,Fin.sum_univ_succ] using h
    rw [hz,mul_zero]

theorem total_gradient_work (μ : Fin 38 → ℝ) (v : Fin 23 → Point) :
    (∑ i, dot (totalGradient μ i) (v i)) =
      ∑ k, μ k*(∑ i, dot (gradient centers faceWitness boundary k i) (v i)) := by
  simp only [totalGradient,dot,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem total_gradient_rotation (μ : Fin 38 → ℝ) :
    (∑ i, dot (totalGradient μ i) (Energy.Graph.Stationarity.tangent (centers i))) = 0 := by
  rw [total_gradient_work]
  simp only [gradient_rotation,mul_zero,Finset.sum_const_zero]

theorem total_gradient_x (μ : Fin 38 → ℝ) (hμ : FullSystem μ) (i : Fin 23) :
    (totalGradient μ i).1 = 0 := by
  fin_cases i
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 0
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 2
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 4
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 5
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 7
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 9
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 11
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 13
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 15
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 17
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 19
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 21
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 23
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 25
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 27
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 29
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 31
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 33
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 35
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 37
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 39
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 41
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 43

 theorem total_gradient_y_except (μ : Fin 38 → ℝ) (hμ : FullSystem μ)
    (i : Fin 23) (hi : i ≠ 2) : (totalGradient μ i).2 = 0 := by
  fin_cases i
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 1
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 3
  · exact False.elim (hi rfl)
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 6
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 8
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 10
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 12
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 14
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 16
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 18
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 20
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 22
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 24
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 26
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 28
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 30
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 32
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 34
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 36
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 38
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 40
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 42
  · simpa [totalGradient,augmented,DiskCovering.N23.Lower.Candidate.Constraints.flatten,DiskCovering.N23.Lower.Candidate.Constraints.sourceCoordinate,DiskCovering.N23.Lower.Candidate.Constraints.target,mul_comm] using hμ 44

 theorem total_gradient_zero (μ : Fin 38 → ℝ) (hμ : FullSystem μ) (i : Fin 23) :
    totalGradient μ i = (0,0) := by
  have hy : (totalGradient μ 2).2 = 0 := by
    have ht := total_gradient_rotation μ
    have he (j : Fin 23) :
        dot (totalGradient μ j) (Energy.Graph.Stationarity.tangent (centers j)) =
          if j = 2 then (totalGradient μ 2).2*(centers 2).1 else 0 := by
      by_cases hj : j = 2
      · subst j
        simp [dot,Energy.Graph.Stationarity.tangent,total_gradient_x μ hμ]
      · simp [dot,Energy.Graph.Stationarity.tangent,total_gradient_x μ hμ,
          total_gradient_y_except μ hμ j hj,hj]
    simp_rw [he] at ht
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
    have hx : (centers 2).1 ≠ 0 :=
      Root.Program.center_x_ne_zero Root.exactRoot Root.exactRoot_isRoot.1 2
    exact (mul_eq_zero.mp ht).resolve_right hx
  apply Prod.ext
  · exact total_gradient_x μ hμ i
  · by_cases hi : i = 2
    · simpa only [hi] using hy
    · exact total_gradient_y_except μ hμ i hi

 theorem weighted_star_identity {J : Type*} [Fintype J]
    (α : J → ℝ) (rod velocity : J → Point) (qv : Point) :
    (∑ j, α j*dot (rod j) (vsub (velocity j) qv)) =
      (∑ j, α j*dot (rod j) (velocity j))-
        dot (∑ j, α j*(rod j).1,∑ j, α j*(rod j).2) qv := by
  simp only [dot,vsub,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_mul]
  simp only [mul_assoc]
  ring

 def faceWork (V : Vertex → Point) (f : Fin 23) : ℝ :=
  ∑ j : Fin 3, facePrices centers faceWitness f j*
    dot (vsub (centers (faceOwner f j)) (faceWitness f))
      (vsub (V (rawCenter (faceOwner f j))) (V (rawFace f)))

 def outerWork (V : Vertex → Point) (b : Fin 15) : ℝ :=
  ∑ j : Fin 2, outerPrices centers boundary b j*
    dot (vsub (centers (boundaryOwner b j)) (boundary b))
      (vsub (V (rawCenter (boundaryOwner b j))) (V (rawAnchor b)))

 theorem faceWork_gradient (V : Vertex → Point) (f : Fin 23) :
    2*faceWork V f =
      ∑ i, dot (faceGradient centers faceWitness f i) (V (rawCenter i)) := by
  have hb := barycentric_balance (centers (faceOwner f 0)) (centers (faceOwner f 1))
    (centers (faceOwner f 2)) (faceWitness f)
    (DiskCovering.N23.Lower.Candidate.ContactBounds.face_nonzero Root.exactRoot Root.exactRoot_isRoot.1 f)
  have hx : (∑ j : Fin 3, facePrices centers faceWitness f j*
      (vsub (centers (faceOwner f j)) (faceWitness f)).1) = 0 := by
    simpa [facePrices,Fin.sum_univ_succ] using hb.1
  have hy : (∑ j : Fin 3, facePrices centers faceWitness f j*
      (vsub (centers (faceOwner f j)) (faceWitness f)).2) = 0 := by
    simpa [facePrices,Fin.sum_univ_succ] using hb.2
  rw [face_gradient_work,faceWork,weighted_star_identity,hx,hy]
  simp [dot]

 theorem outerWork_gradient (V : Vertex → Point) (b : Fin 15) :
    2*outerWork V b =
      (∑ i, dot (outerGradient centers boundary b i) (V (rawCenter i)))-
        2*dot (boundaryForce (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1))
          (boundary b)) (V (rawAnchor b)) := by
  have he : (∑ j : Fin 2, outerPrices centers boundary b j*
        (vsub (centers (boundaryOwner b j)) (boundary b)).1,
      ∑ j : Fin 2, outerPrices centers boundary b j*
        (vsub (centers (boundaryOwner b j)) (boundary b)).2) =
      boundaryForce (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1)) (boundary b) := by
    simp [outerPrices,boundaryForce,Fin.sum_univ_succ,vsub]
  rw [outer_gradient_work,outerWork,weighted_star_identity,he]
  ring

 def force (μ : Fin 38 → ℝ) (v : Vertex) : Point :=
  divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
    (weightedForce rawEdge (weight μ) realization) v

 theorem force_work_split (μ : Fin 38 → ℝ) (V : Vertex → Point) :
    (∑ v, dot (force μ v) (V v)) =
      (∑ f, μ (faceIndex f)*faceWork V f)+∑ b, μ (outerIndex b)*outerWork V b := by
  unfold force
  rw [force_work_identity,sum_rods]
  apply congrArg₂ (fun a b : ℝ => a+b)
  · apply Finset.sum_congr rfl
    intro f _
    rw [faceWork,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [weightedForce,rawEdge_face,face_weight,point_center,point_face]
    dsimp [dot,vsmul]
    ring
  · apply Finset.sum_congr rfl
    intro b _
    rw [outerWork,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [weightedForce,rawEdge_outer,outer_weight,point_center,point_anchor]
    dsimp [dot,vsmul]
    ring

 theorem gradient_face (f : Fin 23) (i : Fin 23) :
    gradient centers faceWitness boundary (faceIndex f) i =
      faceGradient centers faceWitness f i := by
  unfold gradient
  rw [dite_eq_left (show (faceIndex f).val < 23 from f.isLt)]
  exact congrArg (fun j => faceGradient centers faceWitness j i) (Fin.ext rfl)

 theorem gradient_outer (b : Fin 15) (i : Fin 23) :
    gradient centers faceWitness boundary (outerIndex b) i =
      outerGradient centers boundary b i := by
  have hn : ¬ 23+b.val < 23 := by omega
  simp [gradient,outerIndex,hn]

 theorem force_work_identity_root (μ : Fin 38 → ℝ) (V : Vertex → Point) :
    2*(∑ v, dot (force μ v) (V v)) =
      (∑ i, dot (totalGradient μ i) (V (rawCenter i)))-
        2*∑ b, μ (outerIndex b)*
          dot (boundaryForce (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1))
            (boundary b)) (V (rawAnchor b)) := by
  have hf := faceWork_gradient V
  have hb := outerWork_gradient V
  have hface : 2*(∑ f, μ (faceIndex f)*faceWork V f) =
      ∑ f, μ (faceIndex f)*(∑ i, dot (faceGradient centers faceWitness f i) (V (rawCenter i))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [← hf f]
    ring
  have houter : 2*(∑ b, μ (outerIndex b)*outerWork V b) =
      (∑ b, μ (outerIndex b)*(∑ i, dot (outerGradient centers boundary b i) (V (rawCenter i))))-
        2*(∑ b, μ (outerIndex b)*dot
          (boundaryForce (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1)) (boundary b))
          (V (rawAnchor b))) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have h := congrArg (fun x : ℝ => μ (outerIndex b)*x) (hb b)
    nlinarith only [h]
  have hgradient : (∑ i, dot (totalGradient μ i) (V (rawCenter i))) =
      (∑ f, μ (faceIndex f)*(∑ i, dot (faceGradient centers faceWitness f i) (V (rawCenter i))))+
        ∑ b, μ (outerIndex b)*(∑ i, dot (outerGradient centers boundary b i) (V (rawCenter i))) := by
    rw [total_gradient_work,Fin.sum_univ_add (a := 23) (b := 15)]
    change (∑ f, μ (faceIndex f)*(∑ i, dot
      (gradient centers faceWitness boundary (faceIndex f) i) (V (rawCenter i))))+
      (∑ b, μ (outerIndex b)*(∑ i, dot
        (gradient centers faceWitness boundary (outerIndex b) i) (V (rawCenter i)))) = _
    simp only [gradient_face,gradient_outer]
  rw [force_work_split,hgradient]
  linarith only [hface,houter]

 theorem free_work_zero (μ : Fin 38 → ℝ) (hμ : FullSystem μ)
    (V : Vertex → Point) (hV : ∀ b, V (rawAnchor b) = (0,0)) :
    (∑ v, dot (force μ v) (V v)) = 0 := by
  have h := force_work_identity_root μ V
  simp only [total_gradient_zero μ hμ,hV,dot,zero_mul,mul_zero,zero_add,
    Finset.sum_const_zero,sub_zero] at h
  simp only [dot]
  linarith only [h]

 theorem delta_work (F : Vertex → Point) (v : Vertex) (q : Point) :
    (∑ w, dot (F w) (if w = v then q else (0,0))) = dot (F v) q := by
  have ht (w : Vertex) : dot (F w) (if w = v then q else (0,0)) =
      if w = v then dot (F v) q else 0 := by
    by_cases hw : w = v
    · simp only [hw,ite_true]
    · simp [hw,dot]
  simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

 theorem free_balance (μ : Fin 38 → ℝ) (hμ : FullSystem μ)
    (v : Vertex) (hv : v.val < 46) : force μ v = (0,0) := by
  have hanchor (b : Fin 15) : rawAnchor b ≠ v := by
    intro he
    have hi := congrArg Fin.val he
    dsimp [rawAnchor] at hi
    omega
  have hx := free_work_zero μ hμ (fun w => if w = v then (1,0) else (0,0))
    (by intro b; simp [hanchor b])
  have hy := free_work_zero μ hμ (fun w => if w = v then (0,1) else (0,0))
    (by intro b; simp [hanchor b])
  apply Prod.ext
  · rw [delta_work] at hx
    simpa [dot] using hx
  · rw [delta_work] at hy
    simpa [dot] using hy

 theorem rawAnchor_injective : Function.Injective rawAnchor := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp [rawAnchor] at hh
  omega

 theorem boundary_tangent_zero (μ : Fin 38 → ℝ) (_hμ : FullSystem μ) (b : Fin 15) :
    dot (force μ (rawAnchor b)) (Energy.Graph.Stationarity.tangent (boundary b)) = 0 := by
  let V : Vertex → Point := fun v =>
    if v = rawAnchor b then Energy.Graph.Stationarity.tangent (boundary b) else (0,0)
  have hcenter (i : Fin 23) : V (rawCenter i) = (0,0) := by
    have hn : rawCenter i ≠ rawAnchor b := by
      intro he
      have hv := congrArg Fin.val he
      dsimp [rawCenter,rawAnchor] at hv
      omega
    simp only [V,hn,ite_false]
  have hb (j : Fin 15) : V (rawAnchor j) =
      if j = b then Energy.Graph.Stationarity.tangent (boundary b) else (0,0) := by
    simp only [V,rawAnchor_injective.eq_iff]
  have hforce := boundary_tangent_balance (centers (boundaryOwner b 0))
    (centers (boundaryOwner b 1)) (boundary b)
    (DiskCovering.N23.Lower.Candidate.ContactBounds.outer_nonzero Root.exactRoot Root.exactRoot_isRoot.1 b)
  have hsum : (∑ j, μ (outerIndex j)*dot
      (boundaryForce (centers (boundaryOwner j 0)) (centers (boundaryOwner j 1)) (boundary j))
      (if j = b then Energy.Graph.Stationarity.tangent (boundary b) else (0,0))) = 0 := by
    have ht (j : Fin 15) : μ (outerIndex j)*dot
        (boundaryForce (centers (boundaryOwner j 0)) (centers (boundaryOwner j 1)) (boundary j))
        (if j = b then Energy.Graph.Stationarity.tangent (boundary b) else (0,0)) =
        if j = b then μ (outerIndex b)*dot
          (boundaryForce (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1)) (boundary b))
          (Energy.Graph.Stationarity.tangent (boundary b)) else 0 := by
      by_cases hj : j = b
      · simp only [hj,ite_true]
      · simp [hj,dot]
    simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hforce,mul_zero]

  have hh := force_work_identity_root μ V
  rw [show (∑ i, dot (totalGradient μ i) (V (rawCenter i))) = 0 from by
    simp [hcenter,dot],show (∑ j, μ (outerIndex j)*dot
      (boundaryForce (centers (boundaryOwner j 0)) (centers (boundaryOwner j 1)) (boundary j))
      (V (rawAnchor j))) = 0 from by simpa only [hb] using hsum] at hh
  have hw : (∑ v, dot (force μ v) (V v)) = 0 := by linarith only [hh]
  simpa only [V,delta_work] using hw

theorem multiplier_fullSystem : FullSystem DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier := by
  intro i
  have ht : DiskCovering.N23.Lower.Candidate.KKTCompletion.target i = DiskCovering.N23.Lower.Candidate.Constraints.target i := by
    fin_cases i <;> rfl
  have h := congrFun DiskCovering.N23.Lower.Candidate.KKTCompletion.full_equation i
  simpa only [DiskCovering.N23.Lower.Candidate.KKTCompletion.A,Matrix.mulVec,dotProduct,ht] using h

def exactWeight : Rod → ℝ := weight DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier

theorem exactWeight_positive (e : Rod) : 0 < exactWeight e :=
  positive_weights DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier_positive e

theorem exactWeight_sum : ∑ e, exactWeight e = 1 :=
  weights_sum DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier multiplier_fullSystem

theorem exact_free_balance (v : Vertex) (hv : v.val < 46) :
    divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge exactWeight realization) v = (0,0) :=
  free_balance DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier multiplier_fullSystem v hv

theorem exact_boundary_tangent (b : Fin 15) :
    dot (divergence (fun e : Rod => (rawEdge e).1) (fun e => (rawEdge e).2)
      (weightedForce rawEdge exactWeight realization) (rawAnchor b))
      (Energy.Graph.Stationarity.tangent (boundary b)) = 0 :=
  boundary_tangent_zero DiskCovering.N23.Lower.Candidate.KKTCompletion.multiplier multiplier_fullSystem b

end
end DiskCovering.N23.Lower.Candidate.RootStress
