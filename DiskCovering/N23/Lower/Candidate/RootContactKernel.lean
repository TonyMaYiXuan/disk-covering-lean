module

public import DiskCovering.N23.Upper.Tangents
public import DiskCovering.N23.Lower.Candidate.ContactMechanics
public import DiskCovering.N23.Lower.Candidate.ContactBounds

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The three actual shape velocities annihilate the augmented physical
contact matrix.  This is the exact left-kernel input, before solving for any
KKT multiplier.  Every velocity comes from the unique four-variable root. -/

namespace DiskCovering.N23.Lower.Candidate.RootContactKernel
open Root (boundary faceWitness realization realizationAt_boundary realizationAt_center realizationAt_face reflectedCenter)
open Geometry.Basic (dot vsub)
open Geometry.Circle (mirror)
open scoped BigOperators
open DiskCovering.N23.Lower.Candidate.ContactMechanics

noncomputable def velocity (j : Fin 3) : Fin 23 → Point :=
  Root.Program.centerDerivative Root.exactRoot j.succ

noncomputable def faceVelocity (j : Fin 3) : Fin 23 → Point :=
  Root.Program.faceWitnessDerivative Root.exactRoot j.succ

noncomputable def boundaryVelocity (j : Fin 3) : Fin 15 → Point :=
  Root.Program.boundaryDerivative Root.exactRoot j.succ

noncomputable def tangent (j : Fin 3) : Fin 46 → ℝ :=
  DiskCovering.N23.Lower.Candidate.Constraints.tangent (DiskCovering.N23.Lower.Candidate.Constraints.flatten (velocity j))

theorem velocity_reflection (j : Fin 3) (i : Fin 23) :
    velocity j (reflectedCenter i) = mirror (velocity j i) :=
  Upper.centerDerivative_reflection Root.exactRoot Root.exactRoot_isRoot.1 j.succ i

theorem velocity_gauge (j : Fin 3) : (velocity j 2).2 = 0 := by
  have h := congrArg Prod.snd (velocity_reflection j 2)
  change (velocity j 2).2 = -(velocity j 2).2 at h
  linarith only [h]

private theorem rodEnds_faceOwner (f : Fin 23) (k : Fin 3) :
    Upper.RawChart.rodEnds ⟨3*f.val+k.val,by omega⟩ =
      (⟨(faceOwner f k).val,by omega⟩,⟨23+f.val,by omega⟩) := by
  decide +revert

private theorem rodEnds_boundaryOwner (b : Fin 15) (k : Fin 2) :
    Upper.RawChart.rodEnds ⟨69+2*b.val+k.val,by omega⟩ =
      (⟨(boundaryOwner b k).val,by omega⟩,⟨46+b.val,by omega⟩) := by
  decide +revert

theorem face_rod_work (j : Fin 3) (f : Fin 23) (k : Fin 3) :
    dot (vsub (centers (faceOwner f k)) (faceWitness f))
      (vsub (velocity j (faceOwner f k)) (faceVelocity j f)) = 0 := by
  have h := Upper.rod_first_work_zero j ⟨3*f.val+k.val,by omega⟩
  rw [rodEnds_faceOwner f k] at h
  simpa [realization,realizationAt_center,realizationAt_face,
    Upper.realizationDerivative,(faceOwner f k).isLt,
    show ¬(23+f.val < 23) by omega,show 23+f.val < 46 by omega,
    velocity,faceVelocity,centers,faceWitness] using h

theorem outer_rod_work (j : Fin 3) (b : Fin 15) (k : Fin 2) :
    dot (vsub (centers (boundaryOwner b k)) (boundary b))
      (vsub (velocity j (boundaryOwner b k)) (boundaryVelocity j b)) = 0 := by
  have h := Upper.rod_first_work_zero j ⟨69+2*b.val+k.val,by omega⟩
  rw [rodEnds_boundaryOwner b k] at h
  simpa [realization,realizationAt_center,realizationAt_boundary,
    Upper.realizationDerivative,(boundaryOwner b k).isLt,
    show ¬(46+b.val < 23) by omega,show ¬(46+b.val < 46) by omega,
    velocity,boundaryVelocity,centers,boundary] using h

theorem face_gradient_zero (j : Fin 3) (f : Fin 23) :
    (∑ i, dot (faceGradient centers faceWitness f i) (velocity j i)) = 0 := by
  rw [face_gradient_work]
  have h := face_work (centers (faceOwner f 0)) (centers (faceOwner f 1))
    (centers (faceOwner f 2)) (faceWitness f)
    (velocity j (faceOwner f 0)) (velocity j (faceOwner f 1))
    (velocity j (faceOwner f 2)) (faceVelocity j f)
    (DiskCovering.N23.Lower.Candidate.ContactBounds.face_nonzero Root.exactRoot Root.exactRoot_isRoot.1 f)
    (face_rod_work j f 0) (face_rod_work j f 1) (face_rod_work j f 2)
  have hsum : (∑ k : Fin 3, facePrices centers faceWitness f k*
      dot (vsub (centers (faceOwner f k)) (faceWitness f))
        (velocity j (faceOwner f k))) = 0 := by
    simpa [facePrices,Fin.sum_univ_succ] using h
  rw [hsum,mul_zero]

theorem outer_gradient_zero (j : Fin 3) (b : Fin 15) :
    (∑ i, dot (outerGradient centers boundary b i) (velocity j i)) = 0 := by
  rw [outer_gradient_work]
  have h := boundary_work (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1))
    (boundary b) (velocity j (boundaryOwner b 0)) (velocity j (boundaryOwner b 1))
    (boundaryVelocity j b)
    (DiskCovering.N23.Lower.Candidate.ContactBounds.outer_nonzero Root.exactRoot Root.exactRoot_isRoot.1 b)
    (Upper.boundary_unit b) (Upper.boundary_first_work_zero j b)
    (outer_rod_work j b 0) (outer_rod_work j b 1)
  have hsum : (∑ k : Fin 2, outerPrices centers boundary b k*
      dot (vsub (centers (boundaryOwner b k)) (boundary b))
        (velocity j (boundaryOwner b k))) = 0 := by
    simpa [outerPrices,Fin.sum_univ_succ] using h
  rw [hsum,mul_zero]

theorem tangent_left_kernel (j : Fin 3) (k : Fin 38) :
    (∑ i : Fin 46, augmented centers faceWitness boundary i k*tangent j i) = 0 := by
  rw [tangent,augmented_tangent centers faceWitness boundary (velocity j) (velocity_gauge j) k]
  unfold gradient
  split_ifs with hk
  · exact face_gradient_zero j ⟨k.val,hk⟩
  · exact outer_gradient_zero j ⟨k.val-23,by omega⟩

theorem tangent_normalization (j : Fin 3) : tangent j 45 = 0 := by
  rfl

end DiskCovering.N23.Lower.Candidate.RootContactKernel
