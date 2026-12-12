module

public import DiskCovering.N18.Root.Definition
public import DiskCovering.Geometry.Basic.Plane

@[expose] public section

namespace DiskCovering.N18.Root
open Geometry.Basic (sqNorm)
noncomputable section

/-- Binding of a generated rod polynomial to the ordinary squared distance. -/
theorem rodPolynomial_eval (u v : Fin 46) (z : Vector) :
    (rodPolynomial u v).eval z = sqDist (node z u) (node z v)-z radiusIndex := by
  simp only [rodPolynomial, Polynomial.eval_add]
  by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
  all_goals
    simp [coordinateDifference,coordinate,squareAffine,
      Polynomial.eval,hu,hv,node,sqDist]
  all_goals ring

theorem anchorPolynomial_eval (i : Fin 11) (z : Vector) :
    (anchorPolynomial i).eval z = sqNorm (node z ⟨i.val+1,by omega⟩)-1 := by
  simp only [anchorPolynomial, Polynomial.eval_add]
  simp [coordinate,squareAffine,Polynomial.eval,node,sqNorm]
  ring

theorem constraints_zero (i : Fin 83) : (constraint i).eval vector = 0 := by
  have h := congrFun F_zero ⟨i.val,by omega⟩
  simpa [F,system,i.isLt] using h

theorem rod_sqDist (i : Fin 72) :
    sqDist (node vector (rod i).1) (node vector (rod i).2) = radius^2 := by
  have h := constraints_zero ⟨i.val,by omega⟩
  have hi : i.val < 72 := i.isLt
  simp only [constraint,hi,↓reduceDIte,rodPolynomial_eval] at h
  rw [radius_sq]
  exact sub_eq_zero.mp h

theorem anchor_sqNorm (i : Fin 12) : sqNorm (anchor vector i) = 1 := by
  by_cases hi : i.val = 0
  · simp [anchor,node,hi,sqNorm]
  · have h := constraints_zero ⟨72+(i.val-1),by omega⟩
    have hn : ¬72+(i.val-1)<72 := by omega
    have he : 72+(i.val-1)-72 = i.val-1 := by omega
    simp only [constraint,hn,↓reduceDIte,he,anchorPolynomial_eval] at h
    have hidx : (⟨i.val-1+1,by omega⟩ : Fin 46) = ⟨i.val,by omega⟩ := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    rw [hidx] at h
    exact sub_eq_zero.mp h

theorem boundary_rod_left (i : Fin 12) :
    sqDist (anchor vector i) (sourceCenter vector ⟨i.val,by omega⟩) = radius^2 := by
  have h := rod_sqDist ⟨i.val,by omega⟩
  have he : rod ⟨i.val,by omega⟩ =
      (⟨i.val,by omega⟩,⟨12+i.val,by omega⟩) := by
    fin_cases i <;> decide +kernel
  simpa [he,anchor,sourceCenter] using h

theorem boundary_rod_right (i : Fin 12) :
    sqDist (anchor vector i)
      (sourceCenter vector ⟨(i.val+1)%12,by omega⟩) = radius^2 := by
  have h := rod_sqDist ⟨12+i.val,by omega⟩
  have he : rod ⟨12+i.val,by omega⟩ =
      (⟨i.val,by omega⟩,⟨12+(i.val+1)%12,by omega⟩) := by
    fin_cases i <;> decide +kernel
  simpa [he,anchor,sourceCenter] using h

def activeFace (i : Fin 16) : Fin 18 × Fin 18 × Fin 18 :=
  activeFaces[i.val]'(by
    have h : activeFaces.size = 16 := by decide +kernel
    rw [h]
    exact i.isLt)

theorem active_rod (i : Fin 16) (j : Fin 3) :
    sqDist (activeWitness vector i)
      (sourceCenter vector (![ (activeFace i).1,(activeFace i).2.1,
        (activeFace i).2.2] j)) = radius^2 := by
  have h := rod_sqDist ⟨24+3*i.val+j.val,by omega⟩
  have he : rod ⟨24+3*i.val+j.val,by omega⟩ =
      (⟨30+i.val,by omega⟩,
       ⟨12+(![(activeFace i).1,(activeFace i).2.1,(activeFace i).2.2] j).val,by omega⟩) := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa [he,activeWitness,sourceCenter] using h

end
end DiskCovering.N18.Root
