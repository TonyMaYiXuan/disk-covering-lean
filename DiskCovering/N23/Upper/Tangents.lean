module

public import DiskCovering.N23.Upper.Contacts

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Physical chart velocities.  They are derivatives of the same algebraic
configuration, and all contact-length derivatives vanish in the three shape
directions.  These statements are the geometric input to the KKT left-kernel
construction; they do not assert a numerical stress is an exact stress. -/

namespace DiskCovering.N23.Upper
open Root (boundary boundaryAt realization realizationAt)
open Geometry.Basic (dot sqNorm vsub)

noncomputable def realizationDerivative (z : Root.Vector) (j : Fin 4)
    (i : Fin 61) : Point :=
  if h : i.val < 23 then Root.Program.centerDerivative z j ⟨i.val,h⟩
  else if h' : i.val < 46 then Root.Program.faceWitnessDerivative z j ⟨i.val-23,by omega⟩
  else Root.Program.boundaryDerivative z j ⟨i.val-46,by omega⟩

theorem realization_x_derivative (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (j : Fin 4) (i : Fin 61) :
    HasDerivAt (fun t => (realizationAt (Function.update z j t) i).1)
      (realizationDerivative z j i).1 (z j) := by
  unfold realizationAt realizationDerivative
  split_ifs with h23 h46
  · exact Root.Program.center_x_derivative z hz j _
  · exact Root.Program.faceWitness_x_derivative z hz j _
  · exact Root.Program.boundary_x_derivative z hz j _

theorem realization_y_derivative (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (j : Fin 4) (i : Fin 61) :
    HasDerivAt (fun t => (realizationAt (Function.update z j t) i).2)
      (realizationDerivative z j i).2 (z j) := by
  unfold realizationAt realizationDerivative
  split_ifs with h23 h46
  · exact Root.Program.center_y_derivative z hz j _
  · exact Root.Program.faceWitness_y_derivative z hz j _
  · exact Root.Program.boundary_y_derivative z hz j _

theorem rod_squared_derivative (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (j : Fin 4) (e : Fin 99) :
    HasDerivAt (fun t =>
      sqDist (realizationAt (Function.update z j t) (RawChart.rodEnds e).1)
        (realizationAt (Function.update z j t) (RawChart.rodEnds e).2))
      (2*dot (vsub (realizationAt z (RawChart.rodEnds e).1)
        (realizationAt z (RawChart.rodEnds e).2))
        (vsub (realizationDerivative z j (RawChart.rodEnds e).1)
          (realizationDerivative z j (RawChart.rodEnds e).2))) (z j) := by
  have hx := (realization_x_derivative z hz j (RawChart.rodEnds e).1).sub
    (realization_x_derivative z hz j (RawChart.rodEnds e).2)
  have hy := (realization_y_derivative z hz j (RawChart.rodEnds e).1).sub
    (realization_y_derivative z hz j (RawChart.rodEnds e).2)
  convert (hx.pow 2).add (hy.pow 2) using 1
  · funext t
    rfl
  · simp only [vsub,dot,Pi.sub_apply,Function.update_eq_self]
    ring

theorem rod_stationary (j : Fin 3) (e : Fin 99) :
    HasDerivAt (fun t =>
      sqDist (realizationAt (Function.update Root.exactRoot j.succ t) (RawChart.rodEnds e).1)
        (realizationAt (Function.update Root.exactRoot j.succ t) (RawChart.rodEnds e).2))
      0 (Root.exactRoot j.succ) := by
  let F := fun t => sqDist
    (realizationAt (Function.update Root.exactRoot j.succ t) (RawChart.rodEnds e).1)
    (realizationAt (Function.update Root.exactRoot j.succ t) (RawChart.rodEnds e).2)
  let G := fun t => if RawChart.primitiveIndex e = 15 then
    radius^2+Root.Program.seam (Function.update Root.exactRoot j.succ t) else radius^2
  have he : F =ᶠ[nhds (Root.exactRoot j.succ)] G := by
    filter_upwards [Root.coordinate_update_mem_box_eventually j.succ] with t ht
    dsimp [F,G]
    rw [← raw_node_binding, ← raw_node_binding, RawChart.rod_binding]
    rw [(raw_boundary_and_primitives _ ht).2]
    simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)),radius]
  have hg : HasDerivAt G 0 (Root.exactRoot j.succ) := by
    by_cases hp : RawChart.primitiveIndex e = 15
    · dsimp [G]
      simp only [hp,ite_true]
      simpa only [zero_add,Pi.add_def] using!
        (hasDerivAt_const (Root.exactRoot j.succ) (radius^2)).add (Root.stationary_seam j)
    · simpa only [G,hp,ite_false] using hasDerivAt_const (Root.exactRoot j.succ) (radius^2)
  exact hg.congr_of_eventuallyEq he

theorem rod_first_work_zero (j : Fin 3) (e : Fin 99) :
    dot (vsub (realization (RawChart.rodEnds e).1) (realization (RawChart.rodEnds e).2))
      (vsub (realizationDerivative Root.exactRoot j.succ (RawChart.rodEnds e).1)
        (realizationDerivative Root.exactRoot j.succ (RawChart.rodEnds e).2)) = 0 := by
  have h := (rod_squared_derivative Root.exactRoot Root.exactRoot_isRoot.1 j.succ e).unique
    (rod_stationary j e)
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem boundary_first_work_zero (j : Fin 3) (i : Fin 15) :
    dot (boundary i) (Root.Program.boundaryDerivative Root.exactRoot j.succ i) = 0 := by
  have hx := Root.Program.boundary_x_derivative Root.exactRoot Root.exactRoot_isRoot.1 j.succ i
  have hy := Root.Program.boundary_y_derivative Root.exactRoot Root.exactRoot_isRoot.1 j.succ i
  have hd : HasDerivAt (fun t => sqNorm (boundaryAt (Function.update Root.exactRoot j.succ t) i))
      (2*dot (boundary i) (Root.Program.boundaryDerivative Root.exactRoot j.succ i))
      (Root.exactRoot j.succ) := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    · rfl
    · simp only [dot,boundary,Function.update_eq_self]
      ring
  have he : (fun t => sqNorm (boundaryAt (Function.update Root.exactRoot j.succ t) i))
      =ᶠ[nhds (Root.exactRoot j.succ)] (fun _ => (1 : ℝ)) := by
    filter_upwards [Root.coordinate_update_mem_box_eventually j.succ] with t ht
    exact boundaryAt_unit _ ht i
  have hc : HasDerivAt (fun t => sqNorm (boundaryAt (Function.update Root.exactRoot j.succ t) i))
      0 (Root.exactRoot j.succ) := by
    exact (hasDerivAt_const (Root.exactRoot j.succ) (1 : ℝ)).congr_of_eventuallyEq he
  have h := hd.unique hc
  linarith only [h]

end DiskCovering.N23.Upper
