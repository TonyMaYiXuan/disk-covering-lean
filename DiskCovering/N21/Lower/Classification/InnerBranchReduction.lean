module

public import DiskCovering.N21.Lower.Classification.InnerTopology
public import DiskCovering.N21.Lower.Classification.B14EarGeometry
public import DiskCovering.N21.Lower.Classification.B13WheelGeometry
public import DiskCovering.N21.Lower.Classification.B12WheelScalar

@[expose] public section

/-! The actual topology alternatives are immediately consumed.  B12's
complete eight-wheel is impossible, so its genuine inner ear is retained.
B14's genuine six-cycle ear is impossible, so its complete wheel is
constructed.  Neither conclusion retains a finite-graph validity premise.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R≤(upperRadius : ℝ))

include hR

theorem b12_no_complete_wheel (hB : D.B=12) (W : C.CompleteWheel) : False := by
  obtain ⟨hk,hK,_,_⟩ := b12_exact_resources (C := C) (hR := hR) hB
  let e : Fin C.cycle.length≃Fin 8 := finCongr hk
  let a : Fin 8→ℝ := fun i=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support (e.symm i)).owner
  let u : Fin 8→ℝ := fun i=>W.phase (e.symm i)
  apply DiskCovering.N21.Lower.Classification.B12WheelScalar.exclude_resources a u
  · intro i
    exact D.actual_arc_capacity_domain hR (C.support (e.symm i)).owner
  · intro i
    exact W.phase_mem hR (e.symm i)
  · have hsum : (∑ i : Fin 8,a i)=
        ∑ i : Fin C.cycle.length,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner :=
      Equiv.sum_comp e.symm (fun i=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)
    rw [hsum]
    have hb := C.selected_edge_arc_lower hR (by omega : C.K=C.cycle.length)
      (Finset.univ : Finset (Fin C.cycle.length))
    simp only [Finset.card_univ,Fintype.card_fin,hB,hk] at hb
    norm_num only [Nat.reduceSub, Nat.cast_ofNat] at hb
    have hA : (boundaryArcCap : ℝ)≤(B13EnvelopePoint.Data.A : ℝ) := by
      norm_num [boundaryArcCap,B13EnvelopePoint.Data.A]
    linarith
  · have hsum : (∑ i : Fin 8,u i)=∑ i : Fin C.cycle.length,W.phase i :=
      Equiv.sum_comp e.symm W.phase
    rw [hsum]
    exact W.phase_sum hR
  · have hsum : (∑ i : Fin 8,Energy.SupportCapacity.E DiskCovering.N21.Lower.Classification.Capacity.U (a i) (u i))=
        ∑ i : Fin C.cycle.length,
          Energy.SupportCapacity.E DiskCovering.N21.Lower.Classification.Capacity.U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (W.phase i) :=
      Equiv.sum_comp e.symm (fun i=>
        Energy.SupportCapacity.E DiskCovering.N21.Lower.Classification.Capacity.U ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) (W.phase i))
    rw [hsum]
    exact W.actual_E_capacity hR

theorem b12_actual_inner_ear (hB : D.B=12) : Nonempty C.ActualInnerEar := by
  rcases b12_complete_wheel_or_inner_ear (C := C) hR hB with hW | hE
  · obtain ⟨W⟩ := hW
    exact False.elim (C.b12_no_complete_wheel hR hB W)
  · exact hE

theorem b14_six_complete_wheel (hB : D.B=14) (hk : C.cycle.length=6) :
    Nonempty C.CompleteWheel := by
  rcases b14_six_complete_wheel_or_inner_ear (C := C) hR hB hk with hW | hE
  · exact hW
  · obtain ⟨E⟩ := hE
    exact False.elim (C.b14_no_inner_ear hR hB hk E.start E.face
      E.first_mem E.second_mem E.third_mem)

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
