module

public import DiskCovering.N23.Lower.Classification.R1ThreeStepZeroCarriers
public import DiskCovering.N23.Lower.Classification.R1TwoStepZeroCarriers

@[expose] public section

/-! The three actual mixed-carrier exclusions cover every separation
of two nonadjacent true zero fans on the original eight-rim. The only
finite calculation is the eight cyclic indices; there is no face or
geometry enumeration. The resulting zero-fan bound is unconditional on
the B14/eight-shallow/q0 physical subdomain. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b14_true_zero_fans_equal
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0)
    (i j : Fin D.centralBoundary.size)
    (hi : D.fanLength i=0) (hj : D.fanLength j=0) : i=j := by
  let C:=D.eightRimChart hs i
  have hnext (k : Fin 8) : C (finRotate 8 k)=finRotate D.centralBoundary.size (C k) :=
    D.eightRimChart_next hs i k
  have hC0 : C 0=i := by
    change (finRotate D.centralBoundary.size)^[0] i=i
    exact Function.iterate_zero_apply _ _
  have h0 : D.fanLength (C 0)=0 := by rw [hC0];exact hi
  have iter (n : ℕ) (k : Fin 8) :
      (finRotate D.centralBoundary.size)^[n] (C k)=C ((finRotate 8)^[n] k) := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',ih,←hnext]
  obtain ⟨k,rfl⟩:=C.surjective j
  fin_cases k
  · exact hC0.symm
  · exfalso
    apply D.no_adjacent_zero_fans hq (C 0) h0
    rw [←hnext]
    exact hj
  · exact False.elim (D.b14_two_step_zero_fans_impossible hB hs hq (C 0) h0 (by
      rw [iter]
      exact hj))
  · exact False.elim (D.b14_three_step_zero_fans_impossible hB hs hq (C 0) h0 (by
      rw [iter]
      exact hj))
  · exact False.elim (D.b14_opposite_zero_fans_impossible hB hs hq (C 0) h0 (by
      rw [iter]
      exact hj))
  · exact False.elim (D.b14_three_step_zero_fans_impossible hB hs hq (C 5) hj (by
      rw [iter]
      exact h0))
  · exact False.elim (D.b14_two_step_zero_fans_impossible hB hs hq (C 6) hj (by
      rw [iter]
      exact h0))
  · exfalso
    apply D.no_adjacent_zero_fans hq (C 7) hj
    rw [←hnext]
    exact h0

theorem b14_zero_fan_count_le_one
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) : D.zeroFans.card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact D.b14_true_zero_fans_equal hB hs hq i j
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
