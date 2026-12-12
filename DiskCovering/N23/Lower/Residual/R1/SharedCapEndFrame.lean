module

public import DiskCovering.N23.Lower.Classification.B14PeeledFans
public import DiskCovering.N23.Lower.Classification.R1AtMostOneZeroFan

@[expose] public section

/-! A physical rotation based at the original one-step cap fan. The
zero fan may lie on either side; the original boundary orientation is
retained until the final certificate's single reflection. -/
namespace DiskCovering.N23.Lower.Residual.R1

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

structure SharedCapEndFrame {D : StrictVoronoiCover} (E : D.B14Ear) where
  shell : D.centralShell.card = 8
  outside : D.outsideCentral.card = 0
  base : Fin D.centralBoundary.size
  first : E.fanOwner outside base 0 = 0
  unit : D.fanLength base = 1
  deriving DecidableEq

namespace SharedCapEndFrame
variable {D : StrictVoronoiCover} {E : D.B14Ear} (F : SharedCapEndFrame E)

def rimEquiv : Fin 8 ≃ Fin D.centralBoundary.size := D.eightRimChart F.shell F.base
abbrev rimIndex (i : Fin 8) : Fin D.centralBoundary.size := F.rimEquiv i
def fan (i : Fin 8) : ℕ := D.fanLength (F.rimIndex i)

theorem rimIndex_zero : F.rimIndex 0 = F.base := by
  change (finRotate D.centralBoundary.size)^[0] F.base = F.base
  exact Function.iterate_zero_apply _ _

theorem rimIndex_next (i : Fin 8) :
    finRotate D.centralBoundary.size (F.rimIndex i) = F.rimIndex (finRotate 8 i) :=
  (D.eightRimChart_next F.shell F.base i).symm

theorem rimIndex_previous (i : Fin 8) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary (F.rimIndex i) =
      F.rimIndex ((finRotate 8).symm i) := by
  apply (finRotate D.centralBoundary.size).injective
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous, F.rimIndex_next, Equiv.apply_symm_apply]

theorem rimIndex_succ (i : Fin 7) :
    F.rimIndex i.succ = finRotate D.centralBoundary.size (F.rimIndex i.castSucc) := by
  rw [F.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1 < 8 by omega)).symm

theorem fan_zero : F.fan 0 = 1 := by rw [fan, F.rimIndex_zero]; exact F.unit

theorem fan_sum : (∑ i, F.fan i) = 13 :=
  (Equiv.sum_comp F.rimEquiv D.fanLength).trans (E.fanLength_sum F.outside)

theorem fan_le_three (i : Fin 8) : F.fan i ≤ 3 := by
  have h := D.fanLength_bound F.outside (F.rimIndex i)
  change D.fanLength (F.rimIndex i) ≤ 3
  exact h.trans (by simp [E.boundary])

theorem positive_except (z : Fin 8) (hz : F.fan z = 0)
    (i : Fin 8) (hi : i ≠ z) : 1 ≤ F.fan i ∧ F.fan i ≤ 3 := by
  refine ⟨?_, F.fan_le_three i⟩
  have hn : F.fan i ≠ 0 := by
    intro h
    exact hi (F.rimEquiv.injective
      (D.b14_true_zero_fans_equal E.boundary F.shell F.outside _ _ h hz))
  omega

end SharedCapEndFrame
end
end DiskCovering.N23.Lower.Residual.R1
