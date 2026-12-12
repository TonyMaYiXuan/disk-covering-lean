module

public import DiskCovering.N30.Lower.B17.Ears.EarBank
public import DiskCovering.N30.Lower.B17.Rings.RingTurns

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarFloor
open DiskCovering.Geometry.Basic (cross dot)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Ears.EarOriginal DiskCovering.N30.Lower.B17.Ears.EarPartition DiskCovering.N30.Lower.B17.Ears.EarGaps DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerRealizations Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open BareCollar.ChordFloor DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

noncomputable section
theorem price {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (one : ears M.diagram=1) : (67167/20000:ℝ)<objective M.diagram hb := by
  obtain ⟨S,cost⟩:=DiskCovering.N30.Lower.B17.Ears.EarGaps.physical M hm hb one
  rw [←cost]
  simpa [DiskCovering.N30.Lower.B17.Ears.EarPartition.target] using DiskCovering.N30.Lower.B17.Ears.EarBank.lower S

theorem actual {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (one : ears M.diagram=1) :
    (67167/20000:ℝ)<∑ i : Fin M.diagram.B,
      (cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i))/2+
      (1-dot (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)))/4) := by
  let D:=M.diagram
  have row (i : Fin 17) :
      tariff (g D hb i)=2*(cross (D.boundary.switch (ix D hb i)) (D.boundary.switch (D.boundary.next (ix D hb i)))/2+
        (1-dot (D.boundary.switch (ix D hb i)) (D.boundary.switch (D.boundary.next (ix D hb i))))/4) := by
    let j:=D.boundary.next (ix D hb i)
    have gArc : g D hb i=(Energy.Analytic.RadialStrictVoronoiCover.arc D) j:=by
      rw [g,gap_eq_arc D hb (by decide)]
      rw [show j=ix D hb (i+1) from nextIx D hb i];rfl
    rw [gArc,D.boundary.switch_eq_next_start (ix D hb i)]
    change 2*charge (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=2*(cross (boundaryPoint (D.boundary.turns j.castSucc))
      (boundaryPoint (D.boundary.turns j.succ))/2+(1-dot (boundaryPoint (D.boundary.turns j.castSucc))
      (boundaryPoint (D.boundary.turns j.succ)))/4)
    unfold charge cross dot Energy.Analytic.RadialStrictVoronoiCover.arc boundaryPoint
    rw [mul_sub,Real.sin_sub,Real.cos_sub]
    ring
  have eq:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>row i)
  rw [←Finset.mul_sum] at eq
  have reindex:=Equiv.sum_comp (finCongr hb.symm) (fun j=>
    cross (D.boundary.switch j) (D.boundary.switch (D.boundary.next j))/2+
      (1-dot (D.boundary.switch j) (D.boundary.switch (D.boundary.next j)))/4)
  have p:=price M hm hb one
  change (67167/20000:ℝ)<(∑ i,tariff (g D hb i))/2 at p
  change (∑ i : Fin 17,_) = _ at reindex
  rw [eq] at p
  change (∑ i : Fin 17, (cross (D.boundary.switch (ix D hb i))
    (D.boundary.switch (D.boundary.next (ix D hb i)))/2+
    (1-dot (D.boundary.switch (ix D hb i)) (D.boundary.switch (D.boundary.next (ix D hb i))))/4))=_ at reindex
  rw [reindex] at p
  linarith only [p]

end
end DiskCovering.N30.Lower.B17.Ears.EarFloor
