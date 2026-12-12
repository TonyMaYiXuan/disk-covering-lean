module

public import DiskCovering.N26.Lower.B15.Physical.BoundaryFloor
meta import DiskCovering.N26.Lower.B15.Physical.BoundaryFloor

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Exact.Kernels.AreaPrice DiskCovering.Geometry.UnitDiskVoronoi B15.Physical.Residual.B15Physical
open scoped BigOperators
private theorem lookup : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (1/16) (382683432365089/10^15) 1=true ∧
    DiskCovering.Exact.Interval.RationalTrig.checkCosTurn (1/16) 0 (923879532511287/10^15)=true := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
/-- Lower bound with the original circle and any certified convex chord price. -/
theorem priced_lower (cap : R≤workingUpper) (hb : D.B=16) (c : ℝ) (hc : 52/100≤c) :
    (16/2)*((382683432365089:ℝ)/10^15+c*(1-923879532511287/10^15)) ≤
      (∑ i, cross (startPin D i) (startPin D (D.boundary.next i))/2) +
       c*(∑ i, sqDist (startPin D i) (startPin D (D.boundary.next i))/4) := by
  have hw : (∑ _ : Fin D.B, (1/16:ℝ))=1 := by norm_num [hb]
  have j := (convex_cost c hc).map_sum_le (t:=Finset.univ) (w:=fun _ : Fin D.B => (1/16:ℝ))
    (p:=fun i => 2*D.halfArc i) (fun _ _ => by norm_num) hw (fun i _ => hg cap i)
  simp only [smul_eq_mul,←Finset.mul_sum,D.halfArc_sum] at j
  have sc := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ lookup.1).1
  have cc := (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ lookup.2).2
  norm_num at sc cc
  rw [show (1/16:ℝ)*(2*Real.pi)=2*Real.pi*(1/16:ℝ) by ring] at j
  have chord (i : Fin D.B) : sqDist (startPin D i) (startPin D (D.boundary.next i)) =
      2*(1-Real.cos (2*D.halfArc i)) := by
    rw [startPin_next,startPin,boundaryPoint_chord_sq,Real.cos_two_mul_eq_one_sub,(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    unfold Energy.Analytic.RadialStrictVoronoiCover.arc
    rw [show Real.pi*(D.boundary.turns i.castSucc-D.boundary.turns i.succ)=
      -(Real.pi*(D.boundary.turns i.succ-D.boundary.turns i.castSucc)) by ring,Real.sin_neg]
    ring
  have ar := pin_area D
  unfold Energy.Analytic.CircleAnchorArea.area at ar
  simp_rw [chord]
  simp only [jensenF,Finset.sum_add_distrib,←Finset.mul_sum] at j
  simp only [←Finset.sum_div,←Finset.mul_sum]
  ring_nf at sc cc
  rw [show (2:ℝ)*Real.pi*(1/16)=Real.pi*(1/8) by ring] at j
  have c0 : 0≤c := by linarith
  have ccos := mul_le_mul_of_nonneg_left cc c0
  nlinarith only [ar,j,sc,ccos]
end
end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
