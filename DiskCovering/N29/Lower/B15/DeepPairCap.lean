module

public import DiskCovering.N29.Lower.B15.Four.Paired119
public import DiskCovering.N29.Lower.B15.Four.MeshPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.PairCap
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length length_sq vsub)
open AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Wheel.WheelTriangleGeometry
open Exact.Interval Geometry.Circle.HarmonicCapTree Exact.Interval.ScalarTrigInterval
open scoped Classical BigOperators

/-- The two physical faces can have different circumradii. They share the actual chord
through the inner side and its actual outer cost. -/
theorem shared {rate roof : ℝ}
    (endpoints : ∀ φ : ℝ,0≤φ → φ≤Real.pi/2 →
      2*g φ+(rate-77/100)*φ≤roof ∧ 2*Real.sin φ+rate*Real.pi-(rate+77/100)*φ≤roof)
    {a b c : Point} (H : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart a b c) (dp : 0<length (vsub b c)) {out : ℝ}
    (outside : out≤g (halfChord b c)-(77/100)*halfChord b c) :
    triangleArea a b c+rate*DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner a b c+out≤roof:=by
  let φ:=halfChord b c
  let β:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner a b c
  let δ:=length (vsub b c)
  obtain ⟨R,R0,R1,sq,area⟩:=DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter.apex_bound H
  have E:=edge_price a b c H dp
  have ang : β∈Set.Icc 0 Real.pi:=Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have sinB:=Real.sin_nonneg_of_nonneg_of_le_pi ang.1 ang.2
  have ds : δ^2=sqDist b c:=length_sq _
  have side : δ=2*R*Real.sin β:=(sq_eq_sq₀ dp.le
    (mul_nonneg (mul_nonneg (by norm_num) R0) sinB)).mp (by nlinarith only [ds,sq])
  have sb : 0<Real.sin β:=by
    by_contra! z
    linarith only [side,dp,mul_nonpos_of_nonneg_of_nonpos (show 0≤2*R by linarith) z]
  have br : β∈Set.Ioo 0 Real.pi:=⟨lt_of_le_of_ne ang.1 (fun z=>by rw [←z,Real.sin_zero] at sb;exact lt_irrefl _ sb),
    lt_of_le_of_ne ang.2 (fun z=>by rw [z,Real.sin_pi] at sb;exact lt_irrefl _ sb)⟩
  have cap:=DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter.endpoint_cap (k:=rate) dp R0 R1 br side
  change R^2*(Real.sin (2*β)/2+Real.sin β)+rate*β≤
    max (δ*(1+Real.cos φ)/2+rate*φ) (δ*(1-Real.cos φ)/2+rate*(Real.pi-φ)) at cap
  have f:=endpoints φ E.lo E.hi
  change 2*g φ+(rate-77/100)*φ≤roof ∧ 2*Real.sin φ+rate*Real.pi-(rate+77/100)*φ≤roof at f
  have chord : 2*Real.sin φ=δ:=E.side
  change out≤g φ-77/100*φ at outside
  change triangleArea a b c≤R^2*(Real.sin (2*β)/2+Real.sin β) at area
  change triangleArea a b c+rate*β+out≤roof
  rcases le_total (δ*(1+Real.cos φ)/2+rate*φ) (δ*(1-Real.cos φ)/2+rate*(Real.pi-φ)) with h|h
  · rw [max_eq_right h,←chord] at cap
    unfold g at outside
    rw [Real.sin_two_mul] at outside
    nlinarith only [cap,area,outside,f.2]
  · rw [max_eq_left h,←chord] at cap
    have single:=f.1
    unfold g at outside single
    rw [Real.sin_two_mul] at outside single
    nlinarith only [cap,area,outside,single]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem actual {rate roof : ℝ}
    (endpoints : ∀ φ : ℝ,0≤φ → φ≤Real.pi/2 →
      2*g φ+(rate-77/100)*φ≤roof ∧ 2*Real.sin φ+rate*Real.pi-(rate+77/100)*φ≤roof)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size) (i : Fin P.size)
    {z : Fin n} (zm : z∈P.inside i) (ne : z≠P.vertices i) (nw : z≠P.vertices (finRotate P.size i)) :
    area T d (P.inside i)+rate*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (P.inside i) z+pay T (outerFace P i)≤roof:=by
  let f:=P.inside i
  let v:=P.vertices i
  let w:=P.vertices (finRotate P.size i)
  have fm : f∈D.labels.1:=(Finset.mem_filter.mp (P.inside_mem i)).1
  have vw : v≠w:=P.vertices.injective.ne (cycle.1 i).1
  have ⟨vm,wm⟩:=P.inside_edge i
  have H:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual M D.incidences.recurs hu fm zm vm wm ne nw vw
  have eq:=pos_three fm zm vm wm ne nw vw
  have ar : area T d f=triangleArea (p d z) (p d v) (p d w):=by
    rw [←eq];exact area_three T pos (eq.symm ▸ fm)
  have ang:=angle_original M fm zm vm wm ne nw vw
  have endpoint:= (outer_paid P A M hu T pos cycle i).2.2
  have outer : pay T (outerFace P i)≤g (halfChord (p d v) (p d w))-(77/100)*halfChord (p d v) (p d w):=by
    simpa only [pay,phi,DiskCovering.N29.Lower.Classification.AnnularPrice.clusterRate,Rat.cast_div,Rat.cast_ofNat,v,w] using endpoint
  change area T d f+rate*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z+pay T (outerFace P i)≤_
  rw [ar,←ang]
  exact shared endpoints H (scaled_length_pos M vw) outer

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.PairCap
