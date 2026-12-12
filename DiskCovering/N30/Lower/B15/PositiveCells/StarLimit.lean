module

public import DiskCovering.N30.Lower.B15.PositiveCells.StarSamples
public import DiskCovering.N30.Lower.B15.PositiveCells.BandLabels
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.StarLimit
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.LimitDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows DiskCovering.N30.Lower.B15.PositiveCells.HighLabels DiskCovering.N30.Lower.B15.Annulus
open Filter
open scoped Classical BigOperators Topology
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- Every sample has the very same ordered triangle tags and the very same
owner cycle. Their signed areas are polynomials in the centre coordinates. -/
theorem star_tax_27 (z : Fin (original M).val.m)
    (inside : z∉unitBoundaryCells (original M).val.center)
    (low : (neighbors (original M).val.center z).card≤5) :
    let S:=B16.StarFaceGeometry.star (original M).val.center z
    (∑ f∈S,originalArea M f)≤((S.card:ℝ)*(tri:ℝ)-27/100)*(optimalRadius M.count)^2 := by
  let D:=original M
  let S:=B16.StarFaceGeometry.star D.val.center z
  let x:=Fin.cast D.property z
  let T:=DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.tagged (shape D) x
  have eq : T=S.image (labels D):=DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.original_set D z
  have ct : T.card=S.card:=by rw [eq,Finset.card_image_of_injective _ (DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.injective D)]
  have five : T.card≤5:=by rw [ct];exact (star_card D.val.normalizedCover inside).le.trans low
  have free : ¬∃ i b,(shape D).2 i=some (x,b) := by
    intro h;exact inside (by simpa [x] using (DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.owner_code D x).mp h)
  have samples (k : ℕ) :
      (∑ t∈T,DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value (points (M.trace k)) t)≤
        ((T.card:ℝ)*(tri:ℝ)-27/100)*(M.trace k).val.rho^2 := by
    have f:=M.frozen k
    have inner : Fin.cast (M.trace k).property.symm x∉unitBoundaryCells (M.trace k).val.center:=by
      intro h
      obtain ⟨i,b,e⟩:=(DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.owner_code (M.trace k) x).mpr h
      exact free ⟨i,b,by simpa only [f] using e⟩
    have card : (DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.tagged (shape (M.trace k)) x).card≤5:=by rw [f];exact five
    simpa only [f] using DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.sample_tax_27 (M.trace k) x inner card
  have cont : Continuous (fun p : Slot M.count→Point=>∑ t∈T,DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value p t):=by
    fun_prop [DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
  have paid:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
    (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) samples
  have val (f : D.val.Face) : DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value M.positions (labels D f)=originalArea M f := by
    simp only [DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value,labels,originalArea,originalCenter,←M.trace_sites]
  change (∑ f∈S,originalArea M f)≤_
  change (∑ t∈T,DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.value M.positions t)≤((T.card:ℝ)*_ - _)*_ at paid
  rw [ct,eq,Finset.sum_image (DiskCovering.N30.Lower.B15.PositiveCells.StarSamples.injective D).injOn] at paid
  simpa only [val] using paid

theorem star_tax (z : Fin (original M).val.m)
    (inside : z∉unitBoundaryCells (original M).val.center)
    (low : (neighbors (original M).val.center z).card≤5) :
    let S:=B16.StarFaceGeometry.star (original M).val.center z
    (∑ f∈S,originalArea M f)≤((S.card:ℝ)*(tri:ℝ)-1/4)*(optimalRadius M.count)^2 :=
  (star_tax_27 M z inside low).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem deep_star_subset {row : Row} (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M row)
    (hasOwner : ∀ k : Fin (band row.word).length,∃ j : Fin 15,
      DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices ((band row.word).get k))
    {z : Fin (original M).val.m} (hz : z∈deepSites (original M).val.center) :
    B16.StarFaceGeometry.star (original M).val.center z⊆
      Finset.univ\(Finset.univ.image P.originalFace) := by
  let D:=(original M).val
  have interior:=(Finset.mem_sdiff.mp hz).1
  have clear:=(Finset.mem_sdiff.mp hz).2
  intro f hf
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro hold
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hold
  obtain ⟨j,hw⟩:=hasOwner k
  let a:=P.center (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j)
  have fa : a∈(P.originalFace k).val:=DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.cell_mem P k _ hw
  have owner : a∈unitBoundaryCells D.center:=by
    have h:=P.owner j
    cases rev : P.reversed <;> simp only [rev,Bool.false_eq_true,ite_false,ite_true] at h
    · exact (D.boundary.owner_range _).mpr ⟨_,h.1.symm⟩
    · exact (D.boundary.owner_range _).mpr ⟨_,h.2.symm⟩
  have neq : z≠a:=fun e=>(mem_interiorSites.mp interior) (e.symm ▸ owner)
  exact clear (Finset.mem_filter.mpr ⟨interior,a,owner,
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover (P.originalFace k) neq ((mem_star _ _).mp hf) fa⟩)

theorem paid_cut {r : Row} (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M r) (empty : r.faces=[]) (ok : certified r=true)
    (hB : M.diagram.B=15) (hN : M.count≤30)
    (bounds : cancels (outerCycle++(cutCycle r.word).map Prod.swap) (band r.word)=true)
    (count : (band r.word).length+17=43)
    (owners : ∀ k : Fin (band r.word).length,∃ j : Fin 15,
      DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices ((band r.word).get k))
    {z : Fin (original M).val.m} (hz : z∈deepSites (original M).val.center)
    (low : (neighbors (original M).val.center z).card≤5) :
    let Q:=DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.source (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.unordered P empty) ok
    area (cutCycle r.word) (Z M Q.reversed Q.name)≤(17*(tri:ℝ)-1/4)*(radiusCap:ℝ)^2 := by
  let Q:=DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.source (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.unordered P empty) ok
  let B:=DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.labelledBand P empty ok
  let E:=unused M B
  let S:=B16.StarFaceGeometry.star (original M).val.center z
  let R:=(optimalRadius M.count)^2
  have sub : S⊆E:=deep_star_subset M P owners hz
  have starBound : (∑ f∈S,originalArea M f)≤((S.card:ℝ)*(tri:ℝ)-1/4)*R:=
    star_tax M z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1) low
  have pieces:=Finset.sum_sdiff sub (f:=originalArea M)
  have costs : (∑ f∈E\S,originalArea M f)≤((E\S).card:ℝ)*((tri:ℝ)*R):=by
    simpa [R] using Finset.sum_le_sum (s:=E\S) (fun f _=>face_upper_precise M f)
  obtain ⟨cut,total⟩:=cut_faces M hB hN Q (DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.tags P empty ok) B bounds count
  have len : ((E\S).card:ℝ)+(S.card:ℝ)≤17:=by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card sub).le.trans total
  have pos : 0≤(tri:ℝ)*R:=mul_nonneg (by norm_num [tri]) (sq_nonneg _)
  have full := mul_le_mul_of_nonneg_right len pos
  have add : (∑ f∈E,originalArea M f)≤(17*(tri:ℝ)-1/4)*R:=by
    nlinarith only [starBound,pieces,costs,full]
  have lt : optimalRadius M.count<(radiusCap:ℝ):=radius_bound M
  have capped : R≤(radiusCap:ℝ)^2:=sq_le_sq' (by linarith [lt,M.above_fifth]) lt.le
  change area (cutCycle r.word) (Z M Q.reversed Q.name)≤_
  rw [cut]
  exact add.trans (mul_le_mul_of_nonneg_left capped (by norm_num [tri]))

end
end DiskCovering.N30.Lower.B15.PositiveCells.StarLimit
