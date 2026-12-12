module

public import DiskCovering.N30.Lower.B15.PositiveCells.StarLimit
public import DiskCovering.N30.Lower.B16.Leaf.Area
public import DiskCovering.N30.Lower.B17.Base16.Geometry198
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.LimitDiagram
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Filter
open scoped BigOperators Classical Topology
noncomputable section
variable {m : ℕ} {upper : ℝ} (D : Diagram m upper)

theorem four_sample (x : Fin m) (hi : Fin.cast D.property.symm x∉unitBoundaryCells D.val.center)
    (four : (B15.PositiveCells.StarSamples.tagged (shape D) x).card=4) :
    (∑t∈B15.PositiveCells.StarSamples.tagged (shape D) x,B15.PositiveCells.StarSamples.value (points D) t)≤4*D.val.rho^2:=by
  let z:=Fin.cast D.property.symm x
  let star₀:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.val.center z
  have rows : B15.PositiveCells.StarSamples.tagged (shape D) x=star₀.image (Classification.LimitDiagram.labels D):=by
    simpa [star₀,z] using B15.PositiveCells.StarSamples.original_set D z
  have c : star₀.card=4:=by simpa only [rows,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D)] using four
  have deg : (neighbors D.val.center z).card=4:=(star_card D.val.normalizedCover hi).symm.trans c
  have upper:=DiskCovering.N30.Lower.B16.Leaf.four_bound D.val hi deg
  rw [rows,Finset.sum_image (B15.PositiveCells.StarSamples.injective D).injOn]
  simp only [B15.PositiveCells.StarSamples.sample_value,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right upper (sq_nonneg _)

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count
local notation "value₀" => B15.PositiveCells.OriginalRows.originalArea M

theorem four_limit (u : Fin (((Classification.MinimumStress.original M).val).m)) (hi : u∈(((Classification.MinimumStress.original M).val).interiorSites)) (deg : (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4) :
    (∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u,value₀ f)≤4*r₀^2:=by
  let D₀:=Classification.MinimumStress.original M
  let z:=Fin.cast D₀.property u
  let S:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u
  let tags:=B15.PositiveCells.StarSamples.tagged (shape D₀) z
  have orig : tags=S.image (Classification.LimitDiagram.labels D₀):=B15.PositiveCells.StarSamples.original_set D₀ u
  have cnt : tags.card=4:=by rw [orig,Finset.card_image_of_injective _ (B15.PositiveCells.StarSamples.injective D₀)];exact (star_card (((Classification.MinimumStress.original M).val).normalizedCover) (mem_interiorSites.mp hi)).trans deg
  have no : ¬∃i b,(shape D₀).2 i=some (z,b):=by
    intro outside
    exact (mem_interiorSites.mp hi) (by simpa [z] using (B15.PositiveCells.StarSamples.owner_code D₀ z).mp outside)
  have sample (k : ℕ) : (∑t∈tags,B15.PositiveCells.StarSamples.value (points (M.trace k)) t)≤4*(M.trace k).val.rho^2:=by
    have same:=M.frozen k
    have empty : Fin.cast (M.trace k).property.symm z∉unitBoundaryCells (M.trace k).val.center:=by
      intro h
      obtain ⟨i,b,h'⟩:=(B15.PositiveCells.StarSamples.owner_code (M.trace k) z).mpr h
      exact no ⟨i,b,by simpa only [same] using h'⟩
    have four : (B15.PositiveCells.StarSamples.tagged (shape (M.trace k)) z).card=4:=same ▸ cnt
    simpa only [same] using four_sample (M.trace k) z empty four
  have cont : Continuous (fun p : Slot M.count→Point=>∑t∈tags,B15.PositiveCells.StarSamples.value p t):=by
    fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
  have paid:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
    (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) sample
  have val (f : (((Classification.MinimumStress.original M).val).Face)) : B15.PositiveCells.StarSamples.value M.positions (Classification.LimitDiagram.labels D₀ f)=value₀ f:=by
    simp only [B15.PositiveCells.StarSamples.value,Classification.LimitDiagram.labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
  change (∑t∈tags,B15.PositiveCells.StarSamples.value M.positions t)≤4*r₀^2 at paid
  rw [orig,Finset.sum_image (B15.PositiveCells.StarSamples.injective D₀).injOn] at paid
  simpa only [val] using paid

theorem charged_star {u : Fin (((Classification.MinimumStress.original M).val).m)} (hi : u∈(((Classification.MinimumStress.original M).val).interiorSites)) (low : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5) :
    (∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u,value₀ f)≤
      (((DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u).card:ℝ)*(triCap:ℝ)-(if (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4 then 119/100 else 27/100))*r₀^2:=by
  by_cases four : (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4
  · rw [ite_eq_left four,(star_card (((Classification.MinimumStress.original M).val).normalizedCover) (mem_interiorSites.mp hi)).trans four]
    exact (four_limit M u hi four).trans (mul_le_mul_of_nonneg_right (by norm_num [triCap]) (sq_nonneg _))
  · rw [ite_eq_right four]
    apply (B15.PositiveCells.StarLimit.star_tax_27 M u (mem_interiorSites.mp hi) low).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have eq : (B15.Annulus.tri:ℝ)≤(triCap:ℝ):=by norm_num [B15.Annulus.tri,triCap]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left eq (Nat.cast_nonneg _)) _

theorem region {u : Fin (((Classification.MinimumStress.original M).val).m)} (hi : u∈(((Classification.MinimumStress.original M).val).interiorSites)) (low : (neighbors (((Classification.MinimumStress.original M).val).center) u).card≤5)
    (S : Finset (((Classification.MinimumStress.original M).val).Face)) (sub : DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u⊆S) :
    (∑f∈S,value₀ f)≤((S.card:ℝ)*(triCap:ℝ)-(if (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4 then 119/100 else 27/100))*r₀^2:=by
  let V:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u
  have paid:=charged_star M hi low
  have rest:=Finset.sum_le_sum (s:=S\V) (fun f _=>(B15.PositiveCells.OriginalRows.face_upper_precise M f).trans
    (mul_le_mul_of_nonneg_right (by norm_num [B15.Annulus.tri,triCap] : (B15.Annulus.tri:ℝ)≤(triCap:ℝ)) (sq_nonneg _)))
  have pieces:=Finset.sum_sdiff sub (f:=value₀)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub)] at rest
  change (∑f∈V,value₀ f)≤((V.card:ℝ)*(triCap:ℝ)-_)*r₀^2 at paid
  linarith only [pieces,rest,paid]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
