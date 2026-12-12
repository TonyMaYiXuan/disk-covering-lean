module

public import DiskCovering.N26.Lower.Residual.MaxDegree
public import DiskCovering.N26.Lower.Minimality.CapLedger
meta import DiskCovering.N26.Lower.Residual.MaxDegree
meta import DiskCovering.N26.Lower.Minimality.CapLedger

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Minimality Minimality.OriginalAreaLedger
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Radial.RadialNormalization
open scoped Classical BigOperators
noncomputable section

theorem pool_area {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) :
    (∑ f∈DiskCovering.N26.Lower.Residual.Star.pool A,area f) = rimArea D A+exteriorArea D A := by
  have hcore : Finset.univ.image
      (fun f : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.PatchFace D.center (originalBlock A.root) => f.val) = core D A := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.property⟩
    · intro hf
      exact Finset.mem_image.mpr ⟨⟨f,(Finset.mem_filter.mp hf).2⟩,Finset.mem_univ _,rfl⟩
  rw [DiskCovering.N26.Lower.Residual.Star.pool,hcore]
  change (∑ f∈core D A ∪ exterior D A,area f)=_
  rw [Finset.sum_union (disjoint D A),core_area,exterior_area]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem trig_nine :
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2/9) ⟨0,642788/10^6⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallCosPi (2/9) ⟨0,766045/10^6⟩=true := by native_decide

private theorem nine_height :
    height (2*Real.pi/9) ≤ (642788/10^6)*(1+766045/10^6) := by
  have sn := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound trig_nine.1).2
  have cs := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallCosPi_sound trig_nine.2).2
  norm_num at sn cs
  unfold height
  apply mul_le_mul
  · convert sn using 1 <;> ring_nf
  · apply add_le_add (le_refl (1:ℝ))
    convert cs using 1 <;> ring_nf
  · linarith only [Real.neg_one_le_cos (2*Real.pi/9)]
  · norm_num

/-- A single genuine owner ear excludes every four- or nine-valent deep
    site. The star, opposite faces and ear ledger all belong to the supplied
    cover. This also applies when the nine-shell block has two deep sites. -/
theorem capped_star_excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (cap : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=15)
    (full : originalBlock A.root=interiorSites D.center)
    (ear : D.Face) (owners : ear.val⊆unitBoundaryCells D.center)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (degree : (neighbors D.center z).card=4 ∨ (neighbors D.center z).card=9) : False := by
  let p := DiskCovering.N26.Lower.Residual.Star.pairedFaces A.diagram.normalized D.prepared.private_points hz
  have hU := sq_pos_of_pos workingUpper_pos
  have hr := D.rho_lt.le.trans cap
  have count := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at count
  have sites : (originalBlock A.root).card=11 := by rw [full]; omega
  have lower := Minimality.CapLedger.lower_sharp D A cap hm hb ear owners
  rw [sites,←pool_area D A] at lower
  norm_num at lower
  have poolFloor : (2419722:ℝ)/100000 ≤ (∑ f∈DiskCovering.N26.Lower.Residual.Star.pool A,area f)/workingUpper^2 := by
    apply (le_div_iff₀ hU).2
    linarith only [lower]
  have incl : p⊆DiskCovering.N26.Lower.Residual.Star.pool A := DiskCovering.N26.Lower.Residual.Star.paired_in_pool A full _ hz
  have nPool := DiskCovering.N26.Lower.Residual.Star.pool_card_le A
  rw [sites] at nPool
  have np : p.card=2*(neighbors D.center z).card := DiskCovering.N26.Lower.Residual.Star.paired_card _ _ _
  have hρ : D.rho^2 ≤ workingUpper^2 := by
    simpa only [sq] using mul_self_le_mul_self D.radius_nonneg hr
  have cost (f : D.Face) : area f/workingUpper^2 ≤ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A :=
    (div_le_iff₀ hU).2 ((face_area_le D f).trans (mul_le_mul_of_nonneg_left hρ area_bounds.1))
  have rest := Finset.sum_le_sum (s:=DiskCovering.N26.Lower.Residual.Star.pool A \ p) (fun f _ => cost f)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset incl,nsmul_eq_mul,←Finset.sum_div] at rest
  have split := Finset.sum_sdiff (f:=fun f : D.Face => area f) incl
  rw [←split,add_div] at poolFloor
  rcases degree with four | nine
  · have paired := DiskCovering.N26.Lower.Residual.Star.paired_four A.diagram.normalized D.prepared.private_points hz hr four
    change (∑ f∈p,area f)/workingUpper^2 ≤ _ at paired
    have n : ((DiskCovering.N26.Lower.Residual.Star.pool A).card-p.card:ℕ) ≤ 12 := by omega
    have nr : (((DiskCovering.N26.Lower.Residual.Star.pool A).card-p.card:ℕ):ℝ) ≤ 12 := by exact_mod_cast n
    linarith only [rest,paired,poolFloor,
      mul_le_mul_of_nonneg_right nr area_bounds.1,area_bounds.2]
  · have paired := DiskCovering.N26.Lower.Residual.Star.paired_regular A.diagram.normalized D.prepared.private_points hz hr
      9 nine (by decide)
    change (∑ f∈p,area f)/workingUpper^2 ≤ 2*(9:ℝ)*height (2*Real.pi/9) at paired
    have n : ((DiskCovering.N26.Lower.Residual.Star.pool A).card-p.card:ℕ) ≤ 2 := by omega
    have nr : (((DiskCovering.N26.Lower.Residual.Star.pool A).card-p.card:ℕ):ℝ) ≤ 2 := by exact_mod_cast n
    linarith only [rest,paired,poolFloor,nine_height,
      mul_le_mul_of_nonneg_right nr area_bounds.1,area_bounds.2]

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
