module

public import DiskCovering.N26.Lower.Residual.StarLedger

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.EarRows
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarArea
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {ρ : ℝ}

private def faceEdges (f : VoronoiFace c) := directedEdges (positiveTriangle f)

private theorem boundary_count (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hr : ρ<1/2) :
    (boundaryEdges Finset.univ (faceEdges (c:=c))).card=C.count := by
  change (boundaryEdges Finset.univ (fun f : VoronoiFace c => directedEdges (positiveTriangle f))).card=_
  rw [Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hr,Geometry.Radial.BoundaryFaceOrientation.outerEdges,
    Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  exact fun _ _ he => C.owner_injective (congrArg Prod.fst he)

private theorem total_potential (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) :
    (∑ f : VoronoiFace c,∑ e∈faceEdges f,sidePotential c e)=
      (∑ f : VoronoiFace c,area f/workingUpper^2)-(circlePrice:ℝ)*(2*Real.pi) := by
  let hr := hρ.trans_lt workingUpper_lt_half
  rw [sum_faces_eq_boundary Finset.univ faceEdges (sidePotential c)
    (fun f _ g _ e hf hg => directed_edge_unique h f g e hf hg) (by
      intro e he
      obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp he
      exact sidePotential_swap h hr f hf)]
  change (∑ e∈boundaryEdges Finset.univ (fun f : VoronoiFace c => directedEdges (positiveTriangle f)),
    sidePotential c e)=_
  rw [Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hr,Geometry.Radial.BoundaryFaceOrientation.outerEdges,
    Finset.sum_image]
  · have on (k : Fin C.count) : C.owner k∈unitBoundaryCells c := (C.owner_range _).2 ⟨k,rfl⟩
    have cost (i : Fin C.count) :
        sidePotential c (C.owner i,C.owner (C.next i))=W C i-(circlePrice:ℝ)*θ C i := by
      simp [sidePotential,ownerSide,on,W,θ]
    simp only [cost,Finset.sum_sub_distrib,←Finset.mul_sum,Minimality.RawRows.shoelace C h hρ,Minimality.RawRows.angle_total C h hρ]
  · exact fun _ _ _ _ he => C.owner_injective (congrArg Prod.fst he)

/-- Lower bound on the sixteen original central and shell faces. Each internal
owner edge pays according to the number of pure-owner faces on its two sides.
Every original boundary edge leaves exactly one net budget unit, independently
of the number of caps or their triangulations. -/
theorem full_pool_lower {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (A : Frame D.center D.rho D.boundary) (hb : D.B≤17)
    (full : originalBlock A.root=interiorSites D.center) :
    2*Real.pi*(6249799/1000000)-(D.B:ℝ)*(1167/1000) ≤ (∑ f∈pool A,area f)/workingUpper^2 := by
  let C := D.boundary
  let h := A.diagram.normalized
  have hρ := D.rho_lt.le.trans cap
  have hB : C.count=D.B := rfl
  have pe := pool_exact A
  rw [full] at pe
  have ni := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at ni
  have fc := Minimality.RawRows.count_faces C h hρ
  have rest : (Finset.univ \ pool A).card=D.B := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  have bound := sum_ge_boundary (faceEdges (c:=D.center)) sidePayment
    (fun f g e hf hg => directed_edge_unique h f g e hf hg) ((taxT:ℝ)/2)
    (outer_payment C h hρ) (interior_payment_of_le C h hρ hb)
  rw [boundary_count C h D.rho_half,hB] at bound
  have balanced := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun (f : VoronoiFace D.center) _ => face_balance A D.rho_half full f)
  change (∑ f : VoronoiFace D.center,∑ e∈faceEdges f,sidePayment f e)=
    ∑ f : VoronoiFace D.center, ((∑ e∈faceEdges f,sidePotential D.center e)+
      (if f∈pool A then 0 else 3*(taxT:ℝ)/2-area f/workingUpper^2)) at balanced
  have total := total_potential C h hρ
  rw [Finset.sum_add_distrib,total] at balanced
  let g := fun f : VoronoiFace D.center => 3*(taxT:ℝ)/2-area f/workingUpper^2
  have no (f : VoronoiFace D.center) (hf : f∈Finset.univ \ pool A) : f∉pool A :=
    (Finset.mem_sdiff.mp hf).2
  have split := Finset.sum_sdiff (f:=fun f : VoronoiFace D.center =>
    if f∈pool A then 0 else g f) (Finset.subset_univ (pool A))
  have pool_zero : (∑ f∈pool A,if f∈pool A then (0:ℝ) else g f)=0 :=
    Finset.sum_eq_zero (fun f hf => ite_eq_left hf)
  have keep : (∑ f∈Finset.univ \ pool A,if f∈pool A then (0:ℝ) else g f)=
      ∑ f∈Finset.univ \ pool A,g f :=
    Finset.sum_congr rfl (fun f hf => ite_eq_right (no f hf))
  rw [pool_zero,add_zero,keep] at split
  rw [←split] at balanced
  dsimp only [g] at balanced
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,rest] at balanced
  have parts := Finset.sum_sdiff (f:=fun f : VoronoiFace D.center => area f/workingUpper^2)
    (Finset.subset_univ (pool A))
  rw [←Finset.sum_div (pool A)] at parts
  simp only [taxT,circlePrice,Rat.cast_div,Rat.cast_ofNat] at bound balanced
  linarith only [parts,balanced,bound]

theorem seventeen_lower {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (A : Frame D.center D.rho D.boundary) (hb : D.B=17) (hm : D.m=26) :
    2*Real.pi*(6249799/1000000)-17*(1167/1000) ≤ (∑ f∈pool A,area f)/workingUpper^2 := by
  have H := full_pool_lower D cap A hb.le (full_at_seventeen D A hb hm)
  simpa only [hb,Nat.cast_ofNat] using H

/-- Fourfold and eightfold deep stars are impossible in the seventeen-owner
branch, for every realization of the original owner caps. -/
theorem seventeen_degree_four_eight {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=17)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4 ∨
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=8) : False := by
  obtain ⟨A⟩ := frame_of_competitor D cap
  have lower := seventeen_lower D cap A hb hm
  have upper := seventeen_upper D cap A hb hm hz hd
  have strict := pooled_margin
  split_ifs at upper
  · exact (not_lt_of_ge (lower.trans upper)) ((le_max_left _ _).trans_lt strict)
  · exact (not_lt_of_ge (lower.trans upper)) ((le_max_right _ _).trans_lt strict)

end
end DiskCovering.N26.Lower.Residual.Star
