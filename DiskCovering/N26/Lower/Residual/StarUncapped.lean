module

public import DiskCovering.N26.Lower.Residual.StarPrices

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Minimality Minimality.EarRows DiskCovering.N26.Lower.Classification Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ} {C : BoundaryCycle c}

theorem pool_exact (A : Frame c r C) :
    (pool A).card+2=2*(originalBlock A.root).card := by
  let P := Finset.univ.image (fun f : Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock A.root) => f.val)
  let K := Finset.univ.image A.rim.outsideFace
  have off : Disjoint P K := by
    apply Finset.disjoint_left.mpr
    intro f hf hk
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hk
    have hs : A.rim.support i ∈ p.val.val := by
      rw [←hi,A.rim.outside_vertices]; simp
    exact mem_interiorSites.mp ((originalBlock_subset A.root) (p.property hs)) (A.rim.support_outer i)
  change (P∪K).card+2=_
  rw [Finset.card_union_of_disjoint off]
  dsimp [P,K]
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,
    Finset.card_image_of_injective _ A.rimFace_injective,Finset.card_univ,Fintype.card_fin,
    Geometry.CentralPatch.CentralPatchEuler.face_card]
  exact A.faces

private theorem boundary_off_pool (A : Frame c r C) (hr : r<1/2) (i : Fin C.count) :
    outerFace C A.diagram.normalized hr i ∉ pool A := by
  let f := outerFace C A.diagram.normalized hr i
  obtain ⟨_,_,ha,hb,hab,_,_,_⟩ := directed_edge_owners A.diagram.normalized f
    (edge_in_outerFace C A.diagram.normalized hr i)
  have own (k : Fin C.count) : C.owner k∈unitBoundaryCells c := (C.owner_range _).2 ⟨k,rfl⟩
  have ni (k : Fin A.rim.size) : A.rim.vertex k∉unitBoundaryCells c :=
    mem_interiorSites.mp ((originalBlock_subset A.root) (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)
  intro bad
  rcases Finset.mem_union.mp bad with hf|hf
  · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hf
    have H : C.owner i∈p.val.val := hp.symm ▸ ha
    exact (mem_interiorSites.mp ((originalBlock_subset A.root) (p.property H))) (own i)
  · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf
    have unique (j : Fin C.count) (hj : C.owner j∈f.val) : C.owner j=A.rim.support k := by
      change A.rim.outsideFace k=f at hk
      rw [←hk,A.rim.outside_vertices] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      exact (hj.resolve_left (fun e => ni k (e ▸ own j))).resolve_left (fun e => ni _ (e ▸ own j))
    exact hab ((unique i ha).trans (unique _ hb).symm)

theorem uncapped_excludes_four_eight {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (hR : R ≤ workingUpper) (hm : D.m=26) (hb : D.B=17)
    (uncapped : ∀ f : VoronoiFace D.center, ∃ p∈f.val, p∉unitBoundaryCells D.center)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=4 ∨
      (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card=8) : False := by
  obtain ⟨A⟩ := frame_of_competitor D hR
  let B := D.boundary
  let σ := D.rho
  let h := A.diagram.normalized
  let rim := Finset.univ.image (outerFace B h D.rho_half)
  have ir := outerFace_injective B h D.rho_half uncapped
  have cr : rim.card=17 := by
    dsimp [rim]; rw [Finset.card_image_of_injective _ ir,Finset.card_univ,Fintype.card_fin]; exact hb
  have hc := pool_exact A
  rw [full_at_seventeen D A hb hm] at hc
  have hmI := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at hmI
  have cf := Geometry.Radial.BoundaryFaceOrientation.face_count B h D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at cf
  have cf' : (Finset.univ : Finset (VoronoiFace D.center)).card=(voronoiFaces D.center).card := by simp
  have heq : pool A=Finset.univ \ rim := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hfr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hfr
      exact boundary_off_pool A D.rho_half i hf
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ rim),cf']
      omega
  have hρ := D.rho_lt.le.trans hR
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    boundary_face_support B h hρ D.rho_half i)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,Minimality.RawRows.angle_total B h hρ,Minimality.RawRows.shoelace B h hρ] at lower
  have count : B.count=17 := hb
  rw [show (B.count:ℝ)=17 by exact_mod_cast count] at lower
  have outer_sum : (∑ f ∈ rim, area f/workingUpper^2) =
      ∑ i : Fin B.count, area (outerFace B h D.rho_half i)/workingUpper^2 :=
    Finset.sum_image ir.injOn
  have split := Finset.sum_sdiff (f:=fun f : VoronoiFace D.center => area f/workingUpper^2)
    (Finset.subset_univ rim)
  rw [←heq,outer_sum,←Finset.sum_div] at split
  have high := seventeen_upper D hR A hb hm hz hd
  have maxb := pooled_margin
  simp only [circlePrice,taxT,Rat.cast_div,Rat.cast_ofNat] at lower
  split_ifs at high with hfour
  · linarith only [lower,split,high,lt_of_le_of_lt (le_max_left _ _) maxb]
  · linarith only [lower,split,high,lt_of_le_of_lt (le_max_right _ _) maxb]

end
end DiskCovering.N26.Lower.Residual.Star
