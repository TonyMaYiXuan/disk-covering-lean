module

public import DiskCovering.N26.Lower.Minimality.PhysicalChart

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def core := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock A.root)
def exterior := Finset.univ.image A.rim.outsideFace
def rimArea := ∑ i : Fin A.rim.size, cross (D.center (A.rim.vertex i))
  (D.center (A.rim.vertex (finRotate A.rim.size i)))/2
def exteriorArea := ∑ i : Fin A.rim.size,area (A.rim.outsideFace i)

theorem core_euler : (core D A).card+A.rim.size+2=2*(originalBlock A.root).card := by
  have eq : (core D A).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock A.root) := by
    ext f
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨z.prop,(Finset.mem_filter.mp hz).2⟩
    · intro h
      obtain ⟨hF,hQ⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨f,hF⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩,rfl⟩
  have count := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at count
  rw [count]
  exact A.faces

/-- Stokes on the actual induced root block; all its original interior
faces are counted, including those touching two different deep sites. -/
theorem core_area : (∑ f∈core D A,area f)=rimArea D A := by
  let pair := fun i : Fin A.rim.size => (A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i))
  have e := sum_faces_eq_boundary (core D A) (fun f => directedEdges (positiveTriangle f))
    (fun t => cross (D.center t.1) (D.center t.2)/2)
    (fun f _ g _ t hf hg => directed_edge_unique D.normalizedCover f g t hf hg)
    (by intro z _; dsimp [cross]; ring)
  change (∑ f∈core D A,∑ t∈directedEdges (positiveTriangle f), cross (D.center t.1) (D.center t.2)/2)=
      ∑ t∈rim D.center (originalBlock A.root),cross (D.center t.1) (D.center t.2)/2 at e
  rw [A.rim.rim_complete,Finset.sum_image (fun i _ j _ h => A.rim.vertex.injective (congrArg Prod.fst h))] at e
  simpa only [area,Finset.sum_div,rimArea] using e

theorem outer_injective : Function.Injective A.rim.outsideFace := by
  intro i j eq
  have c := congrArg (fun f : D.Face => f.val∩interiorSites D.center) eq
  change (A.rim.outsideFace i).val∩interiorSites _=(A.rim.outsideFace j).val∩interiorSites _ at c
  rw [A.outer_two_shell,A.outer_two_shell] at c
  have ii : A.rim.vertex i∈({A.rim.vertex j,A.rim.vertex (finRotate A.rim.size j)} : Finset _) := by rw [←c]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,A.rim.vertex.injective.eq_iff] at ii
  rcases ii with same|rev
  · exact same
  · have jj : A.rim.vertex j∈({A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i)} : Finset _) := by rw [c]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton,A.rim.vertex.injective.eq_iff] at jj
    rcases jj with same|back
    · exact same.symm
    · have dir := A.rim.outside_edge i
      have other := A.rim.outside_edge j
      rw [←rev,←eq] at other
      rw [←back] at dir
      exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _ dir other).elim

theorem disjoint : Disjoint (core D A) (exterior D A) := by
  apply Finset.disjoint_left.mpr
  intro f hf hh
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  exact (A.rim.outside_not_subset (originalBlock_subset A.root) j) ((Finset.mem_filter.mp hf).2)

theorem exterior_card : (exterior D A).card=A.rim.size := by
  simp [exterior,Finset.card_image_of_injective _ (outer_injective D A)]

theorem exterior_area : (∑ f∈exterior D A,area f)=exteriorArea D A := by
  rw [exterior,Finset.sum_image (outer_injective D A).injOn]
  rfl

def selected (useCore useExterior : Bool) :=
  (if useCore then core D A else ∅) ∪ (if useExterior then exterior D A else ∅)

theorem selected_card (useCore useExterior : Bool) : (selected D A useCore useExterior).card=
    (if useCore then (core D A).card else 0)+(if useExterior then A.rim.size else 0) := by
  cases useCore <;> cases useExterior <;>
    simp [selected,Finset.card_union_of_disjoint (disjoint D A),exterior_card D A]

theorem selected_area (useCore useExterior : Bool) : (∑ f∈selected D A useCore useExterior,area f)=
    (if useCore then rimArea D A else 0)+(if useExterior then exteriorArea D A else 0) := by
  cases useCore <;> cases useExterior <;>
    simp [selected,Finset.sum_union (disjoint D A),core_area D A,exterior_area D A]

/-- All four owner/polygon/outside-face costs hold at the *actual*
working radius; positive and negative total radius prices can therefore
be combined before substituting the certified upper/lower endpoints. -/
theorem cost (hm : D.m=26) (hb : D.B=15) (useCore useExterior : Bool) :
    ownerArea D-(if useCore then rimArea D A else 0)-(if useExterior then exteriorArea D A else 0) ≤
      ((35-((if useCore then (core D A).card else 0)+(if useExterior then A.rim.size else 0)) : ℕ):ℝ)*
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A*D.rho^2 := by
  let F := selected D A useCore useExterior
  have H := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _ => face_area_le D f)
  have total : ownerArea D=∑ f : D.Face,area f := owner_shoelace_eq_faces D.boundary D.normalizedCover D.rho_half
  have split := Finset.sum_sdiff (f:=area) (Finset.subset_univ F)
  have ct := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at ct
  have card : Fintype.card D.Face=35 := by
    change Fintype.card {f // f∈voronoiFaces D.center} = 35
    rw [Fintype.card_coe]
    omega
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ F),Finset.card_univ,card,
    nsmul_eq_mul] at H
  dsimp only [F] at H split
  rw [selected_card] at H
  rw [selected_area] at split
  rw [total]
  linarith only [H,split]

theorem shell_area_cost : rimArea D A≤((core D A).card:ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A*D.rho^2 := by
  have h := Finset.sum_le_sum (s:=core D A) (fun f _ => face_area_le D f)
  rw [core_area,Finset.sum_const,nsmul_eq_mul] at h
  simpa only [mul_assoc] using h

/-- The exact core debit in the nine-shell annulus: eleven original
faces with two deep sites, nine original faces in the one-leaf case. -/
theorem nine_core_card (hm : D.m=26) (hb : D.B=15) (h9 : A.rim.size=9) :
    (core D A).card=if originalBlock A.root=interiorSites D.center then 11 else 9 := by
  have e := core_euler D A
  have ct := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at ct
  split_ifs with full
  · have cardEq : (originalBlock A.root).card=(interiorSites D.center).card := congrArg Finset.card full
    omega
  · rcases DiskCovering.N26.Lower.Minimality.NineRings.block_cases D A hb hm h9 with no|⟨_,_,ten,_⟩
    · exact (full no.1).elim
    · omega

/-- The ten-shell annulus must be saturated and contains ten original
core faces. -/
theorem ten_core_card (hm : D.m=26) (hb : D.B=15) (h10 : A.rim.size=10) :
    originalBlock A.root=interiorSites D.center ∧ (core D A).card=10 := by
  have ct := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at ct
  have low := A.root_off_rim
  have sub := originalBlock_subset A.root
  have high := Finset.card_le_card sub
  have e := core_euler D A
  exact ⟨Finset.eq_of_subset_of_card_le sub (by omega),by omega⟩

end
end DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
