module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTen
public import DiskCovering.N30.Lower.Classification.B17Profile.ThreeStars

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

private theorem interior_eq : M.diagram.interiorSites=interiorSites M.diagram.center := by
  ext i
  simp only [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites,
    Finset.mem_sdiff,Finset.mem_univ,true_and,M.diagram.owner_iff,M.diagram.boundary.owner_range]

/-- The pendant site cannot be on a face with three nonowners: the other two distinct sites
would both be its sole interior neighbor. Thus the two true core face sets coincide. -/
theorem core_eq {x p : Fin M.diagram.m} (one : Classification.ShortCaps.annex M={x}) (L : Classification.ShortCaps.PhysicalLeaf D p x) :
    layer D M.diagram.interiorSites 3=DiskCovering.N30.Lower.B17.Leaf.core M := by
  ext f
  rw [interior_eq M,core_iff]
  change (f.val⊆interiorSites M.diagram.center) ↔ f∈Finset.univ.filter (fun f : M.diagram.Face=>f.val⊆originalBlock M.root)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨?_,fun h=>(interior_eq M) ▸ h.trans (originalBlock_subset M.root)⟩
  intro inside u uf
  by_contra exterior
  have inAnn : u∈Classification.ShortCaps.annex M := Finset.mem_sdiff.mpr ⟨(interior_eq M).symm ▸ inside uf,exterior⟩
  have ux : u=x:=Finset.mem_singleton.mp (one ▸ inAnn)
  subst u
  have pair := Finset.card_eq_two.mp (show (f.val.erase x).card=2 by rw [Finset.card_erase_of_mem uf,f.card])
  obtain ⟨y,z,yz,eq⟩:=pair
  have yIn : y∈f.val.erase x:=by rw [eq];simp
  have zIn : z∈f.val.erase x:=by rw [eq];simp
  obtain ⟨yx,yf⟩:=Finset.mem_erase.mp yIn
  obtain ⟨zx,zf⟩:=Finset.mem_erase.mp zIn
  exact yz ((L.only_neighbor y (inside yf) (Classification.NineShellEars.face_adjacent D f yx.symm uf yf)).trans
    (L.only_neighbor z (inside zf) (Classification.NineShellEars.face_adjacent D f zx.symm uf zf)).symm)

/-- Without charging any leaf face, the non-six branch retains the original deep star.
If all three degrees are six the original core contains a true deep triangle and no SSS. -/
theorem physical (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (S : Classification.OriginalShape.Shape M P)
    (hk : P.size=9) (three : (deepSites M.diagram.center).card=3) {p x : Fin M.diagram.m}
    (one : Classification.ShortCaps.annex M={x}) (L : Classification.ShortCaps.PhysicalLeaf D p x) :
    (∃v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≠6 ∧
      0.207≤∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,tax M.diagram.rho f) ∨
    (∃t : M.diagram.Face,t.val=deepSites M.diagram.center ∧ shellTriangles D=∅ ∧
      ∀v∈t.val,(neighbors M.diagram.center v).card=6) := by
  by_cases six : ∀v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card=6
  · right
    have thirteen : (layer D (interiorSites M.diagram.center) 3).card=13 := by
      rw [← interior_eq M,core_eq M one L]
      change (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root)).card=13
      rw [B16.Individual.RimFlux.count_eq]
      have tally:=S.faces
      have split:=S.partition
      omega
    obtain ⟨a,b,c,ab,ac,bc,T⟩:=Finset.card_eq_three.mp three
    have au : a∈deepSites M.diagram.center:=by rw [T];simp
    have bu : b∈deepSites M.diagram.center:=by rw [T];simp
    have cu : c∈deepSites M.diagram.center:=by rw [T];simp
    have count:=triple_census D ab ac bc T
    rw [six a au,six b bu,six c cu,thirteen] at count
    have bonds : VoronoiAdjacent M.diagram.center a b ∧ VoronoiAdjacent M.diagram.center a c ∧ VoronoiAdjacent M.diagram.center b c := by
      by_contra no
      unfold edgeCount at count
      split_ifs at count <;> first | omega | exact no ⟨by assumption,by assumption,by assumption⟩
    have edges : edgeCount D a b c=3:=by simp [edgeCount,bonds.1,bonds.2.1,bonds.2.2]
    rw [edges,ite_eq_left rfl] at count
    obtain ⟨t,tf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover
      M.diagram.prepared.private_points bonds.1 bonds.2.2 bonds.2.1.symm
    have all:=tf.trans T.symm
    exact ⟨t,all,Finset.card_eq_zero.mp (by omega),fun v h=>six v (all ▸ h)⟩
  · have witness : ∃v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≠6:=by
      by_contra! no
      exact six no
    obtain ⟨v,hv,ne⟩:=witness
    exact Or.inl ⟨v,hv,ne,DiskCovering.N30.Lower.B17.Leaf.core_credit M hm hb hv ne⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore
