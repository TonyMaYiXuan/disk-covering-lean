module

public import DiskCovering.N30.Lower.Classification.B17Profile.ThreeStars
public import DiskCovering.N30.Lower.Classification.TwoFanAttachments

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.TwoFanJunctions
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

def inactiveShell (S : Spine D Q) : Finset (Fin D.m) :=
  (Q∩shellSites D.center)\(neighbors D.center S.x∪neighbors D.center S.y)

theorem inactive_count_of_closed (S : Spine D Q) (P : Data D.center Q) (size : P.size=10)
    (insideQ : Q⊆interiorSites D.center) (H : DeepClosed D Q) (six : ∀ p∈deepSites D.center,(neighbors D.center p).card=6) :
    (inactiveShell S).card=2 := by
  let X:=neighbors D.center S.x
  let Y:=neighbors D.center S.y
  have dx : S.x∈deepSites D.center:=by rw [S.deep]; simp
  have dy : S.y∈deepSites D.center:=by rw [S.deep]; simp
  have a : X.card=6:=six _ dx
  have b : Y.card=6:=six _ dy
  have common : X∩Y={S.z,S.w}:=by
    ext v
    simp only [X,Y,Finset.mem_inter,mem_neighbors,Finset.mem_insert,Finset.mem_singleton]
    exact common_iff S v
  have both:=Finset.card_union_add_card_inter X Y
  rw [common,Finset.card_pair S.zw,a,b] at both
  have deep : deepSites D.center⊆X∪Y:=by
    intro p hp
    rw [S.deep,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact Finset.mem_union_right _ (mem_neighbors.mpr (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry S.adjacent))
    · exact Finset.mem_union_left _ (mem_neighbors.mpr S.adjacent)
  have inside : X∪Y⊆Q:=by
    intro p hp
    rcases Finset.mem_union.mp hp with hx|hy
    · exact H.neighbors S.x dx p (mem_neighbors.mp hx)
    · exact H.neighbors S.y dy p (mem_neighbors.mp hy)
  have agree : (Q∩shellSites D.center)∩(X∪Y)=(X∪Y)\deepSites D.center:=by
    ext p
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_,hs⟩,h⟩
      exact ⟨h,fun d=>(Finset.mem_sdiff.mp d).2 hs⟩
    · rintro ⟨h,avoid⟩
      have q:=inside h
      refine ⟨⟨q,?_⟩,h⟩
      by_contra ns
      exact avoid (Finset.mem_sdiff.mpr ⟨insideQ q,ns⟩)
  have eight:=congrArg Finset.card agree
  rw [Finset.card_sdiff_of_subset deep,S.deep,Finset.card_pair S.xy] at eight
  have partition:=Finset.card_inter_add_card_sdiff (Q∩shellSites D.center) (X∪Y)
  rw [←P.size_eq_shell_card,size] at partition
  change ((Q∩shellSites D.center)\(X∪Y)).card=2
  omega

theorem inactive_count (S : Spine D Q) (P : Data D.center Q) (size : P.size=10)
    (hall : Q=interiorSites D.center) (six : ∀ p∈deepSites D.center,(neighbors D.center p).card=6) :
    (inactiveShell S).card=2 :=
  inactive_count_of_closed S P size (fun _ h=>hall ▸ h) (closed_of_interior hall) six

theorem inactive_faces (S : Spine D Q) (hall : Q=interiorSites D.center)
    {v : Fin D.m} (hv : v∈inactiveShell S) {f : D.Face}
    (vf : v∈f.val) (core : f.val⊆Q) : f∈shellTriangles D := by
  have q:=Finset.mem_sdiff.mp hv
  have vs:=(Finset.mem_inter.mp q.1).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro p hp
  by_contra avoid
  have d : p∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨hall ▸ core hp,avoid⟩
  have pv : p≠v:=fun e=>avoid (e.symm ▸ vs)
  have adj:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f pv hp vf
  rw [S.deep,Finset.mem_insert,Finset.mem_singleton] at d
  rcases d with e|e
  · exact q.2 (Finset.mem_union_left _ (mem_neighbors.mpr (e ▸ adj)))
  · exact q.2 (Finset.mem_union_right _ (mem_neighbors.mpr (e ▸ adj)))

def TenShellPorts {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root), P.size=10 →
  ∃ S : Spine M.diagram (originalBlock M.root),(inactiveShell S).card=2 ∧
    ∀ v∈inactiveShell S,
      (∃ f∈shellTriangles M.diagram,v∈f.val) ∧
      (∀ f : M.diagram.Face,v∈f.val → f.val⊆originalBlock M.root → f∈shellTriangles M.diagram)

theorem ten_ports {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    TenShellPorts M := by
  intro P size
  obtain ⟨x,y,_,deep,adj,_,_⟩:=ten_shell_geometry M hm hb P size
  have hall:=(physical M hm hb).1
  obtain ⟨S⟩:=DiskCovering.N30.Lower.Classification.TwoFanAttachments.spine_of_edge M.diagram (originalBlock_subset M.root) (closed_of_interior hall) deep adj
  obtain ⟨T,H⟩:=Outer.SeventeenProfile.classified M hm hb
  have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have six : Outer.SeventeenProfile.Six M:=by
    rcases H with h|h
    · have s:=h.1; omega
    · exact h.2.2.2
  refine ⟨S,inactive_count S P size hall six,?_⟩
  intro v hv
  have all:=fun (f : M.diagram.Face) (vf : v∈f.val) (h : f.val⊆originalBlock M.root) => inactive_faces S hall hv vf h
  refine ⟨?_,all⟩
  have rim:=(Finset.mem_sdiff.mp hv).1
  rw [←P.vertex_image] at rim
  obtain ⟨i,_,eq⟩:=Finset.mem_image.mp rim
  obtain ⟨_,_,iv,_,_⟩:=directed_edge_owners M.diagram.normalizedCover (P.insideFace i) (P.inside_edge i)
  have inc : v∈(P.insideFace i).val:=eq ▸ iv
  exact ⟨P.insideFace i,all _ inc (P.inside_subset i),inc⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
