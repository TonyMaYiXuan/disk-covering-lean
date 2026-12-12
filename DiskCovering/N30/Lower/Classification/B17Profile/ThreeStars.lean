module

public import DiskCovering.N30.Lower.Classification.B17Profile.InnerEdge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def edgeCount (x y z : Fin D.m) : ℕ :=
  (if VoronoiAdjacent D.center x y then 1 else 0) +
  (if VoronoiAdjacent D.center x z then 1 else 0) +
  (if VoronoiAdjacent D.center y z then 1 else 0)

theorem triple_census {x y z : Fin D.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites D.center={x,y,z}) :
    (shellTriangles D).card+(neighbors D.center x).card+(neighbors D.center y).card+
      (neighbors D.center z).card+(if edgeCount D x y z=3 then 1 else 0) =
      (layer D (interiorSites D.center) 3).card+2*edgeCount D x y z := by
  classical
  let A:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x
  let B:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y
  let C:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z
  let F:=layer D (interiorSites D.center) 3
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have interior {p : Fin D.m} (h : p∈deepSites D.center) := mem_interiorSites.mp (Finset.mem_sdiff.mp h).1
  have ax:=star_card D.normalizedCover (interior dx)
  have ay:=star_card D.normalizedCover (interior dy)
  have az:=star_card D.normalizedCover (interior dz)
  change A.card=_ at ax
  change B.card=_ at ay
  change C.card=_ at az
  have incl : A∪B∪C⊆F:=by
    intro f hf
    rcases Finset.mem_union.mp hf with ab|c
    · rcases Finset.mem_union.mp ab with a|b
      · exact at_deep D dx ((mem_star _ _).mp a)
      · exact at_deep D dy ((mem_star _ _).mp b)
    · exact at_deep D dz ((mem_star _ _).mp c)
  have complement : shellTriangles D=F\(A∪B∪C):=by
    ext f
    simp only [shellTriangles,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_union,A,B,C,mem_star,F,core_iff]
    constructor
    · intro h
      refine ⟨h.trans (fun _ ht=>(Finset.mem_filter.mp ht).1),?_⟩
      rintro ((a|b)|c)
      · exact (Finset.mem_sdiff.mp dx).2 (h a)
      · exact (Finset.mem_sdiff.mp dy).2 (h b)
      · exact (Finset.mem_sdiff.mp dz).2 (h c)
    · rintro ⟨h,avoid⟩ t ht
      by_contra hs
      have dt : t∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨h ht,hs⟩
      rw [deep,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at dt
      rcases dt with rfl|rfl|rfl
      · exact avoid (Or.inl (Or.inl ht))
      · exact avoid (Or.inl (Or.inr ht))
      · exact avoid (Or.inr ht)
  have pay {u v : Fin D.m} (du : u∈deepSites D.center) (uv : u≠v) :
      ((DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center u)∩(DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center v)).card=
        (if VoronoiAdjacent D.center u v then 2 else 0) := by
    by_cases e : VoronoiAdjacent D.center u v
    · rw [ite_eq_left e]
      have eq : DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center u∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center v=Finset.univ.filter (fun f : D.Face=>u∈f.val ∧ v∈f.val):=by ext; simp
      rw [eq]
      exact interior_pair_faces_card D.normalizedCover (interior du) e
    · rw [ite_eq_right e]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      have m:=Finset.mem_inter.mp hf
      exact e (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f uv ((mem_star _ _).mp m.1) ((mem_star _ _).mp m.2))
  have pair1:=pay dx xy
  have pair2:=pay dx xz
  have pair3:=pay dy yz
  change (A∩B).card=_ at pair1
  change (A∩C).card=_ at pair2
  change (B∩C).card=_ at pair3
  have labels (f : D.Face) : f∈(A∩C)∩(B∩C) ↔ x∈f.val ∧ y∈f.val ∧ z∈f.val := by
    simp only [Finset.mem_inter,A,B,C,mem_star]
    tauto
  have triple : ((A∩C)∩(B∩C)).card=(if edgeCount D x y z=3 then 1 else 0) := by
    by_cases tri : VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center x z ∧ VoronoiAdjacent D.center y z
    · obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
        D.prepared.private_points tri.1 tri.2.2 (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry tri.2.1)
      have eq : (A∩C)∩(B∩C)={f}:=by
        ext t; rw [labels,Finset.mem_singleton]
        constructor
        · rintro ⟨tx,ty,tz⟩
          exact Subtype.ext ((face_vertices_of_three D.normalizedCover t xy xz yz tx ty tz).trans hf.symm)
        · rintro rfl; rw [hf]; simp
      simp [eq,edgeCount,tri.1,tri.2.1,tri.2.2]
    · have no : edgeCount D x y z≠3:=by
        unfold edgeCount
        split_ifs <;> first | decide | exact False.elim (tri ⟨by assumption,by assumption,by assumption⟩)
      rw [ite_eq_right no]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨fx,fy,fz⟩:=(labels f).mp hf
      exact tri ⟨DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xy fx fy,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz fx fz,
        DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f yz fy fz⟩
  have hle := Finset.card_le_card incl
  have union1:=Finset.card_union_add_card_inter A B
  have union2:=Finset.card_union_add_card_inter (A∪B) C
  rw [Finset.union_inter_distrib_right] at union2
  have union3:=Finset.card_union_add_card_inter (A∩C) (B∩C)
  rw [complement,Finset.card_sdiff_of_subset incl]
  change _=F.card+2*edgeCount D x y z
  unfold edgeCount at *
  split_ifs at * <;> omega

def NineTriangle {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root),P.size=9 → Outer.SeventeenProfile.Six M →
    ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center ∧ shellTriangles M.diagram=∅

theorem nine_triangle {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    NineTriangle M := by
  intro P size six
  let D:=M.diagram
  obtain ⟨hall,_,T,split,cnt,_,_,_⟩:=physical M hm hb
  have st:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have d3 : (deepSites D.center).card=3:=by rcases split with h|h <;> obtain ⟨a,b⟩:=h <;> omega
  have core : (layer D (interiorSites D.center) 3).card=13:=by rw [core_card,←hall]; dsimp only [D]; omega
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp d3
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have count:=triple_census D xy xz yz deep
  rw [six x dx,six y dy,six z dz,core] at count
  have all : VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center x z ∧ VoronoiAdjacent D.center y z := by
    by_contra no
    unfold edgeCount at count
    split_ifs at count <;> first | omega | exact no ⟨by assumption,by assumption,by assumption⟩
  have eq : edgeCount D x y z=3:=by simp [edgeCount,all.1,all.2.1,all.2.2]
  rw [eq,ite_eq_left rfl] at count
  obtain ⟨f,hf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points all.1 all.2.2 (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry all.2.1)
  exact ⟨f,hf.trans deep.symm,Finset.card_eq_zero.mp (by dsimp only [D] at count; omega)⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
