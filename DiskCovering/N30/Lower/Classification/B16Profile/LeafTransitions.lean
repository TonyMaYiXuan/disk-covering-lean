module

public import DiskCovering.N30.Lower.Classification.B16Profile.ColorCounts

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} (W : Word M P)
variable {r : ℕ} (T : Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r)

def border (x : Fin M.diagram.m) : Finset (Fin r) := Finset.univ.filter fun i=>
  (W.apex (index T i)=x ∧ W.apex (index T (finRotate r i))≠x) ∨
  (W.apex (index T i)≠x ∧ W.apex (index T (finRotate r i))=x)

private theorem incident {i j : Fin r} (touch : P.vertex (T.site (finRotate r i))∈(W.inner (index T j)).val) :
    j=i ∨ j=finRotate r i := by
  rw [consecutive W T j,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at touch
  rcases touch with h|h|h
  · exact Or.inr (T.inj (P.vertex.injective h)).symm
  · exact Or.inl ((finRotate r).injective (T.inj (P.vertex.injective h))).symm
  · exact ((Finset.mem_sdiff.mp (W.depth (index T j))).2 (h ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)).elim

theorem crossing_face {x : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) {i : Fin r} (hi : i∈border W T x) :
    ∃ f∈residue M P W,x∈f.val ∧ P.vertex (T.site (finRotate r i))∈f.val := by
  let D:=M.diagram
  let d:=finRotate r
  let v:=P.vertex (T.site (d i))
  let F:=fun j=>W.inner (index T j)
  let a:=fun j=>W.apex (index T j)
  have xv : x≠v:=fun e=>(Finset.mem_sdiff.mp dx).2 (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)
  have left : v∈(F i).val:=by rw [show (F i).val=_ from consecutive W T i]; simp [v,d]
  have right : v∈(F (d i)).val:=by rw [show (F (d i)).val=_ from consecutive W T (d i)]; simp [v]
  have ident (j : Fin r) : x∈(F j).val ↔ a j=x:=by
    constructor
    · intro mem
      have z : x∈(F j).val∩deepSites D.center:=Finset.mem_inter.mpr ⟨mem,dx⟩
      rw [show (F j).val∩deepSites D.center={a j} from inner_deep M P W _,Finset.mem_singleton] at z
      exact z.symm
    · intro e
      rw [show (F j).val=_ from W.labels (index T j),←e]; simp [a]
  have give (j : Fin r) (h : a j=x) (contains : v∈(F j).val)
      (only : ∀ k : Fin r,v∈(F k).val → a k=x → k=j) :
      ∃ f∈residue M P W,x∈f.val ∧ v∈f.val:=by
    obtain ⟨g,other,gx,gv⟩:=interior_edge_second_face D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
      (F j) ((ident j).mpr h) contains xv
    refine ⟨g,Finset.mem_sdiff.mpr ⟨at_deep D dx gx,?_⟩,gx,gv⟩
    intro used
    rcases Finset.mem_union.mp used with ss|fan
    · exact (Finset.mem_sdiff.mp dx).2 ((Finset.mem_filter.mp ss).2 gx)
    · obtain ⟨b,_,e⟩:=Finset.mem_image.mp fan
      obtain ⟨k,rfl⟩:=(index_bijective T).2 b
      change F k=g at e
      have eq:=only k (e.symm ▸ gv) ((ident k).mp (e.symm ▸ gx))
      exact other (e.symm.trans (congrArg F eq))
  rcases (Finset.mem_filter.mp hi).2 with ⟨h,n⟩|⟨n,h⟩
  · exact give i h left (by intro k vₖ aₖ; exact (incident W T vₖ).resolve_right (fun e=>n (e ▸ aₖ)))
  · exact give (d i) h right (by intro k vₖ aₖ; exact (incident W T vₖ).resolve_left (fun e=>n (e ▸ aₖ)))

/-- Every boundary transition of a path-leaf colour consumes the genuine
triangle on the unique adjacent deep edge and its shared original shell site. -/
theorem leaf_borders {x y : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y)
    (side : ∀ f∈residue M P W,x∈f.val → y∈f.val) :
    (border W T x).card≤2 ∧ ∀ i∈border W T x,∃ f : M.diagram.Face,
      f.val={x,y,P.vertex (T.site (finRotate r i))} := by
  let D:=M.diagram
  let B:=border W T x
  let v:=fun i=>P.vertex (T.site (finRotate r i))
  have sh (i : Fin r) : v i∈shellSites D.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2
  have xs (i : Fin r) : x≠v i:=fun e=>(Finset.mem_sdiff.mp dx).2 (e.symm ▸ sh i)
  have ys (i : Fin r) : y≠v i:=fun e=>(Finset.mem_sdiff.mp dy).2 (e.symm ▸ sh i)
  have mark (i : B) : ∃ f : D.Face,f.val={x,y,v i.val}:=by
    obtain ⟨f,hf,xf,vf⟩:=crossing_face W T dx i.property
    exact ⟨f,face_vertices_of_three D.normalizedCover f xy.1 (xs _) (ys _) xf (side f hf xf) vf⟩
  choose f lab using mark
  have injective : Function.Injective f:=by
    intro i j e
    have vx : v i.val∈(f j).val:=by rw [←e,lab]; simp
    rw [lab,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vx
    have same:=(vx.resolve_left (xs _).symm).resolve_left (ys _).symm
    exact Subtype.ext ((finRotate r).injective (T.inj (P.vertex.injective same)))
  have sub : Finset.univ.image f⊆pair D x y:=by
    intro g h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [lab]; simp⟩
  have c:=Finset.card_le_card sub
  have two : (pair D x y).card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) xy
  rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_coe,two] at c
  exact ⟨c,fun i hi=>⟨f ⟨i,hi⟩,lab ⟨i,hi⟩⟩⟩

theorem path_leaf {x y z : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z)
    (split : residue M P W=pair M.diagram x y∪pair M.diagram y z) :
    (border W T x).card≤2 ∧ ∀ i∈border W T x,∃ f : M.diagram.Face,
      f.val={x,y,P.vertex (T.site (finRotate r i))} := by
  apply leaf_borders W T dx dy xy
  intro f hf xf
  rw [split,Finset.mem_union] at hf
  exact hf.elim (fun h=>(Finset.mem_filter.mp h).2.2)
    (fun h=>(no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent M.diagram f xz xf (Finset.mem_filter.mp h).2.2)).elim)

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
