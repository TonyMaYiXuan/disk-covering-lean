module

public import DiskCovering.N30.Lower.B15.HighCore.Frame

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighCore
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree PositiveCells.FourCensus
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} (X : Frame D)

theorem partition (p : Fin D.m → Prop) [DecidablePred p] :
    ((interiorSites D.center).filter p).card=
      (Finset.univ.filter (fun i=>p (X.shell i))).card+(Finset.univ.filter (fun d=>p (X.deep d))).card := by
  let S:=Finset.univ.filter fun i=>p (X.shell i)
  let T:=Finset.univ.filter fun d=>p (X.deep d)
  have eq : (interiorSites D.center).filter p=S.image X.shell∪T.image X.deep:=by
    ext z
    constructor
    · intro h
      obtain ⟨hi,hp⟩:=Finset.mem_filter.mp h
      rcases X.interior z hi with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩)
    · intro h
      rcases Finset.mem_union.mp h with a|a
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp a
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (X.shallow i)).1,(Finset.mem_filter.mp hi).2⟩
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp a
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (X.low i)).1,(Finset.mem_filter.mp hi).2⟩
  have dis : Disjoint (S.image X.shell) (T.image X.deep):=by
    apply Finset.disjoint_left.mpr
    intro z hs ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hs
    obtain ⟨d,_,e⟩:=Finset.mem_image.mp ht
    exact X.separate d i e
  rw [eq,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ X.shell.injective,
    Finset.card_image_of_injective _ X.deep.injective]

theorem full_degree (d : Fin 4) :
    (neighbors D.center (X.deep d)).card=(Finset.univ.filter (fun i=>VoronoiAdjacent D.center (X.deep d) (X.shell i))).card+
      (Finset.univ.filter (fun k=>VoronoiAdjacent D.center (X.deep d) (X.deep k))).card := by
  have e : (interiorSites D.center).filter (VoronoiAdjacent D.center (X.deep d))=neighbors D.center (X.deep d):=by
    ext z
    simp only [Finset.mem_filter,mem_neighbors]
    exact ⟨And.right,fun h=>⟨deep_neighbor_interior (Finset.mem_sdiff.mp (X.low d)).1 (Finset.mem_sdiff.mp (X.low d)).2 h,h⟩⟩
  rw [←e,partition X]

def third (a b x : Fin D.m) := VoronoiAdjacent D.center a x ∧ VoronoiAdjacent D.center b x

variable {ρ : ℝ} (M : StrictModel ρ) (whole : originalBlock M.root=interiorSites M.diagram.center)

include whole in
/-- Triangular three-cliques are true faces, so the number of interior
common neighbors is the actual one- or two-sided edge incidence. -/
theorem third_count {a b : Fin M.diagram.m} (ha : a∈interiorSites M.diagram.center) (hb : b∈interiorSites M.diagram.center)
    (adj : VoronoiAdjacent M.diagram.center a b) :
    ((interiorSites M.diagram.center).filter (third (D:=M.diagram) a b)).card=
      if {a,b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (interiorSites M.diagram.center) then 1 else 2 := by
  let D:=M.diagram
  let Q:=originalBlock M.root
  let W:=Q.filter (third (D:=D) a b)
  let tri (x : Fin D.m) : Finset (Fin D.m):={a,b,x}
  let F:=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).filter (({a,b}:Finset _)⊆·)
  have eq : W.image tri=F := by
    ext t
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨inside,ax,bx⟩:=Finset.mem_filter.mp hx
      have face:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces D.normalizedCover
        D.prepared.private_points adj bx (Classification.TwoDeepEdge.symmetry ax)
      have aq : a∈Q:=by dsimp only [Q];rw [whole];exact ha
      have bq : b∈Q:=by dsimp only [Q];rw [whole];exact hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨face,by simp [tri,Finset.insert_subset_iff,aq,bq,inside]⟩,by simp [tri,Finset.insert_subset_iff]⟩
    · intro h
      obtain ⟨hf,ins⟩:=Finset.mem_filter.mp h
      obtain ⟨ft,base⟩:=Finset.mem_filter.mp hf
      let f : D.Face:=⟨t,ft⟩
      have fa : a∈f.val:=ins (by simp)
      have fb : b∈f.val:=ins (by simp)
      obtain ⟨x,fx,xa,xb⟩:=face_exists_third_label f a b
      have e:=f.eq_three_members adj.1 xa.symm xb.symm fa fb fx
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨base fx,Classification.NineShellEars.face_adjacent D f xa.symm fa fx,
        Classification.NineShellEars.face_adjacent D f xb.symm fb fx⟩,e.symm⟩
  have inj : Set.InjOn tri W:=by
    intro x hx y hy e
    have h : x∈({a,b,y}:Finset _):=by dsimp only [tri] at e;exact e ▸ (show x∈({a,b,x}:Finset _) by simp)
    have pair:=(Finset.mem_filter.mp hx).2
    simpa only [Finset.mem_insert,Finset.mem_singleton,pair.1.1.symm,pair.2.1.symm,false_or] using h
  have deep : deepSites D.center⊆Q:=by rw [show Q=interiorSites D.center from whole];exact Finset.sdiff_subset
  have card : 3≤Q.card:=(by decide : 3≤11).trans M.block_size
  have he : {a,b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center Q:=Finset.mem_filter.mpr
    ⟨(pair_mem_voronoiEdges_iff _ _ _).mpr adj,by rw [show Q=interiorSites D.center from whole];exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩⟩
  have cost:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence D.normalizedCover M.root M.deep deep card {a,b} he
  change F.card=_ at cost
  rw [←eq,Finset.card_image_iff.mpr inj] at cost
  simpa only [W,Q,whole] using cost

include whole in
theorem split_thirds (X : Frame M.diagram) {a b : Fin M.diagram.m}
    (ha : a∈interiorSites M.diagram.center) (hb : b∈interiorSites M.diagram.center) (adj : VoronoiAdjacent M.diagram.center a b) :
    (Finset.univ.filter (fun i=>third (D:=M.diagram) a b (X.shell i))).card+
    (Finset.univ.filter (fun d=>third (D:=M.diagram) a b (X.deep d))).card =
    if {a,b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (interiorSites M.diagram.center) then 1 else 2 := by
  rw [←partition X (third (D:=M.diagram) a b),third_count M whole ha hb adj]

end
end DiskCovering.N30.Lower.B15.HighCore
