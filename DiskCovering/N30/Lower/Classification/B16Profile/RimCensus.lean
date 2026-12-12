module

public import DiskCovering.N30.Lower.Classification.B16Profile.RimWord
public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Patch

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

def fans : Finset M.diagram.Face:=Finset.univ.image W.inner
def residue : Finset M.diagram.Face:=layer M.diagram (Q M.diagram) 3 \ (shellTriangles M.diagram∪fans M P W)

theorem inner_deep (i : Index M P) :
    (W.inner i).val∩deepSites M.diagram.center={W.apex i} := by
  have sh (j : Fin P.size) : P.vertex j∉deepSites M.diagram.center:=
    fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  rw [W.labels]; ext z
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,m⟩
    exact (h.resolve_left (fun e=>sh _ (e ▸ m))).resolve_left (fun e=>sh _ (e ▸ m))
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl),W.depth i⟩

theorem separated : Disjoint (shellTriangles M.diagram) (fans M P W) := by
  apply Finset.disjoint_left.mpr
  intro f hs hm
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hm
  have dep:=W.depth i
  exact (Finset.mem_sdiff.mp dep).2 ((Finset.mem_filter.mp hs).2 (by rw [W.labels]; simp : W.apex i∈(W.inner i).val))

theorem indexed_count (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) :
    (fans M P W).card+(shellTriangles M.diagram).card=10 := by
  have eq:=(count M P hn hb whole hk).1
  have le:=at_most_one_shell M hn hb
  rw [fans,Finset.card_image_of_injective _ (inner_injective M P W hk),Finset.card_univ]
  change Fintype.card {i : Fin P.size // ¬i∈tips M P}+_=_
  rw [Fintype.card_subtype_compl (fun i=>i∈tips M P),Fintype.card_coe,Fintype.card_fin,eq]
  omega

theorem used_subset : shellTriangles M.diagram∪fans M P W⊆layer M.diagram (Q M.diagram) 3 := by
  intro f hf
  rcases Finset.mem_union.mp hf with s|d
  · exact (core_iff _ _).mpr (fun x hx=>(Finset.mem_filter.mp ((Finset.mem_filter.mp s).2 hx)).1)
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp d
    exact at_deep M.diagram (W.depth i) (by rw [W.labels]; simp)

theorem four (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) : (residue M P W).card=4 := by
  obtain ⟨P',S,_,size,_,_,_⟩:=ten_three M hn hb
  have own:=owner_partition M.diagram
  change M.diagram.B+(Q M.diagram).card=M.diagram.m at own
  rw [←whole] at own
  have faces:=S.faces
  have core : (layer M.diagram (Q M.diagram) 3).card=14:=by rw [core_card,←whole]; omega
  rw [residue,Finset.card_sdiff_of_subset (used_subset M P W),Finset.card_union_of_disjoint (separated M P W),core]
  have n:=indexed_count M P W hn hb whole hk
  omega

theorem two_deep_mem {x y : Fin M.diagram.m} (xy : x≠y) (dx : x∈deepSites M.diagram.center)
    (dy : y∈deepSites M.diagram.center) {f : M.diagram.Face} (xf : x∈f.val) (yf : y∈f.val) :
    f∈residue M P W := by
  refine Finset.mem_sdiff.mpr ⟨at_deep M.diagram dx xf,?_⟩
  intro mem
  rcases Finset.mem_union.mp mem with ss|one
  · exact (Finset.mem_sdiff.mp dx).2 ((Finset.mem_filter.mp ss).2 xf)
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp one
    have xs := Finset.mem_inter.mpr ⟨xf,dx⟩
    have ys := Finset.mem_inter.mpr ⟨yf,dy⟩
    rw [inner_deep M P W i,Finset.mem_singleton] at xs ys
    exact xy (xs.trans ys.symm)

variable {n : ℕ} {R : ℝ}
def pair (D : RadialStrictVoronoiCover n R) (x y : Fin D.m) :=
  Finset.univ.filter fun f : D.Face=>x∈f.val ∧ y∈f.val

/-- On a true deep path, the four residual faces split into the two faces
on each actual deep edge. No face can belong to both pairs. -/
theorem path_of_four (count : (residue M P W).card=4) {x y z : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) :
    residue M P W=pair M.diagram x y∪pair M.diagram y z ∧
    Disjoint (pair M.diagram x y) (pair M.diagram y z) ∧
    (pair M.diagram x y).card=2 ∧ (pair M.diagram y z).card=2 := by
  let D:=M.diagram
  have A : (pair D x y).card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) xy
  have B : (pair D y z).card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1) yz
  have dis : Disjoint (pair D x y) (pair D y z):=Finset.disjoint_left.mpr
    (fun f ha hb=>no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.2))
  refine ⟨(Finset.eq_of_subset_of_card_le ?_ ?_).symm,dis,A,B⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with a|b
    · exact two_deep_mem M P W xy.1 dx dy (Finset.mem_filter.mp a).2.1 (Finset.mem_filter.mp a).2.2
    · exact two_deep_mem M P W yz.1 dy dz (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp b).2.2
  · rw [Finset.card_union_of_disjoint dis,A,B,count]

theorem path (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (dx : x∈deepSites M.diagram.center) (dy : y∈deepSites M.diagram.center) (dz : z∈deepSites M.diagram.center)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (xz : x≠z) (no : ¬VoronoiAdjacent M.diagram.center x z) :
    residue M P W=pair M.diagram x y∪pair M.diagram y z ∧
    Disjoint (pair M.diagram x y) (pair M.diagram y z) ∧
    (pair M.diagram x y).card=2 ∧ (pair M.diagram y z).card=2 :=
  path_of_four M P W (four M P W hn hb whole hk) dx dy dz xy yz xz no

/-- On a true deep triangle the residue is the DDD face and the three distinct
exterior faces, one per original deep edge. -/
theorem triangle_of_four (fourFaces : (residue M P W).card=4) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) (K : B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) :
    residue M P W={K.t,K.l,K.m,K.r} ∧ K.t≠K.l ∧ K.t≠K.m ∧ K.t≠K.r ∧
      K.l≠K.m ∧ K.l≠K.r ∧ K.m≠K.r := by
  let D:=M.diagram
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have tx : x∈K.t.val:=by rw [K.central]; simp
  have ty : y∈K.t.val:=by rw [K.central]; simp
  have tz : z∈K.t.val:=by rw [K.central]; simp
  have tl : K.t≠K.l:=fun e=>K.left.2.2 (e ▸ tz)
  have tm : K.t≠K.m:=fun e=>K.middle.2.2 (e ▸ ty)
  have tr : K.t≠K.r:=fun e=>K.right.2.2 (e ▸ tx)
  have lm : K.l≠K.m:=fun e=>K.middle.2.2 (e ▸ K.left.2.1)
  have lr : K.l≠K.r:=fun e=>K.right.2.2 (e ▸ K.left.1)
  have mr : K.m≠K.r:=fun e=>K.right.2.2 (e ▸ K.middle.1)
  have cover : ({K.t,K.l,K.m,K.r}:Finset D.Face)⊆residue M P W:=Finset.insert_subset (two_deep_mem M P W xy dx dy tx ty)
    (Finset.insert_subset (two_deep_mem M P W xy dx dy K.left.1 K.left.2.1) (Finset.insert_subset (two_deep_mem M P W xz dx dz K.middle.1 K.middle.2.1)
    (Finset.singleton_subset_iff.mpr (two_deep_mem M P W yz dy dz K.right.1 K.right.2.1))))
  refine ⟨(Finset.eq_of_subset_of_card_le cover ?_).symm,tl,tm,tr,lm,lr,mr⟩
  rw [fourFaces]
  simp [tl,tm,tr,lm,lr,mr]

theorem triangle (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z}) (K : B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) :
    residue M P W={K.t,K.l,K.m,K.r} ∧ K.t≠K.l ∧ K.t≠K.m ∧ K.t≠K.r ∧
      K.l≠K.m ∧ K.l≠K.r ∧ K.m≠K.r :=
  triangle_of_four M P W (four M P W hn hb whole hk) xy xz yz deep K

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
