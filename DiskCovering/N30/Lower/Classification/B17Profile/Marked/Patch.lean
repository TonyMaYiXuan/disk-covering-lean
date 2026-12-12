module

public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Caps

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (at_deep core_iff layer shellTriangles)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Patch (x y z : Fin D.m) where
  t : D.Face
  l : D.Face
  m : D.Face
  r : D.Face
  central : t.val={x,y,z}
  left : x∈l.val ∧ y∈l.val ∧ z∉l.val
  middle : x∈m.val ∧ z∈m.val ∧ y∉m.val
  right : y∈r.val ∧ z∈r.val ∧ x∉r.val

theorem patch {x y z : Fin D.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites D.center={x,y,z}) (f : D.Face) (labels : f.val={x,y,z}) :
    Nonempty (Patch D x y z) := by
  have xi : x∈deepSites D.center:=by rw [deep]; simp
  have yi : y∈deepSites D.center:=by rw [deep]; simp
  have xI:=mem_interiorSites.mp (Finset.mem_sdiff.mp xi).1
  have yI:=mem_interiorSites.mp (Finset.mem_sdiff.mp yi).1
  have fx : x∈f.val:=by rw [labels]; simp
  have fy : y∈f.val:=by rw [labels]; simp
  have fz : z∈f.val:=by rw [labels]; simp
  obtain ⟨a,af,ax,ay⟩:=interior_edge_second_face D.normalizedCover xI f fx fy xy
  obtain ⟨b,bf,bx,bz⟩:=interior_edge_second_face D.normalizedCover xI f fx fz xz
  obtain ⟨c,cf,cy,cz⟩:=interior_edge_second_face D.normalizedCover yI f fy fz yz
  have unique (g : D.Face) (gx : x∈g.val) (gy : y∈g.val) (gz : z∈g.val) : g=f:=
    Subtype.ext ((face_vertices_of_three D.normalizedCover g xy xz yz gx gy gz).trans labels.symm)
  exact ⟨⟨f,a,b,c,labels,⟨ax,ay,fun h=>af (unique a ax ay h)⟩,
    ⟨bx,bz,fun h=>bf (unique b bx h bz)⟩,⟨cy,cz,fun h=>cf (unique c h cy cz)⟩⟩⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem deep_in_rim (hall : originalBlock M.root=interiorSites M.diagram.center) (free : shellTriangles M.diagram=∅)
    (i : Fin P.size) : ∃ d,(P.insideFace i).val∩deepSites M.diagram.center={d} := by
  obtain ⟨d,hd,labels⟩:=Path.SeventeenProfile.third M P hall free i
  have sh (j : Fin P.size) : P.vertex j∉deepSites M.diagram.center:=
    fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  refine ⟨d,?_⟩; rw [labels]
  ext p
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,m⟩; exact (h.resolve_left (fun e=>sh _ (e ▸ m))).resolve_left (fun e=>sh _ (e ▸ m))
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl),hd⟩

theorem outside_rim {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) (K : Patch M.diagram x y z)
    (hall : originalBlock M.root=interiorSites M.diagram.center) (free : shellTriangles M.diagram=∅)
    (core : (layer M.diagram (interiorSites M.diagram.center) 3).card=13) (size : P.size=9) :
    let F:=layer M.diagram (interiorSites M.diagram.center) 3
    let I:=Finset.univ.image P.insideFace
    F\I={K.t,K.l,K.m,K.r} ∧ K.t≠K.l ∧ K.t≠K.m ∧ K.t≠K.r ∧ K.l≠K.m ∧ K.l≠K.r ∧ K.m≠K.r := by
  let D:=M.diagram
  let F:=layer D (interiorSites D.center) 3
  let I:=Finset.univ.image P.insideFace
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
  have outside {a b : Fin D.m} (ab : a≠b) (da : a∈deepSites D.center) (db : b∈deepSites D.center)
      {f : D.Face} (af : a∈f.val) (bf : b∈f.val) : f∈F\I:=by
    refine Finset.mem_sdiff.mpr ⟨at_deep D da af,?_⟩
    intro hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨u,hu⟩:=deep_in_rim M P hall free i
    have a' : a∈({u}:Finset _):=hu ▸ Finset.mem_inter.mpr ⟨af,da⟩
    have b' : b∈({u}:Finset _):=hu ▸ Finset.mem_inter.mpr ⟨bf,db⟩
    exact ab ((Finset.mem_singleton.mp a').trans (Finset.mem_singleton.mp b').symm)
  have cover : ({K.t,K.l,K.m,K.r}:Finset D.Face)⊆F\I:=Finset.insert_subset (outside xy dx dy tx ty)
    (Finset.insert_subset (outside xy dx dy K.left.1 K.left.2.1) (Finset.insert_subset (outside xz dx dz K.middle.1 K.middle.2.1)
    (Finset.singleton_subset_iff.mpr (outside yz dy dz K.right.1 K.right.2.1))))
  have sub : I⊆F:=by
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (hall ▸ P.inside_subset i)
  have ic : I.card=9:=by dsimp only [I]; rw [Finset.card_image_of_injective _ (Path.SeventeenProfile.inside_injective M P hall free)]; simpa using size
  have rest : (F\I).card=4:=by rw [Finset.card_sdiff_of_subset sub,ic,core]
  refine ⟨(Finset.eq_of_subset_of_card_le cover ?_).symm,tl,tm,tr,lm,lr,mr⟩
  rw [rest]
  simp [tl,tm,tr,lm,lr,mr]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
