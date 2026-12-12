module

public import DiskCovering.N24.Lower.B16.ShellFans
public import DiskCovering.N24.Lower.B16.CoreIncidence
public import DiskCovering.N24.Lower.B14.M23Ledger

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanCount
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B14.OwnerFan DiskCovering.N24.Lower.B16.ShellFans
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (A : ActualAnnulus D) (hb : D.B=16)

def marks (f : D.Face) := f.val.filter (fun v=>v∈interiorSites D.center)
def pure := Finset.univ.filter (fun f : D.Face=>marks D f=∅)
def rimFaces := Finset.univ.image A.rim.outsideFace
abbrev Position := (i : Fin A.rim.size) × Fin (steps D A hb i)
def middle (p : Position D A hb) := middleFace D A hb p.1 p.2
def middles := Finset.univ.image (middle D A hb)

private theorem shell_mem (i : Fin A.rim.size) : A.rim.vertex i∈interiorSites D.center :=
  originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1

theorem marked_middle (p : Position D A hb) : marks D (middle D A hb p)={A.rim.vertex p.1} := by
  obtain ⟨u,v,_,shape⟩:=soo D A hb p.1 p.2
  have no (i : Fin D.B) : D.boundary.owner i∉interiorSites D.center :=
    fun h=>(mem_interiorSites.mp h) (D.boundary.owner_boundary _)
  ext vtx
  simp only [marks, middle, shape, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨member, inside⟩
    rcases member with equal | equal | equal
    · exact equal
    · exact (no u (equal ▸ inside)).elim
    · exact (no v (equal ▸ inside)).elim
  · intro equal
    exact ⟨Or.inl equal, equal.symm ▸ shell_mem D A p.1⟩

theorem middle_inj : Function.Injective (middle D A hb) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  have s : i=j := by
    have h:=congrArg (marks D) e
    rw [marked_middle,marked_middle] at h
    exact A.rim.vertex.injective (Finset.singleton_inj.mp h)
  subst j
  have t:=(star D (geom D A hb) i).face.injective e
  have kv:=congrArg Fin.val t
  have eq : k=l := Fin.ext (by change k.val+1=l.val+1 at kv; omega)
  subst l
  rfl

theorem marked_rim (i : Fin A.rim.size) :
    (marks D (A.rim.outsideFace i)).card=2 := by
  have no : A.rim.support i∉interiorSites D.center := fun h=>(mem_interiorSites.mp h) (A.rim.support_outer i)
  have marked : marks D (A.rim.outsideFace i) =
      {A.rim.vertex i, A.rim.vertex (finRotate A.rim.size i)} := by
    ext v
    simp only [marks, A.rim.outside_vertices, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨member, inside⟩
      rcases member with equal | equal | equal
      · exact Or.inl equal
      · exact Or.inr equal
      · exact (no (equal ▸ inside)).elim
    · intro member
      rcases member with equal | equal
      · exact ⟨Or.inl equal, equal.symm ▸ shell_mem D A i⟩
      · exact ⟨Or.inr (Or.inl equal), equal.symm ▸ shell_mem D A _⟩
  rw [marked]
  exact Finset.card_pair (A.rim.consecutive_ne D.normalizedCover i)

private theorem ends (i : Fin A.rim.size) :
    let P:=star D (geom D A hb) i
    P.face ⟨0,by have:=P.length_ge_two;omega⟩=A.rim.outsideFace (previous A.rim i) ∧
    P.face ⟨P.length-2,by have:=P.length_ge_two;omega⟩=A.rim.outsideFace i := by
  let P:=star D (geom D A hb) i
  obtain ⟨_,head,tail⟩:=end_supports D (geom D A hb) i
  obtain ⟨_,last⟩:=And.intro P.first_eq P.last_eq
  have n:=P.length_ge_two
  have e : P.length-2+1=P.length-1 := by omega
  constructor
  · apply Subtype.ext
    rw [P.face_vertices,A.rim.outside_vertices,next_previous]
    change {A.rim.vertex i,P.vertex ⟨0,_⟩,P.vertex ⟨1,_⟩} = _
    rw [P.first_eq,head]
    ext v
    simp [geom,or_comm,or_left_comm,or_assoc]
    rfl
  · apply Subtype.ext
    rw [P.face_vertices,A.rim.outside_vertices]
    have endEq : P.vertex ⟨P.length-2+1,by omega⟩=A.rim.vertex (finRotate A.rim.size i) :=
      (congrArg P.vertex (Fin.ext e)).trans last
    rw [tail,endEq]
    ext v
    simp [geom,or_comm,or_left_comm]
    rfl

theorem partition :
    ((DiskCovering.N24.Lower.B16.CoreLabels.original D A∪rimFaces D A)∪middles D A hb)∪pure D=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro f
  rcases original_faces D A hb f with c|⟨i,k,e⟩|p
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩)))
  · subst f
    let P:=star D (geom D A hb) i
    by_cases first : k.val=0
    · have ek : k=⟨0,by have:=P.length_ge_two;omega⟩:=Fin.ext first
      rw [ek,(ends D A hb i).1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    by_cases last : k.val=P.length-2
    · have ek : k=⟨P.length-2,by have:=P.length_ge_two;omega⟩:=Fin.ext last
      rw [ek,(ends D A hb i).2]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have h : k.val < P.length - 1 := k.isLt
    let j : Fin (steps D A hb i) := ⟨k.val-1,by change k.val-1<P.length-3;omega⟩
    apply Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,?_⟩))
    exact congrArg P.face (Fin.ext (by change k.val-1+1=k.val;omega))
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro v inside
    obtain ⟨hf,hv⟩:=Finset.mem_filter.mp inside
    exact (mem_interiorSites.mp hv) (p v hf)

theorem count (hu : R≤comparisonRadius) :
    (∑ i,steps D A hb i)+(pure D).card=16 := by
  have c (f) (h : f∈DiskCovering.N24.Lower.B16.CoreLabels.original D A) : (marks D f).card=3 := by
    have sub:=Finset.mem_filter.mp h
    have all : marks D f=f.val := by
      ext v
      exact ⟨fun hv=>(Finset.mem_filter.mp hv).1,fun hv=>Finset.mem_filter.mpr ⟨hv,originalBlock_subset A.root (sub.2 hv)⟩⟩
    rw [all,f.card]
  have r (f) (h : f∈rimFaces D A) : (marks D f).card=2 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact marked_rim D A i
  have m (f) (h : f∈middles D A hb) : (marks D f).card=1 := by
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp h
    simp [marked_middle D A hb p]
  have z (f) (h : f∈pure D) : (marks D f).card=0 := by simp [(Finset.mem_filter.mp h).2]
  have ds {a b : Finset D.Face} {x y : ℕ} (ne : x≠y)
      (ha : ∀ f∈a,(marks D f).card=x) (hb : ∀ f∈b,(marks D f).card=y) : Disjoint a b :=
    Finset.disjoint_left.mpr (fun {f} fa fb=>ne ((ha f fa).symm.trans (hb f fb)))
  have hsum:=congrArg Finset.card (partition D A hb)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨ds (by decide) c z,ds (by decide) r z⟩,ds (by decide) m z⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ds (by decide) c m,ds (by decide) r m⟩),
    Finset.card_union_of_disjoint (ds (by decide) c r),Finset.card_univ] at hsum
  obtain ⟨L⟩:=DiskCovering.N24.Lower.B16.CoreLabels.labels D A hu hb A.all_centers
  have nc:=DiskCovering.N24.Lower.B16.CoreLabels.family_card D A L hu hb A.all_centers
  rw [DiskCovering.N24.Lower.B16.CoreLabels.family,Finset.card_image_of_injOn (DiskCovering.N24.Lower.B16.CoreLabels.injOn D A L)] at nc
  have nr : (rimFaces D A).card=7 := by
    rw [rimFaces,Finset.card_image_of_injective _ (B14.M23Ledger.rim_inj D A.rim (originalBlock_subset _)),
      Finset.card_univ,Fintype.card_fin,A.size]
  have nm : (middles D A hb).card=∑ i,steps D A hb i := by
    rw [middles,Finset.card_image_of_injective _ (middle_inj D A hb),Finset.card_univ]
    simp [Position,Fintype.card_sigma]
  have eu:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at eu
  rw [Fintype.card_coe] at hsum
  have sites:=A.all_centers
  omega

end
end DiskCovering.N24.Lower.B16.FanCount
