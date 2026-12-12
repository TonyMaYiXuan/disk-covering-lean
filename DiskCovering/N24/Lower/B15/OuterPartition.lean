module

public import DiskCovering.N24.Lower.B15.OuterPrices
public import DiskCovering.N24.Lower.B15.Circle.CoreLabels

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OuterPartition
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.OuterPrices
open B16.FanCount (marks pure)
open B16.CapBoundary (sides ownerCross ownerSides otherCross edgeCross)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)
def rimFaces := Finset.univ.image C.rim.outsideFace
def middleFaces := Finset.univ.image (face D C)

include H in
private theorem original_faces (f : D.Face) :
    f.val⊆originalBlock C.root ∨
    (∃ i,∃ k : Fin ((star D C i).length-1),(star D C i).face k=f) ∨
    ∀ v∈f.val,v∈unitBoundaryCells D.center := by
  by_cases core : f.val⊆originalBlock C.root
  · exact Or.inl core
  right
  by_cases own : ∀ v∈f.val,v∈unitBoundaryCells D.center
  · exact Or.inr own
  left
  push Not at own
  obtain ⟨v,hvf,hint⟩ := own
  have mQ : v∈originalBlock C.root := H.full_patch.symm ▸ mem_interiorSites.mpr hint
  have shell : v∈shellSites D.center := by
    by_contra no
    exact core (DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root mQ no f hvf)
  have img : v∈Finset.univ.image C.rim.vertex := C.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨mQ,shell⟩
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp img
  refine ⟨s,(star D C s).face_complete f core (hs.symm ▸ hvf)⟩

private theorem shell_mem (i : Fin C.rim.size) : C.rim.vertex i∈interiorSites D.center :=
  originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem i)).1

include H in
theorem marked_middle (p : positions D C) : marks D (face D C p)={C.rim.vertex p.1} := by
  obtain ⟨shape,_⟩:=labels D C H p
  have no (i : Fin D.B) : D.boundary.owner i∉interiorSites D.center :=
    fun h=>(mem_interiorSites.mp h) (D.boundary.owner_boundary _)
  ext v
  simp only [marks, shape, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, inside⟩
    · exact h
    · exact (no _ (h ▸ inside)).elim
    · exact (no _ (h ▸ inside)).elim
  · rintro rfl
    exact ⟨Or.inl rfl, shell_mem D C p.1⟩

include H in
theorem middle_inj : Function.Injective (face D C) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  have s : i=j := by
    have h:=congrArg (marks D) e
    rw [marked_middle D C H,marked_middle D C H] at h
    exact C.rim.vertex.injective (Finset.singleton_inj.mp h)
  subst j
  have t:=(star D C i).face.injective e
  have kv:=congrArg Fin.val t
  have eq : k=l := Fin.ext (by change k.val+1=l.val+1 at kv; omega)
  subst l
  rfl

theorem marked_rim (i : Fin C.rim.size) :
    (marks D (C.rim.outsideFace i)).card=2 := by
  have no : C.rim.support i∉interiorSites D.center := fun h=>(mem_interiorSites.mp h) (C.rim.support_outer i)
  have marked : marks D (C.rim.outsideFace i) =
      {C.rim.vertex i, C.rim.vertex (finRotate C.rim.size i)} := by
    ext v
    simp only [marks, C.rim.outside_vertices, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h, inside⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact (no (h ▸ inside)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, shell_mem D C _⟩
      · exact ⟨Or.inr (Or.inl rfl), shell_mem D C _⟩
  rw [marked, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  exact C.rim.consecutive_ne D.normalizedCover i

private theorem endFaces (i : Fin C.rim.size) :
    let P:=star D C i
    P.face ⟨0,by have:=P.length_ge_two;omega⟩=C.rim.outsideFace (previous C.rim i) ∧
    P.face ⟨P.length-2,by have:=P.length_ge_two;omega⟩=C.rim.outsideFace i := by
  let P:=star D C i
  obtain ⟨_,head,tail⟩:=end_supports D C i
  obtain ⟨_,last⟩:=And.intro P.first_eq P.last_eq
  have n:=P.length_ge_two
  have e : P.length-2+1=P.length-1 := by omega
  constructor
  · apply Subtype.ext
    rw [P.face_vertices,C.rim.outside_vertices,next_previous]
    change {C.rim.vertex i,P.vertex ⟨0,_⟩,P.vertex ⟨1,_⟩} = _
    rw [P.first_eq,head]; ext v; simp [or_comm,or_left_comm,or_assoc]
  · apply Subtype.ext
    rw [P.face_vertices,C.rim.outside_vertices]
    have endEq : P.vertex ⟨P.length-2+1,by omega⟩=C.rim.vertex (finRotate C.rim.size i) :=
      (congrArg P.vertex (Fin.ext e)).trans last
    rw [tail,endEq]; ext v; simp [or_comm,or_left_comm]

include H in
theorem partition :
    ((Circle.CoreLabels.original D C∪rimFaces D C)∪middleFaces D C)∪pure D=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro f
  rcases original_faces D C H f with c|⟨i,k,e⟩|p
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩)))
  · subst f
    let P:=star D C i
    by_cases first : k.val=0
    · have ek : k=⟨0,by have:=P.length_ge_two;omega⟩:=Fin.ext first
      rw [ek,(endFaces D C i).1]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    by_cases last : k.val=P.length-2
    · have ek : k=⟨P.length-2,by have:=P.length_ge_two;omega⟩:=Fin.ext last
      rw [ek,(endFaces D C i).2]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have h : k.val < P.length - 1 := k.isLt
    let j : Fin ((star D C i).length-3) := ⟨k.val-1,by change k.val-1<P.length-3;omega⟩
    apply Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,?_⟩))
    exact congrArg P.face (Fin.ext (by change k.val-1+1=k.val;omega))
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro v inside
    obtain ⟨hf,hv⟩:=Finset.mem_filter.mp inside
    exact (mem_interiorSites.mp hv) (p v hf)

include H in
theorem parts (g : D.Face→ℝ) :
    (∑ f : D.Face,g f)=(∑ f∈Circle.CoreLabels.original D C,g f)+(∑ i : Fin C.rim.size,g (C.rim.outsideFace i))+
      (∑ p : positions D C,g (face D C p))+(∑ f∈pure D,g f) := by
  let I:=Circle.CoreLabels.original D C
  let J:=rimFaces D C
  let K:=middleFaces D C
  let Z:=pure D
  have c (f) (m : f∈I) : (marks D f).card=3 := by
    have sub : f.val⊆originalBlock C.root := (Finset.mem_filter.mp m).2
    have eq : marks D f=f.val := by
      ext x
      exact ⟨fun hx=>(Finset.mem_filter.mp hx).1,fun hx=>Finset.mem_filter.mpr ⟨hx,originalBlock_subset C.root (sub hx)⟩⟩
    rw [eq,f.card]
  have r (f) (m : f∈J) : (marks D f).card=2 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
    exact marked_rim D C i
  have k (f) (m : f∈K) : (marks D f).card=1 := by
    obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp m
    simp only [marked_middle D C H p,Finset.card_singleton]
  have z (f) (m : f∈Z) : (marks D f).card=0 := by rw [(Finset.mem_filter.mp m).2,Finset.card_empty]
  have dis {A B : Finset D.Face} {i j : ℕ} (ij : i≠j)
      (a : ∀ f∈A,(marks D f).card=i) (b : ∀ f∈B,(marks D f).card=j) : Disjoint A B :=
    Finset.disjoint_left.mpr (fun {f} fa fb=>ij ((a f fa).symm.trans (b f fb)))
  have cover : ((I∪J)∪K)∪Z=Finset.univ := partition D C H
  have split : (∑ f : D.Face,g f)=(∑ f∈I,g f)+(∑ f∈J,g f)+(∑ f∈K,g f)+(∑ f∈Z,g f) := by
    conv_lhs => rw [←cover]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨dis (by decide) c z,dis (by decide) r z⟩,dis (by decide) k z⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨dis (by decide) c k,dis (by decide) r k⟩),
      Finset.sum_union (dis (by decide) c r)]
  have rm : (∑ f∈J,g f)=∑ i : Fin C.rim.size,g (C.rim.outsideFace i) :=
    Finset.sum_image (B14.M23Ledger.rim_inj D C.rim (originalBlock_subset _)).injOn
  have km : (∑ f∈K,g f)=∑ p : positions D C,g (face D C p) :=
    Finset.sum_image (middle_inj D C H).injOn
  rw [rm,km] at split
  exact split

theorem one_owner_side (p : positions D C) :
    ownerSides D (face D C p)=
    {(D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2)} := by
  let f:=face D C p
  let e:=ends D C H p
  obtain ⟨sh,pos⟩:=labels D C H p
  have outside : C.rim.vertex p.1∉unitBoundaryCells D.center :=
    mem_interiorSites.mp (originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1)
  have endEq (v) (vf : v∈f.val) (vo : v∈unitBoundaryCells D.center) :
      v=D.boundary.owner e.1 ∨ v=D.boundary.owner e.2 := by
    change v∈(face D C p).val at vf
    rw [sh] at vf
    rcases Finset.mem_insert.mp vf with a|b
    · exact False.elim (outside (a ▸ vo))
    · simpa only [Finset.mem_insert,Finset.mem_singleton] using b
  ext x
  obtain ⟨a,b⟩:=x
  constructor
  · intro m
    obtain ⟨dir,own⟩:=Finset.mem_filter.mp m
    obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners D.normalizedCover f dir
    rcases endEq a af own.1 with es|es <;> rcases endEq b bf own.2 with et|et
    · exact False.elim (ab (es.trans et.symm))
    · exact Finset.mem_singleton.mpr (Prod.ext es et)
    · have rev : (D.boundary.owner e.2,D.boundary.owner e.1)∈sides D f := by simpa only [es,et] using dir
      exact False.elim (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f pos rev)
    · exact False.elim (ab (es.trans et.symm))
  · intro eq
    have E:=Finset.mem_singleton.mp eq
    rw [E]
    exact Finset.mem_filter.mpr ⟨pos,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩


/-- The non-owner sides of all actual triangles cancel in the full disk.
Only the directed owner side of each mixed fan triangle pays for central and rim faces. -/
theorem area_balance :
    (∑ p : positions D C,(edgeCross D (D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2)/2-area (face D C p)))=
      (∑ f∈Circle.CoreLabels.original D C,area f)+∑ i,area (C.rim.outsideFace i) := by
  let I:=Circle.CoreLabels.original D C
  have central (f : D.Face) (hf : f∈I) : ownerCross D f=0 := by
    have inside := (Finset.mem_filter.mp hf).2
    have eq : marks D f=f.val := by
      ext v;exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr ⟨h,originalBlock_subset C.root (inside h)⟩⟩
    exact B16.CapBoundary.no_side D f (by rw [eq,f.card];decide)
  have rim (i) : ownerCross D (C.rim.outsideFace i)=0 :=
    B16.CapBoundary.no_side D _ (marked_rim D C i).ge
  have coreId (f : D.Face) (hf : f∈I) : otherCross D f=2*area f := by
    simpa only [central f hf,zero_add] using B16.CapBoundary.split_edges D f
  have rimId (i) : otherCross D (C.rim.outsideFace i)=2*area (C.rim.outsideFace i) := by
    simpa only [rim i,zero_add] using B16.CapBoundary.split_edges D (C.rim.outsideFace i)
  have outer (p : positions D C) : otherCross D (face D C p) =
      2*area (face D C p)-edgeCross D (D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2) := by
    have sum:=B16.CapBoundary.split_edges D (face D C p)
    rw [B16.CapBoundary.ownerCross,one_owner_side D C H,Finset.sum_singleton] at sum
    linarith
  have total:=parts D C H (otherCross D)
  rw [B16.CapBoundary.others_cancel] at total
  rw [Finset.sum_congr rfl coreId] at total
  simp_rw [rimId,outer] at total
  rw [Finset.sum_eq_zero (fun f hf=>B16.CapBoundary.pure_other D hf),add_zero,
      Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at total
  rw [Finset.sum_sub_distrib,←Finset.sum_div];linarith

end
end DiskCovering.N24.Lower.B15.OuterPartition
