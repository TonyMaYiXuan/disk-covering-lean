module

public import DiskCovering.N24.Lower.B16.CapAngles
public import DiskCovering.N24.Lower.B16.FanCount
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CapBoundary
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea B13.OriginalTriangle DiskCovering.N24.Lower.B16.CapAngles DiskCovering.N24.Lower.B16.CapBudget DiskCovering.N24.Lower.B16.CentralStarBudget DiskCovering.N24.Lower.B16.FanCount
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D) (hb : D.B=16)

def kept := (Finset.univ : Finset D.Face) \ pure D
def sides (f : D.Face) := directedEdges (positiveTriangle f)
def cutEdges := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (kept D) (sides D)
def edgeCross (e : Fin D.m × Fin D.m) := cross (D.center e.1) (D.center e.2)
def normalized (f : D.Face) := area f/comparisonRadius^2
def charge (p : Position D C hb) :=
  normalized D (middle D C hb p)+h*corner (middle D C hb p) (C.rim.vertex p.1)

/-- The directed boundary is computed from all and only the retained
original faces. Cancellation is valid even if the removed ears meet. -/
theorem shoelace :
    (∑ e∈cutEdges D,edgeCross D e)/2/comparisonRadius^2 =
      ∑ f∈kept D,normalized D f := by
  have S := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary (kept D) (sides D) (edgeCross D)
    (fun f _ g _ e fe ge=>directed_edge_unique D.normalizedCover f g e fe ge)
    (fun e _=>by dsimp [edgeCross,cross]; ring)
  change _ = ∑ f∈kept D,(∑ e∈sides D f,edgeCross D e)/2/comparisonRadius^2
  rw [←Finset.sum_div,←Finset.sum_div,S]
  rfl


theorem parts (g : D.Face→ℝ) :
    (∑ f : D.Face,g f)=(∑ f∈patch D C,g f)+(∑ i : Fin C.rim.size,g (C.rim.outsideFace i))+
      (∑ p : Position D C hb,g (middle D C hb p))+(∑ f∈pure D,g f) := by
  let I:=patch D C
  let J:=rimFaces D C
  let K:=middles D C hb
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
    simp only [marked_middle D C hb p,Finset.card_singleton]
  have z (f) (m : f∈Z) : (marks D f).card=0 := by rw [(Finset.mem_filter.mp m).2,Finset.card_empty]
  have dis {A B : Finset D.Face} {i j : ℕ} (ij : i≠j)
      (a : ∀ f∈A,(marks D f).card=i) (b : ∀ f∈B,(marks D f).card=j) : Disjoint A B :=
    Finset.disjoint_left.mpr (fun {f} fa fb=>ij ((a f fa).symm.trans (b f fb)))
  have cover : ((I∪J)∪K)∪Z=Finset.univ := partition D C hb
  have split : (∑ f : D.Face,g f)=(∑ f∈I,g f)+(∑ f∈J,g f)+(∑ f∈K,g f)+(∑ f∈Z,g f) := by
    conv_lhs => rw [←cover]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨dis (by decide) c z,dis (by decide) r z⟩,dis (by decide) k z⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨dis (by decide) c k,dis (by decide) r k⟩),
      Finset.sum_union (dis (by decide) c r)]
  have rm : (∑ f∈J,g f)=∑ i : Fin C.rim.size,g (C.rim.outsideFace i) :=
    Finset.sum_image (B14.M23Ledger.rim_inj D C.rim (originalBlock_subset _)).injOn
  have km : (∑ f∈K,g f)=∑ p : Position D C hb,g (middle D C hb p) :=
    Finset.sum_image (middle_inj D C hb).injOn
  rw [rm,km] at split
  exact split

private theorem site_shell (i : Fin C.rim.size) : C.rim.vertex i∈shell D C := by
  rw [shell_vertices]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem owner_out (v : Fin D.m) (hv : v∈unitBoundaryCells D.center) : v∉shell D C :=
  fun m=>mem_interiorSites.mp (originalBlock_subset C.root (Finset.mem_erase.mp m).2) hv

private theorem restrict_weight (f : D.Face) :
    weight D C f=∑ v∈f.val,if v∈shell D C then corner f v else 0 := by
  let g (v : Fin D.m) := if v∈shell D C then corner f v else 0
  have H : (∑ v∈f.val,g v)=∑ v : Fin D.m,g v :=
    Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; dsimp only [g]; split <;> simp [corner,hi])
  have all : (∑ v : Fin D.m,g v)=weight D C f := by
    dsimp only [g,weight]
    rw [←Finset.sum_filter]
    simp
  exact (H.trans all).symm

private theorem middle_weight (p : Position D C hb) :
    weight D C (middle D C hb p)=corner (middle D C hb p) (C.rim.vertex p.1) := by
  obtain ⟨i,j,_,shape⟩:=DiskCovering.N24.Lower.B16.ShellFans.soo D C hb p.1 p.2
  let s:=C.rim.vertex p.1
  have sm : s∈shell D C := site_shell D C p.1
  have ni (t : Fin D.B) := owner_out D C _ (D.boundary.owner_boundary t)
  rw [restrict_weight,show (middle D C hb p).val={s,D.boundary.owner i,D.boundary.owner j} from shape]
  simp [s,sm,ni]

private theorem rim_weight (i : Fin C.rim.size) :
    weight D C (C.rim.outsideFace i)=corner (C.rim.outsideFace i) (C.rim.vertex i)+
      corner (C.rim.outsideFace i) (C.rim.vertex (finRotate C.rim.size i)) := by
  have no := owner_out D C _ (C.rim.support_outer i)
  rw [restrict_weight,C.rim.outside_vertices]
  simp [site_shell,no]
  have := i.neZero
  have ne := C.rim.consecutive_ne D.normalizedCover i
  rw [finRotate_apply] at ne
  exact Finset.sum_pair ne

private theorem pure_weight {f : D.Face} (hf : f∈pure D) : weight D C f=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply dite_eq_right
  intro fi
  have m : i∈marks D f := Finset.mem_filter.mpr ⟨fi,originalBlock_subset C.root (Finset.mem_erase.mp hi).2⟩
  rw [(Finset.mem_filter.mp hf).2] at m
  exact Finset.notMem_empty _ m

/-- The retained boundary's oriented shoelace, minus each actual SOO
face's area and its shell corner price, equals the original net budget. -/
theorem identity :
    (∑ e∈cutEdges D,edgeCross D e)/2/comparisonRadius^2 -
      (∑ p : Position D C hb,charge D C hb p)=net D C := by
  have A:=parts D C hb (normalized D)
  have B:=parts D C hb (weight D C)
  have keep := Finset.sum_sdiff (Finset.subset_univ (pure D)) (f:=normalized D)
  change (∑ f∈kept D,normalized D f)+(∑ f∈pure D,normalized D f)=(∑ f : D.Face,normalized D f) at keep
  have Z : (∑ f∈pure D,weight D C f)=0 := Finset.sum_eq_zero (fun _ m=>pure_weight D C m)
  rw [Z,add_zero] at B
  simp_rw [rim_weight D C,middle_weight D C hb] at B
  have B' := congrArg (DiskCovering.N24.Lower.B16.CapBudget.h*·) B
  simp only [Finset.sum_add_distrib, mul_add] at B'
  rw [shoelace,net]
  simp only [charge,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_div]
  change _ = (∑ f∈patch D C,normalized D f)+_+(_+_)-_
  dsimp only [normalized] at A keep ⊢
  linarith only [A,keep,B']

def outerSide (e : Fin D.m × Fin D.m) : Prop :=
  e.1∈unitBoundaryCells D.center ∧ e.2∈unitBoundaryCells D.center

def ownerSides (f : D.Face) := (sides D f).filter (outerSide D)
def ownerCross (f : D.Face) := ∑ e∈ownerSides D f,edgeCross D e

def unpriced (e : Fin D.m × Fin D.m) : ℝ := if outerSide D e then 0 else edgeCross D e
def otherCross (f : D.Face) := ∑ e∈sides D f,unpriced D e

theorem split_edges (f : D.Face) :
    ownerCross D f+otherCross D f=2*area f := by
  have t := Finset.sum_filter_add_sum_filter_not (sides D f) (outerSide D) (edgeCross D)
  have e : (∑ e∈(sides D f).filter (fun e=>¬outerSide D e),edgeCross D e)=otherCross D f := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro e _
    by_cases p : outerSide D e <;> simp [unpriced,p]
  rw [e] at t
  change _=2*((∑ e∈sides D f,edgeCross D e)/2)
  change (∑ e ∈ sides D f with outerSide D e, edgeCross D e) + otherCross D f = _
  rw [t]
  ring

/-- The full original boundary only has owner-owner edges. Therefore the
oriented cross-products on every other edge sum to zero on the full disk. -/
theorem others_cancel : (∑ f : D.Face,otherCross D f)=0 := by
  have e := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary (Finset.univ : Finset D.Face) (sides D) (unpriced D)
    (fun f _ g _ x m k=>directed_edge_unique D.normalizedCover f g x m k)
    (fun x _=>by by_cases b : outerSide D x
                 · have bs : outerSide D x.swap := ⟨b.2,b.1⟩; simp [unpriced,b,bs]
                 · have bs : ¬outerSide D x.swap := fun t=>b ⟨t.2,t.1⟩
                   simp only [unpriced,ite_eq_right b,ite_eq_right bs]; dsimp [edgeCross,cross]; ring)
  change _=0
  rw [show (∑ f : D.Face,otherCross D f)=_ from e,
    show DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges (Finset.univ : Finset D.Face) (sides D)=
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary from
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half]
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact ite_eq_left ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩

theorem pure_vertex {f : D.Face} (fp : f∈pure D) (v : Fin D.m) (m : v∈f.val) :
    v∈unitBoundaryCells D.center := by
  by_contra neg
  have marked : v∈marks D f := Finset.mem_filter.mpr ⟨m,mem_interiorSites.mpr neg⟩
  rw [(Finset.mem_filter.mp fp).2] at marked
  exact Finset.notMem_empty _ marked

theorem pure_other {f : D.Face} (fp : f∈pure D) : otherCross D f=0 := by
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ am
  obtain ⟨_,_,x,y,_⟩ := directed_edge_owners D.normalizedCover f am
  exact ite_eq_left ⟨pure_vertex D fp a x,pure_vertex D fp b y⟩

private theorem no_owner_sides (f : D.Face) (two : 2≤(marks D f).card) : ownerSides D f=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ m
  obtain ⟨em,own⟩:= Finset.mem_filter.mp m
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners D.normalizedCover f em
  have ds : Disjoint ({a,b}:Finset (Fin D.m)) (marks D f) := by
    apply Finset.disjoint_left.mpr
    intro v pair mark
    exact (mem_interiorSites.mp (Finset.mem_filter.mp mark).2)
      (by rcases Finset.mem_insert.mp pair with h|h
          · rw [h]; exact own.1
          · rw [Finset.mem_singleton.mp h]; exact own.2)
  have sub : ({a,b}∪marks D f)⊆f.val := Finset.union_subset
    (Finset.insert_subset af (Finset.singleton_subset_iff.mpr bf)) (Finset.filter_subset _ _)
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint ds,f.card] at le
  have num : ({a,b}:Finset (Fin D.m)).card=2 := by simp [ab]
  rw [num] at le
  omega

theorem no_side (f : D.Face) (two : 2≤(marks D f).card) : ownerCross D f=0 := by
  simp only [ownerCross,no_owner_sides D f two,Finset.sum_empty]

private theorem kept_owner_sum :
    (∑ f∈kept D,ownerCross D f)=∑ p : Position D C hb,ownerCross D (middle D C hb p) := by
  have Zc : (∑ f∈patch D C,ownerCross D f)=0 := Finset.sum_eq_zero (by
    intro f hf
    have sub: f.val⊆originalBlock C.root := (Finset.mem_filter.mp hf).2
    have eq : marks D f=f.val := Finset.filter_eq_self.mpr (fun x hx=>originalBlock_subset C.root (sub hx))
    exact no_side D f (by rw [eq,f.card];decide))
  have Zr : (∑ i : Fin C.rim.size,ownerCross D (C.rim.outsideFace i))=0 :=
    Finset.sum_eq_zero (fun i _=>no_side D _ (marked_rim D C i).ge)
  have Z := parts D C hb (ownerCross D)
  have split := Finset.sum_sdiff (Finset.subset_univ (pure D)) (f:=ownerCross D)
  rw [Zc,Zr,zero_add,zero_add] at Z
  change (∑ f∈kept D,ownerCross D f)+(∑ f∈pure D,ownerCross D f)=_ at split
  linarith only [Z,split]

/-- Every retained area can be read directly from the original
positive-triangle directions of the SOO owner sides. This identity
uses no proposed outer walk and permits a cap on any actual position. -/
theorem middle_shoelace :
    (∑ e∈cutEdges D,edgeCross D e) =
      ∑ p : Position D C hb,ownerCross D (middle D C hb p) := by
  have full := others_cancel D
  have skip : (∑ f∈pure D,otherCross D f)=0 := Finset.sum_eq_zero (fun _ m=>pure_other D m)
  have split := Finset.sum_sdiff (Finset.subset_univ (pure D)) (f:=otherCross D)
  change (∑ f∈kept D,otherCross D f)+(∑ f∈pure D,otherCross D f)=_ at split
  rw [skip,add_zero,full] at split
  have add := Finset.sum_congr (s₁:=kept D) rfl (fun f _=>split_edges D f)
  rw [Finset.sum_add_distrib,split,add_zero,←Finset.mul_sum,kept_owner_sum D C hb] at add
  have fullCut := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary (kept D) (sides D) (edgeCross D)
    (fun f _ g _ x m k=>directed_edge_unique D.normalizedCover f g x m k)
    (fun x _=>by dsimp [edgeCross,cross];ring)
  have twice : (∑ f∈kept D,∑ e∈sides D f,edgeCross D e)=2*∑ f∈kept D,area f := by
    change _=2*∑ f∈kept D,(∑ e∈sides D f,edgeCross D e)/2
    rw [←Finset.sum_div];ring
  exact (fullCut.symm.trans twice).trans add.symm

theorem per_position :
    (∑ p : Position D C hb,
       (ownerCross D (middle D C hb p)/2/comparisonRadius^2-charge D C hb p))=net D C := by
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,←middle_shoelace D C hb]
  exact identity D C hb

/-- One physical positive orientation determines both owner labels, also
when a pure ear was removed. -/
def PairAt (p : Position D C hb) (e : Fin D.B × Fin D.B) : Prop :=
  e.1≠e.2 ∧ (middle D C hb p).val={C.rim.vertex p.1,D.boundary.owner e.1,D.boundary.owner e.2} ∧
  (D.boundary.owner e.1,D.boundary.owner e.2)∈sides D (middle D C hb p)

theorem exists_pair (p : Position D C hb) : ∃ e,PairAt D C hb p e := by
  obtain ⟨u,v,ne,sh⟩:=DiskCovering.N24.Lower.B16.ShellFans.soo D C hb p.1 p.2
  let f:=middle D C hb p
  have eq : f.val={C.rim.vertex p.1,D.boundary.owner u,D.boundary.owner v} := sh
  have either := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle f)
    (positiveTriangle_valid D.normalizedCover f) (D.boundary.owner u) (D.boundary.owner v)).mpr
    ⟨D.owner_injective.ne ne,by rw [positiveTriangle_vertices,eq];simp,by rw [positiveTriangle_vertices,eq];simp⟩
  rcases either with e|e
  · exact ⟨(u,v),ne,eq,e⟩
  · refine ⟨(v,u),ne.symm,?_,e⟩
    change f.val=_
    rw [eq];ext j;simp;tauto

def owners (p : Position D C hb) := Classical.choose (exists_pair D C hb p)
theorem owners_spec (p : Position D C hb) : PairAt D C hb p (owners D C hb p) :=
  Classical.choose_spec (exists_pair D C hb p)

theorem one_owner_side (p : Position D C hb) :
    ownerSides D (middle D C hb p)=
    {(D.boundary.owner (owners D C hb p).1,D.boundary.owner (owners D C hb p).2)} := by
  let f:=middle D C hb p
  let e:=owners D C hb p
  obtain ⟨uv,sh,pos⟩:=owners_spec D C hb p
  have outside : C.rim.vertex p.1∉unitBoundaryCells D.center :=
    mem_interiorSites.mp (originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1)
  have endEq (v) (vf : v∈f.val) (vo : v∈unitBoundaryCells D.center) :
      v=D.boundary.owner e.1 ∨ v=D.boundary.owner e.2 := by
    change v∈(middle D C hb p).val at vf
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

/-- With no pure-owner faces, the sixteen original exterior edges account
for all sixteen SOO slots. Every retained edge has the forward orientation
and its physical endpoints are consecutive in the original owner cycle. -/
theorem next_of_no_caps (hr : R≤comparisonRadius) (empty : pure D=∅) (p : Position D C hb) :
    D.boundary.next (owners D C hb p).1=(owners D C hb p).2 := by
  let side (p : Position D C hb) := (D.boundary.owner (owners D C hb p).1,
    D.boundary.owner (owners D C hb p).2)
  let outer:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary
  let mapped:=Finset.univ.image side
  have sub : outer⊆mapped := by
    intro e he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨f,dir⟩:=DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face D.boundary D.normalizedCover D.rho_half i
    have om : (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈ownerSides D f :=
      Finset.mem_filter.mpr ⟨dir,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
    have ff : f∈((DiskCovering.N24.Lower.B16.CoreLabels.original D C∪rimFaces D C)∪middles D C hb)∪pure D := by
      rw [partition D C hb];exact Finset.mem_univ _
    rcases Finset.mem_union.mp ff with ff|cap
    · rcases Finset.mem_union.mp ff with ff|mid
      · rcases Finset.mem_union.mp ff with core|rim
        · have inside : f.val⊆originalBlock C.root := (Finset.mem_filter.mp core).2
          have all : marks D f=f.val := Finset.filter_eq_self.mpr
            (fun x hx=>originalBlock_subset C.root (inside hx))
          rw [no_owner_sides D f (by rw [all,f.card];decide)] at om
          exact False.elim (Finset.notMem_empty _ om)
        · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp rim
          rw [no_owner_sides D _ (marked_rim D C j).ge] at om
          exact False.elim (Finset.notMem_empty _ om)
      · obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp mid
        rw [one_owner_side D C hb q] at om
        exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,(Finset.mem_singleton.mp om).symm⟩
    · rw [empty] at cap; exact False.elim (Finset.notMem_empty _ cap)
  have n:=DiskCovering.N24.Lower.B16.FanCount.count D C hb hr
  rw [empty,Finset.card_empty,Nat.add_zero] at n
  have positions : Fintype.card (Position D C hb)=16 := by
    simpa only [Position,Fintype.card_sigma,Fintype.card_fin] using n
  have size : outer.card=16 := by
    change (Finset.univ.image (fun i=>(D.boundary.owner i,D.boundary.owner (D.boundary.next i)))).card=16
    rw [Finset.card_image_of_injective _ (fun i j eq=>D.owner_injective (congrArg Prod.fst eq)),
      Finset.card_univ,Fintype.card_fin]
    exact hb
  have le : mapped.card≤outer.card := by
    rw [size,←positions,←Finset.card_univ]
    exact Finset.card_image_le
  have eq := Finset.eq_of_subset_of_card_le sub le
  have m : side p∈outer := eq.symm ▸ Finset.mem_image_of_mem side (Finset.mem_univ p)
  obtain ⟨i,_,he⟩:=Finset.mem_image.mp m
  have left:=D.owner_injective (congrArg Prod.fst he)
  have right:=D.owner_injective (congrArg Prod.snd he)
  exact (congrArg D.boundary.next left).symm.trans right

private theorem far_owner {v : Fin D.m} (hv : v∈unitBoundaryCells D.center) :
    D.rho<length (D.center v) := by
  have lower := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering hv
  linarith only [lower,D.rho_half]

/-- On the physical SOO owner sides, any edge quantity that reverses sign
and sums to zero on every pure-owner face has its original boundary sum. -/
theorem owner_integral (turn : Fin D.m × Fin D.m → ℝ)
    (reverse : ∀ (f : D.Face) (e),e∈sides D f → outerSide D e → turn e+turn e.swap=0)
    (closed : ∀ f∈pure D,(∑ e∈sides D f,turn e)=0) :
    (∑ p : Position D C hb,turn (D.boundary.owner (owners D C hb p).1,
      D.boundary.owner (owners D C hb p).2))=∑ e∈DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary,turn e := by
  let price (e : Fin D.m × Fin D.m) : ℝ := if outerSide D e then turn e else 0
  let face (f : D.Face) := ∑ e∈sides D f,price e
  have restricted (f : D.Face) : face f=∑ e∈ownerSides D f,turn e := by
    simp only [face,price,ownerSides,Finset.sum_filter]
  have integral := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    (Finset.univ : Finset D.Face) (sides D) price
    (fun f _ g _ e fe ge=>directed_edge_unique D.normalizedCover f g e fe ge) (by
      intro e he
      by_cases own : outerSide D e
      · have rev : outerSide D e.swap := ⟨own.2,own.1⟩
        obtain ⟨f,_,ef⟩:=Finset.mem_biUnion.mp he
        simpa only [price,ite_eq_left own,ite_eq_left rev] using reverse f e ef own
      · have rev : ¬outerSide D e.swap := fun h=>own ⟨h.2,h.1⟩
        simp only [price,ite_eq_right own,ite_eq_right rev,add_zero])
  have total : (∑ f : D.Face,face f)=∑ e∈DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary,turn e := by
    change (∑ f : D.Face,face f)=
      ∑ e∈DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges Finset.univ (sides D),price e at integral
    rw [show DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges Finset.univ (sides D)=
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary from
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at integral
    rw [integral]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    exact ite_eq_left ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
  have core : (∑ f∈patch D C,face f)=0 := Finset.sum_eq_zero (by
    intro f hf
    have sub : f.val⊆originalBlock C.root := (Finset.mem_filter.mp hf).2
    have all : marks D f=f.val :=
      Finset.filter_eq_self.mpr (fun x hx=>originalBlock_subset C.root (sub hx))
    simp only [restricted,no_owner_sides D f (by rw [all,f.card];decide),Finset.sum_empty])
  have rim : (∑ i : Fin C.rim.size,face (C.rim.outsideFace i))=0 := Finset.sum_eq_zero (by
    intro i _
    simp only [restricted,no_owner_sides D _ (marked_rim D C i).ge,Finset.sum_empty])
  have caps : (∑ f∈pure D,face f)=0 := Finset.sum_eq_zero (by
    intro f fp
    have he (e) (em : e∈sides D f) : outerSide D e := by
      obtain ⟨_,_,ha,hb',_⟩:=directed_edge_owners D.normalizedCover f em
      exact ⟨pure_vertex D fp _ ha,pure_vertex D fp _ hb'⟩
    have eq : face f=∑ e∈sides D f,turn e :=
      Finset.sum_congr rfl (fun e em=>ite_eq_left (he e em))
    exact eq.trans (closed f fp))
  have split:=parts D C hb face
  rw [total,core,rim,caps,zero_add,zero_add,add_zero] at split
  simpa only [restricted,one_owner_side,Finset.sum_singleton] using split.symm

/-- Signed turns on the physical SOO owner sides sum to one turn, before
classifying the number, sizes, or positions of the pure-owner caps. -/
theorem owner_turn_one :
    (∑ p : Position D C hb,
      DiskCovering.Geometry.Basic.SignedAngle.turn (D.center (D.boundary.owner (owners D C hb p).1))
        (D.center (D.boundary.owner (owners D C hb p).2)))=1 := by
  let turn (e : Fin D.m × Fin D.m) := DiskCovering.Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)
  have H:=owner_integral D C hb turn (by
    intro f e ef own
    obtain ⟨_,_,ha,hb',_⟩:=directed_edge_owners D.normalizedCover f ef
    have neg:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness D.radius_nonneg
      (far_owner D own.1) (far_owner D own.2) (D.witness_rods f ha) (D.witness_rods f hb')
    dsimp only [turn,Prod.fst_swap,Prod.snd_swap]
    linarith only [neg]) (fun f fp=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.face_turn_zero D.normalizedCover f
      (fun i hi=>far_owner D (pure_vertex D fp i hi)))
  exact H.trans (DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_turn_one D.boundary D.normalizedCover D.rho_half)

/-- Per-position normalized cross-minus-SOO price on the exact, positively
oriented pair of real owner centers. -/
theorem owner_identity :
    (∑ p : Position D C hb,
      (cross (D.center (D.boundary.owner (owners D C hb p).1)) (D.center (D.boundary.owner (owners D C hb p).2))/
        2/comparisonRadius^2-charge D C hb p))=net D C := by
  have E:=per_position D C hb
  simpa only [ownerCross,one_owner_side,Finset.sum_singleton,edgeCross] using E

end
end DiskCovering.N24.Lower.B16.CapBoundary
