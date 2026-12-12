module

public import DiskCovering.N30.Lower.B17.Base16.Geometry009
meta import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry011
meta import DiskCovering.N30.Lower.B17.Base16.Geometry011
public import DiskCovering.N30.Lower.B17.Base16.Geometry016
meta import DiskCovering.N30.Lower.B17.Base16.Geometry016
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
open DiskCovering.N30.Lower.B16.LongCells (physical)
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress
open Classification.MinimumWeights Classification.FaceStressModel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
noncomputable section

def corners (t : Fin 7) : Fin 5×Fin 5×Fin 5:=match t.val with
  | 0=>(0,1,4) | 1=>(1,2,4) | 2=>(2,3,4) | 3=>(0,2,4)
  | 4=>(1,3,4) | 5=>(0,1,2) | _=>(1,2,3)

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} (P : Bridge D i (path D i 3))

structure Order (t : Fin 7) (f : D.Face) : Prop where
  labels : f.val=tagged D P t
  ab : (name D P (corners t).1,name D P (corners t).2.1)∈directedEdges (positiveTriangle f)
  bc : (name D P (corners t).2.1,name D P (corners t).2.2)∈directedEdges (positiveTriangle f)
  ca : (name D P (corners t).2.2,name D P (corners t).1)∈directedEdges (positiveTriangle f)

private theorem finish (hb : D.B=16) (t : Fin 7) (f : D.Face) (labels : f.val=tagged D P t)
    (ab : (name D P (corners t).1,name D P (corners t).2.1)∈directedEdges (positiveTriangle f)) : Order D P t f := by
  have pts : ∀ k : Fin 7,(corners k).2.2∈vertices k ∧
      (corners k).2.2≠(corners k).1 ∧ (corners k).2.2≠(corners k).2.1:=by native_decide
  have third : name D P (corners t).2.2∈f.val:=labels.symm ▸ (in_tag D P hb _ _).mpr (pts t).1
  obtain ⟨bc,ca⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) ab
    (positiveTriangle_vertices f ▸ third) ((distinct D P hb).ne (pts t).2.1) ((distinct D P hb).ne (pts t).2.2)
  exact ⟨labels,ab,bc,ca⟩

private theorem along (hb : D.B=16) (t : Fin 7) (k : Fin 3) (f : D.Face) (labels : f.val=tagged D P t)
    (lo : (corners t).1=low k) (hi : (corners t).2.1=high k) : Order D P t f := by
  have ends : ∀ c : Fin 7,(corners c).1∈vertices c ∧ (corners c).2.1∈vertices c:=by native_decide
  have a : name D P (corners t).1∈f.val:=labels.symm ▸ (in_tag D P hb _ _).mpr (ends t).1
  have b : name D P (corners t).2.1∈f.val:=labels.symm ▸ (in_tag D P hb _ _).mpr (ends t).2
  apply finish D P hb t f labels
  rw [lo,(outer_pair D P k).1] at a ⊢
  rw [hi,(outer_pair D P k).2] at b ⊢
  exact boundary_face_directed D.boundary D.normalizedCover D.rho_half _ f a b

private theorem inner (hb : D.B=16) {t u : Fin 7} {f g : D.Face} (labels : f.val=tagged D P t)
    (adj : Order D P u g) (dist : t≠u) (a : (corners u).1=(corners t).1) (b : (corners u).2.2=(corners t).2.1) :
    Order D P t f := by
  have ne : f≠g:=by
    intro same
    apply dist
    apply unique_code
    ext j
    rw [←in_tag D P hb j t,←in_tag D P hb j u,←labels,←adj.labels,same]
  have ends : ∀ c : Fin 7,(corners c).1≠(corners c).2.1 ∧
      (corners c).1∈vertices c ∧ (corners c).2.1∈vertices c:=by native_decide
  have aa : name D P (corners t).1∈f.val:=labels.symm ▸ (in_tag D P hb _ _).mpr (ends t).2.1
  have bb : name D P (corners t).2.1∈f.val:=labels.symm ▸ (in_tag D P hb _ _).mpr (ends t).2.2
  have back:=adj.ca
  rw [a,b] at back
  obtain forward|reverse:=(directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f) _ _).mpr
    ⟨(distinct D P hb).ne (ends t).1,positiveTriangle_vertices f ▸ aa,positiveTriangle_vertices f ▸ bb⟩
  · exact finish D P hb t f labels forward
  · exact (ne (directed_edge_unique D.normalizedCover f g _ reverse back)).elim

theorem ordered (hb : D.B=16) {r : Fin 3} (F : Filling D P r) (t : Fin 7) (ht : t∈chart r) :
    ∃ f∈capFaces D P,Order D P t f := by
  obtain ⟨f,hf,eq⟩:=F.original t ht
  refine ⟨f,hf,?_⟩
  have pair : ∀ s : Fin 3,(3∈chart s → 5∈chart s) ∧ (4∈chart s → 6∈chart s):=by native_decide
  fin_cases t
  · exact along D P hb 0 0 f eq rfl rfl
  · exact along D P hb 1 1 f eq rfl rfl
  · exact along D P hb 2 2 f eq rfl rfl
  · obtain ⟨g,_,lg⟩:=F.original 5 ((pair r).1 ht)
    exact inner D P hb eq (along D P hb 5 0 g lg rfl rfl) (by decide) rfl rfl
  · obtain ⟨g,_,lg⟩:=F.original 6 ((pair r).2 ht)
    exact inner D P hb eq (along D P hb 6 1 g lg rfl rfl) (by decide) rfl rfl
  · exact along D P hb 5 0 f eq rfl rfl
  · exact along D P hb 6 1 f eq rfl rfl

def leftTag (r : Fin 3) : Fin 7:=if r=1 then 3 else 0
def rightTag (r : Fin 3) : Fin 7:=if r=2 then 4 else 2
def leftTip (r : Fin 3) : Fin 5:=if r=1 then 2 else 1
def rightTip (r : Fin 3) : Fin 5:=if r=2 then 1 else 2

/-- The source labels reflected across the two roots, including either marked
ear, are determined by the positive original triangles in the cap. -/
theorem root_tips (hb : D.B=16) {r : Fin 3} (F : Filling D P r) :
    (∃ f∈capFaces D P,(P.middle,name D P 0)∈directedEdges (positiveTriangle f) ∧
      name D P (leftTip r)∈f.val) ∧
    (∃ g∈capFaces D P,(name D P 3,P.middle)∈directedEdges (positiveTriangle g) ∧
      name D P (rightTip r)∈g.val) := by
  have bank : ∀ s : Fin 3,leftTag s∈chart s ∧ rightTag s∈chart s ∧
      (corners (leftTag s)).2.2=4 ∧ (corners (leftTag s)).1=0 ∧
      (corners (rightTag s)).2.1=3 ∧ (corners (rightTag s)).2.2=4 ∧
      leftTip s∈vertices (leftTag s) ∧ rightTip s∈vertices (rightTag s):=by native_decide
  obtain ⟨ltag,rtag,le,ls,rs,re,ltip,rtip⟩:=bank r
  obtain ⟨f,hf,A⟩:=ordered D P hb F _ ltag
  obtain ⟨g,hg,B⟩:=ordered D P hb F _ rtag
  exact ⟨⟨f,hf,by rw [show P.middle = name D P 4 from rfl]; simpa only [le,ls] using A.ca,A.labels.symm ▸ (in_tag D P hb _ _).mpr ltip⟩,
    ⟨g,hg,by rw [show P.middle = name D P 4 from rfl]; simpa only [rs,re] using B.bc,B.labels.symm ▸ (in_tag D P hb _ _).mpr rtip⟩⟩

variable {ρ : ℝ} (M : StrictModel ρ)

def Mirrors {a : Fin (original M).val.B} (B : Bridge (original M).val a (path (original M).val a 3))
    (r : Fin 3) (x y : Point) : Prop :=
  let z:=fun i=> (scaled M).c (name (original M).val B i)
  sqDist (z (leftTip r)) ((z 0).1+(z 4).1-x.1,(z 0).2+(z 4).2-x.2)≤1 ∧
  sqDist (z (rightTip r)) ((z 4).1+(z 3).1-y.1,(z 4).2+(z 3).2-y.2)≤1

theorem mirror_bills {a : Fin (original M).val.B} (B : Bridge (original M).val a (path (original M).val a 3))
    {r : Fin 3} (F : Filling (original M).val B r) (hb : (original M).val.B=16)
    {x y : Point} {f g : (original M).val.Face}
    (L : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.KernelSide M x (name (original M).val B 0) B.middle f)
    (R : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.KernelSide M y B.middle (name (original M).val B 3) g) : Mirrors M B r x y := by
  let D:=(original M).val
  obtain ⟨⟨l,_,back,t⟩,⟨u,_,rev,v⟩⟩:=root_tips D B hb F
  have bank : ∀ k : Fin 3,leftTip k≠0 ∧ leftTip k≠4 ∧ rightTip k≠4 ∧ rightTip k≠3:=by native_decide
  obtain ⟨t0,t4,v4,v3⟩:=bank r
  exact ⟨L.mirror l _ back t ((distinct D B hb).ne t0) ((distinct D B hb).ne t4),
    R.mirror u _ rev v ((distinct D B hb).ne v4) ((distinct D B hb).ne v3)⟩

theorem ordered_physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (a : Fin (original M).val.B)
    (B : Bridge (original M).val a (path (original M).val a 3)) :
    ∃ r,Filling (original M).val B r ∧ ∀ t∈chart r,∃ f∈capFaces (original M).val B,Order (original M).val B t f := by
  obtain ⟨r,F,_⟩:=CapThree.physical M hb hn a B
  have size : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  exact ⟨r,F,ordered (original M).val B size F⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap gapArcs physical runs_disjoint)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumStress
open Classification.FaceStressModel Classification.MinimumWeights B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem shifted (i : Fin (original M).val.B) (n : ℕ) :
    steps (original M).val ((original M).val.boundary.next i) n=
      (sweptArcs M i n).image (original M).val.boundary.next := by
  ext j
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨afterPin M i k,Finset.mem_image.mpr ⟨k,hk,rfl⟩,?_⟩
    rw [←after_step,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
    exact Function.iterate_succ_apply _ _ _
  · intro h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨k,hk,?_⟩
    rw [←after_step,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem cap_count {i : Fin (original M).val.B}
    {P : Bridge (original M).val i (path (original M).val i 3)}
    {r : Fin 3} (hb : (original M).val.B=16) (F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P r) :
    (capFaces (original M).val P).card=3 := by
  let D:=(original M).val
  have count : ∀ k : Fin 3,(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.chart k).card=3:=by decide +kernel
  have names : Function.Injective (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.tagged D P):=by
    intro t u h
    apply DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.unique_code
    ext v
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.in_tag D P hb v t,←DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.in_tag D P hb v u,h]
  have ledger : (capFaces D P).image Subtype.val=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.chart r).image (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.tagged D P):=by
    ext t
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨u,hu,mark⟩:=(F.complete f).mp hf
      exact Finset.mem_image.mpr ⟨u,hu,mark.symm⟩
    · intro h
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨f,hf,eq⟩:=F.original u hu
      exact Finset.mem_image.mpr ⟨f,hf,eq⟩
  have eq:=congrArg Finset.card ledger
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ names,count] at eq
  exact eq

private theorem cap_owner {i : Fin (original M).val.B}
    {P : Bridge (original M).val i (path (original M).val i 3)}
    (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant (original M).val) (f : (original M).val.Face) (hf : f∈capFaces (original M).val P) :
    ∃ j : Fin (original M).val.B,(original M).val.boundary.owner j∈f.val := by
  by_contra! no
  have sub : f.val⊆{P.middle}:=by
    intro x hx
    rcases DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.only_middle (original M).val V (by decide : 0<3) (by decide) P f hf x hx with eq|own
    · exact Finset.mem_singleton.mpr eq
    · obtain ⟨j,e⟩:=((original M).val.owner_iff x).mp own
      exact (no j (e.symm ▸ hx)).elim
  have bound:=Finset.card_le_card sub
  rw [f.card,Finset.card_singleton] at bound
  omega

/-- The six cap faces used by the two six-rod matrices are pairwise distinct
in the original triangulation. At most one of the two caps can use an ear. -/
theorem paired_caps (hb : M.diagram.B=16) (hn : M.diagram.m=30)
    (G H : IsolatedGap M w) (ne : G.first≠H.first) (gsize : G.inside=2) (hsize : H.inside=2)
    (P : Bridge (original M).val ((original M).val.boundary.next G.first)
      (path (original M).val ((original M).val.boundary.next G.first) 3))
    (T : Bridge (original M).val ((original M).val.boundary.next H.first)
      (path (original M).val ((original M).val.boundary.next H.first) 3)) :
    let D:=(original M).val
    ∃ r s,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D P r ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D T s ∧ (r=0 ∨ s=0) ∧
      Disjoint (capFaces D P) (capFaces D T) ∧ ((capFaces D P)∪(capFaces D T)).card=6 := by
  let D:=(original M).val
  have h16 : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  have V:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn.le
  obtain ⟨r,F,er⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.physical M hb hn.le _ P
  obtain ⟨s,J,es⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.physical M hb hn.le _ T
  have arcs:=runs_disjoint M G H ne
  simp only [gapArcs,gsize,hsize] at arcs
  have sep : Disjoint (capFaces D P) (capFaces D T):=by
    apply Finset.disjoint_left.mpr
    intro f fp ft
    obtain ⟨j,jf⟩:=cap_owner M V f fp
    have p:=owner_on_closed_arc D P fp jf
    have t:=owner_on_closed_arc D T ft jf
    rw [shifted M] at p t
    obtain ⟨u,hu,eu⟩:=Finset.mem_image.mp p
    obtain ⟨v,hv,ev⟩:=Finset.mem_image.mp t
    exact Finset.disjoint_left.mp arcs hu ((D.boundary.next_injective (ev.trans eu.symm)) ▸ hv)
  have unique : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1:=by
    obtain ⟨_,model⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hn hb
    rw [show D=M.diagram from M.trace_initial]
    exact model.ears_le_one
  have noBoth : r=0 ∨ s=0:=by
    by_contra! bad
    have p : ¬∀ f∈capFaces D P,¬IsOwnerFace D f:=fun a=>bad.1 (er.mpr a)
    have q : ¬∀ f∈capFaces D T,¬IsOwnerFace D f:=fun a=>bad.2 (es.mpr a)
    push Not at p q
    obtain ⟨f,hf,own⟩:=p
    obtain ⟨g,hg,pure⟩:=q
    have eq : f=g:=Finset.card_le_one_iff.mp unique ((Classification.B17Profile.Outer.SeventeenProfile.pure_iff D f).mp own)
      ((Classification.B17Profile.Outer.SeventeenProfile.pure_iff D g).mp pure)
    exact Finset.disjoint_left.mp sep hf (eq.symm ▸ hg)
  refine ⟨r,s,F,J,noBoth,sep,?_⟩
  rw [Finset.card_union_of_disjoint sep,cap_count M h16 F,cap_count M h16 J]

def DistinctCaps (w : Leg (original M).val→ℝ) : Prop := ∀ (G H : IsolatedGap M w),G.first≠H.first →
  G.inside=2 → H.inside=2 → ∀
    (P : Bridge (original M).val ((original M).val.boundary.next G.first)
      (path (original M).val ((original M).val.boundary.next G.first) 3))
    (T : Bridge (original M).val ((original M).val.boundary.next H.first)
      (path (original M).val ((original M).val.boundary.next H.first) 3)),
    let D:=(original M).val
    ∃ r s,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D P r ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D T s ∧ (r=0 ∨ s=0) ∧
      Disjoint (capFaces D P) (capFaces D T) ∧ ((capFaces D P)∪(capFaces D T)).card=6

theorem common_caps (hb : M.diagram.B=16) (hn : M.diagram.m=30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ DistinctCaps M w:=by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,paired_caps M hb hn⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end
