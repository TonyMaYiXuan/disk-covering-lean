module

public import DiskCovering.N30.Lower.B16.Individual.RimFlux
meta import DiskCovering.N30.Lower.B16.Individual.RimFlux
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor
meta import DiskCovering.N30.Lower.B17.FourDeep.Anchor
public import DiskCovering.N30.Lower.B17.K9
meta import DiskCovering.N30.Lower.B17.K9
public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry015
meta import DiskCovering.N30.Lower.B17.Base16.Geometry015
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (check)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open Classification.MinimumStress
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} (P : Bridge D i (path D i 3))

private theorem contact (hb : D.B=16) (t : Fin 7) (present : t∈Book D P)
    (a b : Fin 5) (av : a∈vertices t) (bv : b∈vertices t) (diff : a≠b) :
    VoronoiAdjacent D.center (name D P a) (name D P b) := by
  obtain ⟨f,_,eq⟩:=(on_book D P).mp present
  exact original_pair D ((distinct D P hb).ne diff)
    (eq.symm ▸ (in_tag D P hb a t).mpr av) (eq.symm ▸ (in_tag D P hb b t).mpr bv)

private theorem triangle (hb : D.B=16) (a b c : Fin 5) (t : Fin 7) (labels : vertices t={a,b,c})
    (inside : (1:Fin 5)∈vertices t ∨ (2:Fin 5)∈vertices t)
    (ab : VoronoiAdjacent D.center (name D P a) (name D P b))
    (bc : VoronoiAdjacent D.center (name D P b) (name D P c))
    (ca : VoronoiAdjacent D.center (name D P c) (name D P a)) : t∈Book D P := by
  obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points ab bc ca
  have same : f.val=tagged D P t:=by simpa [tagged,labels] using eq
  apply (on_book D P).mpr
  refine ⟨f,?_,same⟩
  rcases inside with one|two
  · exact closed_arc_star D P (by omega) (by decide : 0<1) (by decide) f
      (same.symm ▸ (in_tag D P hb 1 t).mpr one)
  · exact closed_arc_star D P (by omega) (by decide : 0<2) (by decide) f
      (same.symm ▸ (in_tag D P hb 2 t).mpr two)

theorem book_rules (hb : D.B=16) (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) : Rules (Book D P) := by
  let a:=name D P
  have rim (k : Fin 3) : VoronoiAdjacent D.center (a (low k)) (a (high k)):=by
    change VoronoiAdjacent D.center (name D P _) (name D P _)
    rw [(outer_pair D P k).1,(outer_pair D P k).2]
    exact ⟨D.boundary.neighbor_labels_ne (by have hh := D.boundary.seven_le_count D.normalizedCover D.rho_half; omega) _,
      D.boundary.switch _,(D.boundary.switch_cells _).1,(D.boundary.switch_cells _).2⟩
  have r01 : VoronoiAdjacent D.center (a 0) (a 1):=rim 0
  have r12 : VoronoiAdjacent D.center (a 1) (a 2):=rim 1
  have r23 : VoronoiAdjacent D.center (a 2) (a 3):=rim 2
  refine ⟨boundary_entries D P hb V,?_,?_,?_,?_⟩
  · intro diag
    exact triangle D P hb 0 1 2 5 rfl (Or.inl (by decide)) r01 r12
      (contact D P hb 3 diag 2 0 (by decide) (by decide) (by decide))
  · intro diag
    exact triangle D P hb 1 2 3 6 rfl (Or.inl (by decide)) r12 r23
      (contact D P hb 4 diag 3 1 (by decide) (by decide) (by decide))
  · intro ear outer
    exact triangle D P hb 0 2 4 3 rfl (Or.inr (by decide))
      (contact D P hb 5 ear 0 2 (by decide) (by decide) (by decide))
      (contact D P hb 2 outer 2 4 (by decide) (by decide) (by decide)) P.left.symm
  · intro ear outer
    exact triangle D P hb 1 3 4 4 rfl (Or.inl (by decide))
      (contact D P hb 6 ear 1 3 (by decide) (by decide) (by decide)) P.right.symm
      (contact D P hb 0 outer 4 1 (by decide) (by decide) (by decide))

structure Filling (r : Fin 3) : Prop where
  book_eq : chart r=Book D P
  original : ∀ t∈chart r,∃ f∈capFaces D P,f.val=tagged D P t
  complete : ∀ f : D.Face,f∈capFaces D P ↔ ∃t∈chart r,f.val=tagged D P t

theorem exact_filling (hb : D.B=16) (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) : ∃ r,Filling D P r := by
  obtain ⟨r,eq⟩:=classify (book_rules D P hb V)
  refine ⟨r,eq,fun t ht=>(on_book D P).mp (eq ▸ ht),fun f=>⟨?_,?_⟩⟩
  · intro cap
    obtain ⟨t,labels⟩:=face_code D P hb V f cap
    exact ⟨t,eq.symm ▸ (on_book D P).mpr ⟨f,cap,labels⟩,labels⟩
  · rintro ⟨t,ht,tags⟩
    obtain ⟨g,hg,labels⟩:=(on_book D P).mp (eq ▸ ht)
    exact (Subtype.ext (labels.trans tags.symm) : g=f) ▸ hg

theorem owner_face (hb : D.B=16) (t : Fin 7) (f : D.Face) (tags : f.val=tagged D P t) :
    IsOwnerFace D f ↔ t=5 ∨ t=6 := by
  have check : ∀ v : Fin 7,(4:Fin 5)∉vertices v ↔ v=5 ∨ v=6:=by native_decide
  have own (v : Fin 5) (hv : v≠4) : name D P v∈D.boundaryOwners:=by
    have ne : v.val≠4:=fun h=>hv (Fin.ext h)
    change name D P v ∈ unitBoundaryCells D.center
    simpa only [name,ite_eq_right ne] using D.boundary.owner_boundary (path D i v.val)
  constructor
  · intro yes
    apply (check t).mp
    intro mem
    have middle : P.middle∈f.val:=tags.symm ▸ (in_tag D P hb _ _).mpr mem
    exact (Finset.mem_sdiff.mp P.inside).2 (yes middle)
  · intro pure x hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (tags ▸ hx : x∈tagged D P t)
    apply own
    rintro rfl
    exact (check t).mpr pure hv

theorem no_ear_iff {r : Fin 3} (hb : D.B=16) (F : Filling D P r) :
    r=0 ↔ ∀f∈capFaces D P,¬IsOwnerFace D f := by
  have tables : ∀ v : Fin 3,v=0 ↔ (5:Fin 7)∉chart v ∧ (6:Fin 7)∉chart v :=by native_decide
  constructor
  · intro eq f hf pure
    obtain ⟨t,ht,labels⟩:=(F.complete f).mp hf
    rcases (owner_face D P hb t f labels).mp pure with a|a
    · exact ((tables r).mp eq).1 (a ▸ ht)
    · exact ((tables r).mp eq).2 (a ▸ ht)
  · intro absent
    apply (tables r).mpr
    constructor <;> intro present
    · obtain ⟨f,hf,labels⟩:=F.original 5 present
      exact absent f hf ((owner_face D P hb 5 f labels).mpr (Or.inl rfl))
    · obtain ⟨f,hf,labels⟩:=F.original 6 present
      exact absent f hf ((owner_face D P hb 6 f labels).mpr (Or.inr rfl))

variable {ρ : ℝ} (M : StrictModel ρ)

theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30)
    (a : Fin (original M).val.B) (G : Bridge (original M).val a (path (original M).val a 3)) :
    ∃ r,Filling (original M).val G r ∧
      (r=0 ↔ ∀f∈capFaces (original M).val G,¬IsOwnerFace (original M).val f) := by
  have h16 : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  obtain ⟨r,F⟩:=exact_filling (original M).val G h16 (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn)
  exact ⟨r,F,no_ear_iff (original M).val G h16 F⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price physical)
open DiskCovering.Geometry.Basic (cross length sqDist_pos sqNorm vadd vsmul vsub)
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Circle.FixedChordLune
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B15.PositiveCells
noncomputable section

private theorem same_side_center {a b d p c : Point}
    (ne : 0<sqDist b a) (ap : sqDist a p=1) (bp : sqDist b p=1)
    (tie : sqDist a c=sqDist b c) (third : sqDist a c=sqDist d c)
    (weak : sqDist a c≤1) (nearest : sqDist a p≤sqDist d p)
    (positive : orient a b d>0) (side : 0≤orient a b p) : p=c := by
  obtain ⟨t,rfl⟩:=circle_coefficient ne (ap.trans bp.symm)
  obtain ⟨k,rfl⟩:=circle_coefficient ne tie
  have ord : orient a b (center a b t)=t*sqDist b a:=by
    dsimp [orient,center,DiskCovering.Geometry.Circle.FixedChordLune.midpoint,DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint,quarterTurn,vadd,vsub,vsmul,cross,sqDist];ring
  rw [ord] at side
  have t0:=nonneg_of_mul_nonneg_left side ne
  have length (y : ℝ) : sqDist a (center a b y)=(1/4+y^2)*sqDist b a:=
    (DiskCovering.Geometry.Circle.CircleCenterBranch.offset_distance a b y).1
  have rad:=weak.trans_eq ap.symm
  rw [length,length] at rad
  have top : k≤t:=by
    by_contra! bad
    have bigger:=(sq_lt_sq₀ t0 (t0.trans bad.le)).mpr bad
    linarith only [(mul_le_mul_iff_left₀ ne).mp rad,bigger]
  have reverse : orient a d b= -orient a b d:=by dsimp [orient,cross,vsub];ring
  have sign : orient a d b<0:=by rw [reverse];exact neg_neg_of_pos positive
  have both:=power_difference a d b t k
  have bot : t≤k:=by
    by_contra! bad
    have impossible:=mul_neg_of_pos_of_neg (mul_pos (by norm_num : 0<(2:ℝ)) (sub_pos.mpr bad)) sign
    linarith only [both,impossible,third,nearest]
  rw [le_antisymm bot top]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure KernelSide (x : Point) (a b : Fin (original M).val.m) (f : (original M).val.Face) : Prop where
  witness : x=(scaled M).w f
  radii : ∀ j : Vertex f,sqDist x ((scaled M).c j.val)=1
  halfplane : 0≤orient ((scaled M).c a) ((scaled M).c b) x

  support : ∀ {u v : Fin (original M).val.m}, (u,v)∈directedEdges (positiveTriangle f) →
    0≤orient ((scaled M).c u) ((scaled M).c v) x
  mirror : ∀ (g : (original M).val.Face) (d : Fin (original M).val.m),
    (b,a)∈directedEdges (positiveTriangle g) → d∈g.val → d≠a → d≠b →
    sqDist ((scaled M).c d) (((scaled M).c a).1+((scaled M).c b).1-x.1,
      ((scaled M).c a).2+((scaled M).c b).2-x.2)≤1
  edge : (a,b)∈directedEdges (positiveTriangle f)

private theorem side_at_vertex (f : (original M).val.Face) {u v j : Fin (original M).val.m}
    (edge : (u,v)∈directedEdges (positiveTriangle f)) (mem : j∈f.val) :
    0≤orient ((scaled M).c u) ((scaled M).c v) ((scaled M).c j) := by
  by_cases ju : j=u
  · rw [ju];dsimp [orient,cross,vsub];ring_nf;exact le_rfl
  by_cases jv : j=v
  · rw [jv];dsimp [orient,cross,vsub];ring_nf;exact le_rfl
  exact (original_face_left M f edge mem ju jv).le

private theorem face_support {a b : Fin (original M).val.m} {x : Point} (H : Balanced (scaled M) w)
    (left : LoadedStep (scaled M) w ((scaled M).c a) x)
    (right : LoadedStep (scaled M) w ((scaled M).c b) x)
    (side : 0≤orient ((scaled M).c a) ((scaled M).c b) x)
    (inner : sqNorm x<(scaled M).Q^2) (f : (original M).val.Face)
    (forward : (a,b)∈directedEdges (positiveTriangle f))
    (matchW : x=(scaled M).w f) (tie : sqDist ((scaled M).c a) x=sqDist ((scaled M).c b) x)
    {u v : Fin (original M).val.m} (edge : (u,v)∈directedEdges (positiveTriangle f)) :
    0≤orient ((scaled M).c u) ((scaled M).c v) x := by
  let s:=scaled M
  obtain ⟨g,j,idj,hj,atG⟩:=inside_leg M H left inner
  have load : ∃ z : Vertex g,0<faceWeight w g z:=⟨j,hj⟩
  by_cases same : g=f
  · subst g;rw [matchW];exact witness_side M H f load edge
  have ag : a∈g.val:=idj ▸ j.property
  have bg:=second_label M H g load atG right inner
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners (original M).val.normalizedCover f forward
  have alternatives:=(directed_or_swap_iff _ _ (positiveTriangle_valid (original M).val.normalizedCover g) a b).mpr
    ⟨ab,positiveTriangle_vertices g ▸ ag,positiveTriangle_vertices g ▸ bg⟩
  rcases alternatives with impossible|rev
  · exact (same (directed_edge_unique (original M).val.normalizedCover g f _ impossible forward)).elim
  have opp : 0≤orient (s.c b) (s.c a) x:=by rw [atG];exact witness_side M H g load rev
  have anti : orient (s.c b) (s.c a) x= -orient (s.c a) (s.c b) x:=by dsimp [orient,cross,vsub];ring
  have zero : orient (s.c a) (s.c b) x=0:=by linarith only [side,opp,anti]
  have length:=sqDist_pos ((distinct_sites M).ne ab.symm)
  obtain ⟨t,ht⟩:=circle_coefficient length tie
  have area : orient (s.c a) (s.c b) (center (s.c a) (s.c b) t)=t*sqDist (s.c b) (s.c a):=by
    dsimp [orient,center,DiskCovering.Geometry.Circle.FixedChordLune.midpoint,DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint,quarterTurn,vadd,vsub,vsmul,cross,sqDist];ring
  rw [ht,area] at zero
  have t0 : t=0:=(mul_eq_zero.mp zero).resolve_right length.ne'
  have mean (p q A B : Point) :
      2*orient p q (center A B 0)=orient p q A+orient p q B:=by
    dsimp [orient,center,DiskCovering.Geometry.Circle.FixedChordLune.midpoint,DiskCovering.Geometry.Circle.CircleCenterBranch.midpoint,quarterTurn,vadd,vsub,vsmul,cross];ring
  rw [ht,t0]
  linarith only [mean (s.c u) (s.c v) (s.c a) (s.c b),side_at_vertex M f edge af,side_at_vertex M f edge bf]

theorem identified {a b : Fin (original M).val.m} {x : Point} (H : Balanced (scaled M) w)
    (left : LoadedStep (scaled M) w ((scaled M).c a) x)
    (right : LoadedStep (scaled M) w ((scaled M).c b) x)
    (side : 0≤orient ((scaled M).c a) ((scaled M).c b) x)
    (inner : sqNorm x<(scaled M).Q^2) (f : (original M).val.Face) (forward : (a,b)∈directedEdges (positiveTriangle f)) : KernelSide M x a b f := by
  let s:=scaled M
  obtain ⟨d,hd,ha,hb,ab,bd,ad,_⟩:=directed_edge_owners (original M).val.normalizedCover f forward
  have pos:=original_face_left M f forward hd ad.symm bd.symm
  have symm (u v : Point) : sqDist u v=sqDist v u:=by dsimp [sqDist];ring
  obtain ⟨l,hl,la,lx⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.at_site M H left
  obtain ⟨r,hr,rb,rx⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.at_site M H right
  have a1 : sqDist x (s.c a)=1:=by rw [lx,←la];exact unit_of_positive H l hl
  have b1 : sqDist x (s.c b)=1:=by rw [rx,←rb];exact unit_of_positive H r hr
  have near : sqDist x (s.c a)≤sqDist x (s.c d):=by rw [lx,←la];exact tip_nearest M l d
  have eq (j : Vertex f) : sqDist (s.w f) (s.c a)=sqDist (s.w f) (s.c j.val):=
    le_antisymm (tip_nearest M (.inl ⟨f,⟨a,ha⟩⟩) j.val) (tip_nearest M (.inl ⟨f,j⟩) a)
  have cap : sqDist (s.w f) (s.c a)≤1:=sub_nonpos.mp (rods M (.inl ⟨f,⟨a,ha⟩⟩))
  have matchW : x=s.w f:=same_side_center (sqDist_pos ((distinct_sites M).ne ab.symm))
    ((symm _ _).trans a1) ((symm _ _).trans b1)
    ((symm _ _).trans ((eq ⟨b,hb⟩).trans (symm _ _))) ((symm _ _).trans ((eq ⟨d,hd⟩).trans (symm _ _)))
    ((symm _ _).le.trans cap) ((symm _ _).le.trans (near.trans (symm _ _).le)) pos side
  have one (j : Vertex f) : sqDist x (s.c j.val)=1:=by rw [matchW,←eq j,←matchW,a1]
  have eqab : sqDist (s.c a) x=sqDist (s.c b) x:=(symm _ _).trans (a1.trans (b1.symm.trans (symm _ _)))
  refine ⟨matchW,one,side,face_support M H left right side inner f forward matchW eqab,?_,forward⟩
  intro g d back mem da db
  obtain ⟨_,_,gb,ga,_⟩:=directed_edge_owners (original M).val.normalizedCover g back
  have tied {j k : Fin (original M).val.m} (hj : j∈g.val) (hk : k∈g.val) :
      sqDist (s.c j) (s.w g)=sqDist (s.c k) (s.w g):=by
    rw [symm (s.c j),symm (s.c k)]
    exact le_antisymm (tip_nearest M (.inl ⟨g,⟨j,hj⟩⟩) k) (tip_nearest M (.inl ⟨g,⟨k,hk⟩⟩) j)
  have upper : sqDist (s.c a) (s.w g)≤(1:ℝ)^2:=by rw [symm,one_pow];exact sub_nonpos.mp (rods M (.inl ⟨g,⟨a,ga⟩⟩))
  have cw : orient (s.c a) x (s.c b)≤0:=by
    have swap : orient (s.c a) x (s.c b)= -orient (s.c a) (s.c b) x:=by dsimp [orient,cross,vsub];ring
    rw [swap];exact neg_nonpos.mpr side
  have ccw : 0≤orient (s.c a) (s.c d) (s.c b):=by rw [←orient_cyclic];exact (original_face_left M g back mem db da).le
  have ax : sqDist (s.c a) x=(1:ℝ)^2:=by rw [symm,a1,one_pow]
  have bx : sqDist (s.c b) x=(1:ℝ)^2:=by rw [symm,b1,one_pow]
  simpa only [one_pow] using DiskCovering.N30.Lower.B15.four_point_cap (sqDist_pos ((distinct_sites M).ne ab.symm)) ax bx
    (tied ga gb) (tied ga mem) upper ccw cw

theorem bend {n : ℕ} {z : Fin (n+1)→Point} (order : SweepOrder z)
    (e f : Fin n) (next : e.succ=f.castSucc) (elt : e≤f) :
    0≤orient (z e.castSucc) (z f.succ) (z e.succ) := by
  have clockwise:=order.clockwise e f elt
  change cross (vsub (z e.succ) (z e.castSucc)) (vsub (z f.succ) (z f.castSucc))≤0 at clockwise
  rw [←next] at clockwise
  have idn (a b c : Point) : orient a c b= -cross (vsub b a) (vsub c b):=by dsimp [orient,cross,vsub];ring
  rw [idn]
  exact neg_nonneg.mpr clockwise

/-- Both kernel-side faces of an actual six-rod cap retain its two original
witness positions and the exact radius at every one of their three sites. -/
theorem six_kernel (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) :
    let D:=(original M).val
    let i:=D.boundary.next C.first
    ∃ P : Bridge D i (path D i (C.inside+1)), DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c P.middle ∧
      insideSites D P=∅ ∧ ∃ f∈outsideFaces D P,∃ g∈outsideFaces D P,
        f≠g ∧ KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (leftOwner M C) P.middle f ∧
        KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4) P.middle (rightOwner M C) g := by
  let D:=(original M).val
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six
  let e (i : Fin 6):=i.cast n
  have fcs:=facing_sites M hb S C
  have A : p 1=(scaled M).c (leftOwner M C):=fcs.first (e 0) rfl
  have B : p 5=(scaled M).c (rightOwner M C):=fcs.last (e 5) n
  have h:=six_bridge M hb S C six
  rw [←cap_length M C.first C.inside] at h
  obtain ⟨P,mid,_⟩:=h
  have k : C.inside=1 ∨ C.inside=2:=by
    have paid:=minimum_price M hb S C
    simp [Priced,six] at paid
    exact paid.imp And.left And.left
  have count : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  obtain ⟨⟨⟨f,hf,edgeF⟩,_⟩,⟨⟨g,hg,edgeG⟩,_⟩⟩:=cap_sides D (k:=C.inside+1) (by omega) (by omega) P
  have node : D.boundary.owner (path D (D.boundary.next C.first) (C.inside+1))=rightOwner M C:=
    congrArg D.boundary.owner (cap_length M C.first C.inside)
  rw [node] at edgeG
  change p 3=(scaled M).c P.middle at mid
  have ar : LoadedStep (scaled M) w ((scaled M).c (leftOwner M C)) (p 2):=by rw [←A];exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 1
  have cr : LoadedStep (scaled M) w ((scaled M).c P.middle) (p 2):=by rw [←mid];exact loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 2)
  have cl : LoadedStep (scaled M) w ((scaled M).c P.middle) (p 4):=by rw [←mid];exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 3
  have bl : LoadedStep (scaled M) w ((scaled M).c (rightOwner M C)) (p 4):=by rw [←B];exact loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 4)
  have first : 0≤orient ((scaled M).c (leftOwner M C)) ((scaled M).c P.middle) (p 2):=by
    rw [←A,←mid]
    exact bend C.order (e 1) (e 2) rfl (by change (1:ℕ)≤2;decide)
  have last : 0≤orient ((scaled M).c P.middle) ((scaled M).c (rightOwner M C)) (p 4):=by
    rw [←mid,←B]
    exact bend C.order (e 3) (e 4) rfl (by change (3:ℕ)≤4;decide)
  have inner (j : Fin 7) (lo : 0<j.val) (hi : j.val<6) : sqNorm (p j)<(scaled M).Q^2:=
    inner_point M hb S C (j.cast (congrArg (·+1) n)) lo (by change j.val<2*C.pairs;omega)
  have F:=identified M S.pins.balanced ar cr first (inner 2 (by decide) (by decide)) f edgeF
  have G:=identified M S.pins.balanced cl bl last (inner 4 (by decide) (by decide)) g edgeG
  have different : f≠g:=by
    intro same
    have eq : p 2=p 4:=F.witness.trans ((congrArg (scaled M).w same).trans G.witness.symm)
    have vals:=congrArg Fin.val (C.order.injective eq)
    change (2:ℕ)=4 at vals
    omega
  exact ⟨P,mid,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn _ _ (by omega) (by omega) P,f,hf,g,hg,different,F,G⟩

def HasKernelFaces (w : Leg (original M).val→ℝ) : Prop := ∀ (C : MinimumCell M w) (six : C.band=.six),
    let D:=(original M).val
    let i:=D.boundary.next C.first
    ∃ P : Bridge D i (path D i (C.inside+1)), DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c P.middle ∧
      insideSites D P=∅ ∧ ∃ f∈outsideFaces D P,∃ g∈outsideFaces D P,
        f≠g ∧ KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (leftOwner M C) P.middle f ∧
        KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4) P.middle (rightOwner M C) g

theorem six_faces (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ HasKernelFaces M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,six_kernel M hb hn S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerWindows Classification.OwnerRealizations Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.N30.Lower.B16.Individual (receiver prefixSum)
open scoped BigOperators Fin.NatCast

inductive Label (k:ℕ) where
  | pin (a:Pin)
  | owner (a:Pin)
  | shell (a:Fin k)
  | outer (a:Pin)
  | junction (a:Fin k)
  deriving DecidableEq, Repr

def residue (i:ℤ) : Pin := ⟨(i%16).toNat,by omega⟩
noncomputable def turnAt (x:Pin→ℝ) (i:ℤ) := x (residue i)+((i/16:ℤ):ℝ)

theorem residue_succ (i:ℤ) : residue (i+1)=residue i+1 := by
  apply Fin.ext
  change ((i+1)%16).toNat=((i%16).toNat+1)%16
  omega

theorem turn_step (x:Pin→ℝ) (i:ℤ) : turnAt x (i+1)-turnAt x i=gap x (residue i) := by
  unfold turnAt gap
  rw [residue_succ]
  by_cases h:residue i+1<residue i
  · have q:(i+1)/16=i/16+1 := by change ((i%16).toNat+1)%16<(i%16).toNat at h;omega
    rw [ite_eq_left h,q,Int.cast_add,Int.cast_one];ring
  · have q:(i+1)/16=i/16 := by change ¬((i%16).toNat+1)%16<(i%16).toNat at h;omega
    rw [ite_eq_right h,q];ring

def ends {k:ℕ} [NeZero k] (b:Pin) (w:List ℕ) : Label k→List (Label k)
  | .pin a => [.owner a,.owner (a+1)]
  | .owner _ | .shell _ => []
  | .outer a => [.owner (b+a),.owner (b+(a+1)),.shell (receiver w a.val:Fin k)]
  | .junction i => [.shell i,.shell (finRotate k i),.owner (b+(prefixSum w (i.val+1):Pin))]

structure Collar {k:ℕ} [NeZero k] (b:Pin) (w:List ℕ) where
  z : Label k→Point
  x : Pin→ℝ
  gaps : ∀i:ℤ,0≤turnAt x (i+1)-turnAt x i ∧ turnAt x (i+1)-turnAt x i≤(maxTurn:ℝ)
  pins : ∀i:ℤ,z (.pin (residue i))=boundaryPoint (turnAt x i)
  rods : ∀a,∀u∈ends b w a,sqDist (z a) (z u)≤upperRadius^2
  ties : ∀a,∀u∈ends b w a,∀v∈ends b w a,sqDist (z a) (z u)=sqDist (z a) (z v)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)
local notation "base" => Fin.cast hb (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P)
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full

def original : Label P.size→Point
  | .pin a => M.diagram.boundary.switch (a.cast hb.symm)
  | .owner a => M.diagram.center (M.diagram.boundary.owner (a.cast hb.symm))
  | .shell i => M.diagram.center (P.vertex i)
  | .outer a => M.diagram.witness (Classification.BoundaryFacePrices.face D (Individual.OriginalPlacement.ix M P a.val))
  | .junction i => M.diagram.witness (P.outsideFace i)

theorem next (a:Pin) : M.diagram.boundary.next (a.cast hb.symm)=(a+1).cast hb.symm := by
  apply Fin.ext
  simp only [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hb]

theorem face [NeZero P.size] (B:DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.Bounded M P T.full) (zero:ears D=0)
    (a:Label P.size) (witness:(∃t,a=.outer t) ∨ ∃i,a=.junction i) :
    ∃f:M.diagram.Face,original M P hb a=M.diagram.witness f ∧
    ∀v∈ends base W a,∃j∈f.val,original M P hb v=M.diagram.center j := by
  rcases witness with ⟨t,rfl⟩|⟨i,rfl⟩
  · let n:=Individual.OriginalPlacement.ix M P t.val
    obtain ⟨_,left,right,shell⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.coded_receiver M P T.full B zero t
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.decode_source M P T.full B] at shell
    have id:=Individual.OriginalPlacement.turn M hb P t
    have adv:M.diagram.boundary.next n=(base+(t+1)).cast hb.symm := by
      rw [show n=(base+t).cast hb.symm from id,next M hb,add_assoc]
    refine ⟨_,rfl,?_⟩
    intro v hv
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨_,left,congrArg (fun k=>M.diagram.center (M.diagram.boundary.owner k)) id.symm⟩
    · exact ⟨_,right,congrArg (fun k=>M.diagram.center (M.diagram.boundary.owner k)) adv.symm⟩
    · exact ⟨_,shell,rfl⟩
  · have label:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.coded_support M P T.full B i
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.decode_source M P T.full B] at label
    let n:=prefixSum W (i.val+1)
    have name : Individual.OriginalPlacement.ix M P n=(base+(n:Pin)).cast hb.symm := by
      rw [←Individual.OriginalPlacement.periodic M hb P n]
      exact Individual.OriginalPlacement.turn M hb P (n:Pin)
    refine ⟨P.outsideFace i,rfl,?_⟩
    intro v hv
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨_,by rw [P.outside_vertices];simp,rfl⟩
    · exact ⟨_,by rw [P.outside_vertices];simp,rfl⟩
    · exact ⟨P.support i,by rw [P.outside_vertices];simp,congrArg M.diagram.center ((congrArg M.diagram.boundary.owner name).symm.trans label.symm)⟩

theorem physical [NeZero P.size] (hm:M.diagram.m≤30) (zero:ears D=0) :
    ∃F:Collar (k:=P.size) base W,∀j,F.x j=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) j.val := by
  let x:Pin→ℝ:=fun j=>(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) j.val
  let z:=fun j:Label P.size=>(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint M.diagram.boundary) (original M P hb j)
  have H:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm T.ears_le_one
  have raw:=pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have distance (a b:Label P.size) : sqDist (z a) (z b)=sqDist (original M P hb a) (original M P hb b) :=
    (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist M.diagram.boundary) _ _
  have active (j:Pin) : sqDist (original M P hb (.pin j)) (original M P hb (.owner j))=
      sqDist (original M P hb (.pin j)) (original M P hb (.owner (j+1))) := by
    simp only [original,←next M hb]
    exact M.diagram.boundary.switch_equidistant _
  refine ⟨⟨z,x,?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro i
    have bounds:=gap_bounds D hb (by decide) (M.diagram.rho_lt.trans radius_lt_upperRadius) (residue i)
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.unit M hb] at bounds
    simpa only [turn_step,x,gap,Classification.PinRodWindow.delta] using bounds
  · intro i
    have periodic:Function.Periodic boundaryPoint 1:=boundaryPoint_period_one
    have eq:boundaryPoint (turnAt x i)=boundaryPoint (x (residue i)):=by
      simpa only [turnAt,mul_one] using periodic.int_mul (i/16) (x (residue i))
    rw [eq]
    exact (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch M.diagram.boundary) _
  · intro a u hu
    rw [distance]
    cases a with
    | pin i =>
      have bd: sqDist (original M P hb (.pin i)) (original M P hb (.owner i))≤upperRadius^2 :=
        (M.diagram.anchor_rods (i.cast hb.symm)).2.trans raw
      rcases (by simpa [ends] using hu : u=.owner i ∨ u=.owner (i+1)) with rfl|rfl
      · exact bd
      · exact (active i).symm.le.trans bd
    | owner j => simp [ends] at hu
    | shell j => simp [ends] at hu
    | outer j =>
      obtain ⟨f,h,c⟩:=face M P T hb H zero (.outer j) (Or.inl ⟨j,rfl⟩)
      obtain ⟨i,hi,identity⟩:=c u hu
      rw [h,identity];exact (M.diagram.witness_rods f hi).trans raw
    | junction j =>
      obtain ⟨f,h,c⟩:=face M P T hb H zero (.junction j) (Or.inr ⟨j,rfl⟩)
      obtain ⟨i,hi,identity⟩:=c u hu
      rw [h,identity];exact (M.diagram.witness_rods f hi).trans raw
  · intro a u hu v hv
    rw [distance,distance]
    cases a with
    | pin i =>
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | rfl | exact active i | exact (active i).symm
    | owner j => simp [ends] at hu
    | shell j => simp [ends] at hu
    | outer j =>
      obtain ⟨f,h,c⟩:=face M P T hb H zero (.outer j) (Or.inl ⟨j,rfl⟩)
      obtain ⟨i,hi,one⟩:=c u hu
      obtain ⟨j,hj,two⟩:=c v hv
      rw [h,one,two];exact M.diagram.witness_equal_distance f hi hj
    | junction j =>
      obtain ⟨f,h,c⟩:=face M P T hb H zero (.junction j) (Or.inr ⟨j,rfl⟩)
      obtain ⟨i,hi,one⟩:=c u hu
      obtain ⟨j,hj,two⟩:=c v hv
      rw [h,one,two];exact M.diagram.witness_equal_distance f hi hj

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor anchor_area)
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices Classification.ShortSeparator
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def faceCap : ℝ := 12990381057/10^10

private theorem face_cap : maximumArea≤faceCap:=by
  have sq : Real.sqrt 3≤17320508076/10^10:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  unfold maximumArea faceCap
  linarith only [sq]

include full in
/-- The owner and shell polygons each pay the same one-third deficit on
their own original triangulation. Flux is twice the oriented Euclidean area. -/
theorem areas (hm : M.diagram.m=30) (hb : M.diagram.B=17) (sz : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (loss : (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax M.diagram) :
    Classification.OwnerAreaBudget.flux M.diagram < 2*M.diagram.rho^2*(41*faceCap-1/3) ∧
    DiskCovering.N30.Lower.B16.Individual.RimFlux.flux M.diagram P < 2*M.diagram.rho^2*(15*faceCap-1/3) := by
  let D:=M.diagram
  let C:=OneDeep.Nine.core D
  have hmD : D.m = 30 := hm
  have hbD : D.B = 17 := hb
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  have mult : 0<2*D.rho^2:=by positivity
  have card : D.faces.card=41:=by have :=(diagram_faces D).2;omega
  have lossAll : (1/3:ℝ)<∑ f : D.Face,tax D.rho f:=loss.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun f _ _=>tax_nonneg D.normalizedCover pos f))
  have all:=Classification.OwnerAreaBudget.total_tax_eq D
  rw [card] at all
  have cardQ : (originalBlock M.root).card=13:=by
    have hfull : (originalBlock M.root).card = (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card := congrArg Finset.card full
    have :=owner_partition D;omega
  have cards:=S.faces
  have cardC : C.card=15:=by
    change (layer D (Q D) 3).card=15
    rw [core_card]
    change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center M.diagram.interiorSites).card = 15
    rw [←full];omega
  have coreloss : (∑ f∈C,tax D.rho f)=15*maximumArea-∑ f∈C,area f D.rho:=by
    simp [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,cardC]
  have layersEq : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock M.root)=C:=by
    ext f
    rw [full]
    exact (show f∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center D.interiorSites ↔ f.val⊆Q D from
      by simp [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces]; rfl).trans (OneDeep.Nine.mem_core D f).symm
  have inner : DiskCovering.N30.Lower.B16.Individual.RimFlux.flux D P=2*D.rho^2*∑ f∈C,area f D.rho:=by
    rw [DiskCovering.N30.Lower.B16.Individual.RimFlux.flux_eq,layersEq,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun f _=>Classification.OwnerAreaBudget.face_flux_eq D f)
  change (1/3:ℝ)<∑f∈C,tax D.rho f at loss
  rw [Classification.OwnerAreaBudget.flux_eq,inner]
  constructor <;> apply mul_lt_mul_of_pos_left _ mult <;>
    norm_num only [Nat.cast_ofNat] at all <;> linarith only [all,lossAll,loss,coreloss,face_cap]

/-- The raw word starts at one original boundary anchor, advances at every
shell, and marks exactly those jumps with a true OOO face across the chord. -/
structure Ring : Prop where
  ledger : RunLedger M P full
  extent : (∑ i,B16.OriginalRuns.steps M P full i)=17
  bounds : ∀ i,1≤B16.OriginalRuns.steps M P full i ∧ B16.OriginalRuns.steps M P full i≤4
  neighbors : ∀ i,B16.OriginalRuns.steps M P full i+B16.OriginalRuns.steps M P full (finRotate P.size i)≤6
  four : (Finset.univ.filter (fun i=>B16.OriginalRuns.steps M P full i=4)).card≤1
  four_ears : ∀ i,B16.OriginalRuns.steps M P full i=4 → ∀ a∈B16.OriginalRuns.marked M P full,a.1=i
  ear_count : (B16.OriginalRuns.marked M P full).card=Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram
  starts : ∀ k,B16.OriginalRuns.first M P (shellAt M P k)=
    path M.diagram (B16.OriginalRuns.origin M P) (B16.OriginalRuns.walked M P full k)
  slots : ∀ (i : Fin P.size) (j : Fin (width M P full i)),
    let d:=M.diagram
    let a:=path d (B16.OriginalRuns.first M P i) (B16.OriginalRuns.offset M P full i j.val)
    let f:=atom M P full i j
    (jump M P full i j=1 ∧ face d a=f) ∨ (jump M P full i j=2 ∧ Ear d f a)
  anchor_area : (anchorFloor:ℝ)≤(1/2)*∑ i,cross (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i))
  area_bounds : Classification.OwnerAreaBudget.flux M.diagram < 2*M.diagram.rho^2*(41*faceCap-1/3) ∧
    DiskCovering.N30.Lower.B16.Individual.RimFlux.flux M.diagram P < 2*M.diagram.rho^2*(15*faceCap-1/3)

theorem ring (hm : M.diagram.m=30) (hb : M.diagram.B=17) (sz : P.size=9) (S : Classification.OriginalShape.Shape M P)
    (loss : (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax M.diagram) : Ring M P full:=by
  let D:=M.diagram
  have span:=mixed_span_seventeen D hb hm.le (D.rho_lt.trans radius_lt_upperRadius)
  have L:=runs_of_span M P full span
  refine ⟨L,?_,?_,neighbor_steps M P full hb span hm.le,single_four M P full hb hm.le span,
    fun _ h _ m=>ear_at_four M P full hb hm.le span h m,
    B16.OriginalRuns.ear_count_of_span M P full span,
    B16.OriginalRuns.base_at_of_span M P full span,?_,anchor_area D (D.rho_lt.trans radius_lt_upperRadius),areas M P full hm hb sz S loss⟩
  · simp_rw [B16.OriginalRuns.sum_steps M P full]; exact L.total.trans hb
  · intro i
    have pos:=(DiskCovering.N30.Lower.B17.NineReceivers.physical M P hb sz full S.turn i).1
    let k : Fin (width M P full i):=⟨0,pos⟩
    have lo : 1≤jump M P full i k:=by unfold jump;split <;> decide
    have bound:=Finset.single_le_sum (fun j _=>Nat.zero_le (jump M P full i j)) (Finset.mem_univ k)
    refine ⟨?_,(B16.OriginalRuns.prefix_cap_of_span M P full ⟨by omega,by omega⟩ hm.le span i _ le_rfl).1⟩
    rw [B16.OriginalRuns.sum_steps M P full]
    exact lo.trans bound
  · intro i j
    have start:=B16.OriginalRuns.serial_at_of_span M P full span i j.val j.isLt.le
    change left M P full i j=path D (B16.OriginalRuns.first M P i) (B16.OriginalRuns.offset M P full i j.val) at start
    rcases jump_shape_of_span M P full span i j with ⟨u,_,f⟩|⟨u,_,f⟩
    · exact Or.inl ⟨u,start ▸ f⟩
    · exact Or.inr ⟨u,start ▸ f⟩

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep
end
