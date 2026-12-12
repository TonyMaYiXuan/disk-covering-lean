module

public import DiskCovering.N30.Lower.B17.Base16.Geometry007
public import DiskCovering.N30.Lower.B17.Base16.Geometry011
public import DiskCovering.N30.Lower.B17.Base16.Geometry020
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.ThreeEdge.DeepRim

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Circle (mirror sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel Classification.LocalBalance
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Wheel.WheelTriangleGeometry B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def world (p : Point) : Point := vsmul (optimalRadius M.count) p

theorem world_inverse (p : Point) : world M (vsmul (Q M) p)=p := by
  have hr : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  have cancel : optimalRadius M.count * Q M=1:=mul_inv_cancel₀ hr.ne'
  apply Prod.ext <;> dsimp [world,vsmul] <;> rw [←mul_assoc,cancel,one_mul]

theorem world_site (j : Fin (original M).val.m) : world M ((scaled M).c j)=originalCenter M j:=
  world_inverse M _
theorem world_tip (f : (original M).val.Face) : world M ((scaled M).w f)=originalWitness M f:=
  world_inverse M _
theorem world_pin (i : Fin (original M).val.B) : world M ((scaled M).q i)=originalPin M i:=
  world_inverse M _

theorem world_orient (a b c : Point) : orient (world M a) (world M b) (world M c)=
    (optimalRadius M.count)^2*orient a b c:=by
  dsimp [orient,cross,vsub,world,vsmul];ring

theorem world_power (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (j : Fin (2*C.pairs+1)) :
    sqNorm (world M (C.points j))+(j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)*(optimalRadius M.count)^2≤1 := by
  let r:=optimalRadius M.count
  have hr : 0<r:=by dsimp [r];linarith only [M.above_fifth]
  have inv : r * Q M=1:=mul_inv_cancel₀ hr.ne'
  have id : r^2*(Q M)^2=1:=by rw [←mul_pow,inv,one_pow]
  have h:=mul_le_mul_of_nonneg_left (DiskCovering.N30.Lower.B16.LongCells.SixPower.all_sites M hb S C j) (sq_nonneg r)
  change r^2*_≤r^2*(Q M)^2 at h
  rw [id,mul_add] at h
  change sqNorm (vsmul r (C.points j))+_≤1
  rw [sqNorm_scale]
  linarith only [h]

theorem world_wall (j : Fin (original M).val.m) :
    sqNorm (originalCenter M j)+(optimalRadius M.count)^2≤1 := by
  have h:=(Classification.LimitDiagram.minimum_wall M (Fin.cast (original M).property j)).1
  change sqNorm (originalCenter M j)≤_ at h
  linarith only [h]

theorem world_leg (H : Balanced (scaled M) w) {a b : Point} (l : LoadedStep (scaled M) w a b) :
    sqDist (world M a) (world M b)=(optimalRadius M.count)^2 := by
  have eq : sqDist a b=1:=by
    obtain ⟨j,h,s|s⟩:=l
    · rw [s.1,s.2,show ∀ a b : Point,sqDist a b=sqDist b a by intros;dsimp [sqDist];ring]
      exact unit_of_positive H j h
    · rw [s.1,s.2];exact unit_of_positive H j h
  rw [world,world,sqDist_scale,eq,mul_one]

theorem world_bend (C : MinimumCell M w) (e f : Fin (2*C.pairs)) (seq : e.succ=f.castSucc) (le : e≤f) :
    orient (world M (C.points e.castSucc)) (world M (C.points e.succ)) (world M (C.points f.succ))≤0 := by
  rw [world_orient]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  have h:=bend C.order e f seq le
  have swap (a b c : Point) : orient a b c= -orient a c b:=by dsimp [orient,cross,vsub];ring
  rw [swap];exact neg_nonpos.mpr h

structure WorldKernel (x : Point) (a b : Fin (original M).val.m) (f : (original M).val.Face) : Prop where
  center : world M x=originalWitness M f
  legs : ∀ j : Vertex f,sqDist (world M x) (originalCenter M j.val)=(optimalRadius M.count)^2
  supports : ∀ {u v : Fin (original M).val.m},(u,v)∈directedEdges (positiveTriangle f) →
    0≤orient (originalCenter M u) (originalCenter M v) (world M x)
  opposite : ∀ (g : (original M).val.Face) (d : Fin (original M).val.m),
    (b,a)∈directedEdges (positiveTriangle g) → d∈g.val → d≠a → d≠b →
    sqDist (originalCenter M d) ((originalCenter M a).1+(originalCenter M b).1-(world M x).1,
      (originalCenter M a).2+(originalCenter M b).2-(world M x).2)≤(optimalRadius M.count)^2

theorem world_kernel {x : Point} {a b : Fin (original M).val.m} {f : (original M).val.Face}
    (F : KernelSide M x a b f) : WorldKernel M x a b f := by
  let s:=scaled M
  let r:=optimalRadius M.count
  refine ⟨by rw [F.witness,world_tip],?_,?_,?_⟩
  · intro j
    rw [←world_site M j.val]
    change sqDist (vsmul r x) (vsmul r (s.c j.val))=r^2
    rw [sqDist_scale,F.radii,mul_one]
  · intro u v e
    rw [←world_site M u,←world_site M v,world_orient]
    exact mul_nonneg (sq_nonneg _) (F.support e)
  · intro g d ed hd da db
    have h:=F.mirror g d ed hd da db
    let p:Point:=((s.c a).1+(s.c b).1-x.1,(s.c a).2+(s.c b).2-x.2)
    have transport : ((originalCenter M a).1+(originalCenter M b).1-(world M x).1,
        (originalCenter M a).2+(originalCenter M b).2-(world M x).2)=world M p:=by
      rw [←world_site M a,←world_site M b]
      apply Prod.ext <;> dsimp [p,world,vsmul,s] <;> ring
    rw [transport,←world_site M d]
    change sqDist (vsmul r (s.c d)) (vsmul r p)≤r^2
    rw [sqDist_scale]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq (mul_one _)

def SourceRows (w : Leg (original M).val→ℝ) : Prop :=
  (∀ (C : MinimumCell M w) (j : Fin (2*C.pairs+1)),sqNorm (world M (C.points j))+
    (j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)*(optimalRadius M.count)^2≤1) ∧
  (∀ C : MinimumCell M w,∀ e : Fin (2*C.pairs),
    sqDist (world M (C.points e.castSucc)) (world M (C.points e.succ))=(optimalRadius M.count)^2) ∧
  (∀ (C : MinimumCell M w) (e f : Fin (2*C.pairs)),e.succ=f.castSucc → e≤f →
    orient (world M (C.points e.castSucc)) (world M (C.points e.succ)) (world M (C.points f.succ))≤0) ∧
  (∀ j : Fin (original M).val.m,sqNorm (originalCenter M j)+(optimalRadius M.count)^2≤1) ∧
  (∀ (x : Point) (a b : Fin (original M).val.m) (f : (original M).val.Face),
    KernelSide M x a b f → WorldKernel M x a b f)

theorem same_scale (hb : M.diagram.B=16) (hm : M.count≤30) (hn : M.diagram.m=30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ CommonRadii M w ∧ MixedSeven.Installed M w ∧ PairedTen.Installed M w ∧ SourceRows M w := by
  obtain ⟨w,S,A⟩:=common_radii M hb hm
  exact ⟨w,S,A,MixedSeven.actual M hb hn.le S,PairedTen.actual M hb hn S,world_power M hb S,
    fun C e=>world_leg M S.pins.balanced (C.legs e),world_bend M,world_wall M,fun _ _ _ _=>world_kernel M⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price)
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B16.LongCells.Eight (cut left right)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance Classification.OwnerWindows B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchIncidence Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortSeparator (path)
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

private theorem inner_leg {v : Point} {a : Fin (original M).val.m}
    (near : sqDist ((scaled M).c a) v≤1) (small : sqNorm v<((scaled M).Q-2)^2) :
    a∈(original M).val.interiorSites:=by
  let s:=scaled M
  have pos : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  have q : 2<s.Q:=by
    change 2<(optimalRadius M.count)⁻¹
    apply (lt_inv_comm₀ (by norm_num) pos).mpr
    have up:=radius_bound M
    norm_num [upperRadius,upperRadiusQ] at up ⊢
    linarith only [up]
  have smallLen : length v<s.Q-2:=lt_of_pow_lt_pow_left₀ 2 (by linarith only [q]) (by rwa [length_sq])
  have leg:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) (by simpa only [one_pow] using near)
  have tri:=length_vsub_triangle (s.c a) v (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have rad : length (s.c a)<s.Q-1:=by linarith only [leg,smallLen,tri]
  have stricter : sqNorm (s.c a)<(s.Q-1)^2:=by
    rw [← length_sq];exact pow_lt_pow_left₀ rad (length_nonneg _) (by decide)
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro ha
  obtain ⟨i,e⟩:=((original M).val.owner_iff a).mp ha
  exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.owner_wall M i).not_gt (e.symm ▸ stricter)

def corePair {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {a : Fin D.B} {k : ℕ}
    (G : Classification.ThreeEdge.Cut D a (path D a k)) : Prop :=
  ∃ f g : D.Face,g≠f ∧ f.val⊆D.interiorSites ∧ G.p∈f.val ∧ G.s∈f.val ∧
    g.val⊆D.interiorSites ∧ G.p∈g.val ∧ G.s∈g.val

def rawCut (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight) :
    let D:=(original M).val
    Classification.ThreeEdge.Cut D (D.boundary.next C.first) (path D (D.boundary.next C.first) (C.inside+1)):=by
  let D:=(original M).val
  let x:=K.site 1
  let y:=K.site 2
  have left : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next C.first)) x:=by
    have h:=K.edges 0
    change VoronoiAdjacent D.center (K.site 0) x at h
    rwa [K.first] at h
  have right : VoronoiAdjacent D.center y (D.boundary.owner (path D (D.boundary.next C.first) (C.inside+1))):=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cap_length M]
    have h:=K.edges 2
    change VoronoiAdjacent D.center y (K.site 3) at h
    rwa [K.last] at h
  exact ⟨⟨x,y,left,K.edges 1,right⟩,K.middle.1,K.middle.2⟩

/-- Both third vertices on the same original central edge are nonowners. -/
theorem original_pair (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight) :
    corePair (original M).val (rawCut M C eight K):=by
  let D:=(original M).val
  let s:=scaled M
  let X:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight
  let x:=K.site 1
  let y:=K.site 2
  let f:=K.face 1
  have k : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.KernelSide M (X 4) x y f:=K.kernel 1
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight
  let idx:=(4 : Fin 9).cast (congrArg (·+1) n)
  have power:=DiskCovering.N30.Lower.B16.LongCells.SixPower.all_sites M hb S C idx
  have four : 2*C.pairs-idx.val=4:=by change 2*C.pairs-4=4;omega
  rw [four] at power
  change sqNorm (X 4)+(4:ℝ)*4≤s.Q^2 at power
  have q : s.Q<5:=by
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ (by linarith only [M.above_fifth]) (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  have small : sqNorm (X 4)<(s.Q-2)^2:=by nlinarith only [q,power]
  have fi : f.val⊆D.interiorSites:=by
    intro a ha
    apply inner_leg M _ small
    calc sqDist (s.c a) (X 4)=sqDist (X 4) (s.c a):=by dsimp [sqDist];ring
         _≤1:=(k.radii ⟨a,ha⟩).le
  obtain ⟨_,_,xf,yf,ne,_⟩:=directed_edge_owners D.normalizedCover f k.edge
  obtain ⟨g,ng,xg,yg⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover
    (Finset.mem_sdiff.mp K.middle.1).2 f xf yf ne
  have reverse:=((directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) x y).mpr
    ⟨ne,positiveTriangle_vertices g ▸ xg,positiveTriangle_vertices g ▸ yg⟩).resolve_left
      (fun same=>ng (directed_edge_unique D.normalizedCover g f _ same k.edge))
  have atx : X 3=s.c x:=K.sits 1
  have aty : X 5=s.c y:=K.sits 2
  have gi : g.val⊆D.interiorSites:=by
    intro a ha
    by_cases ax : a=x
    · exact ax.symm ▸ K.middle.1
    by_cases ay : a=y
    · exact ay.symm ▸ K.middle.2
    apply inner_leg M _ (result M hb S C eight)
    change sqDist (s.c a) ((X 3).1+(X 5).1-(X 4).1,(X 3).2+(X 5).2-(X 4).2)≤1
    rw [atx,aty]
    exact k.mirror g a reverse ha ax ay
  exact ⟨f,g,ng,fi,xf,yf,gi,xg,yg⟩

theorem supported (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (eight : C.band=.eight) :
    let D:=(original M).val
    ∃ G : Classification.ThreeEdge.Cut D (D.boundary.next C.first) (path D (D.boundary.next C.first) (C.inside+1)),
      corePair D G := by
  obtain ⟨K⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.actual M hb S C eight
  exact ⟨rawCut M C eight K,original_pair M hb S C eight K⟩

def capShell {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {a : Fin D.B} {k : ℕ}
    (G : Classification.ThreeEdge.Cut D a (path D a k)) : Prop :=
  (Classification.ThreeEdge.insideSites D G).Nonempty ∧ (Classification.ThreeEdge.insideSites D G).card≤2 ∧
    (Classification.ThreeEdge.capFaces D G∩shellTriangles D).Nonempty

theorem shell_cap (hm : M.diagram.m=30) (hb : M.diagram.B=16) {a : Fin M.diagram.B} {k : ℕ}
    (size : k=4 ∨ k=5) (G : Classification.ThreeEdge.Cut M.diagram a (path M.diagram a k))
    (pair : corePair M.diagram G) : capShell M.diagram G:=by
  let D:=M.diagram
  obtain ⟨P,A⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  obtain ⟨f,g,ne,fi,pf,sf,gi,pg,sg⟩:=pair
  have internal (t : Fin P.size) : ({G.s,G.p}:Finset _)≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
    intro eq
    let F:=pairFaces D.center (originalBlock M.root) (P.vertex t) (P.vertex (finRotate P.size t))
    have count : F.card=1:=pair_card_one_of_rim D.normalizedCover (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P t)
    have mem (u : D.Face) (sub : u.val⊆D.interiorSites) (p : G.p∈u.val) (s : G.s∈u.val) : u∈F:=by
      have incl : ({P.vertex t,P.vertex (finRotate P.size t)}:Finset _)⊆u.val:=by
        rw [←eq];exact Finset.insert_subset_iff.mpr ⟨s,Finset.singleton_subset_iff.mpr p⟩
      exact mem_pairFaces.mpr ⟨A.full.symm ▸ sub,incl (by simp),incl (by simp)⟩
    exact ne (Finset.card_le_one.mp count.le g (mem g gi pg sg) f (mem f fi pf sf))
  obtain ⟨i,hit⟩:=Classification.ThreeEdge.hits_rim M P A.full G internal
  have hB : D.B=16:=hb
  have small:=Classification.ThreeEdge.two_site_capacity D G hm.le (Or.inl hb) (D.rho_lt.trans radius_lt_upperRadius)
    (by omega) (by omega)
  have none:=Classification.ThreeEdge.deep_free D G small
  let u:=P.insideFace i
  have on : P.vertex i∈u.val:=(Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i).1
  have cap:=Classification.ThreeEdge.inside_star D G hit u on
  have core : u.val⊆D.interiorSites:=by
    change u.val⊆interiorSites M.diagram.center
    rw [←A.full];exact P.inside_subset i
  have ends (z : Fin D.m) (h : z=G.p ∨ z=G.s) : z∈shellSites D.center:=by
    rcases h with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨G.p_inside,_,(D.owner_iff _).mpr ⟨a,rfl⟩,G.left.symm⟩
    · exact Finset.mem_filter.mpr ⟨G.s_inside,_,(D.owner_iff _).mpr ⟨_,rfl⟩,G.right⟩
  refine ⟨⟨_,hit⟩,small,u,Finset.mem_inter.mpr ⟨cap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩⟩
  intro z hz
  by_contra outside
  have dots : z∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨core hz,outside⟩
  have notEnds:=fun h=>outside (ends z h)
  exact Finset.disjoint_left.mp none (Finset.mem_filter.mpr
    ⟨core hz,fun eq=>notEnds (Or.inl eq),fun eq=>notEnds (Or.inr eq),u,cap,hz⟩) dots

def Forced (w : Leg (original M).val→ℝ) : Prop :=
  ∀ (C : MinimumCell M w),C.band=.eight →
    let D:=(original M).val
    ∃ G : Classification.ThreeEdge.Cut D (D.boundary.next C.first) (path D (D.boundary.next C.first) (C.inside+1)),
      corePair D G ∧ capShell D G

/-- Every actual eight-rod gap cuts off a pure shell face on its own short
side, with precisely one or two nonendpoint sites inside that same cut. -/
theorem forced (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) : Forced M w:=by
  intro C eight
  obtain ⟨G,pg⟩:=supported M hb S C eight
  refine ⟨G,pg,?_⟩
  have pay:=minimum_price M hb S C
  have width : C.inside+1=4 ∨ C.inside+1=5:=by
    simp only [Priced,eight,reduceCtorEq,false_and,false_or,true_and] at pay
    rcases pay with h|h <;> omega
  have transport {D : RadialStrictVoronoiCover M.count radius} (same : D=M.diagram) :
      ∀ a : Fin D.B,∀ G : Classification.ThreeEdge.Cut D a (path D a (C.inside+1)),corePair D G → capShell D G:=by
    subst D
    exact fun _ cut cc=>shell_cap M hm hb width cut cc
  exact transport M.trace_initial _ G pg

theorem no_eight (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (free : shellTriangles M.diagram=∅) (C : MinimumCell M w) : C.band≠.eight:=by
  intro eight
  obtain ⟨G,_,_,_,f,hf⟩:=forced M hm hb S C eight
  have hit:=(Finset.mem_inter.mp hf).2
  have zero : shellTriangles (original M).val=∅:=by rw [show (original M).val=M.diagram from M.trace_initial,free]
  exact Finset.notMem_empty _ (zero ▸ hit)

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Forced M w ∧ (shellTriangles M.diagram=∅→∀ C : MinimumCell M w,C.band≠.eight):=by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,forced M hm hb S,no_eight M hm hb S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.Geometry.Basic (cross dot sqNorm)

noncomputable section

private theorem chord_charge {s c : ℝ} {a : Point} (ss : 0≤s) (sc : s^2+c^2=1)
    (cp : 0<c) (u : sqNorm a=1) (y : s≤a.2) :
    |a.1|≤c ∧ (1-a.2)*(1+s)≤|a.1| * c:=by
  change a.1^2+a.2^2=1 at u
  have ay:=pow_le_pow_left₀ ss y 2
  have ax : |a.1|≤c:=le_of_sq_le_sq (by rw [sq_abs];linarith only [u,ay,sc]) cp.le
  have up : a.2≤1:=le_of_sq_le_sq (by nlinarith only [u,sq_nonneg a.1]) (by norm_num)
  refine ⟨ax,?_⟩
  have pay:=mul_le_mul_of_nonneg_left ax (abs_nonneg a.1)
  rw [←sq,sq_abs] at pay
  nlinarith only [pay,u,mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr y)]

theorem ordered_x {a b : Point} (ua : sqNorm a=1) (ub : sqNorm b=1)
    (pa : 0<a.2) (pb : 0<b.2) (ab : cross a b≤0) : a.1≤b.1:=by
  change a.1^2+a.2^2=1 at ua
  change b.1^2+b.2^2=1 at ub
  have den : 0<1+dot a b:=by
    dsimp only [dot]
    nlinarith only [sq_pos_of_pos (add_pos pa pb),sq_nonneg (a.1+b.1),ua,ub]
  have id : (b.1-a.1)*(1+dot a b)=(a.2+b.2)*(-cross a b):=by
    dsimp only [dot,cross]
    linear_combination a.1*ub-b.1*ua
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [id];exact mul_nonneg (add_pos pa pb).le (neg_nonneg.mpr ab)) den)

structure Split (d : Fin 6→Point) : Prop where
  neg : (d 2).1<0
  pos : 0<(d 3).1
  riseL : (d 0).2≤(d 1).2 ∧ (d 1).2≤(d 2).2
  riseR : (d 5).2≤(d 4).2 ∧ (d 4).2≤(d 3).2

/-- Horizontal closure and the six unit-circle chords force three rods on
each side of the vertical. The two end triples retain their original order. -/
theorem split {s c Q : ℝ} (d : Fin 6→Point) (ss : 0<s) (cap : s<1/3)
    (sc : s^2+c^2=1) (cp : 0<c) (q5 : Q≤5) (u : ∀i,sqNorm (d i)=1)
    (y : ∀i,s≤(d i).2) (ord : ∀ i j,i≤j → cross (d i) (d j)≤0)
    (hx : (d 0).1+(d 1).1+(d 2).1+(d 3).1+(d 4).1+(d 5).1=0)
    (hy : (d 0).2+(d 1).2+(d 2).2+(d 3).2+(d 4).2+(d 5).2=2*Q*s) : Split d:=by
  have mono (i j : Fin 6) (ij : i≤j) : (d i).1≤(d j).1:=
    ordered_x (u i) (u j) (ss.trans_le (y i)) (ss.trans_le (y j)) (ord i j ij)
  have ch (i):=chord_charge ss.le sc cp (u i) (y i)
  let total:=|(d 0).1|+|(d 1).1|+|(d 2).1|+|(d 3).1|+|(d 4).1|+|(d 5).1|
  have force : 4*c<total:=by
    by_contra! small
    have hh:=mul_le_mul_of_nonneg_right small cp.le
    have low : (6-2*Q*s)*(1+s)≤total*c:=by
      rw [←hy]
      dsimp only [total]
      linarith only [(ch 0).2,(ch 1).2,(ch 2).2,(ch 3).2,(ch 4).2,(ch 5).2]
    have budget:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q5 ss.le) (show 0≤2*(1+s) by linarith)
    nlinarith only [low,hh,sc,budget,mul_pos (by linarith only [cap] : 0<2-6*s) (by linarith only [ss] : 0<1+s)]
  have ne : (d 2).1<0:=by
    by_contra! positive
    dsimp only [total] at force
    rw [abs_of_nonneg positive,abs_of_nonneg (positive.trans (mono 2 3 (by decide))),
      abs_of_nonneg (positive.trans (mono 2 4 (by decide))),abs_of_nonneg (positive.trans (mono 2 5 (by decide)))] at force
    linarith only [force,hx,(ch 0).1,(ch 1).1,neg_abs_le (d 0).1,neg_abs_le (d 1).1]
  have po : 0<(d 3).1:=by
    by_contra! negative
    dsimp only [total] at force
    rw [abs_of_nonpos negative,abs_of_nonpos ((mono 0 3 (by decide)).trans negative),
      abs_of_nonpos ((mono 1 3 (by decide)).trans negative),abs_of_nonpos ((mono 2 3 (by decide)).trans negative)] at force
    linarith only [force,hx,(ch 4).1,(ch 5).1,le_abs_self (d 4).1,le_abs_self (d 5).1]
  have rise (i j : Fin 6) (h : ((d j).1)^2≤((d i).1)^2) : (d i).2≤(d j).2:=by
    have ui : (d i).1^2+(d i).2^2=1:=u i
    have uj : (d j).1^2+(d j).2^2=1:=u j
    exact le_of_sq_le_sq (by linarith only [ui,uj,h]) (ss.le.trans (y j))
  have l {i j : Fin 6} (ij : i≤j) (end' : j≤2) : (d i).2≤(d j).2:=by
    apply rise
    simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr ((mono j 2 end').trans ne.le))
      (neg_le_neg (mono i j ij)) 2
  have r {i j : Fin 6} (ij : i≤j) (start : 3 ≤ i) : (d j).2≤(d i).2:=
    rise j i (pow_le_pow_left₀ (po.le.trans (mono 3 i start)) (mono i j ij) 2)
  exact ⟨ne,po,⟨l (by decide) (by decide),l (by decide) (by decide)⟩,
    r (by decide) (by decide),r (by decide) (by decide)⟩

/-- Scalar support price for the two physical cross displacements. The same
sum of the two end heights occurs in both coordinate directions. -/
theorem price {s c Q J E H V : ℝ} (ss : 276/1000≤s) (smax : s≤32/100)
    (sc : s^2+c^2=1) (cp : 0<c) (q5 : Q≤5) (jt : 2*s≤J) (ju : J≤10/3*s)
    (endx : 2*c-67/100*(J-2*s)≤E)
    (hor : E+33/25*(2-2*Q*s+2*J)≤H)
    (vert : 2*Q*s+J-64/25*(c*J-s*E)≤V) : 566/100<H+V:=by
  let t:=J-2*s
  have s0 : 0≤s:=by linarith only [ss]
  have t0 : 0≤t:=sub_nonneg.mpr jt
  have tm : t≤43/100:=by dsimp [t];linarith only [ju,smax]
  have jb : 0≤J:=by linarith only [jt,s0]
  have cmax : c≤962/1000:=by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [sc,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤276/1000) ss 2]
  have q:=mul_le_mul_of_nonneg_right q5 s0
  have atE:=mul_le_mul_of_nonneg_left endx (by linarith only [s0] : 0≤1+64/25*s)
  have atC:=mul_le_mul_of_nonneg_right cmax jb
  have rate : -(42/1000)≤364/100-64/25*(962/1000:ℝ)-67/100*(1+64/25*s):=by
    linarith only [smax]
  have lost:=mul_le_mul_of_nonneg_right rate t0
  have paid : 2*c+(128/25)*s*c+264/100-(16/5)*s+
      2*s*(364/100-64/25*(962/1000:ℝ))-(42/1000)*(43/100)≤H+V:=by
    dsimp only [t] at tm lost
    nlinarith only [hor,vert,q,atE,atC,lost,tm]
  have pass (a b c0 : ℝ) (lo : a≤s) (hi : s≤b) (b0 : 0≤b) (a0 : 0≤a)
      (c0pos : 0≤c0) (test : b^2+c0^2≤1)
      (slope : 0≤(128/25)*c0-16/5+2*(364/100-64/25*(962/1000:ℝ)))
      (cut : 566/100<2*c0+(128/25)*a*c0+264/100-(16/5)*a+
        2*a*(364/100-64/25*(962/1000:ℝ))-(42/1000)*(43/100)) : 566/100<H+V:=by
    have cb : c0≤c:=le_of_sq_le_sq (by nlinarith only [test,sc,pow_le_pow_left₀ s0 hi 2]) cp.le
    nlinarith only [paid,cb,mul_le_mul_of_nonneg_left cb s0,cut,
      mul_nonneg slope (sub_nonneg.mpr lo)]
  by_cases z : s≤28/100
  · exact pass (276/1000) (28/100) (96/100) ss z (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  by_cases y : s≤29/100
  · exact pass (28/100) (29/100) (957/1000) (le_of_not_ge z) y (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  by_cases x : s≤30/100
  · exact pass (29/100) (30/100) (953/1000) (le_of_not_ge y) x (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact pass (30/100) (32/100) (947/1000) (le_of_not_ge x) smax (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
open Root (upperRadius)
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal
open scoped BigOperators
noncomputable section

variable {w : Word} {t : ℝ} (T : Realized w t)

def point (v : Site) : Point :=
  if h : v.val<17 then T.pin ⟨v.val,h⟩
  else if h : v.val<34 then T.center (.inl ⟨v.val-17,by omega⟩)
  else if h : v.val<43 then T.center (.inr ⟨v.val-34,by omega⟩)
  else if h : v.val<69 then T.witness ⟨v.val-43,by omega⟩ else (0,0)

theorem pin_at (j : Fin 17) : point T (q j)=T.pin j:=by simp [point,q,j.isLt]
theorem center_at (a : Mark) : point T (c a)=T.center a:=by
  rcases a with i|i
  · have hi:=i.isLt
    simp [point,c,show ¬17+i.val<17 by omega,show 17+i.val<34 by omega]
  · have hi:=i.isLt
    simp [point,c,show ¬34+i.val<17 by omega,show ¬34+i.val<34 by omega,show 34+i.val<43 by omega]
theorem witness_at (i : Fin 26) : point T (witness i.val)=T.witness i:=by
  have hi:=i.isLt
  simp [point,witness,B15.Annulus.site,Nat.mod_eq_of_lt (show 43+i.val<73 by omega),
    show ¬43+i.val<17 by omega,show ¬43+i.val<34 by omega,show ¬43+i.val<43 by omega,show 43+i.val<69 by omega]

theorem paid_leg (e : Edge) (he : e∈legs w) : sqDist (point T e.1) (point T e.2)≤t^2:=by
  rcases List.mem_append.mp he with pin|inside
  · obtain ⟨j,_,eq⟩:=List.mem_flatMap.mp pin
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using eq :
      e=(q j,c (owner j.val)) ∨ e=(q j,c (owner (j.val+1)))) with rfl|rfl
    · simpa only [pin_at,center_at] using (T.pins j).1
    · simpa only [pin_at,center_at] using (T.pins j).2
  · obtain ⟨⟨tri,k⟩,mem,leg⟩:=List.mem_flatMap.mp inside
    obtain ⟨fit,tri_eq⟩:=List.mem_zipIdx' mem
    let i : Fin 26:=⟨k,T.count ▸ fit⟩
    have actual : (faces w).get (i.cast T.count.symm)=tri:=tri_eq.symm
    have bound (a : Mark) (h : a∈[tri.1,tri.2.1,tri.2.2]) :
        sqDist (point T (witness k)) (point T (c a))≤t^2:=by
      change sqDist (point T (witness i.val)) (point T (c a))≤t^2
      rw [witness_at,center_at]
      exact T.rods i a (actual.symm ▸ h)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at leg
    rcases leg with rfl|rfl|rfl <;> apply bound <;> simp

theorem areas :
    (anchorFloor:ℝ)≤B15.Annulus.area pins (point T) ∧
    B15.Annulus.area owners (point T)≤(outerCap:ℝ)*t^2 ∧
    B15.Annulus.area shells (point T)≤(rimCap:ℝ)*t^2:=by
  simp only [B15.Annulus.area,pins,owners,shells,List.map_map,Function.comp_def,pin_at,center_at]
  have ha:=T.anchor
  have ho:=T.owners
  have hs:=T.shells
  simp only [Fin.sum_univ_def] at ha ho hs
  norm_num [outerCap,rimCap,tri,faceCap] at ho hs ⊢
  exact ⟨by linarith only [ha],by linarith only [ho],by linarith only [hs]⟩

theorem diag_sum (r : Row) (h : r.diagonal.length=17) :
    (r.diags.map fun a=>a.energy (point T)).sum=4*(r.diagonal.sum:ℝ):=by
  let aux : B15.Annulus.Row:=⟨[],[],[],r.diagonal,0,0,0,[]⟩
  apply B15.Annulus.anchor_sum aux (point T)
  intro z hz
  have range : z.2<17:=by
    have bound:=List.snd_lt_add_of_mem_zipIdx hz
    change z.2<0+r.diagonal.length at bound
    omega
  let j : Fin 17:=⟨z.2,range⟩
  have atSlot : B15.Annulus.site z.2=q j:=Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [atSlot,pin_at];exact T.unit _

theorem paid_rods (r : Row) {t : ℝ} (pos : 0≤t) (cap : t≤upperRadius)
    (T : Realized (word r.digits) t) :
    (r.rods.map fun e=>(e.weight:ℝ)*e.cost (point T)).sum≤
      (r.rods.map fun e=>(e.weight:ℝ)).sum*upperRadius^2:=by
  have hU : t^2≤upperRadius^2:=pow_le_pow_left₀ pos cap 2
  have paid (e : Incidence 73) (he : e∈r.rods) : 0≤e.weight ∧ e.cost (point T)≤upperRadius^2:=by
    obtain ⟨⟨⟨a,b⟩,k⟩,mem,rfl⟩:=List.mem_map.mp he
    have ab:=paid_leg T (a,b) (List.of_mem_zip mem).1
    constructor
    · positivity
    · convert ab.trans hU using 1
      simp only [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,B15.Annulus.diff,Energy.Graph.IntegerGram.linear,sqDist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      push_cast;ring
  exact B15.Annulus.weighted_le r.rods (point T) _ paid

theorem row_sound (r : Row) (ok : checkRow r=true) {t : ℝ} (pos : 0≤t) (cap : t≤upperRadius)
    (T : Realized (word r.digits) t) : False:=by
  obtain ⟨raw,gram⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,_,_,_,dlen,_,budget⟩:=of_decide_eq_true raw
  have hU : t^2≤upperRadius^2:=pow_le_pow_left₀ pos cap 2
  have psd:=physical_nonneg r.system (2^(2*r.bits)) r.cols gram (point T)
  simp only [Row.system,List.map_append,List.sum_append,B15.Annulus.area_sum,diag_sum T r dlen] at psd
  have hr:=paid_rods r pos cap T
  have all:=areas T
  have O : B15.Annulus.area owners (point T)≤(outerCap:ℝ)*upperRadius^2:=
    all.2.1.trans (mul_le_mul_of_nonneg_left hU (by norm_num [outerCap,tri]))
  have S : B15.Annulus.area shells (point T)≤(rimCap:ℝ)*upperRadius^2:=
    all.2.2.trans (mul_le_mul_of_nonneg_left hU (by norm_num [rimCap,tri]))
  have big:=mul_le_mul_of_nonneg_left O (show (0:ℝ)≤r.outside by positivity)
  have small:=mul_le_mul_of_nonneg_left S (show (0:ℝ)≤r.inside by positivity)
  have floor:=mul_le_mul_of_nonneg_left all.1 (show (0:ℝ)≤r.denominator by positivity)
  have cash : upperRadius^2*((r.rods.map fun e=>(e.weight:ℝ)).sum/4+(outerCap:ℝ)*r.outside+
      (rimCap:ℝ)*r.inside)+(r.diagonal.sum:ℝ)<(r.denominator:ℝ)*(anchorFloor:ℝ):=by
    have h_sum1 : (((r.rods.map fun e=>(e.weight:ℚ)).sum:ℚ):ℝ)=(r.rods.map fun e=>(e.weight:ℝ)).sum:=by
      simp only [Rat.cast_list_sum,List.map_map,Function.comp_def,Rat.cast_intCast]
    have hlt := (Rat.cast_lt (K:=ℝ)).mpr budget
    simp only [Row.budget,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,
      Rat.cast_intCast,Rat.cast_natCast,h_sum1] at hlt
    exact hlt
  simp only [Int.cast_neg,Int.cast_natCast] at psd
  nlinarith only [psd,hr,cash,big,small,floor]

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
end
