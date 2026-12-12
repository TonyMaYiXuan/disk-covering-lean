module

public import DiskCovering.N30.Lower.B15.Annulus.Rows
public import DiskCovering.N30.Lower.B17.Base16.Geometry018
public import DiskCovering.N30.Lower.B17.Base16.Geometry019
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumStress
open Classification.FaceStressModel Classification.MinimumWeights B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i j : Fin D.B}
variable (P : Bridge D i (path D i 3)) (T : Bridge D j (path D j 3))

structure Incident (f : D.Face) : Prop where
  middle : P.middle∈f.val
  outer : ∃ t∈steps D i 4,D.boundary.owner t∈f.val

abbrev five (f g : D.Face) : Finset D.Face:=insert f (insert g (capFaces D P))

private theorem off_cap {f : D.Face} (q : Incident D P f) (apart : Disjoint (steps D i 4) (steps D j 4)) :
    f∉capFaces D T := by
  intro h
  obtain ⟨t,ht,mem⟩:=q.outer
  exact Finset.disjoint_left.mp apart ht (owner_on_closed_arc D T h mem)

private theorem different {f g : D.Face} (F : Incident D P f) (G : Incident D T g)
    (md : P.middle≠T.middle) (apart : Disjoint (steps D i 4) (steps D j 4)) : f≠g := by
  intro same
  obtain ⟨a,ha,af⟩:=F.outer
  obtain ⟨b,hb,bg⟩:=G.outer
  have ab : D.boundary.owner a≠D.boundary.owner b:=fun eq=>Finset.disjoint_left.mp apart ha
    ((D.boundary.owner_injective eq).symm ▸ hb)
  have am := nonowner_ne D P.inside a
  have bm := nonowner_ne D P.inside b
  have eq:=face_vertices_of_three D.normalizedCover f ab am.symm bm.symm af (same.symm ▸ bg) F.middle
  have wrong : T.middle∈f.val:=same.symm ▸ G.middle
  rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at wrong
  exact wrong.elim (nonowner_ne D T.inside a) (fun h=>h.elim (nonowner_ne D T.inside b) md.symm)

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure Six (C : MinimumCell M w) (six : C.band=.six)
    (B : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3))
    (f g : (original M).val.Face) : Prop where
  middle : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c B.middle
  vacant : insideSites (original M).val B=∅
  outsideL : f∈outsideFaces (original M).val B
  outsideR : g∈outsideFaces (original M).val B
  different : f≠g
  left : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (leftOwner M C) B.middle f
  right : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4) B.middle (rightOwner M C) g
  fmark : Incident (original M).val B f
  gmark : Incident (original M).val B g
  reflected : ∀ r,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B r →
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Mirrors M B r (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4)

theorem of_original (hb : (original M).val.B=16) (C : MinimumCell M w) (six : C.band=.six) (two : C.inside=2)
    {B : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3)}
    {f g : (original M).val.Face}
    (mid : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c B.middle) (vac : insideSites (original M).val B=∅)
    (fo : f∈outsideFaces (original M).val B) (go : g∈outsideFaces (original M).val B) (fg : f≠g)
    (A : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2) (leftOwner M C) B.middle f)
    (Z : KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4) B.middle (rightOwner M C) g) :
    Six M C six B f g := by
  let D:=(original M).val
  let start:=D.boundary.next C.first
  have step {u : ℕ} (small : u<4) : path D start u∈steps D start 4:=
    Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr small,rfl⟩
  have r : D.boundary.owner (path D start 3)=rightOwner M C:=by
    change _=D.boundary.owner (afterPin M C.first (C.inside+2))
    rw [two];exact congrArg D.boundary.owner (cap_length M C.first 2)
  obtain ⟨_,_,af,mf,_⟩:=directed_edge_owners D.normalizedCover f A.edge
  obtain ⟨_,_,mg,bg,_⟩:=directed_edge_owners D.normalizedCover g Z.edge
  exact ⟨mid,vac,fo,go,fg,A,Z,⟨mf,path D start 0,step (by decide),af⟩,
    ⟨mg,path D start 3,step (by decide),r.symm ▸ bg⟩,fun _ chart=>
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.mirror_bills M B chart hb A (r.symm ▸ Z)⟩

theorem originals (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) (two : C.inside=2) : ∃ B f g,Six M C six B f g := by
  let D:=(original M).val
  let start:=D.boundary.next C.first
  have raw:=six_kernel M hb hn S C six
  dsimp only at raw
  rw [two] at raw
  obtain ⟨B,mid,vac,f,fo,g,go,fg,A,Z⟩:=raw
  exact ⟨B,f,g,of_original M (by rw [show (original M).val=M.diagram from M.trace_initial,hb]) C six two mid vac fo go fg A Z⟩

theorem five_eq {C : MinimumCell M w} {six : C.band=.six} {B f g s}
    (F : Six M C six B f g) (chart : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B s) (hb : (original M).val.B=16) :
    (five (original M).val B f g).card=5 := by
  have gm : g∉capFaces (original M).val B:=(Finset.mem_sdiff.mp F.outsideR).2
  have fm : f∉insert g (capFaces (original M).val B):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨F.different,(Finset.mem_sdiff.mp F.outsideL).2⟩
  rw [five,Finset.card_insert_of_notMem fm,Finset.card_insert_of_notMem gm,cap_count M hb chart]

def Result (C E : MinimumCell M w) (c : C.band=.six) (e : E.band=.six) : Prop :=
  let D:=(original M).val
  ∃ P f g,Six M C c P f g ∧ ∃ T u v,Six M E e T u v ∧
    ∃ r s,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D P r ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D T s ∧ (r=0 ∨ s=0) ∧
      Disjoint (five D P f g) (five D T u v) ∧ (five D P f g∪five D T u v).card=10 ∧
      (Finset.univ\(five D P f g∪five D T u v)).card=32

theorem actual (hb : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C E : MinimumCell M w) (ne : C.first≠E.first) (c : C.band=.six) (e : E.band=.six)
    (c2 : C.inside=2) (e2 : E.inside=2) : Result M C E c e := by
  let D:=(original M).val
  have hD : D=M.diagram:=M.trace_initial
  have h16 : D.B=16:=hD.symm ▸ hb
  have h30 : D.m=30:=hD.symm ▸ hn
  obtain ⟨P,f,g,F⟩:=originals M hb hn.le S C c c2
  obtain ⟨T,u,v,G⟩:=originals M hb hn.le S E e e2
  obtain ⟨r,s,A,B,plain,capSep,_⟩:=paired_caps M hb hn (asGap M C) (asGap M E) ne c2 e2 P T
  have middle : P.middle≠T.middle:=fun eq=>middle_apart M hb S C E ne c e c2 e2
    (F.middle.trans ((congrArg (scaled M).c eq).trans G.middle.symm))
  have apart:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.MixedSeven.groups M (asGap M C) (asGap M E) ne
  simp only [asGap,c2,e2] at apart
  have split : Disjoint (five D P f g) (five D T u v):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [five,Finset.mem_insert] at hx hy
    rcases hx with xf|xg|inP
    · subst x
      exact hy.elim (different D P T F.fmark G.fmark middle apart) (fun h=>
        h.elim (different D P T F.fmark G.gmark middle apart) (off_cap D P T F.fmark apart))
    · subst x
      exact hy.elim (different D P T F.gmark G.fmark middle apart) (fun h=>
        h.elim (different D P T F.gmark G.gmark middle apart) (off_cap D P T F.gmark apart))
    · rcases hy with xu|xv|inT
      · exact off_cap D T P G.fmark apart.symm (xu ▸ inP)
      · exact off_cap D T P G.gmark apart.symm (xv ▸ inP)
      · exact Finset.disjoint_left.mp capSep inP inT
  have ten : (five D P f g∪five D T u v).card=10:=by
    rw [Finset.card_union_of_disjoint split,five_eq M F A h16,five_eq M G B h16]
  have total:=(diagram_faces D).2
  have card : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  refine ⟨P,f,g,F,T,u,v,G,r,s,A,B,plain,split,ten,?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,card,ten]
  omega

def Installed (w : Leg (original M).val→ℝ) := ∀ C E : MinimumCell M w,C.first≠E.first →
  ∀ (c : C.band=.six) (e : E.band=.six),C.inside=2 → E.inside=2 → Result M C E c e

theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m=30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Installed M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,actual M hb hn S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells.Eight (left)
open Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqNorm vadd vsmul vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance Classification.OwnerWindows B15.PositiveCells
open scoped BigOperators Classical
noncomputable section

def rotate (θ : ℝ) (x : Point) : Point :=
  (Real.cos θ*x.1+Real.sin θ*x.2,-Real.sin θ*x.1+Real.cos θ*x.2)
def chordFrame (Q θ : ℝ) (p x : Point) := rotate θ (endFrame Q 1 p x)

theorem frame_norm {Q θ : ℝ} {p : Point} (pq : 0<Q) (unit : sqNorm p=Q^2) (v : Point) :
    sqNorm (chordFrame Q θ p v)=sqNorm v := by
  let F:=endFrame Q 1 p
  have dist:=frame_distance pq (by norm_num : (1:ℝ)^2=1) unit v (0,0)
  have norm : sqNorm (F v)=sqNorm v:=by simpa [F,sqNorm,sqDist,endFrame,dot,cross] using dist
  change sqNorm (rotate θ (F v))=_
  dsimp only [rotate,sqNorm,Prod.fst,Prod.snd] at norm ⊢
  linear_combination ((F v).1^2+(F v).2^2)*(Real.cos_sq_add_sin_sq θ)+norm

theorem frame_cross {Q θ : ℝ} {p : Point} (pq : 0<Q) (unit : sqNorm p=Q^2) (v u : Point) :
    cross (chordFrame Q θ p v) (chordFrame Q θ p u)=cross v u := by
  let F:=endFrame Q 1 p
  rw [←frame_turn pq unit v u]
  change cross (rotate θ (F v)) (rotate θ (F u))=cross (F v) (F u)
  dsimp only [rotate,cross,Prod.fst,Prod.snd]
  linear_combination ((F v).1*(F u).2-(F v).2*(F u).1)*Real.cos_sq_add_sin_sq θ

theorem difference (Q θ : ℝ) (p x y : Point) :
    chordFrame Q θ p (vsub x y)=vsub (chordFrame Q θ p x) (chordFrame Q θ p y):=by
  rw [chordFrame,frame_sub]
  apply Prod.ext <;> dsimp [chordFrame,rotate,vsub] <;> ring

theorem cone (Q θ : ℝ) (p : Point) {u v e : Point} (h : InRodCone u v e) :
    InRodCone (chordFrame Q θ p u) (chordFrame Q θ p v) (chordFrame Q θ p e):=by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  refine ⟨a,b,ha,hb,?_⟩
  apply Prod.ext <;> dsimp [chordFrame,rotate,endFrame,cross,dot,vadd,vsmul] <;> ring

private theorem in_window {θ t : ℝ} (pos : 0<θ) (a : θ≤t) (b : t≤Real.pi-θ) : Real.sin θ≤Real.sin t:=by
  by_cases h : t≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pos,Real.pi_pos]) h a
  · rw [←Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pos,Real.pi_pos]) (by linarith) (by linarith)

private theorem cone_floor {u v e : Point} {s : ℝ} (sn : 0≤s) (unitU : sqNorm u=1) (unitV : sqNorm v=1)
    (unitE : sqNorm e=1) (su : s≤u.2) (sv : s≤v.2) (h : InRodCone u v e) : s≤e.2 := by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  have norm (z : Point) (hz : sqNorm z=1) : length z=1:=by nlinarith only [length_sq z,length_nonneg z,hz]
  have dotCap:=dot_le_length_mul u v
  rw [norm _ unitU,norm _ unitV,one_mul] at dotCap
  have eq : sqNorm (vadd (vsmul a u) (vsmul b v))=a^2*sqNorm u+b^2*sqNorm v+2*a*b*dot u v:=by
    dsimp [vadd,vsmul,sqNorm,dot];ring
  rw [unitE,unitU,unitV] at eq
  have coeff : 1≤a+b:=by
    by_contra! bad
    nlinarith only [eq,mul_le_mul_of_nonneg_left dotCap (by positivity : 0≤2*a*b),
      mul_pos (sub_pos.mpr bad) (by linarith only [ha,hb] : 0<1+(a+b))]
  change s≤a*u.2+b*v.2
  linarith only [mul_le_mul_of_nonneg_left su ha,mul_le_mul_of_nonneg_left sv hb,
    mul_le_mul_of_nonneg_right coeff sn]

private theorem horizontal {a b : Point} (au : sqNorm a=1) (bu : sqNorm b=1)
    (ay : 0<a.2) (by' : 0<b.2) (turn : cross a b≤0) : a.1≤b.1:=by
  have plus : 0<1+dot a b:=by
    dsimp only [sqNorm,dot] at au bu ⊢
    nlinarith only [au,bu,sq_pos_of_pos (add_pos ay by'),sq_nonneg (a.1+b.1)]
  have idn : (a.1-b.1)*(1+dot a b)=cross a b*(a.2+b.2):=by
    dsimp only [dot,cross]
    dsimp only [sqNorm] at au bu
    linear_combination b.1*au-a.1*bu
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ plus
  rw [idn];exact mul_nonpos_of_nonpos_of_nonneg turn (add_pos ay by').le

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

def conjugate (C : MinimumCell M w) (eight : C.band=.eight) : Point:=
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight
  ((p 3).1+(p 5).1-(p 4).1,(p 3).2+(p 5).2-(p 4).2)

/-- The physical window and all its component sums are measured in the chord
bisector frame fixed by the two original ends of this minimum cell. -/
theorem result (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (eight : C.band=.eight) :
    sqNorm (conjugate M C eight)<((scaled M).Q-2)^2 := by
  let s:=scaled M
  let Q:=s.Q
  let i:=C.first
  let k:=C.inside
  let j:=afterPin M i (k+2)
  let θ:=sweep M i (k+2)
  let X:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight
  let F:=chordFrame Q θ (s.q i)
  let e:=fun t : Fin 8=>F (rodDelta X t)
  let U:=vsub (s.c (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.leftOwner M C)) (s.q i)
  let V:=vsub (s.q j) (s.c (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.rightOwner M C))
  let H:=S.pins.balanced
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have two : 2≤(original M).val.B:=by omega
  have hQ : 0<Q:=zero_lt_one.trans (admissible M).1
  have small : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  have rangeL : 4≤Q:=by
    have upper:=radius_bound M
    change 4≤(optimalRadius M.count)⁻¹
    apply (le_inv_comm₀ (by norm_num) small).mpr
    norm_num [upperRadius,upperRadiusQ] at upper ⊢
    linarith only [upper]
  have rangeR : Q<5:=by
    change (optimalRadius M.count)⁻¹<5
    apply (inv_lt_comm₀ small (by norm_num)).mpr
    simpa only [one_div] using M.above_fifth
  have tpos : 0<θ:=DiskCovering.N30.Lower.B16.LongCells.LimitPins.sweep_pos M i (k+2) C.room (by omega)
  have short : θ<Real.pi/2:=(S.gap i _ C.room C.gap).1
  have sin:=Real.sin_pos_of_pos_of_lt_pi tpos (by linarith only [short,Real.pi_pos])
  have cos:=Real.cos_pos_of_mem_Ioo ⟨by linarith only [tpos,Real.pi_pos],short⟩
  have lp:=(Finset.mem_filter.mp C.isolatedL).2
  have rp:=(Finset.mem_filter.mp C.isolatedR).2
  have oriented : 0≤cross V U:=turn_of_isolated_ends M H i _ C.room two lp rp short C.loadL C.loadR C.gap
  obtain ⟨_,_,hL,hR,ne⟩:=swept_data M i k C.room
  obtain ⟨a,b,ap,atop,bp,btop,rawU,rawV,_,_⟩:=paid_ends_of_unique M H i j C.loadL C.loadR
    (sweptArcs M i (k+2)) hL hR ne two lp rp
  have pu : sqNorm (s.q i)=Q^2:=(admissible M).2.1 i
  have angles:=sweep_frame_any M i (k+2)
  change dot (s.q i) (s.q j)=Q^2*Real.cos (2*θ) ∧ cross (s.q i) (s.q j)=Q^2*Real.sin (2*θ) at angles
  let G:=endFrame Q 1 (s.q i)
  have ip : G (s.q i)=(Q,0):=by
    apply Prod.ext
    · change dot (s.q i) (s.q i)/Q=Q
      apply (div_eq_iff hQ.ne').mpr
      simpa only [dot,sqNorm,pow_two] using pu
    · change 1*cross (s.q i) (s.q i)/Q=0
      simp only [cross];ring
  have jp : G (s.q j)=(Q*Real.cos (2*θ),Q*Real.sin (2*θ)):=by
    apply Prod.ext
    · change dot (s.q i) (s.q j)/Q=_
      rw [angles.1];field_simp [hQ.ne']
    · change 1*cross (s.q i) (s.q j)/Q=_
      rw [angles.2];field_simp [hQ.ne']
  have A : G U=(-Real.cos a,Real.sin a):=by
    change endFrame Q 1 (s.q i) (vsub _ _)=_
    have rawU' : endFrame Q 1 (s.q i) (s.c (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.leftOwner M C))=_:=rawU
    rw [frame_sub,rawU']
    change vsub _ (G (s.q i))=_
    rw [ip]
    apply Prod.ext <;> dsimp [vsub] <;> ring
  have B : G V=(Real.cos (2*θ+b),Real.sin (2*θ+b)):=second_axis hQ ((admissible M).2.1 j) angles.1 angles.2 rawV
  have trig : 0≤Real.sin (2*θ+b+a):=by
    rw [←frame_turn hQ pu V U] at oriented
    change 0≤cross (G V) (G U) at oriented
    rw [A,B] at oriented
    rw [Real.sin_add]
    dsimp only [cross,Prod.fst,Prod.snd] at oriented
    linarith only [oriented]
  have window : 2*θ+a+b≤Real.pi:=by
    by_contra! bad
    let t:=(2*θ+b+a)/2
    have ht : t<Real.pi:=by dsimp [t];linarith only [short,atop,btop]
    have ct:=Real.cos_neg_of_pi_div_two_lt_of_lt (show Real.pi/2<t by dsimp [t];linarith only [bad]) (by linarith only [ht,Real.pi_pos])
    have st:=Real.sin_pos_of_pos_of_lt_pi (show 0<t by dsimp [t];linarith only [tpos,ap,bp]) ht
    rw [show 2*θ+b+a=2*t by dsimp [t];ring,Real.sin_two_mul] at trig
    nlinarith only [trig,mul_neg_of_pos_of_neg st ct]
  have u : F U=(-Real.cos (θ+a),Real.sin (θ+a)):=by
    change rotate θ (G U)=_
    rw [A,Real.cos_add,Real.sin_add];apply Prod.ext <;> dsimp [rotate] <;> ring
  have v : F V=(Real.cos (θ+b),Real.sin (θ+b)):=by
    change rotate θ (G V)=_
    rw [B]
    have subtract : θ+b=(2*θ+b)-θ:=by ring
    rw [subtract,Real.cos_sub,Real.sin_sub]
    apply Prod.ext <;> dsimp [rotate] <;> ring
  have eu (t : Fin 8) : sqNorm (e t)=1:=by
    rw [show sqNorm (e t)=sqNorm (rodDelta X t) from frame_norm hQ pu _]
    obtain ⟨l,hl,h|h⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.step M C eight t
    · change sqDist (X t.succ) (X t.castSucc)=1
      dsimp only [X];rw [h.1,h.2];exact unit_of_positive H l hl
    · change sqDist (X t.succ) (X t.castSucc)=1
      dsimp only [X];rw [h.1,h.2,sqDist_swap]
      exact unit_of_positive H l hl
  have floor (t : Fin 8) : Real.sin θ≤(e t).2:=by
    have h:=cone Q θ (s.q i) (C.cone (t.cast n))
    change InRodCone (F U) (F V) (e t) at h
    rw [u,v] at h
    apply cone_floor sin.le _ _ (eu t) _ _ h
    · simpa only [sqNorm,neg_sq] using Real.cos_sq_add_sin_sq (θ+a)
    · exact Real.cos_sq_add_sin_sq _
    · exact in_window tpos (by linarith only [ap]) (by linarith only [window,bp])
    · exact in_window tpos (by linarith only [bp]) (by linarith only [window,ap])
  have mono : Monotone (fun t=>(e t).1):=by
    intro a b ab
    apply horizontal (eu a) (eu b) (sin.trans_le (floor a)) (sin.trans_le (floor b))
    change cross (F (rodDelta X a)) (F (rodDelta X b))≤0
    rw [frame_cross hQ pu]
    exact C.order.clockwise (a.cast n) (b.cast n) ab
  have xbound (t : Fin 8) : -(Real.cos θ)≤(e t).1 ∧ (e t).1≤Real.cos θ:=by
    have h:=eu t
    have y:=pow_le_pow_left₀ sin.le (floor t) 2
    exact abs_le.mp (abs_le_of_sq_le_sq (by dsimp only [sqNorm] at h;nlinarith only [h,y,Real.cos_sq_add_sin_sq θ]) cos.le)
  have start : X 0=s.q i:=C.ends.1
  have stop : X 8=s.q j:=by
    have ix : (8 : Fin 9).cast (congrArg (·+1) n)=Fin.last (2*C.pairs):=Fin.ext n
    change C.points _=_
    rw [ix];exact C.ends.2
  have f0 : F (X 0)=(Q*Real.cos θ,-Q*Real.sin θ):=by
    change rotate θ (G (X 0))=_
    rw [start,ip];apply Prod.ext <;> dsimp [rotate] <;> ring
  have f8 : F (X 8)=(Q*Real.cos θ,Q*Real.sin θ):=by
    change rotate θ (G (X 8))=_
    rw [stop,jp,Real.cos_two_mul,Real.sin_two_mul]
    apply Prod.ext <;> dsimp [rotate]
    · linear_combination 2*Q*Real.cos θ*(Real.cos_sq_add_sin_sq θ)
    · linear_combination 0*(Real.cos_sq_add_sin_sq θ)
  have delta (t : Fin 8) : e t=vsub (F (X t.succ)) (F (X t.castSucc)):=difference _ _ _ _ _
  let x:=fun t=>(e t).1
  let y:=fun t=>(e t).2
  have zx : (∑ t : Fin 8,x t)=0:=by
    simp only [x,delta,vsub]
    rw [telescope (fun t=>(F (X t)).1)]
    change (F (X 8)).1-(F (X 0)).1=_
    rw [f0,f8,sub_self]
  have zy : (∑ t : Fin 8,y t)=2*Q*Real.sin θ:=by
    simp only [y,delta,vsub]
    rw [telescope (fun t=>(F (X t)).2)]
    change (F (X 8)).2-(F (X 0)).2=_
    rw [f0,f8];dsimp only [Prod.snd];ring
  have paid:=radial rangeL rangeR sin cos (Real.cos_sq_add_sin_sq θ) x y mono (xbound 0).1 (xbound 7).2 zx zy floor eu
  let v0:=conjugate M C eight
  have add : F v0=((F (X 3)).1+(F (X 5)).1-(F (X 4)).1,(F (X 3)).2+(F (X 5)).2-(F (X 4)).2):=by
    change chordFrame Q θ (s.q i) ((X 3).1+(X 5).1-(X 4).1,(X 3).2+(X 5).2-(X 4).2)=_
    apply Prod.ext <;> dsimp [F,chordFrame,rotate,endFrame,cross,dot] <;> ring
  have four (v : Fin 9→ℝ) : (∑ t : Fin 4,(v (left t).succ-v (left t).castSucc))=v 3+v 5-v 4-v 0:=by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change v 1-v 0+(v 2-v 1+(v 3-v 2+(v 5-v 4+0)))=_
    ring
  have form : (F v0).1=Q*Real.cos θ+∑ t : Fin 4,x (left t) ∧ (F v0).2= -Q*Real.sin θ+∑ t : Fin 4,y (left t):=by
    rw [add]
    simp only [x,y,delta,vsub]
    rw [four (fun i=>(F (X i)).1),four (fun i=>(F (X i)).2),f0]
    dsimp only [Prod.fst,Prod.snd]
    constructor <;> ring
  rw [←frame_norm (θ:=θ) hQ pu v0]
  change (F v0).1^2+(F v0).2^2<_
  rwa [form.1,form.2]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped Classical
noncomputable section

private theorem third_owner {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} {k : ℕ}
    (two : k=2) (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) (P : Bridge D i (path D i k))
    (f : D.Face) (hf : f∈capFaces D P) {x} (mem : x∈f.val) (middle : x≠P.middle)
    (left : x≠D.boundary.owner i) (right : x≠D.boundary.owner (path D i k)) :
    x=D.boundary.owner (D.boundary.next i):=by
  subst k
  rcases DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.only_middle D V (by decide : 0<2) (by decide) P f hf x mem with eq|own
  · exact (middle eq).elim
  obtain ⟨j,rfl⟩:=(D.owner_iff x).mp own
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp (owner_on_closed_arc D P hf mem)
  have range : a<3:=Finset.mem_range.mp ha
  interval_cases a
  · exact (left rfl).elim
  · exact congrArg D.boundary.owner (path_step D i 0)
  · exact (right rfl).elim

def reflectedTip (a c q : Point) : Point:=(a.1+c.1-q.1,a.2+c.2-q.2)

private theorem diameter {a b z : Point} (ha : sqDist z a≤1) (hb : sqDist z b≤1) : sqDist a b≤4:=by
  dsimp only [sqDist] at ha hb ⊢
  nlinarith only [ha,hb,sq_nonneg (a.1+b.1-2*z.1),sq_nonneg (a.2+b.2-2*z.2)]

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure FourPorts (C : MinimumCell M w) (six : C.band=.six) : Prop where
  covered :
    let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
    let s:=scaled M
    let i:=(original M).val.boundary.next C.first
    let j:=(original M).val.boundary.next i
    let z:=s.c ((original M).val.boundary.owner j)
    sqDist z (s.q i)≤1 ∧ sqDist z (s.q j)≤1 ∧
      sqDist z (reflectedTip (p 1) (p 3) (p 2))≤1 ∧ sqDist z (reflectedTip (p 3) (p 5) (p 4))≤1
  cross_bound :
    let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
    let s:=scaled M
    let i:=(original M).val.boundary.next C.first
    let j:=(original M).val.boundary.next i
    sqDist (s.q i) (reflectedTip (p 3) (p 5) (p 4))+
      sqDist (s.q j) (reflectedTip (p 1) (p 3) (p 2))≤8

theorem ports (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) (six : C.band=.six) (one : C.inside=1) : FourPorts M C six:=by
  let D:=(original M).val
  let s:=scaled M
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  let i:=D.boundary.next C.first
  let j:=D.boundary.next i
  let z:=D.boundary.owner j
  have orig : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  obtain ⟨P,mid,_,F,_,G,_,_,left,right⟩:=six_kernel M hb hn S C six
  obtain ⟨P',mid',_,no⟩:=no_triangle M hb hn S C six
  have idm : P'.middle=P.middle:=(distinct_sites M) (mid'.symm.trans mid)
  rw [idm] at no
  obtain ⟨⟨_,f,hf,rev⟩,⟨_,g,hg,back⟩⟩:=cap_sides D (k:=C.inside+1) (by omega) (by omega) P
  have b : D.boundary.owner (path D i (C.inside+1))=rightOwner M C:=congrArg D.boundary.owner (cap_length M C.first C.inside)
  rw [b] at back
  obtain ⟨x,hx,fc,fa,_,ax,cx,_⟩:=directed_edge_owners D.normalizedCover f rev
  obtain ⟨y,hy,gb,gc,_,cy,by',_⟩:=directed_edge_owners D.normalizedCover g back
  have xz : x=z:=third_owner D (by omega) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn) P f hf hx cx.symm ax.symm
    (fun eq=>no f fa fc (by rwa [eq,b] at hx))
  have yz : y=z:=third_owner D (by omega) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn) P g hg hy cy.symm
    (fun eq=>no g (by change D.boundary.owner ((original M).val.boundary.next C.first)∈g.val;rwa [←eq]) gc gb) (by rw [b];exact by'.symm)
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six
  let e (u : Fin 6):=u.cast n
  have A : p 1=s.c (leftOwner M C):=(facing_sites M hb S C).first (e 0) rfl
  have B : p 5=s.c (rightOwner M C):=(facing_sites M hb S C).last (e 5) n
  have unit1 : sqDist (s.c z) (s.q i)≤1:=by rw [sqDist_swap];exact sub_nonpos.mp (rods M (.inr (i,true)))
  have unit2 : sqDist (s.c z) (s.q j)≤1:=by rw [sqDist_swap];exact sub_nonpos.mp (rods M (.inr (j,false)))
  have v1 : sqDist (s.c z) (reflectedTip (p 1) (p 3) (p 2))≤1:=by
    rw [←xz,A];dsimp only [p];rw [mid]
    exact left.mirror f x rev hx ax.symm cx.symm
  have v2 : sqDist (s.c z) (reflectedTip (p 3) (p 5) (p 4))≤1:=by
    rw [←yz,B];dsimp only [p];rw [mid]
    exact right.mirror g y back hy cy.symm by'.symm
  exact ⟨⟨unit1,unit2,v1,v2⟩,by linarith only [diameter unit1 v2,diameter unit2 v1]⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.ShortCaps DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center) (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "D" => M.diagram

/-- The source patch contains the root ear and kernel, the three consecutive
boundary faces of the nonroot fan and its two original flanking rim faces. -/
def faces (i : Fin P.size) (n : width M P full i=3) : Finset M.diagram.Face :=
  insert (face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z))
    (insert (atom M P full Z.root Z.seam)
      (Finset.univ.image (fun j : Fin 3=>atom M P full i (j.cast n.symm))) ∪
      {P.outsideFace (previous P i),P.outsideFace i})

structure Patch (i : Fin P.size) (n : width M P full i=3) : Prop where
  count : (faces M P full Z i n).card=7
  soo : ∀ j : Fin 3,(atom M P full i (j.cast n.symm)).val=
    {P.vertex i,O D (path D (first M P i) j.val),O D (path D (first M P i) (j.val+1))}
  before : (P.outsideFace (previous P i)).val={P.vertex (previous P i),P.vertex i,O D (first M P i)}
  after : (P.outsideFace i).val={P.vertex i,P.vertex (finRotate P.size i),O D (path D (first M P i) 3)}

theorem physical (few : ears D≤1) (i : Fin P.size) (away : i≠Z.root) (n : width M P full i=3)
    («prefix» : ∀ k≤width M P full i,offset M P full i k=k) : Patch M P full Z i n := by
  let ports:=fun j : Fin 3=>atom M P full i (j.cast n.symm)
  let kernel:=atom M P full Z.root Z.seam
  let ear:=face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)
  let pre:=previous P i
  let fan:=insert kernel (Finset.univ.image ports)
  let rim : Finset M.diagram.Face:={P.outsideFace pre,P.outsideFace i}
  let L:=runs M P full few
  have inj : Function.Injective ports := by
    intro j k eq
    have both : entry M P full ⟨i,j.cast n.symm⟩=entry M P full ⟨i,k.cast n.symm⟩:=Subtype.ext eq
    exact Fin.ext (congrArg (fun a : Port M P full=>a.2.val) (L.actual.1 both))
  have notin : kernel∉Finset.univ.image ports := by
    intro mem
    obtain ⟨j,_,same⟩:=Finset.mem_image.mp mem
    have both : entry M P full ⟨i,j.cast n.symm⟩=entry M P full ⟨Z.root,Z.seam⟩:=Subtype.ext same
    exact away (congrArg Sigma.fst (L.actual.1 both))
  have four : fan.card=4 := by
    dsimp only [fan]; rw [Finset.card_insert_of_notMem notin, Finset.card_image_of_injective _ inj]
    simp
  have one (f : M.diagram.Face) (h : f∈fan) : (f.val∩Q D).card=1 := by
    rcases Finset.mem_insert.mp h with eq|rest
    · subst f
      exact (Finset.mem_filter.mp (atom_incidence M P full Z.root Z.seam).2.1).2
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp rest
      exact (Finset.mem_filter.mp (atom_incidence M P full i (j.cast n.symm)).2.1).2
  have diff : pre≠i := by
    intro eq
    have sep:=P.consecutive_ne M.diagram.normalizedCover pre
    rw [show finRotate P.size pre=i from next_previous P i,eq] at sep
    exact sep rfl
  have two : rim.card=2 := Finset.card_pair ((rim_faces_injective M P).ne diff)
  have tier (f : M.diagram.Face) (h : f∈rim) : (f.val∩Q D).card=2 := by
    change (f.val∩interiorSites M.diagram.center).card=2
    rw [←full,two_iff_rim M P full]
    rcases Finset.mem_insert.mp h with h|h
    · exact ⟨pre,h⟩
    · exact ⟨i,Finset.mem_singleton.mp h⟩
  have dis : Disjoint fan rim:=Finset.disjoint_left.mpr (by
    intro f h g
    have a:=one f h
    have b:=tier f g
    omega)
  have zero : (ear.val∩Q D).card=0 := (Finset.mem_filter.mp ((pure_iff D ear).mp Z.cap.pure)).2
  have free : ear∉fan∪rim := by
    intro mem
    rcases Finset.mem_union.mp mem with h|h
    · have other:=one ear h;omega
    · have other:=tier ear h;omega
  have totals : (faces M P full Z i n).card=7 := by
    change (insert ear (fan∪rim)).card=7
    rw [Finset.card_insert_of_notMem free,Finset.card_union_of_disjoint dis,four,two]
  have endp:=serial_at M P full few i _ (le_refl (width M P full i))
  change serial M P full i ⟨width M P full i,_⟩=path D (first M P i) (offset M P full i (width M P full i)) at endp
  rw [last_serial,«prefix» _ le_rfl,n] at endp
  refine ⟨totals,?_,?_,?_⟩
  · intro j
    let u:=j.cast n.symm
    have a:=serial_at M P full few i u.val u.isLt.le
    have b:=serial_at M P full few i (u.val+1) u.isLt
    rw [«prefix» _ u.isLt.le] at a
    rw [«prefix» _ u.isLt] at b
    exact ((atom_incidence M P full i u).1).trans (by dsimp only [left,right];rw [a,b];rfl)
  · rw [P.outside_vertices,next_previous]
    change _={_,_,M.diagram.boundary.owner (index M P _)}
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
  · rw [P.outside_vertices,←endp]
    change _={_,_,M.diagram.boundary.owner (index M P _)}
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
open Root (upperRadiusQ)
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal
open scoped BigOperators

abbrev Site := Fin 73
abbrev Edge := Site × Site
def group : ℕ → List ℕ
  | 0=>[1] | 1=>[1,1] | 2=>[2] | 3=>[1,1,1] | 4=>[1,2] | 5=>[2,1]
  | 6=>[1,1,1,1] | 7=>[1,1,2] | 8=>[1,2,1] | 9=>[2,1,1] | 10=>[2,2] | _=>[]
def word (ds : List ℕ) : Word := fun i=>group (ds.getD i.val 11)
def q (j : Fin 17) : Site := ⟨j.val,by omega⟩
def c : Mark → Site
  | .inl j => ⟨17+j.val,by omega⟩
  | .inr i => ⟨34+i.val,by omega⟩
def witness (i : ℕ) : Site := B15.Annulus.site (43+i)
def pins := (List.finRange 17).map fun j=>(q j,q (pos17 (j.val+1)))
def owners := (List.finRange 17).map fun j=>(c (owner j.val),c (owner (j.val+1)))
def shells := (List.finRange 9).map fun i=>(c (shell i.val),c (shell (i.val+1)))
def legs (w : Word) : List Edge :=
  (List.finRange 17).flatMap (fun j=>[(q j,c (owner j.val)),(q j,c (owner (j.val+1)))]) ++
    (faces w).zipIdx.flatMap fun t=>
      [(witness t.2,c t.1.1),(witness t.2,c t.1.2.1),(witness t.2,c t.1.2.2)]
def tri : ℚ := 12990381057/10^10
def outerCap : ℚ := 41*tri-1/3
def rimCap : ℚ := 15*tri-1/3

structure Row where
  digits : List ℕ
  weights : List ℕ
  diagonal : List ℤ
  outside : ℕ
  inside : ℕ
  denominator : ℕ
  bits : ℕ
  cols : List (Energy.Graph.IntegerGram.Vector 146)

def Row.rods (r : Row) : List (Incidence 73) :=
  ((legs (word r.digits)).zip r.weights).map fun t=>
    ⟨0,B15.Annulus.diff t.1.1 t.1.2,4*(t.2:ℤ)⟩
def Row.diags (r : Row) : List (Atom 73) :=
  r.diagonal.zipIdx.map fun t=>⟨B15.Annulus.site t.2,B15.Annulus.site t.2,4*t.1,0⟩
def Row.system (r : Row) : System 73 :=
  ⟨r.rods,r.diags++B15.Annulus.areas owners r.outside++B15.Annulus.areas shells r.inside++
    B15.Annulus.areas pins (-(r.denominator:ℤ))⟩
def Row.budget (r : Row) : ℚ :=
  upperRadiusQ^2*((r.rods.map fun e=>(e.weight:ℚ)).sum/4+outerCap*r.outside+rimCap*r.inside)
    +(r.diagonal.sum:ℚ)

def checkRow (r : Row) : Bool :=
  decide (r.digits.length=9 ∧ r.digits.all (fun d=>decide (d<11))=true ∧
    (faces (word r.digits)).length=26 ∧ (legs (word r.digits)).length=112 ∧
    r.weights.length=112 ∧ r.diagonal.length=17 ∧ 0<r.denominator ∧
    r.budget<(r.denominator:ℚ)*anchorFloor) &&
    Energy.Graph.IntegerGram.check (2^(2*r.bits)) r.system.form r.cols

def readRow : StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option Row := do
  let digits ← DiskCovering.Exact.Certificate.CompactStream.readMany DiskCovering.Exact.Certificate.CompactStream.readNat 9
  let w ← DiskCovering.Exact.Certificate.CompactStream.readMany DiskCovering.Exact.Certificate.CompactStream.readNat 112
  let d ← DiskCovering.Exact.Certificate.CompactStream.readMany DiskCovering.Exact.Certificate.CompactStream.readInt 17
  let big ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let small ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let denominator ← DiskCovering.Exact.Certificate.CompactStream.readNat
  let bits ← DiskCovering.Exact.Certificate.CompactStream.readNat
  if bits>120 then fun _=>none else
    let cs ← DiskCovering.Exact.Certificate.CompactStream.readMany B15.Annulus.readGramColumnCS 69
    return ⟨digits,w,d,big,small,denominator,bits,cs.flatMap fun pair=>[pair.1,pair.2]⟩

def decode (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) : Option (List Row) :=
  DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked p (DiskCovering.Exact.Certificate.CompactStream.readList readRow)
def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool :=
  match decode p with
  | none=>false
  | some rs=>decide (rs.map Row.digits=ws) && rs.all checkRow
abbrev Checked := {rs : List Row // rs.all checkRow=true}
def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(decode p).getD [],?_⟩
  cases e:decode p with
  | none=>simp [accepts,e] at h
  | some rs=>rw [accepts,e] at h;exact (Bool.and_eq_true_iff.mp h).2
theorem checked_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Row.digits=ws:=by
  cases e:decode p with
  | none=>simp [accepts,e] at h
  | some rs=>rw [accepts,e] at h;simpa [checked,e] using
      (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 : rs.map Row.digits=ws)

end DiskCovering.N30.Lower.B17.Base16.FourDeep.Prices
end
