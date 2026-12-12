module

public import DiskCovering.N30.Lower.B16.LongCells.Eight.Product
public import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.Geometry017
public import DiskCovering.N30.Lower.B17.Base16.Geometry018
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.OwnerRealizations

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.MixedSeven
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap MinimumCell runs_disjoint)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumStress
open Classification.FaceStressModel Classification.MinimumWeights B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem groups (G H : IsolatedGap M w) (ne : G.first≠H.first) :
    Disjoint (steps (original M).val ((original M).val.boundary.next G.first) (G.inside+2))
      (steps (original M).val ((original M).val.boundary.next H.first) (H.inside+2)) := by
  rw [shifted M,shifted M]
  have dis:=runs_disjoint M G H ne
  change Disjoint (sweptArcs M G.first (G.inside+2)) (sweptArcs M H.first (H.inside+2)) at dis
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨p,hp,pu⟩:=Finset.mem_image.mp hu
  obtain ⟨q,hq,qu⟩:=Finset.mem_image.mp hv
  exact Finset.disjoint_left.mp dis hp (((original M).val.boundary.next_injective (qu.trans pu.symm)) ▸ hq)

abbrev selected {n : ℕ} (D : RadialStrictVoronoiCover n radius) {j : Fin D.B}
    (P : Bridge D j (path D j 3)) (ear kernel f g : D.Face) : Finset D.Face :=
  insert ear (insert kernel (insert f (insert g (capFaces D P))))

theorem count (hb : M.diagram.B=16) (hn : M.diagram.m≤30)
    {i j : Fin (original M).val.B} (P : Bridge (original M).val j (path (original M).val j 3))
    {ear kernel f g : (original M).val.Face} (four : Faces (original M).val i ear kernel)
    (sep : Disjoint (steps (original M).val i 3) (steps (original M).val j 4))
    (fo : f∈outsideFaces (original M).val P) (go : g∈outsideFaces (original M).val P) (fg : f≠g)
    (first : (owner (original M).val j 0,P.middle)∈directedEdges (positiveTriangle f))
    (last : (P.middle,owner (original M).val j 3)∈directedEdges (positiveTriangle g)) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P 0 ∧ (selected (original M).val P ear kernel f g).card=7 := by
  let D:=(original M).val
  have h16 : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  have step (u : Fin D.B) {t k : ℕ} (lt : t<k) : path D u t∈steps D u k:=
    Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr lt,rfl⟩
  have different {a b : ℕ} (ha : a<3) (hb' : b<4) : owner D i a≠owner D j b:=fun eq=>
    Finset.disjoint_left.mp sep (step i ha) ((D.boundary.owner_injective eq).symm ▸ step j hb')
  have cap_out {q : D.Face} (mem : owner D i 0∈q.val) : q∉capFaces D P:=fun inside=>
    Finset.disjoint_left.mp sep (step i (by decide : 0<3)) (owner_on_closed_arc D P inside mem)
  have ek : ear≠kernel:=by
    intro same;apply four.residual;rw [four.cap,←same];exact Finset.mem_singleton_self _
  have ea : owner D i 0∈ear.val:=by rw [four.labels];dsimp only [D];simp
  obtain ⟨x,xi,tags⟩:=four.third
  have ka : owner D i 0∈kernel.val:=by rw [tags];dsimp only [D];simp
  have em : ear∉capFaces D P:=cap_out ea
  have km : kernel∉capFaces D P:=cap_out ka
  obtain ⟨r,F,plain⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.physical M hb hn j P
  have zero : r=0:=plain.mpr (fun q inCap pure=>em (((four.sole q).mp pure) ▸ inCap))
  subst r
  obtain ⟨_,_,af,mf,_⟩:=directed_edge_owners D.normalizedCover f first
  obtain ⟨_,_,mg,bg,_⟩:=directed_edge_owners D.normalizedCover g last
  have ear_out {q : D.Face} (mem : P.middle∈q.val) : ear≠q:=by
    intro eq
    exact (Finset.mem_sdiff.mp P.inside).2 (((four.sole ear).mpr rfl) (eq.symm ▸ mem))
  have kernel_out {q : D.Face} {b : ℕ} (lt : b<4) (mem : owner D j b∈q.val) : kernel≠q:=by
    intro eq
    have slots : owner D j b∈kernel.val:=eq.symm ▸ mem
    rw [tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at slots
    rcases slots with a|a|a
    · exact different (by decide : 0<3) lt a.symm
    · exact different (by decide : 2<3) lt a.symm
    · exact (Finset.mem_sdiff.mp xi).2 (a ▸ D.boundary.owner_boundary (path D j b))
  have fm : f∉capFaces D P:=(Finset.mem_sdiff.mp fo).2
  have gm : g∉capFaces D P:=(Finset.mem_sdiff.mp go).2
  have fnew : f∉insert g (capFaces D P):=by simp only [Finset.mem_insert,not_or];exact ⟨fg,fm⟩
  have knew : kernel∉insert f (insert g (capFaces D P)):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨kernel_out (by decide : 0<4) af,kernel_out (by decide : 3<4) bg,km⟩
  have enew : ear∉insert kernel (insert f (insert g (capFaces D P))):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨ek,ear_out mf,ear_out mg,em⟩
  refine ⟨F,?_⟩
  rw [selected,Finset.card_insert_of_notMem enew,Finset.card_insert_of_notMem knew,
    Finset.card_insert_of_notMem fnew,Finset.card_insert_of_notMem gm,cap_count M h16 F]

theorem residual {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hb : D.B=16)
    (F : Finset D.Face) (seven : F.card=7) : (Finset.univ\F).card=2*D.m-25 := by
  have count:=(diagram_faces D).2
  have whole : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,whole,seven]
  omega

def Result (G H : IsolatedGap M w) : Prop :=
  let D:=(original M).val
  ∃ C E : MinimumCell M w, C.first=G.first ∧ C.inside=1 ∧ E.first=H.first ∧ E.inside=2 ∧
  ∃ h : E.band=.six, ∃ j ear kernel,Realization M C j ear kernel ∧
  ∃ P : Bridge D (D.boundary.next E.first) (path D (D.boundary.next E.first) 3),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E h 3=(scaled M).c P.middle ∧ insideSites D P=∅ ∧ ∃ f∈outsideFaces D P,∃ g∈outsideFaces D P,
      f≠g ∧ KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E h 2) (leftOwner M E) P.middle f ∧
      KernelSide M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E h 4) P.middle (rightOwner M E) g ∧
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D P 0 ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Mirrors M P 0 (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E h 2) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M E h 4) ∧
      (selected D P ear kernel f g).card=7 ∧
      (Finset.univ\selected D P ear kernel f g).card=2*D.m-25

theorem actual (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (G H : IsolatedGap M w) (ne : G.first≠H.first) (one : G.inside=1) (two : H.inside=2) : Result M G H := by
  let D:=(original M).val
  obtain ⟨C,E,fc,sc,fe,se,kinds⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.original_pair M hb S G H ne
  have c1:=sc.trans one
  have e2:=se.trans two
  have bands : C.band=.four ∧ E.band=.six:=by
    rcases kinds.mixed_or_plain with good|bad|bad
    · exact ⟨good.1,good.2.2.1⟩
    · have impossible:=bad.2.1;omega
    · have impossible:=bad.2.1;omega
  obtain ⟨j,ear,kernel,F⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.actual M hb hn S C bands.1
  have six:=six_kernel M hb hn S E bands.2
  dsimp only at six
  rw [e2] at six
  obtain ⟨P,mid,empty,f,fo,g,go,fg,A,B⟩:=six
  have right : owner D (D.boundary.next E.first) 3=rightOwner M E:=by
    change D.boundary.owner (path D (D.boundary.next E.first) 3)=D.boundary.owner (afterPin M E.first (E.inside+2))
    rw [e2];exact congrArg D.boundary.owner (cap_length M E.first 2)
  have apart:=groups M G H ne
  rw [one,two,←fc,←fe] at apart
  have paid:=count M hb hn P F.faces apart fo go fg A.edge (right.symm ▸ B.edge)
  have h16 : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  have mirrors:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.mirror_bills M P paid.1 h16 A (right.symm ▸ B)
  exact ⟨C,E,fc,c1,fe,e2,bands.2,j,ear,kernel,F,P,mid,empty,f,fo,g,go,fg,A,B,paid.1,mirrors,paid.2,
    residual D (by rw [show D=M.diagram from M.trace_initial,hb]) _ paid.2⟩

def Installed (w : Leg (original M).val→ℝ) := ∀ G H : IsolatedGap M w,G.first≠H.first →
  G.inside=1 → H.inside=2 → Result M G H

theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Installed M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,actual M hb hn S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.MixedSeven
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells.Eight (left product right)
open scoped BigOperators Classical
noncomputable section

theorem partition (f : Fin 8→ℝ) : (∑ i : Fin 4,f (left i))+(∑ i : Fin 4,f (right i))=∑ i,f i:=by
  simp [left,right,Fin.sum_univ_succ]; ring

/-- The conjugate of the central circumcenter lies strictly more than two
unit rods inside the target circle. All eight components are taken in the
one chord-bisector frame. -/
theorem radial {Q c s : ℝ} (low : 4≤Q) (high : Q<5) (sn : 0<s) (cp : 0<c) (trig : c^2+s^2=1)
    (x y : Fin 8→ℝ) (mono : Monotone x) (lo : -c≤x 0) (hi : x 7≤c)
    (zero : ∑ j,x j=0) (rise : ∑ j,y j=2*Q*s)
    (floor : ∀ j,s≤y j) (unit : ∀ j,(x j)^2+(y j)^2=1) :
    (Q*c+∑ i : Fin 4,x (left i))^2+(-Q*s+∑ i : Fin 4,y (left i))^2<(Q-2)^2:=by
  let r:=-(∑ i : Fin 4,x (left i))
  let L:=∑ i : Fin 4,y (left i)
  let R:=∑ i : Fin 4,y (right i)
  have same : L+R=2*Q*s:=(partition y).trans rise
  have sumx:=(partition x).trans zero
  have ordered:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _=>mono (show left i≤right i by fin_cases i <;> decide))
  have r0 : 0≤r:=by dsimp only [r];linarith only [ordered,sumx]
  have baseSum:=Finset.sum_le_sum (s:=Finset.univ)
    (fun (i : Fin 4) _=>lo.trans (mono (Fin.zero_le (left i))))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at baseSum
  have r4 : r≤4*c:=by dsimp only [r];linarith only [baseSum]
  have yL:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _=>floor (left i))
  have yR:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 4) _=>floor (right i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at yL yR
  change 4*s≤L at yL
  change 4*s≤R at yR
  have c1 : c<1:=lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ)≤1) (by nlinarith only [trig,sq_pos_of_pos sn])
  change (Q*c+_)^2+(-Q*s+L)^2<_
  rw [show (∑ i : Fin 4,x (left i))= -r by dsimp [r];ring]
  rcases le_total (2*c) r with big|small
  · have xpos : 0≤Q*c-r:=by linarith only [mul_le_mul_of_nonneg_right low cp.le,r4]
    have xr:=pow_le_pow_left₀ xpos (show Q*c-r≤(Q-2)*c by linarith only [big]) 2
    have yr : (-Q*s+L)^2≤((Q-4)*s)^2:=by
      have a : 0≤(Q-4)*s-(-Q*s+L):=by linarith only [yR,same]
      have b : 0≤(Q-4)*s+(-Q*s+L):=by linarith only [yL]
      nlinarith only [mul_nonneg a b]
    have gain : 0<((Q-2)^2-(Q-4)^2)*s^2:=mul_pos (by nlinarith only [low]) (sq_pos_of_pos sn)
    nlinarith only [xr,yr,gain,congrArg (fun t : ℝ=>(Q-2)^2*t) trig]
  · have pay:=product cp c1.le x y mono lo hi zero (fun i=>sn.le.trans (floor i)) unit
    have bound : 16≤L*R+8*c*r:=by simpa only [L,R,r,mul_neg,sub_eq_add_neg] using pay
    have cr : c*r<2:=by
      nlinarith only [mul_le_mul_of_nonneg_left small cp.le,mul_pos (sub_pos.mpr c1) (by linarith only [cp] : 0<1+c)]
    have gain:=mul_pos (sub_pos.mpr high) (show 0<4-2*c*r by linarith only [cr])
    have slack:=mul_nonneg r0 (sub_nonneg.mpr small)
    have area : (Q*c-r)^2+(-Q*s+L)^2=Q^2-2*Q*c*r+r^2-L*R:=by
      linear_combination Q^2*trig+L*same
    nlinarith only [area,bound,gain,slack]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (sqNorm vadd vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

/-- In the physical six-rod chain the far owner misses both unit-circle
intersections on the first root edge. These are two different triples of
original forward rods. -/
theorem end_misses (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (six : C.band=.six) :
    let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
    1<sqDist (p 5) (p 2) ∧ 1<sqDist (p 5) ((p 1).1+(p 3).1-(p 2).1,(p 1).2+(p 3).2-(p 2).2):=by
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  have sum1 : vadd (vadd (rodDelta p 2) (rodDelta p 3)) (rodDelta p 4)=vsub (p 5) (p 2):=by
    change vadd (vadd (vsub (p 3) (p 2)) (vsub (p 4) (p 3))) (vsub (p 5) (p 4))=_
    apply Prod.ext <;> dsimp [vadd,vsub] <;> ring
  have sum2 : vadd (vadd (rodDelta p 1) (rodDelta p 3)) (rodDelta p 4)=
      vsub (p 5) ((p 1).1+(p 3).1-(p 2).1,(p 1).2+(p 3).2-(p 2).2):=by
    change vadd (vadd (vsub (p 2) (p 1)) (vsub (p 4) (p 3))) (vsub (p 5) (p 4))=_
    apply Prod.ext <;> dsimp [vadd,vsub] <;> ring
  have a:=ordered_six M S C six 2 3 4 (by decide) (by decide)
  have b:=ordered_six M S C six 1 3 4 (by decide) (by decide)
  change 1<sqNorm (vadd (vadd (rodDelta p 2) (rodDelta p 3)) (rodDelta p 4)) at a
  change 1<sqNorm (vadd (vadd (rodDelta p 1) (rodDelta p 3)) (rodDelta p 4)) at b
  rw [sum1] at a;rw [sum2] at b
  exact ⟨a,b⟩

def NoTriangle (w : Leg (original M).val→ℝ) : Prop :=
  ∀ (C : MinimumCell M w) (six : C.band=.six),
    let D:=(original M).val
    let i:=D.boundary.next C.first
    ∃ P : Bridge D i (path D i (C.inside+1)),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c P.middle ∧
      insideSites D P=∅ ∧ ∀ f : D.Face,leftOwner M C∈f.val → P.middle∈f.val → rightOwner M C∉f.val

theorem no_triangle (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) : NoTriangle M w:=by
  intro C six
  let D:=(original M).val
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  let a:=leftOwner M C
  let b:=rightOwner M C
  obtain ⟨P,mid,vac,F,_,_,_,_,left,_⟩:=six_kernel M hb hn S C six
  let e (j : Fin 6):=j.cast (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six)
  have A : p 1=(scaled M).c a:=(facing_sites M hb S C).first (e 0) rfl
  have B : p 5=(scaled M).c b:=(facing_sites M hb S C).last (e 5) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six)
  have m : p 3=(scaled M).c P.middle:=mid
  have diff {i j : Fin 7} (ne : i≠j) : p i≠p j:=by
    intro eq
    exact ne (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (C.order.injective eq)))
  have ac : a≠P.middle:=by intro eq;exact diff (by decide : (1:Fin 7)≠3) (A.trans ((congrArg (scaled M).c eq).trans m.symm))
  have ba : b≠a:=by intro eq;exact diff (by decide : (5:Fin 7)≠1) (B.trans ((congrArg (scaled M).c eq).trans A.symm))
  have bc : b≠P.middle:=by intro eq;exact diff (by decide : (5:Fin 7)≠3) (B.trans ((congrArg (scaled M).c eq).trans m.symm))
  obtain ⟨leftMiss,mirrorMiss⟩:=end_misses M S C six
  refine ⟨P,mid,vac,?_⟩
  intro f ha hc hit
  rcases (directed_or_swap_iff _ (positiveTriangle f)
    (positiveTriangle_valid D.normalizedCover f) a P.middle).mpr
    ⟨ac,by simpa only [positiveTriangle_vertices] using ha,by simpa only [positiveTriangle_vertices] using hc⟩ with edge|edge
  · have same : f=F:=directed_edge_unique D.normalizedCover f F _ edge left.edge
    have paid:=left.radii ⟨b,same ▸ hit⟩
    change sqDist (p 2) ((scaled M).c b)=1 at paid
    rw [←B,sqDist_swap] at paid
    exact leftMiss.ne' paid
  · have bound:=left.mirror f b edge hit ba bc
    rw [←A,←m,←B] at bound
    exact mirrorMiss.not_ge bound

theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ NoTriangle M w:=by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,no_triangle M hb hn S⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.ShortSeparator Classification.BoundaryFacePrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

/-- The unique marked port contains the actual cut-chord face and its owner
ear. Every other port is an original boundary SOO face at its measured phase. -/
structure Source where
  root : Fin P.size
  seam : Fin (width M P full root)
  skip : jump M P full root seam=2
  cap : Ear D (atom M P full root seam) (path D (first M P root) (offset M P full root seam.val))
  ordinary : ∀ (i : Fin P.size) (j : Fin (width M P full i)),
    (⟨i,j⟩ : Port M P full)≠⟨root,seam⟩ →
      jump M P full i j=1 ∧ face D (path D (first M P i) (offset M P full i j.val))=atom M P full i j
  widths : ∀ i,steps M P full i=width M P full i+(if i=root then 1 else 0)
  slots : ∑ i,width M P full i=15
  ordinary_count : (∑ i∈Finset.univ.erase root,width M P full i)+(width M P full root-1)=14
  flanks : let l:=seam.val
    let r:=width M P full root-1-seam.val
    (l=0 ∧ r=0) ∨ (l=0 ∧ r=1) ∨ (l=1 ∧ r=0)

/-- Both the tight one-ear case and the four-rod case use this same word,
root shell and true SOO/cut distinction. The root can receive at most
one ordinary SOO, on exactly the displayed side of the ear. -/
theorem physical (hm : M.diagram.m≤30) (hb : M.diagram.B=16) (one : ears D=1) : Nonempty (Source M P full) := by
  let B:=bounded M P full hb hm (show ears D≤1 by omega)
  obtain ⟨⟨r,t⟩,mark⟩:=Finset.card_eq_one.mp (B.ears.trans one)
  let e : Port M P full:=⟨r,t⟩
  have markedAt (u : Port M P full) : jump M P full u.1 u.2=2 ↔ u=e := by
    change _ ↔ u=⟨r,t⟩
    have cut : u∈marked M P full ↔ jump M P full u.1 u.2=2 := by simp [marked]
    rw [←cut,mark,Finset.mem_singleton]
  have skip : jump M P full r t=2:=(markedAt e).mpr rfl
  have cap : Ear D (atom M P full r t) (path D (first M P r) (offset M P full r t.val)) := by
    rcases B.at_step r t with ⟨no,_⟩|yes
    · omega
    · exact yes.2
  have normal (i : Fin P.size) (j : Fin (width M P full i)) (ne : (⟨i,j⟩ : Port M P full)≠e) :
      jump M P full i j=1 ∧ face D (path D (first M P i) (offset M P full i j.val))=atom M P full i j := by
    rcases B.at_step i j with yes|⟨two,_⟩
    · exact yes
    · exact (ne ((markedAt ⟨i,j⟩).mp two)).elim
  have offsetAt (i : Fin P.size) : steps M P full i=width M P full i+(if i=r then 1 else 0) := by
    rw [sum_steps]
    by_cases same : i=r
    · subst i
      have amount (j : Fin (width M P full r)) : jump M P full r j=1+(if j=t then 1 else 0) := by
        by_cases eq : j=t
        · simpa only [eq,ite_true] using skip
        · have ne : (⟨r,j⟩ : Port M P full)≠e := by
            intro h
            exact eq (Fin.ext (congrArg (fun u : Port M P full=>u.2.val) h))
          simpa only [ite_eq_right eq,add_zero] using (normal r j ne).1
      simp_rw [amount]
      simp [Finset.sum_add_distrib]
    · have amount (j : Fin (width M P full i)) : jump M P full i j=1 :=
        (normal i j (fun h=>same (congrArg Sigma.fst h))).1
      simp [amount,same]
  have rootBound:=B.cap r
  rw [offsetAt,ite_eq_left rfl] at rootBound
  have mass:=B.word
  simp_rw [offsetAt] at mass
  rw [Finset.sum_add_distrib] at mass
  have count : (∑ i,width M P full i)=15 := by simpa using Nat.eq_sub_of_add_eq (by simpa using mass :
    (∑i,width M P full i)+1=16)
  have rest:=Finset.sum_erase_add (Finset.univ : Finset (Fin P.size)) (width M P full) (Finset.mem_univ r)
  rw [count] at rest
  have inside:=t.isLt
  exact ⟨⟨r,t,skip,cap,normal,offsetAt,count,by omega,by dsimp only;omega⟩⟩

def start (S : Source M P full) : Fin M.diagram.B :=
  path D (first M P S.root) (offset M P full S.root S.seam.val)

private theorem consecutive_three {n : ℕ} (count : n=16) (a b : Fin n)
    (each : ∀ j : Fin 3,∃ k : Fin 3,(finRotate n)^[j.val] a=(finRotate n)^[k.val] b) : a=b := by
  subst n
  have all : ∀ a b : Fin 16,(∀ j : Fin 3,∃ k : Fin 3,
      (finRotate 16)^[j.val] a=(finRotate 16)^[k.val] b) → a=b := by decide +kernel
  exact all a b each

/-- The four-rod unit-root kernel is the mixed face at this seam, with
the same clockwise initial owner and the same outer ear. -/
theorem root_faces (hb : M.diagram.B=16) (few : ears D≤1) (S : Source M P full)
    {i : Fin M.diagram.B} {ear kernel : M.diagram.Face} (R : LongCells.Double.FourEar.Faces D i ear kernel) :
    start M P full S=i ∧ face D (start M P full S)=ear ∧ atom M P full S.root S.seam=kernel := by
  let s:=start M P full S
  have first : face D s=ear := (R.sole _).mp S.cap.pure
  have double : path D s 2=N D (N D s) := by rw [Classification.ShortCaps.path_step D s 1,Classification.ShortCaps.path_step D s 0]; rfl
  have single : path D s 1=N D s:=Classification.ShortCaps.path_step D s 0
  have names (j : Fin 3) : O D (path D s j.val)∈ear.val := by
    rw [←first]
    fin_cases j
    · exact (boundary_labels D s).1
    · exact single.symm ▸ (boundary_labels D s).2.1
    · have hsame : face D (N D s) = face D s := S.cap.same
      rw [double,←hsame]
      exact (boundary_labels D (N D s)).2.1
  have idx : s=i := consecutive_three hb s i (by
    intro j
    have hit:=names j
    rw [R.labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with h|h|h
    · exact ⟨0,M.diagram.boundary.owner_injective h⟩
    · exact ⟨1,M.diagram.boundary.owner_injective h⟩
    · exact ⟨2,M.diagram.boundary.owner_injective h⟩)
  refine ⟨idx,first,?_⟩
  have phase : left M P full S.root S.seam=s :=
    serial_at M P full few S.root S.seam.val S.seam.isLt.le
  rcases jump_shape M P full few S.root S.seam with ⟨one,_⟩|⟨_,advance,_⟩
  · have two:=S.skip
    omega
  · have dir:=(atom_incidence M P full S.root S.seam).2.2
    rw [advance,phase,←double,idx] at dir
    exact directed_edge_unique M.diagram.normalizedCover _ _ _ dir R.forward

theorem transport_faces {n : ℕ} {G H : RadialStrictVoronoiCover n radius} (eq : G=H)
    {i : Fin G.B} {e f : G.Face} (R : LongCells.Double.FourEar.Faces G i e f) :
    LongCells.Double.FourEar.Faces H (eq ▸ i) (eq ▸ e) (eq ▸ f) := by
  subst H
  exact R

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.FourDeep (anchorFloor anchor_area)
open DiskCovering.Geometry.Basic (cross dot length sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerRealizations Classification.ShortCaps Classification.ShortSeparator
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

private theorem tile_count (size : P.size=9) (i k : ℕ) (hk : k<(raw M P full (pos9 i)).length) :
    (tiles (raw M P full) i k).length=(raw M P full (pos9 i)).getD k 0:=by
  let s:=shellAt M P i
  have fit : k<width M P full s:=by simpa only [raw,List.length_ofFn,wrap M P size] using hk
  have eq : (raw M P full (pos9 i)).getD k 0=jump M P full s ⟨k,fit⟩:=
    (raw_cost M P full size i k).trans (dite_eq_left fit)
  unfold tiles
  rw [eq]
  unfold jump
  split <;> simp

theorem faces_count (size : P.size=9) (R : Ring M P full) : (faces (raw M P full)).length=26:=by
  let w:=raw M P full
  have each (i : ℕ) : (outer w i).length=extent w i:=by
    rw [outer,List.length_flatMap]
    change (((List.range (w (pos9 i)).length).map (fun k=>(tiles w i k).length)).sum)=_
    rw [List.map_congr_left (g:=fun k=>(w (pos9 i)).getD k 0)
      (fun k h=>tile_count M P full size i k (List.mem_range.mp h))]
    exact range_sum (fun k=>(w (pos9 i)).getD k 0) _
  have sum : (∑i∈Finset.range 9,extent w i)=17:=by
    simp_rw [show ∀i,extent w i=B16.OriginalRuns.steps M P full (shellAt M P i) from raw_extent M P full size]
    rw [←size,←Fin.sum_univ_eq_sum_range]
    convert R.extent using 1
    exact Finset.sum_congr rfl (fun i _=>congrArg (B16.OriginalRuns.steps M P full)
      (Fin.ext (Nat.mod_eq_of_lt i.isLt) : shellAt M P i.val=i))
  change (faces w).length=26
  rw [faces,List.length_append,List.length_map,List.length_range,List.length_flatMap]
  change ((List.range 9).map (fun i=>(outer w i).length)).sum+9=26
  simp_rw [each]
  rw [range_sum,sum]

/-- The original 69 points form three labelled collections: seventeen switches,
twenty-six sites (owners and shells), and twenty-six exterior face witnesses.
All 112 legs use the radius of this one strict cover. -/
structure Realized (w : Word) (r : ℝ) where
  count : (faces w).length=26
  pin : Fin 17 → Point
  center : Mark → Point
  witness : Fin 26 → Point
  unit : ∀j,sqNorm (pin j)=1
  pins : ∀ j : Fin 17,sqDist (pin j) (center (owner j.val))≤r^2 ∧
    sqDist (pin j) (center (owner (j.val+1)))≤r^2
  rods : ∀ k : Fin 26,let f:=(faces w).get (k.cast count.symm)
    ∀ a∈([f.1,f.2.1,f.2.2] : List Mark),sqDist (witness k) (center a)≤r^2
  anchor : (anchorFloor:ℝ)≤(1/2)*∑j : Fin 17,cross (pin j) (pin (pos17 (j.val+1)))
  owners : (∑j : Fin 17,cross (center (owner j.val)) (center (owner (j.val+1))))<
    2*r^2*(41*faceCap-1/3)
  shells : (∑i : Fin 9,cross (center (shell i.val)) (center (shell (i.val+1))))<
    2*r^2*(15*faceCap-1/3)

  angles : ∃ g : Fin 17 → ℝ,(∑j,g j)=2*Real.pi ∧ ∀j,
    0≤g j ∧ g j≤11/25 ∧
    dot (pin j) (pin (j+1))=Real.cos (g j) ∧ cross (pin j) (pin (j+1))=Real.sin (g j)

private theorem idx_wrap (hb : M.diagram.B=17) (j : ℕ) : idx M P (pos17 j).val=idx M P j:=by
  apply Fin.ext
  simp only [idx,pos17,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

private theorem sum_idx (hb : M.diagram.B=17) (f : Fin M.diagram.B→ℝ) :
    (∑j : Fin 17,f (idx M P j.val))=∑i,f i:=by
  let D:=M.diagram
  let a:=B16.OriginalRuns.origin M P
  let:=a.neZero
  have std (j : Fin 17) : idx M P j.val=(j.cast hb.symm)+a:=by
    apply Fin.ext
    rw [idx,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add]
    change (a.val+j.val)%D.B=(j.val+a.val)%D.B
    rw [Nat.add_comm a.val]
  simp_rw [std]
  exact ((finCongr hb.symm).trans (Equiv.addRight a)).sum_comp f

private theorem sum_shell (size : P.size=9) (f : Fin P.size→ℝ) :
    (∑i : Fin 9,f (shellAt M P i.val))=∑i,f i:=by
  have eq (i : Fin 9) : shellAt M P i.val=i.cast size.symm:=by
    apply Fin.ext;exact Nat.mod_eq_of_lt (size.symm ▸ i.isLt)
  simp_rw [eq];exact (finCongr size.symm).sum_comp f

theorem realize_centers (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) (R : Ring M P full) :
    ∃ T : Realized (raw M P full) M.diagram.rho,∀a,T.center a=M.diagram.center (label M P a):=by
  let D:=M.diagram
  let w:=raw M P full
  have count:=faces_count M P full size R
  let T (i : Fin 26):=(faces w).get (i.cast count.symm)
  have originalAt (i : Fin 26) : original M P (T i):=
    original_faces M P full hn hb size _ (List.get_mem _ _)
  let F (i : Fin 26):=(originalAt i).choose
  let pin (j : Fin 17):=D.boundary.switch (idx M P j.val)
  let site (a : Mark):=D.center (label M P a)
  refine ⟨⟨count,pin,site,fun k=>D.witness (F k),fun j=>D.boundary.switch_unit _,?_,?_,?_,?_,?_,?_⟩,fun _=>rfl⟩
  · intro j
    dsimp only [site,pin]
    rw [owner_label M P hb,owner_label M P hb]
    rw [show idx M P (j.val+1)=D.boundary.next (idx M P j.val) from path_step D _ _]
    exact ⟨(Incident.before (D:=D) (idx M P j.val)).bound,(Incident.after (D:=D) (idx M P j.val)).bound⟩
  · intro k f a ha
    dsimp only [site]
    apply D.witness_rods
    rw [(originalAt k).choose_spec]
    change a∈[(T k).1,(T k).2.1,(T k).2.2] at ha
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ha :
      a=(T k).1 ∨ a=(T k).2.1 ∨ a=(T k).2.2) with rfl|rfl|rfl <;> simp
  · have eq (j : Fin 17) : pin (pos17 (j.val+1))=D.boundary.switch (D.boundary.next (idx M P j.val)):=by
      rw [show pin (pos17 (j.val+1))=_ from congrArg D.boundary.switch (idx_wrap M P hb _),idx,path_step]; rfl
    simp_rw [eq]
    have hsum := sum_idx M P hb (fun u=>cross (M.diagram.boundary.switch u) (M.diagram.boundary.switch (M.diagram.boundary.next u)))
    change (anchorFloor:ℝ)≤(1/2)*∑j : Fin 17,
      cross (M.diagram.boundary.switch (idx M P j.val)) (M.diagram.boundary.switch (M.diagram.boundary.next (idx M P j.val)))
    rw [hsum]
    exact R.anchor_area
  · dsimp only [site]
    simp_rw [owner_label M P hb]
    have step (j : ℕ) : idx M P (j+1)=D.boundary.next (idx M P j):=path_step D _ _
    simp_rw [step]
    have hsum := sum_idx M P hb (fun v=>cross (M.diagram.center (M.diagram.boundary.owner v))
      (M.diagram.center (M.diagram.boundary.owner (M.diagram.boundary.next v))))
    change (∑j : Fin 17,cross (M.diagram.center (M.diagram.boundary.owner (idx M P j.val)))
      (M.diagram.center (M.diagram.boundary.owner (M.diagram.boundary.next (idx M P j.val)))))<_
    rw [hsum]
    exact R.area_bounds.1
  · dsimp only [site]
    simp_rw [shell_label M P size,shell_step]
    have hsum := sum_shell M P size (fun v=>cross (M.diagram.center (P.vertex v)) (M.diagram.center (P.vertex (finRotate P.size v))))
    change (∑i : Fin 9,cross (M.diagram.center (P.vertex (shellAt M P i.val))) (M.diagram.center (P.vertex (finRotate P.size (shellAt M P i.val)))))<_
    rw [hsum]
    exact R.area_bounds.2
  · let gap (u : Fin D.B):=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next u)
    refine ⟨fun j=>gap (idx M P j.val),?_,?_⟩
    · rw [sum_idx M P hb]
      simp only [gap,←Finset.mul_sum,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,Equiv.sum_comp,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),mul_one]
    · intro j
      let u:=idx M P j.val
      let v:=D.boundary.next u
      have gpos:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) v
      have cap:=Classification.OwnerWindows.actual_gap D (D.rho_lt.trans radius_lt_upperRadius) v
      have cap' : 2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v≤11/25:=by
        have q:=mul_le_mul_of_nonneg_left cap.le (show 0≤2*Real.pi by positivity)
        norm_num [Classification.OwnerWindows.maxTurn] at q
        linarith only [q,Real.pi_lt_d4]
      have next : idx M P (j+1).val=v:=by
        change idx M P (pos17 (j.val+1)).val=D.boundary.next (idx M P j.val)
        rw [idx_wrap M P hb,idx,path_step]; rfl
      change 0≤2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v ∧ _ ∧ dot (D.boundary.switch u) (D.boundary.switch _) = _ ∧
        cross (D.boundary.switch u) (D.boundary.switch _) = _
      refine ⟨by positivity,cap',?_,?_⟩ <;> rw [next,D.boundary.switch_eq_next_start u]
      · change dot (boundaryPoint (D.boundary.turns v.castSucc)) (boundaryPoint (D.boundary.turns v.succ)) =
          Real.cos (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v)
        unfold dot boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
        rw [mul_sub,Real.cos_sub]; ring
      · change cross (boundaryPoint (D.boundary.turns v.castSucc)) (boundaryPoint (D.boundary.turns v.succ)) =
          Real.sin (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) v)
        unfold cross boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
        rw [mul_sub,Real.sin_sub]; ring

theorem realize (hn : M.diagram.m≤30) (hb : M.diagram.B=17) (size : P.size=9) (R : Ring M P full) :
    Nonempty (Realized (raw M P full) M.diagram.rho):=
  ⟨(realize_centers M P full hn hb size R).choose⟩

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep.Chart
end
