module

public import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord
meta import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord
public import DiskCovering.N30.Lower.B16.Individual.WordSymmetry
meta import DiskCovering.N30.Lower.B16.Individual.WordSymmetry
public import DiskCovering.N30.Lower.B16.LongCells.SixPower
meta import DiskCovering.N30.Lower.B16.LongCells.SixPower
public import DiskCovering.N30.Lower.B17.Base16.Geometry008
meta import DiskCovering.N30.Lower.B17.Base16.Geometry008
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
meta import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry011
meta import DiskCovering.N30.Lower.B17.Base16.Geometry011
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import Mathlib.Data.Nat.Digits.Lemmas
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section

namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Block000
open DiskCovering.Geometry.Basic (length)

def words : List (List Nat) := [[3, 0], [4, 0], [5, 0], [6, 0], [7, 0], [8, 0]]
def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨727, #[⟨727, r"2;0^:fB?-92n2eG6cP]%HbfQ[b#NpzKgCc*)u61P2hdSR-A7pn*?wcOq,w.IF!XZ$7#1[0:MJ*(W,[2NoJQ$]knBYyMWnPv-6.Tmp!h^g#i0B_z@6YL4ZwgIS]KAx#9CBD*MwN+K_Q=/eu9WU0]sOHK^&i(,hzxjy?4t1wt[~EhBTu^^7~6b4(JWGJK127zjLwfoqY8_7FEB%[2(Pgqv.pG60sKq=)A_PIIk-~yV*s1$YdMB-@-]_8bzXlS+KCIqT34!g/DC,0%vf~0OO5nPH$9?0LA=8$5_$5DdvU&(NV!.;I$qWvEa(Q77fd2mTKe~?1h(rXe/lX#gW8y%zM9h;4mM[4fu&06Gl(VK(U^MtZznGw_^XmAENl!Oe=*eH?d]UBTfh,t^L,fQI-c7.58L-jYdc!xQ#~uEVzwJjB=ae;~5aVO8=~n1MKh!TFmIYKgu.uOA^]T74cWJ*TyKXA/33Yf;lQf8Z0E&*ei0Uvsf~i5k~ig3d%*?:Ly/KpchmUR3ZZUS,NzWC=d,tU??,)SXvDbg=vlvWgyY*C50s/8;L^~sIdy.rj&5cBMMRR/&Z$_N2D/kOJeI((il=^Hz@3twGbR/LY:D^e[*.rt3hc%Mj$Cebfeu%,+N(]yl/e#:gqC%umz0%]?1.qe9EI:hh)0rT!zVXVK5-1(H;w3l2IDn8;?Bo(HpOkuJIeL8;ONy*aCPLb@64JBX/qzlp_A50J,BqW#B^uO~uZi(XATR..XxIvaBX$pjVq.!z63WQ,&bv&1/.%xoV9TBy;K?)#^:wnw!iXD[,b~s@_iA7F_Zt7g*Bk4.WjnO.-IB1bA3l-N%)0hzDGO4._$xYP2piHf-SIF6umC1voV*G@X8oo4R8d@&zfO!%4YcI!&oKBso?H0=Zsv.sDiI:i]tU45Q2*=Gkr6[:XJTf4~+qYHdVk#Ch6-@YH(+l9~.j%jh6o3kb%Ca)^R_+!lz^2-D1)[v~0u,24dKbLarLBXkxcm;L#OKbj+LSOB=:pJn(&c27mmo.1P(=/U(VuQl-xIM.s1+y&EsTIsJ*w&kWY@[A@,S0eP9/0a-_Q=qFRzR8udu%*:pd3A-?pzzzNI$%6Mn9-y@XhZu^7()mo!Hdy%=#8e9#u&ki[?FR9+,Wx_2T8Rhjz/s3c^d.:JY%at,Csr?F@d]=t@9zH5CX&ixu_f)jmGGWaE)jXjL45RzFz?b3$jz85t-!!5$4hsHxaDwx;vHx5xNW!]t:zWx)l+*5xS=m*b%nY09?5(viu;_Cz9un&med?3jlaHT]s5_UiBZqI2V9B9J5~xr+q#o/0R&@wrg+~5I@$nfOvoFgJAM;g669,#t:l88A9$e#%Xhd6Tkp(:@8q4he=;1jK;ecLqLCLTu3^^+fYV,M(V?y%tq.Zv$#g!bq71f9*zJFBXke^P9t.AZLA_8Sb(MDd%=u39xGoAsdWM*h&x~GSs(^K^EYm:$.@hktjY_o1-Pv32X[652Myv6lJp[EVgLhr6Vb"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload words = true := by native_decide
attribute [irreducible] payload

def block : Checked := checkedScaled payload words accepted
theorem word_map : block.val.map Double.Row.word = words := checkedScaled_words payload words accepted
theorem size_eq : block.val.length = 6 := by
  have hw : words.length = 6 := by native_decide
  simpa only [List.length_map, hw] using congrArg List.length word_map

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank

def blocks : List Checked := [Block000.block, Block001.block]
def words : List (List Nat) := [Block000.words, Block001.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 73 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq, Block001.size_eq]
  decide

def entry (i : Fin 73) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 73) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 73) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Double.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Double.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.word_map, Block001.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance Classification.OwnerWindows B15.PositiveCells
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem size (C : MinimumCell M w) (six : C.band=.six) : 6=2*C.pairs := by
  simpa only [six,Classification.OwnerWindows.LengthBand.steps] using C.steps_eq

def point (C : MinimumCell M w) (six : C.band=.six) (j : Fin 7) : Point :=
  C.points (j.cast (congrArg (·+1) (size M C six)))

theorem step (C : MinimumCell M w) (six : C.band=.six) (e : Fin 6) :
    LoadedStep (scaled M) w (point M C six e.castSucc) (point M C six e.succ) :=
  C.legs (e.cast (size M C six))

theorem at_site (H : Balanced (scaled M) w) {x : Point} {z : Fin (original M).val.m}
    (leg : LoadedStep (scaled M) w ((scaled M).c z) x) :
    ∃ l : Leg (original M).val,0<w l ∧ site l=z ∧ x=tip (scaled M) l := by
  obtain ⟨l,hl,h|h⟩:=leg
  · exact ⟨l,hl,((distinct_sites M) h.1).symm,h.2⟩
  · exact (loaded_tip_not_site M H l hl z h.2.symm).elim

theorem owner_wall (i : Fin (original M).val.B) :
    ((scaled M).Q-1)^2≤sqNorm ((scaled M).c ((original M).val.boundary.owner i)) := by
  let s:=scaled M
  let p:=s.q i
  let a:=s.c ((original M).val.boundary.owner i)
  have rod : sqDist p a≤1^2:=by
    simpa only [one_pow] using sub_nonpos.mp (rods M (.inr (i,false)))
  have unit : length p=s.Q:=by
    have e:=length_sq p
    have eq : sqNorm p=s.Q^2:=(admissible M).2.1 i
    have q:=zero_lt_one.trans (admissible M).1
    nlinarith only [e,eq,length_nonneg p,q]
  have le:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) rod
  have tri:=length_vsub_triangle p a (0,0)
  rw [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,unit] at tri
  have lower : s.Q-1≤length a:=by linarith only [le,tri]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr (admissible M).1.le) lower 2).trans_eq (length_sq a)

private theorem face_at (H : Balanced (scaled M) w) (z : Fin (original M).val.m)
    (inside : ∀ i : Fin (original M).val.B,z≠(original M).val.boundary.owner i)
    (x : Point) (leg : LoadedStep (scaled M) w ((scaled M).c z) x) :
    ∃ (f : (original M).val.Face) (v : Vertex f),v.val=z ∧ 0<faceWeight w f v ∧ x=(scaled M).w f := by
  obtain ⟨l,hl,lab,tipEq⟩:=at_site M H leg
  rcases l with ⟨f,v⟩|⟨i,b⟩
  · exact ⟨f,v,lab,hl,tipEq⟩
  · cases b
    · exact (inside i lab.symm).elim
    · exact (inside ((original M).val.boundary.next i) lab.symm).elim

/-- The middle point is an original interior site. Its incoming and outgoing
witnesses belong to different actual loaded faces containing that site. -/
structure Roots (C : MinimumCell M w) (six : C.band=.six) : Prop where
  original : ∃ z : Fin (original M).val.m,point M C six 3=(scaled M).c z ∧
    (∀ i : Fin (original M).val.B,z≠(original M).val.boundary.owner i) ∧
    ∃ (f g : (original M).val.Face) (v : Vertex f) (u : Vertex g),f≠g ∧ v.val=z ∧ u.val=z ∧
      0<faceWeight w f v ∧ 0<faceWeight w g u ∧
      point M C six 2=(scaled M).w f ∧ point M C six 4=(scaled M).w g ∧
      (∀ a : Vertex f,sqDist (point M C six 2) ((scaled M).c a.val)=1) ∧
      (∀ a : Vertex g,sqDist (point M C six 4) ((scaled M).c a.val)=1)

theorem roots (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (six : C.band=.six) : Roots M C six := by
  let p:=point M C six
  let H:=S.pins.balanced
  let a:=site (.inr (C.first,true) : Leg (original M).val)
  have first : p 1=(scaled M).c a:=(facing_sites M hb S C).first ((0 : Fin 6).cast (size M C six)) rfl
  have leg1 : LoadedStep (scaled M) w (p 1) (p 2):=step M C six 1
  rw [first] at leg1
  obtain ⟨l,hl,_,tipEq⟩:=at_site M H leg1
  have no (z : Fin (original M).val.m) : p 2≠(scaled M).c z:=by
    rw [tipEq]
    exact loaded_tip_not_site M H l hl z
  have leg2 : LoadedStep (scaled M) w (p 2) (p 3):=step M C six 2
  have leg3 : LoadedStep (scaled M) w (p 3) (p 4):=step M C six 3
  obtain ⟨z,cz⟩ : ∃ z : Fin (original M).val.m,p 3=(scaled M).c z:=by
    obtain ⟨u,_,straight|back⟩:=leg2
    · exact (no _ straight.1).elim
    · exact ⟨_,back.1⟩
  have inner : sqNorm (p 3)<((scaled M).Q-1)^2:=
    DiskCovering.N30.Lower.B16.LongCells.SixPower.inner M hb S C six ((3 : Fin 7).cast (congrArg (·+1) (size M C six))) rfl
  have nonowner (i : Fin (original M).val.B) : z≠(original M).val.boundary.owner i:=by
    intro equal
    rw [cz,equal] at inner
    exact (owner_wall M i).not_gt inner
  rw [cz] at leg2 leg3
  obtain ⟨f,v,av,vw,pf⟩:=face_at M H z nonowner _ (loaded_symm leg2)
  obtain ⟨g,u,au,uw,pg⟩:=face_at M H z nonowner _ leg3
  have distinct : f≠g:=by
    intro equal
    have points : p 2=p 4:=pf.trans ((congrArg (scaled M).w equal).trans pg.symm)
    have idx:=C.order.injective points
    have vals:=congrArg Fin.val idx
    change (2:ℕ)=4 at vals
    omega
  constructor
  exact ⟨z,cz,nonowner,f,g,v,u,distinct,av,au,vw,uw,pf,pg,
    fun x=>by change sqDist (p 2) _=1; rw [pf];exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.all_unit M H f ⟨v,vw⟩ x,
    fun x=>by change sqDist (p 4) _=1; rw [pg];exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.all_unit M H g ⟨u,uw⟩ x⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.MotherChords
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} [NeZero n]

abbrev Sizes (n : ℕ) := n = 10 ∨ n = 11 ∨ n = 12

private theorem short_component (sz : Sizes n) (k : Fin n) (lo : 2 ≤ k.val) (hi : 2*k.val ≤ n)
    (S : Finset (Fin n)) (nz : S.Nonempty) (atMost : S.card ≤ 2) (closed : closedAt k S) :
    k.val ≤ 3 ∧ S = middle k := by
  let all := (Finset.univ : Finset (Fin n)).powersetCard 1 ∪ Finset.univ.powersetCard 2
  have table : ∀ j : Fin n, all.checkAll (fun T => decide
      (2 ≤ j.val → 2*j.val ≤ n → closedAt j T → j.val ≤ 3 ∧ T = middle j)) = true := by
    dsimp only [all]
    rcases sz with rfl | rfl | rfl
    · have hnz : ‹NeZero 10› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 11› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 12› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
  have pos := Finset.card_pos.mpr nz
  have sizes : S.card = 1 ∨ S.card = 2 := by omega
  have hit : S ∈ all := Finset.mem_union.mpr (sizes.imp
    (fun h => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
    (fun h => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩))
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (table k) S hit) lo hi closed

private theorem not_rim (sz : Sizes n) (k : Fin n) (lo : 2 ≤ k.val) (hi : 2*k.val ≤ n) :
    ∀ t : Fin n, ({0,k} : Finset (Fin n)) ≠ {t,t+1} := by
  have all : ∀ j : Fin n, 2 ≤ j.val → 2*j.val ≤ n → ∀ t : Fin n, ({0,j} : Finset (Fin n)) ≠ {t,t+1} := by
    rcases sz with rfl | rfl | rfl
    · have hnz : ‹NeZero 10› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 11› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 12› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
  exact all k lo hi

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=n) (i : Fin n)
private theorem step_next (sz : Sizes n) (j : Fin n) : P.vertex (finRotate P.size ((i+j).cast hk.symm))=vertex M P hk i (j+1):=by
  apply congrArg P.vertex
  change finRotate P.size ((i+j).cast hk.symm)=((i+(j+1)).cast hk.symm)
  rw [←add_assoc]
  apply Fin.ext
  rcases sz with rfl|rfl|rfl <;> simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,hk]

theorem chord_off (sz : Sizes n) (k : Fin n) (lo : 2≤k.val) (hi : 2*k.val≤n)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) (t : Fin P.size) :
    (edgeOfAdjacent edge).val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let v:=vertex M P hk i
  have ne:=vertex_inj M P hk i
  let j:=t.cast hk-i
  have h : (i+j).cast hk.symm=t:=by
    have cancel : i+j=t.cast hk:=by dsimp only [j];abel
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val cancel)
  have v0 : P.vertex t=v j:=congrArg P.vertex h.symm
  have v1 : P.vertex (finRotate P.size t)=v (j+1):=by rw [←h];exact step_next M P hk i sz j
  intro eq
  apply not_rim sz k lo hi j
  apply Finset.image_injective ne
  change ({v 0, v k} : Finset _) = _ at eq
  dsimp only [v] at v0 v1 eq
  simpa only [Finset.image_insert,Finset.image_singleton,←v0,←v1] using eq

private theorem profiled_side {q : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover q r) (upper : D.B≤18) (cap : ShortCapacity D) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (sx : x∈shellSites D.center) (sy : y∈shellSites D.center)
    (xy : VoronoiAdjacent D.center x y) {f g : D.Face} (ne : f≠g)
    (cf : f.val⊆Q D) (cg : g.val⊆Q D) (tf : touch f (edgeOfAdjacent xy)) (tg : touch g (edgeOfAdjacent xy)) :
    ∃ W : ShellSide D,W.base=edgeOfAdjacent xy ∧ 0<W.k ∧ W.k+10≤D.B:=by
  classical
  have owner {z : Fin D.m} (sh : z∈shellSites D.center) : ∃i : Fin D.B,VoronoiAdjacent D.center z (O D i):=by
    obtain ⟨o,ho,adj⟩:=(Finset.mem_filter.mp sh).2
    obtain ⟨i,eq⟩:=(D.boundary.owner_range o).mp ho
    exact ⟨i,by change VoronoiAdjacent D.center z (D.boundary.owner i); rwa [eq]⟩
  obtain ⟨a,xa⟩:=owner sx
  obtain ⟨b,yb⟩:=owner sy
  have ab : a≠b:=by
    rintro rfl
    obtain ⟨t,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points xy yb xa.symm
    have tt : touch t (edgeOfAdjacent xy):=by change ({x,y}:Finset _)⊆t.val;rw [eq];simp
    have v : t∈Finset.univ.filter (fun u : D.Face=>touch u (edgeOfAdjacent xy)):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,tt⟩
    rw [two_touch D ne tf tg,Finset.mem_insert,Finset.mem_singleton] at v
    have ct : t.val⊆Q D:=v.elim (fun h=>h.symm ▸ cf) (fun h=>h.symm ▸ cg)
    exact out D a (ct (by rw [eq];simp))
  have left:=(Finset.mem_filter.mp sx).1
  have right:=(Finset.mem_filter.mp sy).1
  rcases Classification.ShortCaps.shorter_order D a b ab upper with ⟨k,k0,k9,kB,e⟩|⟨k,k0,k9,kB,e⟩
  · subst b
    let C : Classification.ThreeEdge.Cut D a (Classification.ShortSeparator.path D a k):=⟨⟨x,y,xa.symm,xy,yb⟩,left,right⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨a,k,C,sx,sy,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,Subtype.ext (Finset.pair_comm y x),k0,show k+10≤D.B by omega⟩
  · subst a
    let C : Classification.ThreeEdge.Cut D b (Classification.ShortSeparator.path D b k):=⟨⟨y,x,yb.symm,xy.symm,xa⟩,right,left⟩
    have long:=ten_edges D (b:=D.B-k) (by omega) hU C.toChain
    exact ⟨⟨b,k,C,sy,sx,cap C k0 (by omega),deep_free D C (cap C k0 (by omega))⟩,rfl,k0,show k+10≤D.B by omega⟩

/-- Extract the actual short side of a specified two- or three-step chord.
Every possible exterior face at its base would make it an original rim edge. -/
private theorem extract (sz : Sizes n) (whole : originalBlock M.root=Q M.diagram) (upper : M.diagram.B≤18) (cap : ShortCapacity M.diagram)
    (k : Fin n) (lo : 2≤k.val) (hi : 2*k.val≤n) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram,W.base=edgeOfAdjacent edge ∧ (0<W.k ∧ W.k+10≤M.diagram.B) ∧
      ∀t : Fin P.size, W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let D:=M.diagram;let v:=vertex M P hk i
  let e:=edgeOfAdjacent edge
  have ne:=vertex_inj M P hk i
  have core (t : Fin n) : v t∈Q D:=(Finset.mem_filter.mp (site_mem M P hk (i+t))).1
  have notRim:=chord_off M P hk i sz k lo hi edge
  let F:=Finset.univ.filter fun f : D.Face=>v 0∈f.val ∧ v k∈f.val
  have cnt : F.card=2:=interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (core 0)) edge
  obtain ⟨f,g,fg,fs⟩:=Finset.card_eq_two.mp cnt
  have touches {f : D.Face} (hf : f∈F) : touch f e:=by
    obtain ⟨l,r⟩:=(Finset.mem_filter.mp hf).2
    exact Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩
  have tf : touch f e:=touches (by rw [fs];simp)
  have tg : touch g e:=touches (by rw [fs];simp)
  have inQ {a : D.Face} (t : touch a e) : a.val⊆Q D:=by
    by_contra no
    obtain ⟨j,eq⟩:=exposed M P whole e (Finset.insert_subset_iff.mpr ⟨core 0,Finset.singleton_subset_iff.mpr (core k)⟩) a t no
    exact notRim j eq
  obtain ⟨W,b,span⟩:=profiled_side D upper cap (D.rho_lt.trans radius_lt_upperRadius)
    (site_mem M P hk _) (site_mem M P hk _) edge fg (inQ tf) (inQ tg) tf tg
  exact ⟨W,b,span,fun t=>b.symm ▸ notRim t⟩

/- For either shell chord type, the original short cap contains exactly the
intermediate shell labels in the designated clockwise interval. No deep
neighbor can attach behind it. -/
theorem sector_of (sz : Sizes n) (whole : originalBlock M.root=Q M.diagram)
    (k : Fin n) (lo : 2≤k.val) (hi : 2*k.val≤n) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    (W : ShellSide M.diagram) (base : W.base=edgeOfAdjacent edge) :
    k.val≤3 ∧ ∀j : Fin n,vertex M P hk i j∈Classification.ThreeEdge.insideSites M.diagram W.C ↔ j∈middle k:=by
  let D:=M.diagram;let v:=vertex M P hk i
  have offRim (t : Fin P.size) : W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
    rw [base];exact chord_off M P hk i sz k lo hi edge t
  let S:=Finset.univ.filter fun j=>v j∈Classification.ThreeEdge.insideSites D W.C
  have mem (j : Fin n) : j∈S ↔ v j∈Classification.ThreeEdge.insideSites D W.C:=by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  have ne:=vertex_inj M P hk i
  have hcount : S.card≤2:=by
    have sub : S.image v⊆Classification.ThreeEdge.insideSites D W.C:=by
      intro x hx;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx;exact (mem j).mp hj
    have h:=Finset.card_le_card sub;rw [Finset.card_image_of_injective _ ne] at h;exact h.trans W.small
  obtain ⟨t,vt⟩:=hits_rim M P whole W.C offRim
  let j:=t.cast hk-i
  have h : (i+j).cast hk.symm=t:=by
    have eq : i+j=t.cast hk:=by dsimp only [j];abel
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val eq)
  have nz : S.Nonempty:=⟨j,(mem j).mpr (show v j∈Classification.ThreeEdge.insideSites D W.C by change P.vertex ((i+j).cast hk.symm)∈_;rwa [h])⟩
  have flags (u : Fin n) : v u∈W.base.val ↔ u=0 ∨ u=k:=by
    rw [base];change v u∈({v 0,v k}:Finset _) ↔ _
    dsimp only [v]
    simp only [Finset.mem_insert,Finset.mem_singleton,ne.eq_iff]
  have ends (u : Fin n) (hu : u=0 ∨ u=k) : u∉S:=by
    intro hit
    obtain ⟨_,p,s,_⟩:=Finset.mem_filter.mp ((mem _).mp hit)
    have inside:=(flags u).mpr hu
    change v u∈({W.C.s,W.C.p}:Finset _) at inside
    exact (Finset.mem_insert.mp inside).elim s (fun e=>p (Finset.mem_singleton.mp e))
  have link (a : Fin n) : VoronoiAdjacent D.center (v a) (v (a+1)):=by
    let j:=(i+a).cast hk.symm
    have memF:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P j
    dsimp only [v]
    rw [←step_next M P hk i sz a]
    exact Classification.ShortCaps.original_pair D (P.consecutive_ne D.normalizedCover j) memF.1 memF.2
  have grow {a b : Fin n} (atA : a∈S) (no : ¬(b=0 ∨ b=k)) (adj : VoronoiAdjacent D.center (v a) (v b)) : b∈S:=
    (mem _).mpr (neighbor_inside W ((mem _).mp atA) (Finset.mem_filter.mp (site_mem M P hk (i+b))).1
      (fun h=>no ((flags b).mp h)) adj)
  have c : closedAt k S:=by
    refine ⟨ends _ (Or.inl rfl),ends _ (Or.inr rfl),?_⟩
    intro a a0 ak b0 bk
    exact ⟨fun ha=>grow ha (not_or.mpr ⟨b0,bk⟩) (link a),fun hb=>grow hb (not_or.mpr ⟨a0,ak⟩) (link a).symm⟩
  obtain ⟨short,eq⟩:=short_component sz k lo hi S nz hcount c
  exact ⟨short,fun a=>(mem a).symm.trans (Iff.of_eq (congrArg (fun S : Finset (Fin n)=>a∈S) eq))⟩

structure Sector (k : Fin n) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    (W : ShellSide M.diagram) : Prop where
  base : W.base = edgeOfAdjacent edge
  short : k.val ≤ 3
  ownerSpan : 0<W.k ∧ W.k+10≤M.diagram.B
  inside : ∀ j : Fin n, vertex M P hk i j ∈ insideSites M.diagram W.C ↔ j ∈ middle k
  no_spoke : ∀ j ∈ middle k, ∀ x ∈ deepSites M.diagram.center,
    ¬VoronoiAdjacent M.diagram.center (vertex M P hk i j) x

/-- Every original shell chord of a tight mother cuts off one or two
intermediate shell sites on the shorter arc. Neither site meets a deep site.
The statement includes chords of the twelve-shell mother. -/
theorem sector (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hm : M.diagram.m = 30) (hb : M.diagram.B = 16)
    (k : Fin n) (lo : 2 ≤ k.val) (hi : 2*k.val ≤ n)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W, Sector M P hk i k edge W := by
  have sizes := T.sizes
  have sz : Sizes n := by unfold Sizes; omega
  have cap : ShortCapacity M.diagram := fun C => two_site_capacity M.diagram C hm.le (Or.inl hb)
    (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨W,base,span,_⟩ := extract M P hk i sz T.full (by omega) cap k lo hi edge
  obtain ⟨short,h⟩ := sector_of M P hk i sz T.full k lo hi edge W base
  refine ⟨W,base,short,span,h,?_⟩
  intro j mid x dx rod
  have off : x∉W.base.val:=by
    rw [base];change x∉({vertex M P hk i 0,vertex M P hk i k}:Finset _)
    rcases Finset.mem_sdiff.mp dx with ⟨_,ns⟩
    intro mem
    rcases Finset.mem_insert.mp mem with e|e
    · exact ns (e.symm ▸ site_mem M P hk (i+0))
    · exact ns ((Finset.mem_singleton.mp e).symm ▸ site_mem M P hk (i+k))
  exact Finset.disjoint_left.mp W.empty_deep (neighbor_inside W ((h j).mpr mid) (Finset.mem_sdiff.mp dx).1 off rod) dx

private theorem local_sites (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {k : Fin n}
    {edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)}
    {W : ShellSide M.diagram} (H : Sector M P hk i k edge W) {j : Fin n} (mid : j ∈ middle k)
    {f : M.diagram.Face} (within : f.val ⊆ originalBlock M.root) (jf : vertex M P hk i j ∈ f.val)
    {q : Fin M.diagram.m} (qf : q ∈ f.val) (neq : q ≠ vertex M P hk i j) :
    q = vertex M P hk i 0 ∨ q = vertex M P hk i k ∨ ∃ t ∈ middle k, q = vertex M P hk i t := by
  let D := M.diagram
  let v := vertex M P hk i
  by_cases base : q ∈ W.base.val
  · rw [H.base] at base
    change q ∈ ({v 0,v k} : Finset _) at base
    rcases Finset.mem_insert.mp base with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp e))
  have qi : q ∈ Q D := by change q ∈ interiorSites M.diagram.center; rw [←T.full]; exact within qf
  have inside := neighbor_inside W ((H.inside j).mpr mid) qi base (Classification.ShortCaps.original_pair D neq.symm jf qf)
  have shell : q ∈ originalBlock M.root ∩ shellSites D.center := by
    refine Finset.mem_inter.mpr ⟨within qf,?_⟩
    by_contra no
    exact Finset.disjoint_left.mp W.empty_deep inside (Finset.mem_sdiff.mpr ⟨qi,no⟩)
  rw [←P.vertex_image] at shell
  obtain ⟨a,_,qa⟩ := Finset.mem_image.mp shell
  let t := a.cast hk-i
  have reindex : (i+t).cast hk.symm = a := by
    have eq : i+t = a.cast hk := by dsimp only [t]; abel
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val eq)
  have atIndex : v t = q := (congrArg P.vertex reindex).trans qa
  have inside' : vertex M P hk i t ∈ insideSites M.diagram W.C := by change v t ∈ _; rwa [atIndex]
  exact Or.inr (Or.inr ⟨t,(H.inside t).mp inside',atIndex.symm⟩)

abbrev Face (a b c : Fin n) := ({vertex M P hk i a,vertex M P hk i b,vertex M P hk i c} : Finset _) ∈
  voronoiFaces M.diagram.center

/-- A two-step boundary chord is an original triangle; a three-step chord has
one of the two original diagonals of its actual four-vertex disk. -/
def Faces (k : Fin n) : Prop :=
  (k.val = 2 ∧ Face M P hk i 0 1 2) ∨ (k.val = 3 ∧
    ((Face M P hk i 0 1 2 ∧ Face M P hk i 0 2 3) ∨ (Face M P hk i 0 1 3 ∧ Face M P hk i 1 2 3)))

private theorem cap_faces (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (sz : Sizes n) {k : Fin n} (lo : 2 ≤ k.val)
    {edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)}
    {W : ShellSide M.diagram} (H : Sector M P hk i k edge W) : Faces M P hk i k := by
  let D := M.diagram
  let v := vertex M P hk i
  have small := H.short
  have facts : (0:Fin n)+1 = 1 ∧ (1:Fin n)+1 = 2 ∧ (2:Fin n)+1 = 3 ∧
      (2:Fin n).val = 2 ∧ (3:Fin n).val = 3 ∧ middle (3:Fin n) = {1,2} := by
    rcases sz with rfl | rfl | rfl
    · have hnz : ‹NeZero 10› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 11› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
    · have hnz : ‹NeZero 12› = NeZero.mk (by decide) := Subsingleton.elim _ _; rw [hnz]; clear hnz; native_decide
  obtain ⟨step₀,step₁,step₂,two,three,between⟩ := facts
  have next (t : Fin n) : VoronoiAdjacent D.center (v t) (v (t+1)) := by
    dsimp only [v]
    rw [←step_next M P hk i sz t]
    exact Classification.TwoDeepEdge.ring_edge D P ((i+t).cast hk.symm)
  have ab := next 0
  have bc := next 1
  have cd := next 2
  rw [step₀] at ab
  rw [step₁] at bc
  rw [step₂] at cd
  have tri {a b c : Fin n} (ab : VoronoiAdjacent D.center (v a) (v b))
      (bc : VoronoiAdjacent D.center (v b) (v c)) (ca : VoronoiAdjacent D.center (v c) (v a)) :
      Face M P hk i a b c := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
        D.normalizedCover D.prepared.private_points ab bc ca
  rcases (show k=2 ∨ k=3 from (show k.val=2 ∨ k.val=3 by omega).imp
    (fun e => Fin.ext (e.trans two.symm)) (fun e => Fin.ext (e.trans three.symm))) with rfl | rfl
  · exact Or.inl ⟨two,tri ab bc edge.symm⟩
  · refine Or.inr ⟨three,?_⟩
    let a := (i+1).cast hk.symm
    let f := P.insideFace a
    have adj := Classification.B16Profile.SixteenProfile.Shell.rim_inside M P a
    have one : v 1 ∈ f.val := adj.1
    have twoMem : v 2 ∈ f.val := by
      have mem := adj.2
      change P.vertex (finRotate P.size ((i+1).cast hk.symm)) ∈ f.val at mem
      rwa [step_next M P hk i sz 1,step₁] at mem
    obtain ⟨q,qf,avoid₁,avoid₂⟩ := face_exists_third_label f (v 1) (v 2)
    have labels := local_sites M P hk i T H (j:=1) (by rw [between]; simp) (P.inside_subset a) one qf avoid₁
    rcases labels with e | e | ⟨t,mt,eq⟩
    · change q = v 0 at e
      have diag : VoronoiAdjacent D.center (v 0) (v 2) := e ▸ Classification.ShortCaps.original_pair D avoid₂ qf twoMem
      exact Or.inl ⟨tri ab bc diag.symm,tri diag cd edge.symm⟩
    · change q = v 3 at e
      have diag : VoronoiAdjacent D.center (v 1) (v 3) := e ▸ Classification.ShortCaps.original_pair D avoid₁.symm one qf
      exact Or.inr ⟨tri ab diag edge.symm,tri bc cd diag.symm⟩
    · rw [between,Finset.mem_insert,Finset.mem_singleton] at mt
      rcases mt with rfl | rfl
      · exact (avoid₁ eq).elim
      · exact (avoid₂ eq).elim

/-- All sixteen-anchor chords use the original turn order, with both
shell and deep membership inherited from the competing cover. -/
def Measured : Prop := ∀ {k : ℕ} [NeZero k] (size : P.size = k) (start offset : Fin k),
  2 ≤ offset.val → 2*offset.val ≤ k → ∀ edge : VoronoiAdjacent M.diagram.center
    (vertex M P size start 0) (vertex M P size start offset),
    (∃ W, Sector M P size start offset edge W) ∧ Faces M P size start offset

theorem measured (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hm : M.diagram.m = 30) (hb : M.diagram.B = 16) :
    Measured M P := by
  intro n inst size start offset lo hi edge
  have bounds := T.sizes
  have sz : Sizes n := by unfold Sizes; omega
  obtain ⟨W,H⟩ := sector M P size start T hm hb offset lo hi edge
  exact ⟨⟨W,H⟩,cap_faces M P size start T sz lo H⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.MotherChords
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole

structure Row where
  flank : ℕ
  size : ℕ
  forward : List ℕ
  backward : List ℕ
  weights : List ℤ

def branch (back : Bool) (root shift offset : ℕ) (digits : List ℕ) (j : ℕ) : Terms :=
  let cur:=if j=0 then root else shift+2*(j-1)
  let next:=shift+2*j
  let witness:=next+1
  let used:=(digits.take j).sum
  let d:=(digits[j]?).getD 0
  let owner:=if back then offset-used else offset+used
  let fan:=(List.range d).map (fun h=>soo cur (if back then owner-1-h else owner+h))
  let outer:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (if back then owner-d else owner+d)
  let f:=if back then (next,outer,cur) else (cur,outer,next)
  concat ⟨fan.flatMap Whole.Terms.legs,fan.flatMap Whole.Terms.faces⟩ (sso witness f)

def arm (back : Bool) (root shift offset : ℕ) (digits : List ℕ) : Terms :=
  let parts:=(List.range digits.length).map (branch back root shift offset digits)
  ⟨parts.flatMap Whole.Terms.legs,parts.flatMap Whole.Terms.faces⟩

def terms (d : ℕ) (f b : List ℕ) := concat (concat («prefix» d) (arm false 36 39 (2+d) f))
  (arm true 35 (39+2*f.length) 16 b)

def model (row : Row) := terms row.flank row.forward row.backward

def Row.check (row : Row) := DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rowCheck (chargesOf (model row)) row.weights

abbrev Read (α : Type) := StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option α
def readRow : Read Row := do
  return ⟨←DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,
    ←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt⟩

def readScaledRow : Read Row := do
  let sc←DiskCovering.Exact.Certificate.CompactStream.readNat
  if sc==0 then StateT.lift (none : Option Row) else do
    let fl←DiskCovering.Exact.Certificate.CompactStream.readNat
    let sz←DiskCovering.Exact.Certificate.CompactStream.readNat
    let fw←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat
    let bw←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat
    let ws←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt
    return ⟨fl,sz,fw,bw,ws.map (· * (sc : ℤ))⟩

def decode (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readRow)
def decodeScaled (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readScaledRow)

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.Block000

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨24026, #[⟨24026, r"0RdA(2m!m/5fBaxLl+Yg0CXcW(uj3*hzKM9fDi#[0w5$L0pN%Uv^xyU37q5N4?O_r*I0a6+Y/eVG24qyj3KG$1(xv)1rku-%El,VNGuvL*UKot6[1TyZej/~k6PJaH8Yf#$^80Cj#7PVID/rLm@on)0ZM52EHNTUDAs]EeMjK,CGNv*KbmdiiY%*+f5%o6a*oVZ4Q,MYvyIo2]BpbvgcUk-.yYvSLM$(%.8xv5%,[f:b2MR=GY$Ft,,B#A(J[lwW3BE^E)kOAkoD3x67kyRi4mO$=m^Fqz?NCa/zz%Avswzg&WHr;iYiE/BFKOr%d6yzPKZE)/vu&sUM^Hj&xPC^M:yPiJ/kd2N&o@0I7&cfq?y!c$wVVWA~aD*q/:Q,6(L;Fh7@?FSSv&zs#J/hK&@RMnNur-FQQh8623wJMNq003V~EA3zw/=TnPdp,3Qn%3g!G$jw(M$FAh/V@bTljpe^4jcc^74W!BEw*4Zg*R3P;4MaIXK-lgk=YjKPF3nK97xY6ewx5=:~W/oc-N9HWL8G#=,Twy$k2Bv&@6~!SF8f!bx[lJkd64Rl!?o/!Z/N58Cuu1U-f(K[^V77$nJ70?-9~RNnpBef+TarnS;)H0U6gu*bZVMy=:=6nt@](]x6#R]@FEUvLHge:Ns?W]TcxXk_&@*3@UmRe6KCV7tfBr!WFbRM~j*j=SHgJej5T4iyu,1qmWD3q0j).84U&ytb@[LB7@sNUJ1P=AJ4GoCW8G?VbNR1MU/[.w8k~U8Wq//1@$r&OnXO&D:OYsFP6(XosDrHoyRSLmSu=!/=R4WBYqF0KUNU9Z5kx;qeVRH2fv_yn=:qx[mKk%D.Kh;%9f2M$,F:F9U*vPR(2l+=#fq(%#SKv7IqTO_UFzpMMBGBbh3iu&2M%L:@LSX(kT%Bb?l~kz=-!8R-.BVnjfD?!eavdlC0sr?ftnH7EKFJfO@hgyAf3[OBselu_.s#rl0]-R15#y8EBSr2k)7msjYCVlZE[cKDnqrTTBb68^&JsFE59(DSa,afui-]R5AtWVOKuAjQKmmQyYR-.yvR;/(RH:CRSJ5g(kyIfUGNe]YmyiH[0SX[s!sy@L]yr:53CHDG!y;oFd^hN4,P8qTHjM)6;6C_4GK$+&Hi&G6KIPv^vsCCBH^*i0)kbN:d4XMMp0oPeB)PC_Ss^kZ6Xl;QV_@oJ3%jr#-+Ud.q*NL@iW=kSOJ$z7L]h](3AQlUT%nTwwQkpnVD,cPy$-iPL2gi&v4q#h]sO@FQDq[?IYf#+Jzz3sqqvwPvKa@~/4ey0mSoR8d#sIfSe!MX3.b&RMX()PSN6N%rSQH))8rr~R~?kSu*,~%D1,IE?di^DVkmArj6dmCA#j1naIa&F/T-BAQ42W$i,2II4EVV7VBu(w!a.D8!9gyoMoBLWm6FoT8z$szKt@rYq:vRtYN08@=Pik!30f,!Qm^UfWk9Nx0ugw7Wmu;^irG:s6*8z):5xz9-E6)]$N?j=42Q*t-XwTH+,zEZyAOjSTOaVJQDKYjJ&:S?19bt,-]KM4qugAoVh!B!vaGGT;k6puXdS,N$XSgl(6fZO;j7%]kaPt/4qRSRn8xQ0!RS2@gx3_4!T:IZi%c=GtP(i85sYo^Bb%6h;YtD6B;a]ev1,?cT;UUbegj2(Fx1f*jd**0aGjK6PFC+PRTU]yTOo0vr*k%3rhu&.tzO7Y7GSL-9O,NQA#(H/8htM%M-_d58.QcS)K_M%ivX~SIEcssc&=^.;zLJ&*ock=3;8VdpbM5UUUmFHyMk2u5J:9$$Cv&SMuN+X5eK;(p^qv]1gFMuF(C#sE:B3&@:2]jacLtY0/P?GF/+s*lCob&#i*~9%867el~SlxDn&%ES&EratChmAQ7UCrs#J/Bh+jQ&eR3D4#vLC~^Ahncjlr:LuA(fQId2GpFa[#.D]*joKN_eu04qcs=vz~=:aD=bWlOZNTp,VCI9hipNp*1xG!=1k[Srv!g]F~Q0rWnt?N@ArgU2cfi28L:z)+m#1Je3g4P_)t7jT,NFsYRpAT1))(bg5H9d?L&eUcXL%o]9GUtJF=W5:2er+JkG+^yQJ$_$T%&dbAU6!xj3wcuHa*E-TiHZfxueQPV1;1L7l1#]NgP%5~+0y^h,h3ft+SH6D[X@$./Nb8G;s^g7Abcy)=i!PXinb5IRXy.tkrS_UsDGOvs4)mzFu2^sUfWT6Wk(e*[Oi1A+jFm!GL;eXwrbr0UG;WqY[EXPv5P%qBEQMgKR13LLLKZKqc)en_REn7i=+23u._a/j08Sx%K0$os2kA?G-;w?MMX;zCd@_7K4k)@g-^O2_9yE30ia44!L#/LBMun!LHIvJDiQ!R,:^+6p9wUSJvQW[NMywhJhdAv[dOFGubcTERvEDW:.tHwl;t-$oy2!srtFa!p&HQS*/*L6ExXOilAhGvwO:vyDZ(bFx:R10QV))&$WQ29~O3pf]n3Ad)sN,72SALWeeA~Yb32e7;AGe6trGg[GnI2spL0NMZ&U)*(dg7n8;g4OVz^^~:.h:4-LcKt+6j=wsmk1*+p4gT9kn0qTvbBmXFO6Cdis?vgBXFTg(6por,N@Ej*$ib?FLJQE*&;BrGD/EF#FUbhi4j605z:%HgvAV!kYbP?D+OG;S-~/StCdosP%5Qds#J/_M5[52AijEKzHtCoGz.q^*irFf@)tGc$b1%[,l8$E*Asj!]^s:MkQWhx-jba1YO!&@HTNA+U(z*YCV]9SFm2b1dXKAS;k/*p2C-gf6%~!3G-%ZjIR4)j2QI~F*z[Hy:;?_T1qG1If3D0fIYw^1amhk1V8?ZcZ3R=DRe*vHqnjG^buD#=4i;(/[8iQ8Q8Ge$w57HkGoblR(SL6xNkN:IOFr_ydfGqT/jlW=,Cy3zW?R]9/T/@*bA#&bCb*T!TG3n&UNY!]DG%eq4I.4Pqf-z3ifk,+L?]mEDRM6)i,SE?+^^L?.1nZsq&Pa[-4PzKH@QWqN5dRM%iD%8Hb_5#1do!U*P^q5As,.N5/cnOKz0(8oQN,-yXPupZwdK=vZ6u&,%zNPML:iCw_8HS2NCoy@)tGb*]c;xo1(.%mfJQe(1dGd6J@5bcxpU,s-c-IO=)Usss!0xf4I!3L?d?rJj(U4@CHscvsk*2r9.P/m_89OH(8I6U^55apYn[95-~yh.:weu&8Av2YmPJ##xq%IQ3gACnUBpu.1v(AhW%Gfnv5;^V[R8,d-_b37lCCjN:fG(S&BTCnI*Tu;u#a.XDu0)4)k5wu6Chs!DU3zYa&+?]Fbh5bC&^[Xt/$3VRc+2@A^~RDz$?!^H9:tqu)9.&/4$fiXlM)D/z^nw4y[cFEd~^B7ql+LFvOBX5oG:gg[]NU6?u3*;eh7M=cFSq!JQZLnB0#Fi*(goRgJO@#!DJ7]e3-D&.?+[3jM0[vfJ=j$SHCD#dh!5U/aqDrG:aFP?bfa0Cd53?x$Iq48oeP(L7uP!?x~-.Dh@03IwIG-He?7STfW)?VX5:cRS9UkwBrqS/?G*wYo[Nrn7i5!rArU*HTk[vZ~y$k~AwXI+*!lEP[@1@w~#C[rQK5f3Q]*d)5uXDh-axsOZ5Mm3(4WKUvgvZ9%Mu:8MUvxitQ?,6,q3*X^lYO:gRvO3x!1^FC)8B0]AmU%W%7^?Q9S2Dg;BR#Wdjdw.3wV(U1%WzoyAX.&JyH=q5VqEB-Ib&iw=k72Eudkdr3Rel;i$f=xqPX*Nu%#D:f:R0b5ep!YkCiyEEFk645Tve)xF,v8osRcV48I8A?x(nbB:^W(+DnMp+:R1b%flmNSx?!q0AY*Y6:@pdDy2lNT8hb7AxD;ec@Yi/FSix]L@v1/A[yddNcgcBC;A,VKZ]TNK~EHHkh2yL5H?$xj*&s~Mdh6ON4B/xdNM9+jqY)0J~(NNyB*bI#wYl=]%9#ujN]XmD5q~0awiufkCqN-YzOfAB6*?R%8thd(Q[tSbj+7anWM[.V)EJ+c_^USOM/q-h0yd~$zWXo1;V+]Xp^[nQuaCt!A^=oF,B+%^7cw*T.oE)wO,j)GpA@[@&!2%c*o;u[J^_GF7WEF1QOC,71Uj/;TY92k++):.DMMGse7E!0(iLVpky._NrT6af5k#b1Zw.HwlHjt0y6Af)]Z;*aT!*xvQ[%0-_PA@7FzK~uz=+/N=FTtXqFL=DH$cD(tbz?.aCx1iSZsM#qCh1iqU%=6%wdcD=AClR^.(&ua$z]Rx3qBwp7Zg5CeT8@3V[b%rBh.1bl@]6c5Qt%!Q_?xT:l(!S4$p%o_axMa8JU,=It5sHK*CM~vC_BUlJm)GisAY]zxr!G;$~KxwK(K(XeFs8gE=xpIq?J4*@Lodb_56C&^Wzz2xnMiG]3vuaT^Ux%hV85+=wGApq)+M!Mocz(DoS]JMxg%v?jweam*w!UmdZ(V9M2M.u$471Kt&c:SCS2315I(BU%[6sjuJ+8LP2DmSExk~FEt!qvq7ic)N0!y0_#=rZ4htzYOb;y8IC9:m(ag3c5AUz&EC:2U!5SCFqCedT[A=A1~W)mFAm/vMW7Yre8C86KaF@?U+]b3kOB$zV/RtaGmpplYVd3dCBJh_oDzs(wo%DD.WB-kDZE,ifgVSM.H#AGkduO~y^Kk%S@fxreWS1JYt:aEKB1(,.G@pHmBC1JF]J4HoXD6RDwGjqnI,Qk@qh+Dvp6iCAV(_Q]y@X@qQi,3et1e~~x?l(!lp.%lMy=C]%y/gszk/?@bjd:R%P!KYQYgS6Jn0PfBnh!#OY?);vqny?-OsMOfb_7)s?@ubiq+_SD#bqSug]&gUS!n#~5u;;TV^!~_$@_ANj@A?R3o@Yls=f#3,ySWbI@7$X!^4(]EFGZ1d^W~C?0?AtWd@9^DM#^;Md6rASA0~^bbHq.SHy)A9RydbUA]DYUoMLKj7OIUgh(@C3N:GqbiWZoBcz!^ObYQYjFa**HX]X0T1$x8T~3t_5Mhg/FITWah4a,RLiy+r5~f*5Wk]%%L;nj%ilI-^&TH/V5(G*YSopCRC;A.F0*g/lvFHeWL9P=zgmDdv(0mwr)N6EZ-Ifo+6;tO@WH8Xh7Be_93!V^qi&S9L.!$rA=mY2[Y]rTl@;G__jv#U%E+_AFQeu^cM;j!=ALPL/xsjRhx_-Qm6?^iCC96H0n5Bq%uuZ^IvPbf[a5u.[j(QQt0byE(-w$MU%5!l_UCohm&3V@mBRlZ2rr3*Pg@h9MnN76%Ux&2z$-Gz6Wz3me!P2]Y0!Eo!!=4-y!alhpBF3+l/%roP5kS0vXi5^WRIml=O)OLdg)5ME2tZcAOk86G3wT^6$T)CfEYt%7FhlcrQ(WTp=:3%^Wtf/_ox7SQMF5MC3aKe0R=F912vLSD$XH6jaH?FOfmbVqlHOLzB__uG9*I*b&8y06&rGWjTqo!kMhJ*6;ifBS]^X1[7/J;3/X?q)I@9oLU6YQ58?YD,X:5WtaZrHCE3Jmjlwqk5D0/:k88TzTT#(G8XzY5Gu/h~vj,35p8hqN9),Er_Uxlq[WxX~ySy(+T4Ve1yW7cI?jZkHU)wr31psltTJxA9(:J_F)n$MlA[zNitP7UwMdh+Q_9lbLZj7+15&b3.?8lsFk+%^-2GCC~neQP+jfwq0yE?^V@m%7RlrQEKp0aE5%!L7s+%Uc_weR]D[8hp6tt_q:3-_-fUOcx7+#)ez8g&weXt29_x*l%TqP~Js)Fh!,.hj[3eNKkL81Yev6=XMFSB&1_JNy#ZjppoKE$0Nju%:ggFU&t];trc:t//#M,&=7_&[;#b7?vaPMHLgqUj,h.xBLqSKp/uu%^Ahnh41CdP/AtAZZE)cND;NuCk@J;C?~Xhr!YjiEkzZ-xW&-giOrydy=W)3Us(_VhLI+pW;MI?r7.3hixtzS)4E=5cC)HtEKq4TPK%=/^M;NW-IO&B#Rs:oKIq@o2Y@UHE+PG~qSBbXyWk#--rWAog43YYv!$Y)bfQ1Yo7FF:m4!$i:xP%PxZ&.flop]dA2E@UCN*LKqy5xPW&W)@)L^zu?AK$K5eH#xE9T,v2/9jNL!Sid5+T$5j5nXX=#QrY0i^AfdfJYj~QJ]qvC.JndUFZ-a2[+lxiTsxZTt]xpevgMp&6k(,#B7mxNijzxk+M/sCggaVNy#_IOM(K3K=2fQ!md;@F(6+(7sONxfm.OXnFs*BWC]053DoYK#9)a4?nl~yKk%S@fqeKaU^Pe~=Gggh1.EMwKvXRXkH):jj4SpAfnAa_WA2SQX9M7T(8&rOt0V;;@,%Gz:$Rzwk,B$RXk3cZ.YOvu0RNaCGJVD*gN0JCKF]Q9:cu6oSosa3NyA^9/Ejp+y79]VNz3OPWp*Ak*RNUf;i&f?@1xmHJ7s43A2~%:LuyMis&/k)0jFx(/VtlSO_AE,vh@L&&I;ykdRXUGyRKD=:^DvRHL5~BJY$,UuU7?+%NHI[!*olAvLokZIe+6,e1oI*arr9sNVsh^SsYw5#57cbD_f[v$l~k(!.9BU54tlIT)qS2BP4?yNeUSxpOP^09wcOpL[cdBCKMCm]6UIjQXvZ$n_q(cAOU#0wsD)MTRlP+dkgE679&8p@Q_5/Y5#/,n2Zb&0[H6.O)YV;nk(=~2ef8c4G:LeZT8pF9,@wZFwNQ.J+z02%VCcMxmB==4Kv!n,rbOS3/Kir1EU-W&lg,=i3P5M.&C0[s]w5Gk_-mhN9y9SI+80u=G,Pf[C0%CGYy)(skUfDye)M~N+^S(8K#v$g~w^hx]467tgg-bopIWbYVmZVqe^V0ikmxIiQU&$Jz3b!V&lIp$~G*ZOkN7g9a*kXiW-h+9JsN?&X/jD!o+KhlHnFLl!g+~6&,w07C.3Ih7qYmk!4]T,k/n1oq2G9C5pL!E+w~IuW/qgA=v3vLo]8#k[baqBqW6pL]JFnN.-t-C/(O]1YwF(Jz_atp3x]=1w=J4-x~GF&s3,tM0V/d#AMe@a;HcxKk%S@fvw0bSf^A$N,j!N$D4rLZO_O.fvoH1Oss6$MU248onkhfZ4Z;JL%jrL!^WbYF,Of95xM*:Z^sbE*(,R!OKSSI1?9c%)?S$WhdkX7J=6@)9-Nf*u+~2tHj72ZXEAYLabqbBV*wUuqz_+@Tqyv6/Qg4z=#Rf-voh_coT$1Pwl7)7hg++6G68Y?(x++69?P!6RAg=BF.vIqXvr6OEf#!LbN$ll+zBG3j?,fROF,OtTtQO3!Ga0n602(eYLRqe-U4oGPm&Zmof3G@c;f~&nz?0PTwTPz2uF~d1t1@v/1?C.seaf5MoA^Ol=&5jJ^l#vG*JlwfS!=![kg1l=PilBNQE5V!B]HAf_m9jXN/mt0c-])/;DeC/de=;B0PBu@5F7rY5#/,R*dXn-=0*j3l(r+0xP9Q2chOx4G%3~YAhGXxgxzV*vs!4H(5u@L1Dgron0IbD.sA^jzN^fG.&9twL]BVVQWkf6$R*h5$AzXRYyP6[n!([Ijd@uX)(;OD9Eg:sZj=X38N4$7]aO,W-Yd)%)-pCFw7^$,tC8VhTvd1T9kA[Hnrm_5^k%n,+*L0L7k!&*e,?HlFr0URIGH[EduJ]+se/+u3nm59I+zPLDoJSsT3Rsi-5qY7/?*d6AGf:!(nw1=f.ZAPz=A9(h=+idBWk$XNZ_Zk6ggr/Bx39B1RR%n_eA4i]H]aHc04ZljRa(c$^/zffy(RQcOuoB482_?~wz%u2slIWT+KFYsstM.Qh1&z:x*:h[^s~#b._bf8jv/.07D1xGxDGSX;YviqkR1.dKyo]ZY?]YC[X?yjQLb8Ehj_B-fai0yXW&t6gEbJvhsaHZbXh5By.fnT2WPacE.fz?aeUPSPr8*y,*f77T6)EbU=!ez3zvnT4%BF9jRCt1,.SwZY1.B]fxAkfxCwWINRy7#*w@A_DBvGQl_Sb@]CyMUyJZ-SKMWVl$H2EPZ.KHq8[jR~[9kb=gXVdhoB71R,+0fY-dx-du?;YQ09d4#iwk7XVwXqv)AMFy^Qyq56o!Oo_Wpj_b@X@RG7^-4L,JQE?3rHDI[_Vm4J/;]GR3:HN[SkV!~RY;BgVu?lGlqEbf5.p[4!r-Kd@-Z[9#E5=7NAYVAItW_EHJg_8Ap,;Ub2&?xj=nSF_KU&)n7N7V~03X:Apg*pbJ4a8f!G~DK029D^fYInEHhP7TYN4XaU~pNF9Ja%PWum(y]8uuJ7l9)=#o+S^Eo:cD[_^h1xTp#c3*_&.5F:wp?$Imv3CIu8vs]6c2~d,=Z~d^_JO_R@?lF#?AJ%EDe/INXj)WH=.qcb44d)/]dkfMkAdiK@Hm~,A7TW.YI3dSNe;bHh6#x?!aFU;TGfwox1:zUZXb1=aLKn]w*gj&+d5i0e052f8&jEb$-:2P]esed2EkE#_o.Xx=]8;4SSxzms:*jm^.BdJc/8rNBRA$T88mdCO:6pznsxwx]4;0ob-*4TE,xpY-Mrfep#ELd(mRv-=KJA6VyRd/^d.suM)jUJVnL[Q4gjsz6HBRHlgFp.$%029Lv6/*0&=;XV3P#=uq1cczUVMy+5V[.~WKtoEWq7iZ;dI5=lI_!Q/wuzj;VdQwSute!/~lHwd[PP5oVA2YcVi1!Ub$g8Y[O%EtcPxNUYF/;[7RvNe~K]ze~D,94kvK5NwA1In4iT8wWbIn77F?]jkEy!^Ioh@xadiWD15!rh4*@zMsT2JCnJQFR7#3=Y=89YIT^PgQaV/2@l-2%LJ(n#=D*~d?=)q?D&#p]Rf;HYs_*9R(.;/Me7d8]V2BAB^KsAs=SuK4pujCZ*~IK^t^Tm3:PX;/TrIc,tcf-5D+AfGxX94RxH(_3JK*)R-Xqz;t6yL:sy~sf:q6E9@_&RFV8WFP(Cg5+0lD=w&#tZ1+LxxFYUcf+[&2G5L?bwm$h/xrg1QL2X$(lwBmdE6,sxgAnJX$.ueQqF,z#C].LkV2RC*fAXV!9.rsCb[q8lPVu;jX*)[03vYuU734-Hz]Lb%imvxloYMb_.BOOnf(21a_2g.x!W4scw)sBkq$UgO3_R^g-9hn4Vp%,nI~Tw=)=bZJK6LPeJ@1$sPISCCohP-UfBUv~yc%a@:51Z0uGNhwJrk%Fd4BjlK:Nl5uia6,b2KnyWNXRcMq$JQbjnNlI)KmqoO=_/~M?N0dGk$k%au/s[ZC;BXx%8O6=VG#UcmKYanY&p^QGa_J$ZyG-NRyxdwvWBeH(b[Zh.?;VYq$.b_(#1hXRcJPT&B)MKWBDmq9Yr-s0Epc#]H-C5t,;oG)j$0nXi7RQxg2N@CBs]+sMhutvBVai?IEbcvis()SQZU8HWre,2HAOce4eS]=L81oN:T%ko3L#IX5#dhyFAfa[$.1.Ze@C@m0]6iYSO*AO3J9N+lH*60@E5Rmst_4tR1fL7G*I.pV6pnVP-(#,;tQf4S9D#6E;Yit_EtT/$95MO8#qt4aR+7g/1[ZB/_sp3~;=pV9*9u%a@qW#AJ~O%E!bb2^*qqJTg8;l4urJp&PoqF4*-oRK:!60;bs1vbpn:./iiwtQ36@]uB;(GxG(fFL0iOmB3O9vQ[[]2H9^kEo1]Xu~):+F6YLBPEp@BVdH@W2g3=!sZz!O4y#Tc1iTDtr0~ba!4/m.v7zw=qKAVHUl?u~+J!3vO*LKIWW4r98:VAF)Jofch.EV_8=XdH(KzZZqBd-=ExqCCjL5,T47DIf1.&0dNuDSvKeOKH@0wN(BVgsPEtdY/=:rUYb[)eLV.guy!q)_))@P56w+ihqiGYc6+px-j7?JR@)np4jPYw*&3Ncu(G$?ijNa.z?z(Wn7jte3fj$@E.)[.A(nBB.=0?q&g!U5P?cjh,FWWDeMBSek]NeVF?j_)Rj87hR7N/ZtI*cB8)$/zNg?~i.w[b06.hHM=a2K!_Dae3rJb6-nAG9M7Wg#+:+kAZ3bU=L$PZ@;tw7lzHTL2H69WZW@eTiVZPS4Kyz5!)m#-5IHiuG+T&[ovs?Dgz#xzuaf#3e7?q!vP#=!w@MmA/4Mc53cf#[,y*(qBm&.j4:fyy_VP0XBI/FR,#DYWmxZ9ao2-LTDO&Z*IX[gnXe3zwX:sP%M$CInz(vcF/x(lwrD2b8=[N?X5_:ObbB@Enz9-?W?3g,%ap*eO:ngi:2?8G!l1d3FlMwwRL_:GDFwl@hpsSfkla]s+(J*qROW:4$pn8SUMgI9Vy/0*8Lg2e$YJT]fpuOL!Al$[hZ%b=^N4Q0BqTXp/E*TlNXV;YloEoTs8l5^a]8zFm2wjFdgVl]W$zHMl@I/FdnI723+EQSL^WeX0r6rmP(LOg#_/RXqPdvZ[64U.q,;KNW,p=Lk#?nnWurJ9(HSjO$7ATYfvUL3wu-)vixIRQr@6eKJh7lU%Q^oq2%K@-2Z56b$88_Lu,i~M+3PNBVT?@^Tz;H!.:QeIu*RVmu?or33C$~LS!]+CW8W76:_usaD^[sCOd:TP)#^[Ch.vciXQdLDXY$[1y$qQqva~Rpl%s^fG~JoKVWm3Fl31~B;6oV4c9hFc1i6K2X41sN,?Y+_MZ)k=y;AXV5Lfw!K@&&0Lj;8^gig::n.RPzE=UQMbnzHS=#Q8QkZc!$r5!Zk8dFi%=//!/3+FOlz7ZND$oUSol7d)RD+++65F,p.@3RabkT0A;k6RyD$B!SJU!KDGd@wue56%Ff1*iTL)vP+5/n84r8NPL~g.!TXCAUWzWY3*t1@Cu*+O94mVy/M?Qm%2[!I4MKXC9u~IB1V4)&4~G79AZDP-#ch^A=wJdf3r1-5uW%;s7tvA(91n]b0S-*iJ@zU4?F5.AGV*Vj8I)Yl?oVLrTTI:(Zv]onSCVvBL^#q=~?zH:KIWDcPChQUmj&2F#fjqu6-*iIbU5CC7?/zPMZSg.J6j%z8@?=+Px2KEA@KL88pAFNcCK@.-qQ0dfu%Tk]Yp]ItK35l0c,fFV.@7bTk)Jjj8uT^]cUldeE0knooiI/=kPewl.Wi9L+*m10Oo@vC1lBV.,wRmqV&EpcTwhloLjsZt;3EnfBtpq9y/=pUUD68/-Q?N$=piF,JOf+QoSm/B8)!h!h21L(B:I2UsVv93[N)yn]IYjl9R^Ijf~zF6~x6?:(]zqJ]tNyn2Q5pb9=R1OTbe#3XfSjY$zFXYDi00q4;RihVOfyh4vuIRFXgUdsSh?JLcuo$6l1JmnS4Q_NrL@nA_xT0@wAZCKhwAK~$8ChWMd.hodXvbHHj&+1J2Yrm%vnk1AB$2?!hBn=p!.nh/g[WbnmcENFTkpNt/.lvlo,M5!1:h3daKL;VLIKfUDXRW2hzNmkudDH11]yF)fP]Ewh*d&FLf!/dy~Uc0N7kHJs$@I0?izX]U3JCH0!N(;hI!C-GL&U#lQ@&4AS:i,f._v(Y=[v/0b3*@GOS3+F:(2,U$9=uVjz-DgkIk9rpmv76(XoZcTYsBo[HPkMhJvnf%rZw]^X1@9ZbU0I*4hi2*kp~Z7tWo[bKgYmF/[Xo1Iv838k=v@[psXG8]*9SP?F)$Wuj(6afQh*$~F!4leM.T$A-$LcpQW+5vPp3bxR]#*yu2WQXB13!1;B7(:w$L0Dh#8^5][ci7f^L=%tyioubc#9(#Kof%eQ9Zj-y7]K;tB.P_JWi?C3F6UY_7P1cB6I#m5BZ]-fCX-;q*N*Lw454x]X:gyHKVhQ_F0WOVe_gdw&bYcQ]60h:m;iM@KaRr^r6NkqBBXRK,05MvN+]WbBA#NuQv/jAbJx1.0/P5nNp4(DD*H1cpAryiB:Xd@NXuCspAn+^7%RkNW/9Fhe5-az3^aXKeS#1_6-cv2UoUX66=tD(NVT/^1SEj=N^]hAo_&8oMhKBjnhZWH]^X1?86rZ]%G?gf0;(@&-h;P%Pz[meE7VwjG@.lvA(j,)-~rdT%(xyPAlCSxgO[M7j&D:^*6qOttt^H&W:N!Km7+_))U0Uk#vDB29(iKkeETdVWGrbMa/2mYOS_f1ON=2/i,ZtX6]8/BAa@cOYj;1@nLNKq5F5dxCVVGLCq=6HX3dt^&oT]vw8uDs(hY9^T]W(uI~m[5DO-toS/cqy5yhM7K/t4Z@u34WqYr0L4U^aqsu/qATz?u&hOR6]nAFz[G:p)/3ThbgZ@u=,kl;6^qelw_$O_pkj[bL_yAbH]sK#K7=s_)CQ%K1ola)d[L;h&wm[BMW9FP&:iJJvQ(-:45TOk&Qk=ZUX#t&RzK]&O0IIru9h4YSBkC;u=f%@/-0JQ(Y5]Cv+Inh6MOH2&36&kX=JRD]t7tC1RmJDFGz%kzH4.dn+Zs/wG=G~Kcs%b&W69B[yO36!wnwTYUkfIEUa02MjX/99xWRaFooR9la9x7-H:QW*.0sIN56/U62u~!B_PmLPdY]-tz8ij#oR+tYYQOc)u,:Q@=1q4]ls_0CLE/jHN$,2(@eUXq:@qKiG?t.fLWMn$[Ynej2MNqU/vl(D38f0.nsp0Dl5#:)F?DY_:RedfYQChg^E(-l4aX~!jq2P/cMluo4kQ8m99x$ODH&/K8!9i/Dvf?=u(%uqVz/As$ftxJBR7lw)lofJ3LpE,pl##,4A_GX/!xSgvWn6;1%Ary!74o)JDuq.5=ZQ,@[Xz9LG9EwzoTJUi1?vh[ynI,V6c5k&;;tEnn2Z83uayd8HCt,67:[Ama&X/x]y1_ni?$/~6TpAojUB6F7aXw5v6N^rBGRNQmpWxz:7jglr7l2PEFd&p?kMhkgpMS#W1XOJm?W8L.fHn/0KaHu7bc=J2l(Ye6^aJq2R*W/lfuDTHeEzDUWXO1+QGxDo3],N=z,lUJ/StN$tG@TC_XGe,xiV?Rr*#P,EQkNrK1@rE[D0lzUs[aMct3Aexe_9di[1h&vy]X!5pix7%Bl_xRJF$5pDGw+y=mH5qYQ)Bs#fGt[b39yU]3G=!DA#aR(J/ZyZZ88Hb@F!r@Z(MI$a+Xr:X8AtoxsVm;tx2=3zZxL8q10fs2TD$g&7Wk](IUgzK^9xm;j8rjPHx1v,=AiH%h(efA9P(M9B4HlpHqCtqrxWp.ngl:lx9fc#&:e$IWYBN*;jVEEEDu8v#M-/zAR^xpcw+Lwg9MYfb!%jU@7Fl3CmsfTV0yQKsPIO=*HU_0%SzTa@ZzIt/e2py;KXcWL&n8$_O%1x;s;5M^nOf9aQM*LdNNU!VAxAVe+yE*E+4)zn98lkkdY[.9Wz4b~ur.[g!((ghP0fcc:G!3Y.ZTH!Yl;)pIg+!L&3J!H/4?,+IKKxNar/ZJIL9E+1?EbALG)_,fLX4[QgB6W&IN)rhO&fkE^6MOSa[aHU$tId7YVek4XcVkUrs.tj3Nc1i,v5q(M_?^-!IWu9(bjZgq(zr-YmXz1]k7N@WHyj-zy1m!hR/Q?vGbfRY+R:cFO0Z07o#s0r6rpP(L~p(,xoj!pQ*He99(r#b$^;VlozC!h;dS-OPh&D_/]_ZE?Y3P-=H]TOwl=%K=9ak-#)TF0_gZIokfdHmaf;M4jYexLV6FgaS.*#N$X_kP+6HqpwIh4qsZ*KrC.J&=nTM3cCT=D+qX~G#eyCN1Uj]*+;;vG@E%Rc~p;cP=s&83tW*%vD!pWv6?49hW2^S8HsHnZhrJ?m7muUDQe(7GS/~~,q^f[S^G4h^1SfGdl2m69kGGd$kA[[A,;SxWdk3ubQdu(6e9r+P+;j/A:76i&k1;3IOP5a=t_[MMZ*INnj^8#+B~TPRA!4(m4Y=&B@)WBM+zYut&xI&P9%h+]J#_3FPup6d&Ojk6-d5yh*#z5y~3.l!J~):?P2m(Pr#A^#fZTW]WC4cT7Tg]93w+SfTRbCsNY(S+7IJ#.2-CY)twlR9R_LiLEQ2&c8&~=Z,XOH!JXS%$^kPKu%h@E%D]BSD(fCXsQh7ys:-vAf(9Ju2Jm9+aoT0YtU2%xlJd#R(P7n$Gg8@=UZgklS3[_Fal=Je+iAmPVNj+y*(oYx*0~q(fKdVr&aT]vGW]DjB?-Vf]:Jh9[&m&-oIfr1h+&C2D~~L:PYks0Ie4~9/Ya;.9/~ibbJ4?ubB9q#MjWhK-K*)]yjc9lLSaS3ghd8WL_g=C&+K~;E]TR+2v,C5#xtvo-?H19+36BSu!94aQJgJ*RY:6?lojGO75F4.lF^i/DI_PeKko]m1=n$q!ujnHe2SYKz(Z$m;e[S^m-gSD(2t7^!h!h^:0q;~f0O^J(ggwi*sn7h/s$&9fB[%Q)JFi/v50OnVKELjVM^&RW!o^]SqwRb-FaGlBg)%fjBN!!]fL.xW1$6EjZ%-,057ptctDN*(rOFh:U8iAqRhw]HZ0W=r#HbF0G.Q&7V$Yu@z&yziQ5(z0_s_KL+=+(SH~4@g]+u&[P5.kf&&0v-]Yq#h#,:UCxHHuv79OZR:.Kcl$IhonJ5Hkqa*+q!xu)vY/y)qzQF^iUV#miuVjP*z!l;u1c)!4.Eh5JepXMzEkE#_it)X2G(xonJOPYoCKfbq7RIf6rtN66Nblwr2V#j(QywZzU(1:Hd~JwuIx94E;5kGkjM!S?JGFEFSzyW+V090,A1*1F[0Z:W*B4z&Z$Wpl?gb;!FVO):[yk%&WGFeuULMu,-5Fm-.brNI3O~TUT7$orK.Q-g]9YK#WMcA_EB.^spq52(2wGX~!-rd,MGCz5n+(XBYYMeN3fN4qS[]r:KL@d*A_*EWvM-WPhr[z?MaK)v3(hG53@V06DhEPMprVM_BVYa@VWRE95$InL#,)CZh@uRxjA=OL8VYmRi63yU8A8L#9E@4]**GMnB0?Efq[Z$5h_k^PSoJtkOTh*%l=h8_h)%[rmGYopEG1-RN?!5!fD7#q?NKw.hyc8W[wxo^!h!h&!hp2=XcdVDv6~;h7fS)&:x!bh8CbH2j.j3LO4f&LQJy+H#Ilt!V_=?BL!=JCw]Zbl*g^EJseovBF1j/eepm^!Qu+gA]1VXtO0dU;IdBn4].A9~3R;%GFM1lJvN9*ZEu$exF64h+!P[14t,5l$np*f?:~IK.8Pi.Ek#:&0;?AA*NNG0]qiqT=0jHAAnQa]Qo^HB1&hsG2,Cb+NTHe*K9*D$hYsN?AM3@Svu20!t*%u6WQR!/prp5:C1c4NJ]QOkXyhAJmSx5z$MhCwrg]2?K#H3S96kQs]cDsj-H3o5b75r3XXp*;hu@Y,4SB6H(0azk-=_=^MF;MMwJ+l8u5WagP3+E66aj)VciQ@nmJh,ppxrOtZj1dVP7gT&$]uB;,J/cY&J2m0_f&JQF#kd9wpsy!VElyI_HgeKLnJK*.#c@b/b-Qdy.-TN7x[$H6OKi_h[K9E?7SL$FD5,LgaO0ceqZcj(%8)8O#ES?q1CTT!zaT1aHxz4*mT38WJHTs(4Ox$)Sk5(]DTB(f&53IGYUogr,dHQeq%6aJSt-Fyr[5(oWcAXb,h6xy,%Y2QW%-,]twwVHC01VSmn$)N)q!z3!36Fu.K/o*EAoYiIt9&qa(cSsNea(RLewk4QACqi1s*(EkibDg3^9F:(yzvDULeXP3@:sK/z(Y#$$?U.!VA]$EUI];(J9fEGE!8CWeAQGNYP];m0~PXQ)P?h5Msd/Dy3+:k$&k:1:k]7%duT5rH^59780gHD+Oe$uHMmBo&x#BY/@A1-XwT_gaBH9#0(b$7@/ygwc[8MdeAnlf3l1Q&Q=i0ePmGUDq]x]mbOy7qCd3blsXVL(]IuhZDaOQxW5KdG)t3)M+veJ7O+4qP^,)*W[^Hb9we~vI3aP3E(0Waw+kx?RRd?3-M:X;F,pa/SaD6x-8wSfSdGIN)q_GkDgz/OPa,8071*Z1:m~A$W,-T[jqr@gC~3uY/[%+ywhP6?:v#?im&&(z(-k@Th$+]a8otf&B2!$fS02PJIe4d4!~pEP%IHaI/v5L$e8;.N+yx,81X%P_wdi@Lu6f-EPL~C9Nkl7&7hhK3vfUyKq;;9t$w5#flma$RBPC:vOi1B4P8Bjv%pYm:+):=epY(,(IM:Q)q*O:13:rQ]nhhSw=x*/v+bn$u]uB;/F-#[9a,fHRb(.6k*VkFP-anHRSfC_3rB$t.Ze9R8i(#SGlZ-$[EOqE/q.:6!2QOZ-hS?4v(?U$RJXMj%dzE7Qc)WKSx=ZSmK*y0@5g):9dYwxjr#7ybFB0hy6^h4a)#BjxlEt6LuGAga*ZSS-u-)cD&a]V7/8:UIU?xU3pzS0#tbOEYb)P_o]*D[T+S+Y?lDJONzGC2?8qMM?WJ4?^7l&&EAXTN]R.E7bhTT?x)x,YF3fkfVxQZchFkBdHGhCu!nIpLpV%J(JgW=&[QY;IfEo1@c/mOx.BdpFlA51e4+3#s%LQqIrq;eMi8AT(+n2rq]3]hBc3%bA3s8q@iNU=a;/~6F+!Czs1RES]F8a*.m[jO+5?cU9&KXv*+7N7V~F?I+tS^;_1Xd6~?oz^NT.IWUjn/)R72WpQ6Bak;-w+a=Eh!q&9knAApIb(SFjTMeZl?BhtEIFjK7e/QOf,@I+[5z?a]@K:mo%9M/jwDs0fSwMSDlK3Z6k]dU(iqDSh:UY?z_9HYnEAP/t3ySEpY54Su(bmD58okg8RyZkqd]9_ZN0wgGr8Nt,kfJkDg(Yz9JSS:.)F=8(X;6)[i[^YKz@=[/3hAc4pXjC%ZPKAB&EbIaUx3M*0:K5Ut+_fB*%VSMJWtOg/^vHh.RK=cXwU&7X?;m/Szv1UqJLpbYcmCj0SA65kw.ovS3Qd$qX7gB2q?QV0=wyF6!]&C(.fJ8BrlpU-I/])*x0_IH)zRi]rc+5178Wf%~MlFtq/^4:LvbIKewB:r=[JcF4KPFtI30wOQ*26D;:Eh.E^jW*uU+XC_WyfCm[Iyz1G9TyYe1[nHUH6@~;mTrkfIian!,jCN7]s@14x3f4rbvuov_8stTo,QcsqvbC8-RbGvW4=NjGJ*:~xEqQ^aEwc3s$avz88bEyr=AkGvv:=K9D#0iF1*kI0H)Pq.&Azskwaj[U*dSX^,C05vjFn_Q[:?b@1P:y+9~JY-aNdgLpt!7k4_M%*p&uiz&q*4~ZyivfkVcoT?~0TO)+*traicvFS-Za,H5XAK9gC61Bte:_#eUrx7$hz,Qb,B$1d.YRtE41@oS@j,Wb%$M)+$6(wvdbKu1:!^d[0QtRDn:f1x$i_/UK9PF=19j@Ru&VY5#/,FN=;MLW6W4yZLA%-b:46JLtw-ot5CQCZr5mI!H=H79m?sQeT#].AVdQ1z^(6X;i*8yzpr@io-oKINm=O?mta.(_[.XRbs=Wt14SAO$/qdA?31Cj-GSjV&G~)6jltQjJ?h_Du.dG&U-#71qz+9+gWK,YBF:yy%gUJ(F0.KGUMixsf@Th*K^@b(9slTze@v1:!OBXF2uR^[m*n99PII,^51h7m&m0b#:.kM-(_GeiE%tKyR?6?6lO/nQjf/e8,._fMy&]IFnn5k0C@hBUg_.M7YZ*fBg/@)UoUV.!/eTvhQ;?H2^pu5]+-ScQan&dr2LSQVv+rXzPN!HAyPMx[AUIr#/b#r=4iB*!F/QaW9bHtpnk?juq]9E#JoY6yU.GvTFh?()j/)SD#!W^t3cwvzXWy5k7J^ki!SvQIu$kTI&wG0l9pAf)3(OLTUA[lD*-eu368Lye1Fsn0Y)^jI!qC17V25YD:!Pq$q+dNlPz39M^?O^:c_hLmkiCp-~w-H&,Wi$Gl!#;jZc[mG_JoPAm$%buqM?#.@DIiv71c15=/L6o1SXX4zkN:*BNaAkmYlyeQ53$JAMNvf3Fn?eKv6iEV)cQF#B9T7Z;7n0IPyr#s2hAnNWIsz*5shO4~(KQb$JIB0aU~)&qZ9FSRf[KbHvhjwe[)IC$@SBe9t*L]SLQaF!C%5g-c,fkdr,BPisALi]GQm)nAg=)9U[;_VrpU$#R]+#p)gIBF6vh4ZW$5s(5ozKjox^H6U$]wMIX]P9EpT18a:bOoYtAMWrO:-MGtb6XYexT33s)V$^q#[FhEinE7G*syZIt3]e_XpHR/Ru.i02FxKR6M&.RzCgk$0yp:ooYV-6P-d^aK6++sm&~Ac6L_4[3E)3/bX,)xfc_2%*PQ[:m3Ygs/m,cPWyy.6ViMuCxT_;Mu3QO_FT0^BB16rD]*$C6dH?SY6fzmIC1kLX/gGkv2gv]hFvSw[7i)0:-6z,n[SBG3$N-:-y_AYS@/WSBAE0ZHi%.M09Ry?3pAvmhvr~&OB5SWO3m$y9O!%.*7.OZ8qquOiEF2XXt(Dw6Y&y6)4@TH!Z1C2vEi78zyYo*qi!SSd2G?j:MIyI?^6agDYJ:)!3#S_oBzcU:ft2vJ68REUZWhHON9.zQ,U[MZC$3,_FVpJYN:Jx[?Ukw_DCk^FH+eY?Yvb*Dv;]~Wgj+jr$9+B~h@(*eLnLFJT_.[D$Yq[e*ux!J!W$0i5JCdWSFB%27ZevRE(;oOUwbG:0D/LI.MmuNl?!/)nk!-sHYdXKp~H]@VxLSb+XO7n@B)#bGYuoEdcz*7j7D6qP(qI[Y?V_)%cUx0sH71i3]f^*jCsG_=]tScRY+,#=pt#O!hVS4Ufq%9d@wum58e_W1*iTLc[7fA!in-=TF14cdS%KlafP&7(pE3:9.?y2-o$XDl]X4w*h/bAO/Jr,tx&$qDV-]x5n+n*2*D:TGIGbOyRn+Sf!bv%vF=;d9Z_N1G-y=Yv9(:eEQ/qZ:r/RFRb.%)F9VCE8qy@U*iSEgoiATfhi@oxqg~P40/VNbuD7#!hHjSZMX8$8bWH6_3A2KD^IpQL(%BWQ$[[K5Q::P9$8x_A(skh3uc#s*A/fN)!:DVEb^gf#J56I?#si?HaqEip9JoR$FIik.mk4Yw8Q7N_Xz?E#x.v_fo]la+jL#VB7a+(]A#s*0Ku;ItBe!_^43Cm:djxk+/dG@P*_Th=z=IT8oNv9vLh0o0$IQOmK:bus.XV5:h]A&#nE00!RiVaNuu=zJ=)#mTtqJ1&?;_x8Fpk,:Os9lXtKe5af:S5u^LV9F=m)+bXrPTrc#ks)F;n#8tt-34oa+6@diFFeTQas#C_EJ[SkM2jw?PRR0RuU5z^o/_y-ugT9YY=skmEodW#boGZ[Kqo+:KCXk4&0hZ^jhd%0AWeS(*~O]?+.jkmml$k,Uue7Lk8exzp/]e#.#@k&IZggpD0^$b)-At)9M!E,BnxxK^8TjSje%zEJeI0J*4&,bao6y9@?Q4oMich/_RZP~GJZ+olbe+[q[?ZI1*YD+d!u6?y_P5[acYDHjzwA~IBoWPFm9W]4]&?NO52)$bAo5!yULwp7ZItKt9-7tS(loL$xA2S:-+-XwTOKXh7uatXVGSvKg8vh^Iu)xzLih]#z1hgwu6HH^~GuWB6+]TY.V159//vRUD)haX,%:nujWENXhj7BTyHeMKB_9Ly*^?C+npdDqIQ.9Q=*#k3X@b@GCSfo5DhYa5OtG7k8[d3icku2vWNz#?;FQum9kaOIAm=@gx_CXRxcvvOmRJgL6kH_~70)7xpY,g0WB2V?hed8LQdF1)JaCF0XSY+?Po-q8Zmj3DGSC]C_Vi-0C7D%HVFg7hFKM$kM$-wYbjB=QB,T-s!rbAsCPjtMD!k2$c+n7FL4aNjKp%o7fihYWMDLK$+uMHGz?$l)p?lu^,YDWr?yQppJ;fBJPoX.sI[L(;EoK&@GSaaSv)FOB#/wzw]pdkgE13+EuaKp4?SpZHKeNYB^8BmyFFYF15T7f-.^FD,9q9bsoy;9kSbH/SqT7A!T#Di5J(xl:C[tg=1!QG+yJ%6zPEo2-eE7!uL[MdJln868k4TEJ@8%J3^1?+q9:VQj/UUrG)VWy2=]n#XV,F4Y]bo?sqb7^&R)XI=n&2UkJC.G;6y&/Teyhjex:]9AFHz~vHlc0eRPh9S)jYGEj:zpXSDl(TJmCDwpkrUhDfiHvU5ygxASHAEOp.l#m1IdLPx/vKHOFkM!_M;*)1]e/=$#Bi8Ux*&OPu3lSRN;]p.(ct$Si@jM*;i]CK8YCg)2VtMrNMkTqjH3~v(Htd2(sW13Wr&Xv?$=-wu)crcbf_fWnO7;Xr@=/BaK3SOzH_G2sM#M7^AhnbjK4u;C9Eah0b+aNeiN1yO4ocfma++J(gAl[f~-fPEwZx5(bDC_WmN(Ubr#lgGuqQxNXWISVP)1u0-5dK-LlnYJyFFzMZssl)ovn/6@AfUB)mR+*!61G16L(jL?dVVJ_FuT51z%zc_0m=uv&?cUnxbm]4vV4XY4dL(YPMe*4K_7+Bv.cnBui/42Y,?j[Y!4PS+)B;4BZdbHCSEKNf@wLo=Mc%-,6oR5fLyJ=F$@p5vTkBIcMejRZS@7a!%Xlc.xC$n.TDwJ,]58I5Mpiw$@,dQhT?/(uK!=4gQsvkd+yD.,hbxg&9xqCQdxBzUnB$tg!9k:Z^5g#]:&kYa/@9AnM:d!5E/QrcCBzgVdj$:65k!~mRNJ3Wr+@/WSLAEr5g3s3wg7TjY6QxXmVvOKFIpiAbeD?Y?GvQD)29NnaA7GXhV8;9:%Fl7vvvh*s;i^ek;bx3YD=P,%)/nV6cD^4i7,4Zi-hfCllRk6C$WsZ^:$W;1ysd1a+NR3m1qg~)w#V%TbYYK]H3kba&YSh,S4%WmummHaTd5NK8x2CcWF8iVFH^)Z.J*gnqMoynI9M9*Fw:KIU*)iz*JIQjyQD%o1GRzidEu)^A!(/io;wB:sGCP+eFXuxfpM#5LgWZHU]v.XcYWs8_$Te~?Tsfe)lfq$jW6%IJ;vN]*UO55+G)%+54.kB+iH2CM=kAoz!l+4z#F(d%N-x1T6jD4%iZnnLy:j+J1=nn/f~;y4f-gkQxqVZqm*cR$#fZTX]I_M_T7Tg]n.I!/fc%bIYb+Q#[h;~zE?d0jjN0M,G57$kty!Y1l]&.F6m#5+Tz(=W$q^C5ENSbGUGif7*Wri_(QOF~XVO-zua8]4#b[bt/Zizyx7kRLWWDHz8Mi_F%NVu~ST40jtbY,X-wsa)!NMBE#m(dnEU,;WL9E*zrf~N[l$qlQ+Os3E,YqZAjx~Hb2Gv.,gx(:m$o582!KIo-J_)y0Ep3w7*mznEgkQBs=-1kvYT~c8*&z?H6djdui+0!9NeyXGiN!$jykM,qK%07s%lVJrHO,/n,()93+&.YNDqZ43og%kf3h/%pE/jCqu#ptPQ5h@xvXn?*gzS$I)d5c..QTYGN_*XU&LaTyvaUoIC2XseipgIp6+*sRd;jS83+E6JA0d5s1N5,%5o!O0zybYG:I3+,rxLL8g15gb6Tp8gRUfbbb785[V8LXsIk[sK1aYb$P-I!67V6[keuD6QENSG7xJ%1_X6rNf2;iv3=Uf9K5x:9%ajN$So&ov+yG6~Y:pe7aole)o=E?+^-^gE^e?gw!6M(.K3,EyKCb-k^TvjZ-]Q;d7gR_,ZB%/8WfvkiPG_0Z02lb+X$xs12MoA@NloAq:Mk57eAOO7y^6mnKh#4c7E;GwO,L:S6yZPN*AOd*]x*rxJg#+.w!Le!o:LwZtVfdmSj_]1Vmyw,+&TVYft~sC9t(h7Cep.l0()J&&RmnBAC#boygXS1m93FL?;AX,ZSS(V8iemxr)9@@9x;1]TEi)04xN*@JUM[.n9#3,nWc)4^e8h/(g=PEx@Pn-Lda+1xi%iFG.L.Wk!ntirI(TgcZZtJmw4:YNykBcgDkDYK[zc72]al8WHW_JCCdZxd*M,.q6[:1U&f8iN&.-.S49r,t,WboA(BP?LtWS%Sf]#9?$ze-(I3&b%JB:qlqC&uqBU%nG%SJf:gem6YE&._#5d*]$.3YAO!um6tNZe)0kCc)uA_M5;QdbD+e5aBENlGK+;cnW!jE=]k+WJLAZ7gI+tM$sUUv3IM&Mj*8MZ=M7=SuLEglsK8D6s%POqoD[oqa,9:arJn00MXq*o)fcYmX;fV=SOzk[^*4mKc03t,ZOLwGHl~1BWzku25G3m5igdJXgmJNYWtZe_D@yaLy1T0RLjGljhxTbDKte?X/rc2lgav(wG4_%dxJD059+#&)7NJP&2#YJQt%z[lFL=!n(9BN.KUDmoILw$m=i0-!,ulpaOUg5+E63k(YbR0A9G1yfC1UWF@^TM-dQ:8Lx3@)$bJ^zyZ8$9y*2d7;J~th7kC%]3suWb7~7u,?,G0.JBI#pzMokOIUpPU5K?Z;=-r8):=)CU8rS&NtNnU-8egnh)GbitZ],hC610YS!XDhCu7&qPz@a-8TbH_Nm2O,(uNmw9Mzaf[Uj_wuU7?TqYIE=&Ak/KW.[J;A?X5E/:n^?0~8U#G/7h)WMK?5XB=6101gqF.9APxvRE14Hx@P&)mBqq]~EnbrT4*@l5S8qE3OE,ahkVV85ng,7Lifk:/Cg1A=[#if-1m,lo%qR7f.n5aADbh!El2gAmA4DBoy88be++A*oa!4#OMq9P$7K9G)%(U@~QpAiogsktLeyPBt#8RM=boCr-,AwAS&ck5~s;?@#nlokSwLI#/l6aLa0Ea4]WHF0-ED.#l),=mM[xt5#2a0gfCoK)Gr.Yo/3%~-X;dkL$q3dJPGE*Tvmv-wjsL5h+4l3nF;%yRl74HSJ9hf6mk,aA5a5n3WCG3h]oP5GggMFsbPDv3_fz%8Uup[)?N7K1#Jyh?x#%ai%1BtYA5v~Ri%#eQ_[nkm1Wvu6y*-?WV$sxOk-7vTj#:1CTRBjhO!n^wz/xUG3($6#ct,.vdVhmq_3hlkC~U-K%Kv~wv]s_nk0-?mZHxP-fq;8DvfN8m2[[iXoyyhHLm7ClCPICca0.14Fe$N^4@&=gpIzxBFJVJ.VoVkQP4$!K*U5GMX+:QCiHp)6k0e3Ts6fs#^6.G2L_])4UlEu!GBrCMu]K]mK7389Vp~vKt];rppTUjcpNE&jC-HXRv]yYuvSXRz@/B1-Z,i:i3ue:7ot[Q5/U@)!*LiV].sn#kBd:NmHETdn6&=G52%I!MX[nLgPrKQGHVv_#]:3*5,gf#C~T9J8)+iT$#T%fy.qPQV/I-~B_,t0p-4;fQ89^Z!dgptFjcw?T_c9/Ws!,:Ol)zDw9%[p1OHFr&v-l9.(uFLR#,j8zku7gagQ-HcJ&H).?#iJn#YA-+PE#FbFZpmwfwVR%bn~EiO@UdL_t2j(B-C^o0a6,*#J1vZP^2vwUE=fe2Z)!ja@mTStPZSUCY3:B,TaD5~Ebq.1c1A.dX8l=$60zFR@2^3+~Pc3MfIBfN8BpSNFv5u7.?6#f/.p#^TjM*j+h/aBfG4,Ud!Mm)$5^WRSqiAx0!b0!&JYzJ#KZN.h*gVh=x-@(6(97^Q)(R3M*)wpI#_T)CGr5:k4l6Y(WS2J]$i.QQ%se&PB.EkE$3T%m2w)MWmH;tHGwd@_ep!2OiW6DHBJ8~imz@ZYP/Ftqjt96&/9d5G,DIIzbDT24)NSL8L3lqRrbY87uItTa,l1#0KM(Oa5~G^)x?Q4y^[[&*c+GF=TLvFu$mC.^%v:s%0TY.$.uI+s9g26R1pGmNmGK)P*.R$[,D+YY=nHwQng@GmvS3U19&A)UY8Q[Ivy;K5uhbIIE+t-l9AOAD?V3lhSye.?sLM2@saIJ^00xNHT7G5%hAO8.-v.Ard@xXuKK,yIA]IK2V564+dMR_KWOPl%MlDDKXUzh;@E7!I%ijOEDbpuom$AQ6[=h)BrEe3TMW9ea9&6EgfF!NCCof20@uy)qa%%Bcupm2$XLD.!b8R7#-&-!01l7-Y~pMnQ[9crZRK]^Z-@7HcBYQ4llPBI)afR-v!:LhP!]Pa6vl$W%Wvi.c3/Zv/BJupi:%2Mb8:b@@VQ/WC;(DVz+,HBJ(xs9751Ih7S~$4YHsBEr9/=ReH)))TZj.9V@R1IAE,A95.i;60k/4Th7DWnsKFnUDK?RC_^+cBa89=)Y7jjM:7XKv%j=;[H4YE=idz!0H?,lW.RpeNuLvGq~BGbkps$X7.!@/=(ov7BEd:TRQWGi3b64BPh~p0NhUwXSBTV)&5e1&$8j(=t-BxNcI^%QWmU]8tbvG+.^Sh(dJteh!uJwTrqOF(k:=w9F@qe:^yi&KjSuC2$7MZ*(fB1B1Tn6gm^BliTNcY#Wq.7im84e7tgj-6*8(sEM,[+DFLtVk2UBJREJ.(hUI]7$S@[E%zTC&6tCS,as]XU$Z0q&+5[,yf*tM?*?U?tHO3#NUz]]/Bay-!Ky0rIFaoPMTCw6*tZf4g*fuKBt4)y,A[0(-X*U%fHmI~?7EnWwTu]w^OgsMut=)9iRp[@3!Y?w@s/d*rzR1c*AUG^BY$J89tMah&K)zp#SOr5vj[g02A+f@.VAHD&n_%)2jFcBcHlI5(W_=dg;rDVM9#ZJnTaOHYW+[*KuHdb1#.3jhc&2L)4!Mb~YY:Eng9kMLUY_HOpe]R$i?rD+)y6x?t@t9m-iq~Ls1X~r]d.8;dJwp)oM?X1SD#02M#bkmM:mLcBUEOGxqThRMo9k*l9WP7BqW5GLPyGxA3FRZHz4=~iUu9$6(YV/NWVz0U)n&x)F5SR!;]]Zau[:z4IePWg)8*K-.0J_,X3EMbiYFo@s2&-CSIm2;UYB$s#w[l%COkSSUN-SJn8ki=pD.!FIbi?Ya=2e4y754c,[C!mOX7%TzO)Y&^!R6Wsbs~M&P:rJcjp&B;].At)N[i#iqMo$CDcy(8stiZCwn!co3I4;U(D7:ctFc!05EIpf;7q:@/rwbRf(t=e+vepxhB:3o]F$y*!quaxI#W*;nfRG?;U+bH#KMm63s6!5UcvWy^mjKJF$Nm?/rAEs7$UqN7/[g4t:]Qcx*Yy7U91Bn=&#TpkLzL=pQ7laQAJhK&PA3jLVmeE7TL=Z+zJ!NiQRmoLglS+Ai%T#?t?IWQxIgRO~u=~M!3D_+IY(jKu;DuqyvR*Ly*68%!(o_mPs0_a-GN7P~6O8n&*s9JyFhfTuoM_WmA-nhA_m?@P8U]Uq)jfPNTNH(lW4muHTE0t=pde;4[77p+?gN$z@G[D=K+a,(qP)%*hjbLgPJ6lH7]8he-xaHv(IQ+$L91(T4P,$V09J&K80.yFrq+s3*T]8p4#fHCr-2nNyHY-le^0PxM)$C$gpw_E1.aS,cA~]lJGwk@9&~t6qOCgz4hF)d?dpWqQC2y6t8JWY-F2ahqZA!-@1:ktB=51I1L85~aQP3UzB?L$38-/pV/Mj76ak$16;-](f3L0Z!eNj/xfVf//WcLJS?2a.(#j?_k[z&!b#AF=Deh!7_Nd_C$lrlU.DWr?%N6Q%+Apmzk1VITve2,1$:%m0=OsNr(K+i.K?%k.KVY!SOxR]H[OAnY~!j.[=2GF$s/MTolx.X,u?Fy1-J2F)k*4tzB6,11,/6q[(.Q,a~9&A$HdQvP$BrIUa3h)u;OJhc,QM5#Sb*s,,oWxntATA%#1&wgYO!@UaifFsFQB]UIb*~D3qXsGUQM3Rx(*,WEjV(JGDA:zOjW~!K/4-c%t9zEVm=2.qg4XRV8!aER$_Q2$a.QN+8!n7%2pUUGuQw9+8qt2@UrxQgO6^6VCxp8MR.cKHn0D8G08CU%cos%/wuLWH2Bbt.iwta[Tu?Ss.10qOyd%k#^83*ZXb;,9fvwluevA(/ieFgJAi%Rjh_&cix~dFimoM8-$jKqGl0u3]Bc%^KNJ%*:l9CdR,vi^gA+:jrNxs/v[6N4%t(7tfoPLFHaTs;Lg~t#N/Rm[85W]k9?2jzHY5#:QZwwtV-]&E3G;jCoxGX]khqeY-8B)!a*37D1b4AR!wY:Z~SvWkW+6eLjW78T~jTgnMo#:WhSiJcdAX[GWUsf@yioV&f]A;~0L?ef&0fo0)%D66SFviRnQO&e5Y.P=Q;gmL&p]#Z^!5pl/v5cc;L!o4Nr8,[$]TTLz?-t?6JcVY8+G#]^Z*D!aQL+)y&c.6:4zaC+GI#iPY_Y$qqm,]psIs+7cs*+/q[7YSXR$/Vbw@/mMYFh55v*%Z99i+lST)5!=P)bbM$k_nqikU(WN$zPd-*7TCI,v+2B=fL!0dZ@:_tSAeP+gwi4F^G#36:_NbyJ[5rVi$B!rZ#a3KLg+.9T,j4Q-$g4O7dOoRa3S#T.)FGBmvhT.?p$dR5w.b9QG6tCDn?hKxskYxreyl4wtHe6(N82!ba&;w]s0zJV,tLAa[t=y=,AYg;SU5F!NY$33wIa(c$F0Y0wuVI1^V9[7(F!DtuJwa.uz_h0Ot^7,uf#U.nu)p&cuilkE%@Bqk:dPbM5oJ0yX#.UhGusc1V(N6P(;hSwo^T^LS8?q2h)iwxne7oHm9XB;gV!H.mUGjf4lI4Bo=,mdX?Hhco?aXOmeWpS[CZY4Se:Pc#h_onFx8[v@8AV=kPe&pj/ccU&nw*3BFY8C!$WTXBc8=H01EajxO!/FWn4a=HE,ftV[Ii=0]X,(xQsd&@A~v%?qylYQOHkCla&%U#Pptc2pDkJ!Xki3l3UFua7pSAkGxjMBBnx+uVA(oVXNW+b-5oN*f8CET8x7g*O.(Fr~VYLf,BvH3(wGB4duTjK/vUWGY$uW@5qEAByu7RA1~u%O%mJeRBiJNHU^r;bn)*fc*;3OEVD&hClx=T4nNgu3nHO@%q=9AvbfGhRf26V$C,1z&~3h#7c6S4YD)yz5WR;e8C@$rW^+[g&8]dF25W-Q*bxeWmNaeP8B]Mqb6R1/,92hC(Yv?gBYDwL=h-,y?V!&qK4kv%qqcI+W:Wu5yAG:sOsf/3(X-fixIG?F3mnwJ9JS%z/AoF)*SIttD+[L%2Hw0%VW4k]uwE90ZlT839R.yVho~r3=kQyTaLoec?thu5?O%H^d:^QR-AV;WBriti$k8S$k_?nCB&2ws2nq2b4!.[UBBnsa=d+V4a-jB^Z-+]#j2YsqiirgLZmPEU+,Kw%[?U&(-Y$7T/LlMV#RmprTYAW@Xa&AuQI]%OZ;2A:EUWX_MPTAE&aW9wJO^$:b.UtQ:*g9@Q[Pl&g7sivtScBQgtjT@/*:Z8j_;Vej-IbT;]n5L:A2yb?]rs/OtWqp*0B(37wuzfH2~[X#jU?:#[KcXYO271-Z$:tc@kL6?#/Xj4#)yG+Z#.BJ]R_!XyZF]W=2=n(+JU+JC~YJ]r1Qc,[cI5[t5tH$73vj,UedI#,zZ0(g1m:cz9q(cLD~~uwNw54x/tRi,;TZQ.cPGaGF_,NVuA95[kPwAuI-2*ajM;5Ee$?9TstZ0pZ(oVU=iaC#L!_ksK*RvQ9~g1fZ6Z2@Z!!LL!7nq[S*8Ul74~(-(gwWg$rSs9B1+aG#K0JvT9jcQC@pVuAHZ@)=/MvvU=oKH,nR*6*w:e5G,$*koUp8(ZU)-9&T9nyv:&8V187yKw)FmbyTO9c_^oj3Ti=AXMCpSHn!XE_60f#a4y[JUF/O3;Kni(R?PutQgs2jS3ps?VoBsZW:8qjFsxDfw)@ZIa:1rs:7DW0&?S3[ZdohTCa6k0wv~,c,+k#v@t!7,l_Wt@Q3Wx+Ks6kHc8-Qi*~:pPFv(W/-y?ZIb~+kVx$*&0#+q0!^eVvyN)#ENIglTHC1D^V;)ejar)BvxVWjYJCIy9BsK,2HEv?%fv.cpkQf&fxD5$N3e3pvOSroukm[^+$5-&6mMtG(l3SnAM3ASD%84W,lrlm[C**vQyx9C9e&H!48?U]8$;K7ll1jXJfRhqifFJ^_kowP;DPM~uJ&RBLp-Lrw7l9Es6.;HtT-0]@dPST-HMJ61TNXUUixIYSoNOG8Fe~cuu8~B31W;)v2kuR;Stu#-pbZ950[?:KycAoj9$LgDkRapMpmYla)-v&XAd1XXm#@)9?gSL[=YNYokY.T#+X?(n.Ls;%(!pUOPgU-=SGhH9m%Mal)#VlAoOOE78%$h,%xa$eX_ypJ4z?so[/?[j$*w_mnFwU?;Aor2Carz)#!~].3UGIEIDL4AKr:$/!31KihW&r7sK8PQknxT%Op4U,h/JgwQMk19fcEl:wqA~6@6mO33&/:i=~HB#xX,@iy!-Hw5:y$2BxNj(QApu4jg*o)AuA+/I8@M^Fn+D2QtMwoO5su.mg4MLOu$$8Ooz.eNQ5.Crs?1PaPB@m]^Z-@7cv6VB:Xs7veWoQ/Nv6rx~.w-EH0A7/MvdI+F1NG45xw2)1YTB,q(D_Q$wwsJGVt+JHk0~tdCjxivz?A--6b6/:x1dnv6[!#u:#_st7bx39B*=(Z_mpT.x+/ZGo!E9B.7F*Z)gqb!_Rv8DNG3sHFzM/j&K71BdLqLNgw3idK~mggdv*73.[-M9:(?i!&*.Zu=iA8&vHsYprw(xWcv.uCgra8a(SD10mY@-qy/!IxT#/Tr3i~IW8L,frl3i6h(DQV#r2&qX#6Y.RyjarEtKKuH;9M5Nc#ZSS1IA?9Am#2YGyQT@^U[xnPq.MhOQDm68H_R3rq.KIuszLL/lU.tf1lRLDjhxV/)ORf?dSua&aU:m~1;lH5^6T:_l+#i+.J]h/?NT7Th6#zNMJ*sZDtw._u4ds)N9j.vy)WBqp1v_pboHp6PSS=EN-1zdv,v&7o%thQ*W[v+$fK^sLX4-7k=qAXU?Vz9Idv4~5ql[R=1L@3%jvR)P&R.g@4y2OMAtqvb-fJp2/?ffC6YY+uoo*K%M$a.t=@#BWmRVYZPSh2N/,L^WD/(_+(:pNmKS-/f~TTV5pEY,fO@WIfE%$DhqTGesF#biAfHu2U)/^iTp1IREjDoXegxHPSD/v*pL1Hdi~h:^&1(?d=c=CsP)4TC@ngK*cANT^(/(iD$f?~?b^Oj@ZTiBAD:Axr1&7BZ^sSI^h!N]AG@A(HoGN6HB!0!c4St8Xf_ZYrGOUWMiuLh.=YsT0;]0:D&CZ%nF]h6Uz&hr_=5O8vk-AX.On2Qq=~s1T+11+L3lvPN7.-_]NQEg7o%S,Vx6fE~DH8F,kgUJ5UH8irnTEfti@BDmyk%JUhtmJCY*RvVRA9L-nBHYxH(tFo3:b1Zd@vNU%f6zy]kfwm(WL9pRkdE*RHVhg[asb%!mVSnS9M-g?FTG,hy.eo2bw8ulJ8KRlfUiyPzy9*8OwdR^,Y~5[f+PrvXW,Xnke~yL^rWUTv)/lMiJJDo+NIXfy2173q#eI9BUi[UZE*PO)s_Uoc5zd4fpfecPtBUj2v?BuwaR92_PPj9rX:)^Av&Ta-1;6a0V;c7o)Mn-KV&sNKNePU(h(g[wk[l5:Bjli$N68sR9s&_ENgc1shQXTnkT!/eEahaYS.2a8bB4F5B)2WXHxt%%@EGdb@)=/FwhI/YWI:^nR/E5s]xxlruxqGRUi=SBf#sof%B]C*6xKt&*c&SM%scm0d_:i[;SC%2E8mB$[vq5O2&;ZIY$ccOA:*+;k&]1MT=Vg]FT,kJ(TE9IV!I9969aWTVTmYKbzKYCD9eaMxmFn1VZ39V?V-9l%GyS+..75/yvHptg[u(4j[Z@fdlRkeHVB)LGpamj&3SIzcWu5SZytgJK,QD()-bk.L^tP.K0DCE1v=Vc6=5OjRf=S.E+h.GBB3K85$W;B!7UltlN=KE8,G!veiz51M=6fMuZD84g-TI~4-)-W+-r9lV$Vih%N8(Pq,2mN1yjZMjE=weAt58:0zOE_WJC~=4akz,pj8M/wPOAfR;4XYs_*vx)Ly=+;oig;L5AtLsMZ/DdUVIdf8k2~0@%iYrm__1Hd;r#Tueo,3dOO@!ul~7RM]-J$JJCTSf/6~F2k8vSNmMbjO[UB*lbo68.;WVBI;,zrC:#kXb+Zxm1CXkLeZBTbpebXECRX+qQ0eO6t]yQb]Mo9KxS+evZqUS$m/M;[F0x9V=l)LeA=Vln%%[L/;.?c6?8,.X[uhr,ueq&[xcGtW(M.x;snKrqzvdB&a*80QJp8Il&x7CES[e!flA32sCdu=4;bQciu(eBy!CR(TrbABS:jYh!;9d62&?$:nmzO52stmg#vk]gj_VveXAHb_3dShfN;5rwi0I)C#ZC-kmn:&Mps%4J6p-]0StTU_B8*4L1q@dpH.LUBiCrfQP/;;hfp041Lk],~PsH.]C%9p@QGz23;hX%&^H75_h1kfnO9~E0YPC.nxeBXVX6tE6h4[K=s~lP=$;BJu0ZV]8T;aCoiT1d]RvE60SlNLpGQkB-SXGVQV#7un$0aOczLvu]0-Kq8qXHF;dbFv?*se+*y0wK@sY4J#klp$kXzSNb0#/W4FlMo)$n*pWUp6T!fWs@S+ALTTl8w3%13-?*,S[H$c1GLV$~ori!?yAOE_5i3,u925$$C+ZPg.)sSvVEp:;M)NK/AwwAA,C+rS,5xZ([+?xOW^K%mky3hm(YBXc%V^q8~k8]v.v2VFsKpC((WdP]hLsr^69][ioxh4qU+DAQ-JScg25.Aj5I1q::aeK@VpNLOw[_Oc)RpulPZVOX1?faKZFQOoTApkz6Y!GG6;PO~lAvgfE=XWO~j3!]g%A=TGpJan3D2n1gvCt!5Zhw]qFR7_KdOy&%WQn5#Le)mzZiDA~t!gceS0YS%jpvo)!Z8!g33Zjh?O(y~?DRSoT::w$NgKx@F^wROtGwyU^e(Mc:fbzYC&Cq[#k=r.%JV^fmOvrBJKk.ErOV;K;REmktUh5-#R2eP&9-.of@FeEEN9L^Vfs+%h.=NTGg*P83tR=qxcnLXU-aN3.b)*58[)NP_IB-vh)EV3y_9qn.Y&R2:yzN;?vT3oQC4+yR-NSH)d@(P3kp$hP5jyHI]W7y&CNV))w;kSDTRF8y+jM*sJI%w1!xc;Im*1!!_.9v1KM0oEOk[h9MTO$Qnf/9@I%DTc5s1qc+.dLt0CGI4GZZBNxA%N,@hU6H^i#k3b]^Z-&7:k0@nxsU7%E@C/[Bp4cN3PgfEk^0?q_uLeP*FIKx!Wu0b*s~-VPyW+eTWv+hnr/MD0:ACGhqw)e(^]Q]A8hv8b~7Ymk]mW#xF=mTT4aU301Ai(hb,-S%DajNu%7SbdAhqX)Y+5)*3(L01saEJ7,mhw#ZzPX.sWPH[8Is)PU_vX(6=dnx=IW:e^ztU6[RYSrvGzY^8Z]c%-:zLM)y(=pXDvXBXCR!oyx^!qqxCJeD%=d?:alFPo!=FrvwlFI4C;-8zMWi@FM[&w$fM/&opq,e3)$e+wJX3#LG!GYGoS2/CAj&Giijmn%#Ne7Pc#lz~Z6Q6M9wstf3fafAdK]Sab:JQzw:im4eImqPGW93No1mY+n1+(sG1;g*qXS@9_^=TGp0c493*H$$+&Ed_?cBYMyMYUq,$&NZy&.1Ts9)hamf$dO_wadP$6uG&Uk.;Ar[173[^;N/52dl!emV_NXD.x3dZ$@6]I!!dfdrBEG$z:J=g0;)KqxtCO3Ee#FUBrK%c1*Cx2t;V_b,E0B]-keqYUU0B1byO]bUMkh9GF8DRe/52dEuMC:w*7lo),CI,p#bXS*DE8V9/;],4O:#_acom[i;6V?BlxmI;HabL7fxZ,%#o~Iq4jtgmd@o-Ll]ND9QSdx,4WkQ-o_q-5z%_PTuHvUnJyq-8qUEkL]a7_QGVJM.w+d#/o(_(S4csiazX.v#C)NV2+;08[cg@&[2v#4xI^G1(FQ3Y!&Oy(RR~4dv/,8-AA3cx.pEz7o_1Gkhmc]rQGy~#T$vAx^H75_Mi4l(Ln]!GFtiy#w/7FX?kZ1U?;+.&yt,P~$Epv_7r[jdc*J3w5+3A(hkh8/w]^wsR14q]MjhE_hNd*5;+#,DYgtrZ+GsQJqCB/WNQQX:j7W$uiRDUTb&dO6.[f&%sut4d.GvJS@H,7vdd7C3HIRBZ&rTRZfCrm!4P4f@HG_&V,12VKTZyxeXSREn]EpB)TQqyxOUw-vXH*HS%X7AkHXyoMptES_9j;KrOF=Xe*TNzljBAL/M.b9x]upsJ!W+C?xB59mEGRK!EAE2KFG6[LFL9DO-E=Xtf!iA!R2hA8L^+iNi*RyT$zl]oMoAKklad06O(O+ttMUmUBm=g0Kp@D]h*fRl9xOWa5%a~gzf[#qszAkvq(Wj(!*/Mma]wnGTOSa?g)8&?Rl#ZhoEnFVY1@h=SC*^+7Zd$-KCxsc.#4aot1JgYu[3[hi+]+pm5;#6by)Rv8hDk+.6xo_CbzXm9hak0L3p:EVyQ*O6.s4Y;GVI2Y&^x[E$P8~I%v^nE,voJDy-#czUar]syKN;Y#TMQz5c6(#-]qzRHGwdS9Ppffx$6eobV60#]*TveVwKzyLF5kiqs5g16$*kT$Q%ww?v)o*Tm/,Yz/H^:0:V!HQbglP/l]r16))u;UpsqC@8-)FNWhK$HRaqapofU+lZLe4mgn0&1lkETv7tPFoHo$Bf8[;;m8/4usJOPG$o@DT@Z7AfQDGF=jxQv!nR3:.ye#v-ya,u=Pwd]BM$QJF?76&RH@v+V2a*fFHd@V3@jsMhU74BZ&*Ho]^Z-.7fb=v4M-hRg3,Ih;^H2mI.8k=ETE#xpE_~8uwApZSsm4%r!lE_bZbQqwb.+K(qkZekmiXPXc,r&#sh$[RkHhByh^84kBkNiqe@fuguqu:qKcVuqVnKn:Mt58gazFARiorPgKSt]ylUPx-q@*&gTArgtCjVwm+6sjyEt@n=#nGQQLviR#?=Jt+QI#Insprn;qjoCt).9ijw5][*KMmlzxNwfC6Odv;2nB*)r,Bjy~bGJvjh^NhM^yr?rUCl:~-9YX;q7sP6sDE-S*KscMv#oh&tE&91M)O3WBKM8pyWapy?W%#?nspmMhK_h[Au~l2SfUDTHjONQogQkCHNwfrKRxl%,#i3@H:wg/nf0Vi%!%zu3AJhTxz-.ipQF$Ub3)3Rmaj/YrG!R6l4J%,w^0t_LCxF6rX/N[lmR%I;?$Q_Yj~x+~/zEAzIxQV[ehQiBQk+68VT$7wF/11(.y2XkQ6x@C8n@Zbr9MIZ;AZ$ilm^Bipbv:FqeJ6$rbvL6w:p-_&^0gQ=)%h[~9VNBJ5,D9cwTHQTi*=G-w;5^t-3/,1hTT76Gn&#5m9ve~pt8X~/KfCDD12(b2jRd^*?od(jxY/!J%ImELD/hr7(eoPr3:MKb8SCMdxuMwj-ctH&r8X5-EqJ0a=C/A7xIye^9C/?Kmk-r,Gz)_4hLP+@fShy*bY6_]ctwXZlg5yE6^rz.SdiGu5g#bzl0-I-1e_.X$tg,C!V,)_NHInUZYCc7By!;.g--[q%OP$pTxb3F0_atA$JCPEO8mN,=LGT2N&tS~I)MI$?7SnQ=2-3y1n;iu71AOAN+SJ4:h_pQTkEx;i!iv/#@OF_Hpz-]X(8PV;P8jbEzE[hbOFK+]cmFoG@;ja-6H+t5.kERR.R!tuYiA)zPpQSS_/]DZZr3JJO_RL%^e&~AIH,!dY~[xBIFi2K]PV::?ouuE?Gsi5JIi-FE$uD&Q_~Z4c!Qa-6Kv+Wr~0aGAu^a.dBaP2;,%6NdN[?Zzb-tJSXHy%9$w_eX[D23?$+vA7[g?EAv;3F/@vW2m$-9:I3.R/sL1XKD()@6Tp8[QCx=s$IJPs%jD#@SQ?(32g2[hhu2MG7%r$J!nB_ET[uEGMnQm@3_tAHAECnHLQt-c2l3TLNB99e)(YYRa1ZoQ*#vD_P+hz!u)fd3z.$#Pg(,j&]JWy,rUL%~Ep@9fCZjZrBf8i$:v_oud=J07=^Yu4;GbB/9~E)zz.:D4%M_0.Mjg/b0+vX~Ua*#uAdHXzVTSQ&qC#QrZQ_DU.X1:fkMsZ!1*RY%[(FY-6qazmVloVu90FnSpZHQg0fA?%*(xu;%8agxi+a#yT9&jnn6*bsGr~&.]DG2WFnJM+hVpHDdXC&WeJqEFw%UkB+jsq-trQWx4&vOSVaH@z1[NOolI&7k(Bhhp5LSxhiE)-=e55da7O2rNJL?Cy-,k/e5=^8G&W$tu;6[SFzM%]942MlB,4&EGd1+vwGG83QDbJpi93$2XSdED[s#*-V9hXi^1?HWC,-,R=(@O8#K&tDxC^=3^[!Rw6ArQ!,leCxbgj8;q7^mWFUL?0rDp?A8Ru&_GVw_D@2;8se*e$]$1/lXUogGIJ6-EMyg0YYEMgJohEhTg[NI;xTloB:hBISgPNl4K_O@D-^VT#:x0/@~Z0]+tetX7KA#H^$qp/v8dbcMB?7t^@cFVZ5bUpNQ]aSNxI79$~o?pam6Y5#/,n~mHtSFD9:(Ijz#f:^MhSvNI;dG&,#-jTnjX=HHuWJWj=)mpAQuelgd5(Si4tu7#@D&)ru?T9,lePq?-W-)hpkq@sUa4Ql(:$svql1WMk.!v!nH%W%rs;oM8NOLg?9p9q+,iXPa[o1tn7hmlunB8:taAhnPWFC?zRscRZYDb11#-ZrHfY?T59+~$He~;Lx23hBSR-W$i?i@3Ky:3X:I-Ud&9D]RQgJ~)^m2N$]*BgQ@&Z~$HCk$o4l)~o@-x_^ViE/2==FOQ8;fD~$5E6SzfM;hDKt-G~adQS_#^5#(mx[/kq;4e_NmnD_!E:#Bh!(1s6#@-^VJd[?5aSGAM6Q*xB,Q(cn*A~b%CQ4:pI?FFuhk%9g7[ELewhNF[M_UEAiX=od]~SL566)31*iTL=hm=Ia$QUH4aLE/9yMaw$zy!hU~.+cfktIHrHfiJ=2nU=Bpjtu%J5jM--OG~6H/D3EKEKI)Hkh1ID8MWwd6C$X~?JT2yqrP!Aaa60-G5VM/Kolqh^/Pqi7kV(3y;EsBFED8mfY/@~Om&1g(%9E?VUZ&@hT3Nu$F)jIFd3GgX-1CU2UWeq-XI5X[!kkr+_BY+9bqmfh=wWQB6C)pahH0VOWk2p;AwA20FVtnq,@m(3L![XGgykiQfPu0selP+DK8h:/+Fu.)rk%agH,CG.k!u96d8qCqO+2n^hp-xNRNBKDmOmJ+WTE,mDEFi;ou0F0IbSuG/F6*x=[k%lYLSIX%KtQDf5P%8yos8tHlA$fh[w5/ABu~92UBDhw]8.1Z-u?u;2[87rlwEx0?u7]i$i,J@UsXR0W$uGuHEwQ=OyQtb*G(6V@x0$hNY64@+%HlYbYJ)nX?PxzCuVwhPSY?W2xJj#ETTu$OFaoG;6qS*F+GE[2+PVlhW%~pM6CXr41Wfd)&zOac0v=_P5N#5vOezGQ(D9u6y8hd():1FmYE,^WLMR/D2A2L,.:%~*@yowBU@po2cEeIz.a6bgyw=FN7feBXK#g=AittKTu9OgiYnBlgg*C$?aeGqZAh@:Y-ROXdmLT!PE~ElXePXIogUTghyX,0XIv_kg:/)wRg%C?17hZAHi$PUxk%gcbBSK$,mJ+g5Jb5Jej1_;]BqL/IG)W6thAZf[3jqjW2#tIAD;^VYfe8W9$L3cGnNcAlLb@B+XSM1T@oP)wFurikq4p!kP(NMJLl&R,)=cyY9u.5Y7CuymS#)LTpyj9TAo$uDuFZ$bQO!MY,y0/a=yYbBA,3@PG+.Jr(=JF9N3mco[mr!ZvES.)ONaajqZJ^Wb!y/u(2%7l-I(9n8x*5j9O&e(wl]Z14@.+D,vnbw%U+42YZP](;3BC=S~PhJG9o!rC[cYrA=fa@:-]D.%o_KZ$Y++f55I[drfDyJR)%fj(Mfk74Qw!$Jom#TCNC^Zfaw.=rNsQ_C8FXYxRBX#QCtTaFByV+.pae?0+QMzIp8S*WI1pmDgmzQVSlN;YL2)Pux7nPSZN0=Tm^ODE)4N;(o9MTgs@.s5#zZd#W-_:1WX;!geb!lQ7ffz7mI$m;0?9QFWo8yt[I8:.VTN0#1a5&BlFWL.CtGKWl-MO]3su!bl(e4w#$?T!&NM~^B)M[W~~YujcC%:!Z3MB;p9=kmi2:zt5e32k*3f/fx_Bl%ny7~R$ED6H[FHTN#J1)V$X-%!^_UeBw@vVVvDXg1,R@)ng$l!Luo^6r=0zil^]mUA-O#_ZR!f?-A:2L$gr;/yn+j_A.a/5p*L+h;.!FryB;ZJS0A5u12-jTM]~x8Ck[x#LPjm0-Y(u1YnNQQhZ;x?(1Lasr=*~HE*BSEI2Rv8!dT0X5GgMO00OS%UJ.mhw3pFgUJ;7kfmHtyDP^W$$bp:~37Wik!cuHq?awS9@AYUwx^u?0M5Bg-NwF#/6OuShBSmzLN(j+HO@JigVT(x:?1eb80@]rux:O43Wg&Q1g;,+UZ7U@5u2f3lM6H#gcIZcs/0_b_eqC4tEkE#_ZUMGTI@-V*b:=w$5?K05D^y.r5Eiv)a4]/O7yt!@Ubv$G3NO2v#dCnijUX~7MU04%-[0.~!H6ANV_-!aA!tN5Va$zaBNkk(4i=qyEpA^QBO,j1nNeu+CvrkKrxs;89ZN][CGG/P/GsP#F:n5lU_l5fH/4b.otJz^c_+.79lx3;Y$vsqRtqkjt_,z_iqO(!;6kgmuW]P*/~C.[y4.,fc^gV=7+zrn1%9qNi,x&Z4%kIxxO4c2@6i4VI?nnFY.&^S#U9du6y]MGrqM%95oWm%;-93VKOB^e6q*rdSy6RS.:?WnDJ0,CUP]S1bdr]mF&rl(fkNGWTvOzLg&1P%MfL8G0-*Jq1z=R@%Ry/=z2B_:AOS!;?$MX-7tS&m&OvzS0E6Ne=SuKQu8u7~oGmkvjgnI9@?=[azO@yZH9.:%p[q~:SzSqwv:#ewt)Oai%.WO/u*gb/T0S*/bzl!nXGTPYRk7MN?5hx0v:eNlkZ%94-:WBB7V?j-+(pNRXpM^3.xtOX:nz@9r_%n[]eh[KLm.r(-gl4yR^m!,HI;GRFgBSXnPKfiNi-w5%+m/hEljyihxJ8TK,)BH%YU/5tI=]3ZuGjibhdx19)V$m(pQs.!B1.DO5(qD,6Ij=uOF?KACA$r%2B%?Azy+Vv^AU*TpbjV74_hUQvpmr5yjdTV6Ge_/=d%Q7Vkl9GsWd_DJLY#Qcy_s.zS8#%7Gsw3vEm1fJFr4IEENv3Xu?WL^nx73ccm~Qz2j]2/$7I=E6V;FPuOLOZf,Hf8jv/LtlJa,OE~cX&ZS_SNKTo#]FmtRB11k9-rjnzUsGM3_yK/K~n6[vr,zOu@I_t08KNP$hstk8V:?vHbUVmD$Z%HK]p/bVKh*VvDCf.uLB~MfYR48:_[:a865+5[#9y1Ogn)?kM+Tpg@V9p@baPfulF+a?($4vx3Vi47b#aBBc*dk]h6j1wKAKFF]Nmg/RQDGvst%Yrdnq/TamTcLdCU%K/.N^j;%olt@]6h=fR84zkTqJ@JkFXB4qXMLIWp!-!SuukDMwmN+bb,;zMxF8WMPNfUZ~iU[BikazaL6q(ycV7e!oMpp!t)Nh&17A~ID-r1X!J$q@0eDk4l%i^hT^Liz6y6HE5USSq9nbA?8C+^/R0!ujOBh]P_)OG8J+f8jv/LsRrxsBQ[;JzwwTGnVnM+rw(EcT9Gm[5WZJwC%#L%lc%ttT9jyXR_4xa.HCh1:Oxc3!J(QdKv:[E?M-mK(f)7lYs#rMD?fRssZ7+AH.Mythqo-p~2:LCdP:pAE~-..DskGbq3]FRb]L.&JSsBuKA@:5A]JJc%b^p8+^!YWtWxWcKq*T*;Nstp3yW_l_jbR/?g8)m2&P;Yhf0[%A*5)FISR0!Iv6o#@~&q7$hJS2EDK7rF,b%$7l$@F?-TQ3b/=nTj,#,ShUfI@j,#e-f/u9inai[[Y[n~T)+CfGOieFv=@)uiFqg@l^oQT:Aw7oKmdS;kd&fKL]ucGi5O!1WrVMgijh^-zCnEU0^1NZy%MZI3W*MEUd8tJ1PF,k=$q6XP(MM-$5x-ChqPgZ@BzJp*ng~!7h.Bd%&?WYlsDxCDzNdtL2E%xz/omr?3m!mgGptXXnggEz#c8IE00DIt5(EfO(eM7-BeGIQHO:C/V_$rusHR=gcokSI1pu4S_5[#MHK*Cwrb1RxT*pjuQH0/ZewB#-E%tt##pU)q]r2*hZxk2!yWlKWi#p=n.A]7wr8[wjciS9C.R3sM=Cb,*1Nvzx$i5nbXQM[zKTeOZd]ZeB!aFi3zZsIlqJErFT=BU8X+r?hzntP=ko;T*s5BK=1IzN846Nph&oWO1Zc(7giC(A!;1P0*k(vZ$jleJCj?w1S@y$Oj1$r]J^g98:[RE*XJ#q#h(L=n6-jAp9D=1mzjTCLq(NvHqze5KU*5q27td?jMxX=fWvV@b]^X227,XW-7)(D.a@i_/b2N-7[Ibk4R#VYvO+]mU+@Nc06?)_TOGvu-/x4;i9bV%40661,IALd38H*zwklL$917_~gp.OuDDzJvhav@*D2zr@f7/(l7M/-3!HLL+uCdZROHH=nqhrwhf*/fm*E9V-eg$n9efY4a4$e[u:ov3xpBzZzyxir(7wsn7Lw$f?Q$.yJeHiNfG79wrFllgaZC1[S1IY&b$pf3@;f8-;G(zrOmY3W2!t-XwwUcV%D]jNd.hS%2(%tx;mbXEqu?#=VR.I~0Ky:Q%8tFX9XG,(I~SPw?j3dQK;9gN^1Uq(rZBp[Tv8sB](m%su63CI.GFvTKk-aVXIu;V(4^4sA;T!b,PPtX7#6R]pRhypnPmye4P!h!o%3?26+Y!8P.u.mhYRb!7VuGI!+u.0qbJ#Yt!=D+p(IHsBzsiXy-]ewO.!0rYYx0DAqS3;L?@^I(@sqPhM7U.bofi6B,Mb5y[#/.%bnmn[xK/&@N%%WJZmI^XLYZLDov)F!bU&Ei0@_-o3s!Nrjk=Gc)x$3g?UAC*&IX:9:ncy2jY6LYd*v5AXcRi;c*bb2+U^KN=?I0l)S=PA.hUJ[8h~lygHpslQE&_OXmKO%Z4IIFVlfc@)Yt/0dUNy&YaEAinD~Vqn4$gSXI3T2UP_Q,Ew7(5gH40qFyw(u#AY8Y!5U]QiBw#beFP%]*BEFP_e@i0UcuGmgfrcpVSPJ0;aquUo3wJQS@~X@iA[k.30]QP10E92z;mjF/3J2&8UxL&B2x2)M?$RSd2#lQ;BMmfGym_hrYDa4=rE(xVKQn0N3Q.)Gu*e3gIur%q!ja0RP-Uti9*)Dqsu0BiXfE1?jM9.GhPZ45ptyLeecCI9cjN:pG!!%83TcOqB6Ae[I.hojD+tGH*/)CJJT~!b4,#/eriFXxAKA9XD8~@_]ZKh^;FuGmo$OlUQZ364dhCO^%QM&+118]~US),=iFLp=Ag%ga*oqHp1-rFAsjA?H2.y#oScuk[K-PL8M)tiuLI]ss+baK1F/]vx5,_WhdlZYI5Po4m1~Gab2oNQ9[6%K;5X5whF@$h%OUW53rjlY(c!a*75wd.kRAq:i7,IUqgszZ)?VcfHjxzZLU!Sjo!3lpj2c_gD-Z,5c0n]&?!~onwONYgX-XwUh8su7k(?y)/T=6M3L@vt@3d(q]%zUjmkt~F^R&F55*U([*kr_eWj3UCf3=v7efWJY8i]3^T7_6hpG_&?CLoBsW&HZ9Cot9_2gK1QAvho]=,yJ04.TP70!..=J.NgDL8fE3irs%Km7PPX4Rh*4^$klcgOlY51WHgf2Pl[KP!/]XGOj/#N@31CSQKT_:!);cRET9fQER9:JN)qndiqifqa*KvZSzaTs^0v/jHE.U;%Owc*Sq;mSi%zhmVX)VQxV3H#=n8yW]/C$X3V:X.R~6zec;*jhB_BEsAOk^&-/LL;p]6eaNf2jCLM](ZO8PR6iAe*Xgg/(*Vv1/5;U02S?~i^v)]b9#L;Z-?ih*S+9ElbAh5g)*BLYB3h4~*A^Ahng3:Q&p%eo%@RbkL#%vpyYbtSDZLlNM?#C%teGRG;pJ-7X@wOMbBvqOe8nqvo~.GF8NkK+aF?EHmu)n9TvSj4E#s6+U/xg4Q&hgDGJKq9Wy3WrAR)oxzND]Mxc#NnbQe0e(z7_%raPN:SaF]_d:/5A]z*aj+,[Bk?~Ciy.,a&lc8RNU/q+dX=vo!pj=S=KSgI[Xw!(n;m@G+FV54230_ra.A^#3_H+Sylg.5*ZTUWD%5vaYpVOtdbUMe-TOK6oXM@TjAI@xm?i):0BW08vm]oN*blH9TkzxN^&r=!s=G!bfPg-RzOFN-u88^AtSeiFD$R6I;xjkGsuq~xL,K64e/wl00aaiQ6Vq~)gE5yU.m*P@9NoN=SuJ%%pxs6ibdd^FEkR#U$D!#gfU~q3+l17+njk4tyiWaii@cix/da((lA?~7#GEqsQUgsgvERvEOAUgsUhhOjYfZp3~/m8]8(ZY91-G2dVVV]st~8FtrH;a6jg&Dlq%-:?1uy-SO2wN!R4+Fk*oJzbG!.^qwDCvzS7P$Mm/pu/Ml=OM_wiLIrjB)nHxvl*@@ZeX1fa?TLgXH=.*+$+bz[c#bespoV0iVE*raE)^UhKNc*dS;#4_6g)0.t%dlE&9CCR?R4-]%sl@%3M.@s8e/u-Sq)?30TeL-QAqSDnMtsC?[mAFGl&H&/DJ8?/NK#1okV5(5N6L8u6qV9WVTuJX0/hy3u;ZeNE6I9Zikmrp/#c---EIUx&OUMG3J2u;rJ~dSdeI0P,g@=Hmj^YB:p@0ERVcPX#.Q%-8c9Pv09fW(v?J;m4otCxGKFbziDJ]%g3FGUF^-6k0Q3G9!!X58V1OkTDB?b(BLZ9(lI$g3z*KLJ:+:]xvt~CVVhX^[f^J,?u!J3H#m4La$7s~FyHqPTFH6=3m$RVNVd.lLpOTuEXPfn6Xo_xvw=i@SI5hIxg*OvtvK$d:+QC_&Hd_m?j8P=Df;(*v#6&*450(D:5xAn=dGVDtu~EnzyTum?.sPpg7Lb8v7jX~3kyh:$:mm^O?;1zzkkGl(oM*N~SlLIb#6^ApG7Rx=!cIy@r9@aDib)$Jk)nu4B_G(]zgEJZM^YdLh9lG:sSdO@f$.G~LIN+im@3rPd4/.:79$V=?m#,dY5#/,8w~rwBDne]:%Cx?+]qV4(]lZ*53&*C5v+dqv=jrRjB0UV-t*RF$yvOESS*Ewwu7!hI*1KmJtcLI&E8Yg)QNbIIS,YX!:.KIQVHp3r62:VqflOe036XZ)@?GDqfB9g3YD!b!#2gI:ZW#ja6ohgvXputBt1#cpeP;lhSV,o8ZNyYnW8tB;E=!Pdd(Ony7gb#IC]KqYnw!-Qbx6e=)$acdO88k5V&b^2=YHgks.9a%*h#mcoh*58=FL@QbF#$L1?+8L3t3kjumr_9bJ(i+;S4)z3f1XVuT&^.MvhjU2%+x=t,J_OUX$j/8?(bw^Lo8l=(GJZ&W0(iWp,0%Zpn$n7+89w^NEgs1-&X=E6aVSd4/0(G1]xr~VWVsyKE.S!GDJXEo_1@=?ZqHXH?SNYQnSEPKO[FgvRPA5mJsoLPwsS%yR96m?5GqpxUKh!7~LGv$t](NmZ[37CM+N:!YQbObs%iW,:79wWC(X-=N,8L-J:7)r,zQymJl1&3Q8(@m=F:vg&cGBjbzBInp0uuTle%kyK8(DKBA[^3D1dA$tKnL@,]Xel:$L4GR1a2g/@WnEFRTg-[_o?[h%=a.,cIL?IFE(su9mX[$rjKW_%i~#3*$hc$*[2G#q#^sTOh&8CQWvHMHsEcljx5W/Q1.*gsYvSOyi1xj4K5OuRmg[VJoRlcd2[VN8WxMl9z5oabRzU2MgsqaI3^]04mEsVC8Ksx,T!/56kyt7vfP?w$p-s#fLZDX4?Nb,qA$NHN=$=6dP(LJ([WBz~-x[D&V3_dYy[)eVt!RqhHp1S_d@!G?*7mF&ZsOo?vgX098um5KV[%uJ+&[*?tqxI(=_k=h!TX]tMXlfrDS%ZM6@^z($5T]p/WJ7jSAen^tRGs%Z[j(C6e*PkiZW4d!N6.f$]aNU9d$z4=wqEmcrQJw+_Uy2k2M(zx.u53t=9%fJdHMvcGzAGt~z!#899AxG7=2M,acDLj#~gV42^[y8xYF&!0;w0+jS0.e+;f]M+GbT5MK5;CktW$(1QnBf,Zh4neZWOiY.a,2==@+k$AijwQ9OHW$XLI=j=UQZZXfoNN3Bel9E.QBL&cySxC[Ejg&GrFf2r.=Sc;ESBOsOvi&lmim3vRm2$LIklAbTD=CBGR7%loapWhi7VkN,MneYXV&Fb3]^X1:7FEL2pYSg+a[xUVRrxiYFIB6sK)VH8kM0QLdOc@5VAS$f]Bc+ahBZ~g(BixtEwl%0o*~PKv^^^xTJnOwbuqEYLG(B-1led1Kwv=)$0:guEtP[n:[2*G]4~Nw4$gs[ha@UOj#:2MSWwl5wN],B$]tz=)_~7bo7P(.e_?h-LEVyR5Y@#b&JJY^OaZJ!0&$&FRPG?iJ,(:TFFhL8#6r!daA;G/TJnXtK*q=kMXuCpt2k6MRpix2Sd!%S0hG8CEq5NKQx!,,5:,J,jDg4ai6cpOGOPUMBN-[&1:,O(-.,LKnW8SvNN]IMlafMG8YE:jfJlltjFu7N[6nu57[uOzx!xj1dWA=b6(TM#Tfelg,~s=alAJ~johik]Ljlk)2z*$K6c5QAD_^?27,MuTiLDG:ia#tB/%lg~tlI?Z9m~qjhm]@@xnv9cxC[~B$g9kL8]T7!tWfG!@Bq/H3[=~bWJFh(dN%5,KRiYEq#yyr6NzM4HC]u&mlX)VELlQu1wbRqhhdEDh(B6Yp_[tgaO=5iNb1!X(W^i0?[85A,l?$en#6km-7uVM[3+],Oz5?yvw=n[.e&Mkrn1PsaG!j!:^KIISveJzFVM]q$h=+Q*3S)0-EQkA4@Rob%xlWACoDC^ienw*B1[H$g,9z2nj#tEEfV6?Cu7*Cg6nEG(kv;_3iIwGSt)YP6hUIRppdA~aVRB3GBilaWgw3fifJb!sp42j3?8_I$XCclzH*Lt:UQr;p1w0/-e6oi074h-K@3.)g#+.3SdnS_5GOc^V9w&=-SVZx#4s@$EWS~[0g~_BLExq=t@2#zi~]mWg(]:U2KYGKW5zkhC/ENIg5iWx%oY?YOD&T!9Dn3NV5tD9?F/Y(4k:u_1Te1SUKrMqN-/2OKv5R[p0acCYJ5jvwY0X7NY]odBiXoMi27Zhjdb9#LNiNiCkf72M$?nocPA)UV;~~3*i@glf@PmZ5oGMLE6,B3QFyi3TNe*Y8IjSqdQruffrvUB6t#CFE7jl#BjwBQuNR&vjiC*Fv3Ld&67dx~s~%9x71;1+[2h*F7hvZY&ghAh0Ne$R[NItql5!b:CIrNi(!EJuM#/#nP8YIZVT%6Yg2X_yWkjl$BDc?gzhPS.&6B6nfvigU3HgQd0wDl5d]~SL5868DMW@B0N!BV0=LAWOY;,zEK~k.(*taXI5pS@ra*HW;Ah*bS5uw4j[iB9vQaciA4lx12psiZNX.NyT:8$[75xODJ?3Ad4RCJAFs,q!DAodR!F)ateM*osrD4MWUJZ!ZzgHUR++ENx.Hx]p$0.2,M](~--MU7]/%$+([$s5MzK3kD:(3Xk^cS.H*sJ@EMNBPmMz1D^U#MU9LRzPKXQn@PgC=jmvHEM#&9pg)ILX?BMIHWxe*E6].F$-tm.3we~O:m=I+IEQjfey)dy]_-HVqAlM4o)s0sFvPW?2m)p-fn)?E@x8XIUoU:?n2)uBmf8r2]9/p9g?$ujjV)(5Q!LK97yr(NX?G6UVHfnP5/l9Er]zjeCY13VgRmzlOy89=SuLDQ,Uo&i,K-U#CZs1tf9cJ9)$uZrB=m&[FCC&aBRhuk)ABD@V_:,i-Et^0li]6T3e0[fDV]paT+!o5zeM8BSTX_8f4Yf,Z,+lw6.f$%R)z/5Y8TA.k:K5!zL+K#2I1rn3j8w17#3%voRZ%2sI=7]MNi?X3s5LcDTqKHk@0Ed)v89LGIu*BgNovdv&RtjLDvi@fQ%s+~8Q,i&(q[4IJf(d)T~LaM1q;v.Qt+C5lmiyvq:sg.QhO7dkErD~p@0.~6~ZBRXs)pVB.4]4Jt@HQvKsC_Q14qsr(i,[ex/xK&MZ&J-Z8.d~1hUogIOCGc;#0wN2.3?7I!#8(JKEpa-sU0h$N1=qk=5ujkZJra+L^H6U$g+l.eIok.FUcZZLRo3m1/*ehr;kil=Wip~I/MQY%PB!qC-6%bTN@_9sjycnZE2?Q@yt[0fM6w0J=u,PfW!;&:)Po#&koKz]GCGDY$hA?@5IOWZI#+%=#*!nV:!k*VV8%5@wGCfE8xi$s=0Y5h]4enWrCvzZZf;oX7MzjLyfgB,t/!-fDWhELW23WDF7]Fq?4vaVm#iUSH!WloI5jC2ET#g=$HP~A0=3I+#l$H-[tx!FT*Y$]Ts.tfo.ctMW3o&(X-M2P7a!m+d#i-d-~S-M*:IaO)3gb4%8x(zi[MY38M5a=2);/jOh.^tcjA&@01y()un1pV++SWbx-#R[nCP#l?Q;KekiNPF[[#muwEx0?]zW#JL7Hg=2fq;0K4QSfaITjWc?cJerkD5)8q9gK#UF,@%?&4Lu.8vgIv0l,b%k._5Y[K7qRmOYRP@yYvSTVZ*!o%+GD8Qczww,Kvsvh:EmoFzZ2J_As/_=yfXFr(KD)/OgOP]WWmIB_vf5hDtCVP2Ml*i?HadW0oTV-Fv?g0Vb^LOpseII~))~)LoKsUN4._0o2D]QLu*vHYUJ.1]p:3_hs+k%jVHS)r9u+_JO@!T;!q/-qdg0Wiv6vC[yB%c#dlDhimbn6v9$Z]J5g,XJ)1Mn75FK@AkQLXn1-e4MMsT7OrX.9CkXpg7NJa6^q$GanVv.J$t&oZs._a?/FphzIk2jz~!XO55ySQIHB,r]d]3suhSw)Lap1[~-%iTP(R@fN8&]m::!sYdEK_I8&NcH2EV@j)gBBmmr7glEumQvAcTr6dM8yfaQ$H?ehnF2Ldye.#Ht,ONU7%_QfR7FS39NgeS?VTT;Nms,u.7Y5!z%v!2Aq6YIF/Bo=YHAJdMULD,,FL-,tU@1K8(hmt0_fBw)4TN3p]GMQ/*IE@K$1K[T.toB2Tg$5jD;(9dG*$;43/x]BSlqa*TyZ%d?SxYEfu3)yMmMEuN^?D$Wa,g*Y:F&zG#ruIN~)6q:2e8nu;[R4=/-d;5oOMB&#*ef.r#G0:rXCkfJYUl!-CsX(1[Z0X3(6MIe9yikT%N+hsmVQbjm?,![#*06.e.j-d.#/b_XhA$=rZ?cs90Y5#/,3yTl2117u^;Y&~_7R4qHp.0Y6?293GTrakIs@-;gMJ$Ggl?iQT+Sy]Q#=Vb?gGP@w5sjodXG)I&ydz~a1+&&$,vV18rT8ubpp8n3QfxXI*9F_n5yz)lXp]~eTgD(MF.qM4vxQo6s+4ErHit#%]S5:yJE-9uQRcIG.gIdKs8YxVlV?SH^LyF4R.u%?mDGl4QR)G;uFKkzecH(ZlxFBGU5^zaHpZDq#iEF8B[]Kp)#N/#07~PH*ZElxwg8hIu-bhdq:u:)@KKOn4xH$d:I/%sUhtem?_,Ghat9jy-.(ANSk9C]B@y1XND5gbN%ZelP!h6KVT.*_$Gk!;@tGJ1!,eyL)xDw%BKsGQCmQe8UpN3DG7Go3DxvXW@)tGRzGW7l7op5J77Dg4QV]h(l%q750;W[H[ExG&#vWEeoMu$7!gEAPX@Dmevd3]PYJ,f6exrXdi1^MmG!%xe/XJ$;HN9b50+K!i51@FHBdqO,SQZc;2,T3Gy2G*/YHc)3TRz$C+uDH16l-#NEhRp+xz~o~phG2UuHHrK9HGE$o4L(u=7gshKuIyQJu(P!?3OkLQT$K8Rnrp?o*[aTOj)AU3^g;pK*+u92,&+0rHYG4@:L-DMrF&#NJsO~B$ze*Qv%?E-xw8#k]l;&1^!NM;$e]tZFBN?U[V(#f.IPVIJ*4KCA+?6CM0e%m[O/daFvo0(H.v+qEtr,ih!&V!wg;Hv6a#gQWwu$;,dfZ96Vsr?~#^Ma72C9BgYWEixGe#@.wE:wEx0?uSR;*VRDxenSihn4MJ[Qkm21JdEAy-AXk6?p,*7)A%24-DTYcQ5K!1KltGEN,aV)FsMu0bwIT[:5IM8-0PQ/196r3hlMJpLBhW,53&bg5[/C-f76wgYObBk?I$DPf:/vLlMqP@-MfgoHT0,3RSYu*r/SD6b!=@3X%XH-Va2cHSHrd1zkUuvwq]?meErf]hnMyqC;4vI:v8[)*1[MjyQWR:T6mddEUu%bo?Toihh3ODi9+mh[Lcy]j3,B&Gsw:T6JdYNhfkGyLg6^9_-1cBzmx%QcRST-w-2#Cbfe^.Yt_~@L$%!c:5-ELKBIOW[P)NyPfg7;m,^.ZlLL6a/:lTv6su1=:U=9e0iZ#BO5Gv8HE=f!7RtkArCjFwW0007s:Eg%.7[!_%)L/*nA*(~-Kk%V]abrp;VPpd0f~:MM*=*z[Y;(Cg=pd.+NDu1K#+ub,fxaviWUB;SMo:u7:Lfq1--pukhLpI)X:c~ZD-b1?hGgid+LkVzh#I1m1=GA4bH+bRfs5j;TN7PVX_U9MezvWt=D)p/1^;^9[LsU#Rg5)p3Z,ylk+RqBLW41RsqHkC=OMz$DX(0TwUBMoF2Qq0P3ebMPFc;yw3VBTT1[2JM.w5ab&,cz,)oI;=Vtfa06$zU7X=H0@kfA82,V7r(j?XP#l/yJb]ryB5HxpV@CCX!:2dPPK[yv@Vn5(qrt~&dC?~yXA2F^G%ZC]k4CzGL#E/~bh#J9H[a+-b1Oi8n2gxY@FvT?t[CB0fREC.Kszn7)u(6dQ:f~VWLII9Fa@.MC7%woxMj#C2r*/Lq]^Z-]7ocL(Vt@dS-[HvUbmok;Miw.-),!QuD-Z%:ys]C76q-j24^uS?Ols%V8]GolL9o]j9AM0s87;CYxr(XcENGWCon$cCEH/jC(=~+;Xny.*UoB$RDh0]K5TG:_Ec/,xUvpEP*,avrux!(n9eHB]d~)g))n7a]Ug:4kyy2b6v60!#IW7R?G%#^$(h+K*]QT!IYk]+5&./FteVHHJU^2*pS]jAqBgLLa(CE:PVY.9ut?zk)yVnZ!jeRhS#z?9MtJ/]H6J?KzaIzZW8i=eCjtXGW=TkUnTyhq;)500c5;Mn3$[PRA0cB;#+@x9UBw]m#$$cRvgph+l30Wa34~fg=3]tw@a$gW*o7W)Fl^uS[R!YGF:lQ,Zg#1HUVYw.3[3yU@U&-B]i%.M1zbsj=1Q,k8I$~/oTNZPMaT]$,-CCtxSVQB=G7+$Qlvi&GHZ:_UPQi8,IBoh4F,D7-fH8x:;NoV-Gbmd8tcz(6ufvHhaJ%vpU=aBCX5#FmL9A(9U78N(Dnm7x0hk9:Z%B)3IKx:[Q206=HlD@,,!*0K-LMwA(yhIrZe]kQN#-ASH5A#t(L8Q9qW7mv$eT;$F^Orf?@tktt*%#[EUoJAv#QBk&~f($A(UQC7XtdO2MdMGhO:M^XDDy@rR=@35)$M_xPRqwxx]~rM;WZR:%3=ut^F0M8$l90(ZtUhrotRpE03(#b7jJvg$8t=%j7WbVV)0Jkg6lZSa5uj5MvBeW%C$!3s(gbVkdlYzpSg34&b@k!+T?yaWJP~7Na1.=%/9!Y5#:QsEro?7qjVR,/J^2u3T1QTOQS)9tEPU0hF#-dISu/v@jelK)7xhvjvBo:H[D]1FOJakH59O&b5oe(?P~!2:@VLou!Xi8U~?[39(SOA@JYDOkDkS8ljbmi7;eiN,@q8jAoH=]q$~#J]Va7tbmf$n=Yk=&Q=),U,lL1kd~=PS!7eQ]!q3&]Z*!cx1,tVA[6+,7e;dL30ZSZ+*rQNR:^y$+0A#*&1^[rI:m!0]4XPjf8?m3/C_^!W)1]*k@Rt%#luuojofZB1Y83LMc&1?%SA6R1hQOMVu*7Su0WDrvXKiZF_freazhn[JY4$[wO:oaDwOb5[AQ:%LN,!JM3^^PU,k%7)*#n2%y=tcA:*ebS4xpoxtFr6SSrQPbxnS-01"⟩]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

def cost (i : Fin P.size) (j : ℕ) := if h : j<width M P full i then jump M P full i ⟨j,h⟩ else 0
def offset (i : Fin P.size) (k : ℕ) := ∑ j∈Finset.range k,cost M P full i j
def steps (i : Fin P.size) := offset M P full i (width M P full i)
def first (i : Fin P.size) := B15.PositiveCells.ShellFan.index M P (previous P i)

theorem sum_steps (i : Fin P.size) : steps M P full i=∑ j,jump M P full i j:=by
  unfold steps offset
  rw [←Fin.sum_univ_eq_sum_range (cost M P full i) (width M P full i)]
  exact Finset.sum_congr rfl (fun j _=>dite_eq_left j.isLt)

theorem next_offset (i : Fin P.size) (j : Fin (width M P full i)) :
    offset M P full i (j.val+1)=offset M P full i j.val+jump M P full i j:=by
  rw [offset,Finset.sum_range_succ]
  exact congrArg (fun e : ℕ=>offset M P full i j.val+e) (dite_eq_left j.isLt : cost M P full i j.val=jump M P full i j)

theorem serial_edge (i : Fin P.size) (k : Fin ((star M P full i).length-2)) :
    VoronoiAdjacent M.diagram.center (P.vertex i) (O M.diagram (site M P full i k)):=by
  let D:=M.diagram
  let T:=star M P full i
  have lim : k.val<T.length-2:=k.isLt
  let j : Fin (T.length-1):=⟨k.val+1,by omega⟩
  have e : O D (site M P full i k)=T.vertex ⟨j.val,by omega⟩:=serial_eq M P full i k
  rw [e]
  exact original_pair D (T.vertex_ne _).symm
    (show P.vertex i∈(T.face j).val by rw [T.face_vertices];simp)
    (show T.vertex ⟨j.val,by omega⟩∈(T.face j).val by rw [T.face_vertices];simp)

theorem serial_at_of_span (span : MixedSpan M.diagram) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    site M P full i ⟨k,by have :=length_three M P full i;unfold width at fit;omega⟩=
      path M.diagram (first M P i) (offset M P full i k) := by
  induction k with
  | zero =>
    change serial M P full i ⟨0,_⟩ = path M.diagram (first M P i) 0
    simpa only [path, first, Function.iterate_zero, id_eq] using first_serial M P full i
  | succ k ih =>
    let j : Fin (width M P full i):=⟨k,by omega⟩
    have prev:=ih (by omega)
    have ad:=next_offset M P full i j
    change offset M P full i (k+1)=offset M P full i k+_ at ad
    rw [ad,←B15.PositiveCells.ShellFan.path_add M]
    change right M P full i j=path M.diagram _ _
    rw [←prev]
    rcases jump_shape_of_span M P full span i j with ⟨one,yes,_⟩|⟨two,yes,_⟩
    · rw [one,path_step M.diagram _ 0];exact yes
    · rw [two,path_step M.diagram _ 1,path_step M.diagram _ 0];exact yes

theorem serial_at (few : ears M.diagram≤1) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    site M P full i ⟨k,by have :=length_three M P full i;unfold width at fit;omega⟩=
      path M.diagram (first M P i) (offset M P full i k) :=
  serial_at_of_span M P full (mixed_span M P full few) i k fit

/-- Both endpoints of every prefix meet the same physical shell site. Once the
previous prefix has at most four steps the next one has at most six, so the
short-cap estimate applies to that exact clockwise prefix. -/
theorem prefix_cap_of_span (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) (hn : M.diagram.m≤30)
    (span : MixedSpan M.diagram) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    offset M P full i k≤4 ∧ (M.diagram.B=16 → offset M P full i k≤3) ∧
      (M.diagram.B=17 → M.diagram.m≤29 → offset M P full i k≤3) := by
  let D:=M.diagram
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    let j : Fin (width M P full i):=⟨k,by omega⟩
    have prev:=(ih (by omega)).1
    have ad:=next_offset M P full i j
    change offset M P full i (k+1)=offset M P full i k+jump M P full i j at ad
    have step : jump M P full i j≤2:=by unfold jump;split <;> decide
    let d:=offset M P full i (k+1)
    have short : d≤6:=by dsimp only [d];omega
    have edge0:=serial_edge M P full i ⟨0,by have :=length_three M P full i;omega⟩
    change VoronoiAdjacent D.center (P.vertex i) (O D (serial M P full i ⟨0,_⟩)) at edge0
    rw [first_serial] at edge0
    have edge1:=serial_edge M P full i ⟨k+1,by have :=length_three M P full i;unfold width at fit;omega⟩
    rw [serial_at_of_span M P full span i (k+1) fit] at edge1
    have hmem : P.vertex i ∈ Q D := by
      change P.vertex i ∈ interiorSites M.diagram.center
      rw [←full]
      exact (Finset.mem_inter.mp (P.vertex_mem i)).1
    let B : Bridge D (first M P i) (path D (first M P i) d):=
      ⟨P.vertex i,hmem,edge0.symm,edge1⟩
    have hB1 : 16 ≤ D.B := hb.1
    exact actual_span_bounds D (l:=D.B-d) (by omega) (by omega) hb hn B
      (D.rho_lt.trans radius_lt_upperRadius)

theorem prefix_cap (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) (hn : M.diagram.m≤30)
    (few : ears M.diagram≤1) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    offset M P full i k≤4 ∧ (M.diagram.B=16 → offset M P full i k≤3) ∧
      (M.diagram.B=17 → M.diagram.m≤29 → offset M P full i k≤3) :=
  prefix_cap_of_span M P full hb hn (mixed_span M P full few) i k fit

def marked := Finset.univ.filter (fun a : Port M P full=>jump M P full a.1 a.2=2)

theorem ear_count_of_span (span : MixedSpan M.diagram) : (marked M P full).card=ears M.diagram := by
  let D:=M.diagram
  let A:=Port M P full
  let Z:=marked M P full
  have identity (a : A) : jump M P full a.1 a.2=1+(if a∈Z then 1 else 0):=by
    rcases jump_shape_of_span M P full span a.1 a.2 with ⟨one,_,_⟩|⟨two,_,_⟩ <;> simp [Z,marked, *]
  have eq : (∑ a : A,jump M P full a.1 a.2)=Fintype.card A+Z.card:=by
    simp_rw [identity]
    simp [Finset.sum_add_distrib,Finset.sum_ite_mem]
  have total:= (runs_of_span M P full span).total
  have flat : (∑ a : A,jump M P full a.1 a.2)=D.B:=(Fintype.sum_sigma _).trans total
  have size : Fintype.card A=(layer D (Q D) 1).card:=(Fintype.card_congr (entries M P full)).trans (Fintype.card_coe _)
  have all:=count M P full
  have dis : Disjoint (layer D (Q D) 0) (layer D (Q D) 1):=by
    apply Finset.disjoint_left.mpr;intro f a b
    have A':=(Finset.mem_filter.mp a).2;have B':=(Finset.mem_filter.mp b).2;omega
  change (family D).card=D.B at all
  rw [family,Finset.card_union_of_disjoint dis] at all
  change Z.card=(layer D (Q D) 0).card
  omega

theorem ear_count (few : ears M.diagram≤1) : (marked M P full).card=ears M.diagram :=
  ear_count_of_span M P full (mixed_span M P full few)

def walked (k : ℕ) := ∑ j∈Finset.range k,steps M P full (shellAt M P j)
def origin := first M P (shellAt M P 0)

theorem base_at_of_span (span : MixedSpan M.diagram) (k : ℕ) :
    first M P (shellAt M P k)=path M.diagram (origin M P) (walked M P full k) := by
  induction k with
  | zero => simp [walked,origin,path]
  | succ k ih =>
    let i:=shellAt M P k
    have run:=serial_at_of_span M P full span i (width M P full i) le_rfl
    change serial M P full i ⟨width M P full i,_⟩=path M.diagram (first M P i) (steps M P full i) at run
    rw [last_serial] at run
    have same : first M P (shellAt M P (k+1))=B15.PositiveCells.ShellFan.index M P i:=by
      rw [first,shell_step];exact congrArg (B15.PositiveCells.ShellFan.index M P) ((finRotate P.size).symm_apply_apply i)
    rw [same,run,show walked M P full (k+1)=walked M P full k+steps M P full i from by dsimp only [walked,i]; rw [Finset.sum_range_succ]]
    rw [←B15.PositiveCells.ShellFan.path_add M,←ih]

theorem base_at (few : ears M.diagram≤1) (k : ℕ) :
    first M P (shellAt M P k)=path M.diagram (origin M P) (walked M P full k) :=
  base_at_of_span M P full (mixed_span M P full few) k

/-- Each receiver is numbered from one common start of the original owner circle.
The two faces on a skipped owner are the actual ear and its neighboring SOO face. -/
structure Bounded : Prop where
  ledger : RunLedger M P full
  word : (∑ i,steps M P full i)=16
  cap : ∀ i,steps M P full i≤3
  ears : (marked M P full).card=Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram
  starts : ∀ k,first M P (shellAt M P k)=path M.diagram (origin M P) (walked M P full k)
  at_step : ∀ (i : Fin P.size) (j : Fin (width M P full i)),
    let D:=M.diagram
    let a:=path D (first M P i) (offset M P full i j.val)
    let f:=atom M P full i j
    (jump M P full i j=1 ∧ face D a=f) ∨ (jump M P full i j=2 ∧ Ear D f a)

theorem bounded (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (few : ears M.diagram≤1) : Bounded M P full := by
  let L:=runs M P full few
  refine ⟨L,?_,fun i=>(prefix_cap M P full ⟨hb.ge,by omega⟩ hn few i _ le_rfl).2.1 hb,
    ear_count M P full few,base_at M P full few,?_⟩
  · simpa only [sum_steps,hb] using L.total
  · intro i j
    have eq:=serial_at M P full few i j.val j.isLt.le
    change left M P full i j=path M.diagram (first M P i) (offset M P full i j.val) at eq
    rcases jump_shape M P full few i j with ⟨one,_,act⟩|⟨two,_,act⟩
    · exact Or.inl ⟨one,eq ▸ act⟩
    · exact Or.inr ⟨two,eq ▸ act⟩

/-- In the ear-free branch each switch in a fan belongs to its original
SOO face, even when neighboring shell vertices receive zero switches. -/
theorem simple_port (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (i : Fin P.size) (j : Fin (width M P full i)) :
    jump M P full i j=1 ∧
    face M.diagram (path M.diagram (first M P i) (offset M P full i j.val))=atom M P full i j := by
  rcases B.at_step i j with yes|⟨two,_⟩
  · exact yes
  · have member : (⟨i,j⟩ : Port M P full)∈marked M P full :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
    have empty : marked M P full=∅ := Finset.card_eq_zero.mp (B.ears.trans zero)
    rw [empty] at member
    exact (Finset.notMem_empty _ member).elim

theorem simple_offset (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (i : Fin P.size) (d : ℕ) (fits : d≤width M P full i) : offset M P full i d=d := by
  induction d with
  | zero => simp [offset]
  | succ d ih =>
    let j : Fin (width M P full i) := ⟨d,by omega⟩
    rw [show offset M P full i (d+1)=offset M P full i d+jump M P full i j
      from next_offset M P full i j, (simple_port M P full B zero i j).1, ih (by omega)]

/-- The shell support is the owner at the right end of this particular run
measured from the common original switch. -/
theorem support_at (B : Bounded M P full) (k : ℕ) :
    P.support (shellAt M P k) =
    M.diagram.boundary.owner (path M.diagram (origin M P) (walked M P full (k+1))) := by
  rw [←B.starts (k+1),first,shell_step]
  change P.support (shellAt M P k) =
    M.diagram.boundary.owner (index M P ((finRotate P.size).symm ((finRotate P.size) (shellAt M P k))))
  rw [Equiv.symm_apply_apply]
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq _ _ _).symm

theorem walked_total (B : Bounded M P full) : walked M P full P.size=16 := by
  rw [walked,←Fin.sum_univ_eq_sum_range _ P.size]
  calc
    _ = ∑ i : Fin P.size, steps M P full i := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (steps M P full) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    _ = 16 := B.word

theorem locate (p m : ℕ) (fits : p<walked M P full m) :
    ∃ k<m,walked M P full k≤p ∧ p<walked M P full (k+1) := by
  induction m with
  | zero => simp [walked] at fits
  | succ m ih =>
    by_cases before : p<walked M P full m
    · obtain ⟨k,h,lo,hi⟩ := ih before
      exact ⟨k,by omega,lo,hi⟩
    · exact ⟨m,by omega,by omega,fits⟩

/-- Every one of the sixteen positions locates the exact receiving shell
interval and its original Voronoi face. Prefixes count from the same
switch used to identify all SSO support owners in `support_at`. -/
theorem receiver_at (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (p : Fin 16) :
    ∃ k<P.size, walked M P full k≤p.val ∧ p.val<walked M P full (k+1) ∧
      ∃ j : Fin (width M P full (shellAt M P k)),
        walked M P full k+j.val=p.val ∧
        face M.diagram (path M.diagram (origin M P) p.val)=atom M P full (shellAt M P k) j ∧
        P.vertex (shellAt M P k)∈(face M.diagram (path M.diagram (origin M P) p.val)).val := by
  obtain ⟨k,small,lo,hi⟩ := locate M P full p.val P.size (by rw [walked_total M P full B];exact p.isLt)
  let i := shellAt M P k
  have next : walked M P full (k+1)=walked M P full k+steps M P full i := by
    simp only [walked,Finset.sum_range_succ,i]
  have width_eq : steps M P full i=width M P full i :=
    simple_offset M P full B zero i _ le_rfl
  let j : Fin (width M P full i) := ⟨p.val-walked M P full k,by omega⟩
  have add : walked M P full k+j.val=p.val := by dsimp [j];omega
  have inc := (simple_port M P full B zero i j).2
  rw [simple_offset M P full B zero i _ j.isLt.le] at inc
  change face M.diagram (path M.diagram (first M P (shellAt M P k)) j.val)=_ at inc
  rw [B.starts, B15.PositiveCells.ShellFan.path_add M, add] at inc
  refine ⟨k,small,lo,hi,j,add,inc,?_⟩
  rw [inc,(atom_incidence M P full i j).1]
  simp [i]

def sourceWord := (List.range P.size).map (fun j => steps M P full (shellAt M P j))

def sourceCode := Nat.ofDigits 4 (sourceWord M P full).reverse

theorem decode_word (w : List ℕ) (small : ∀ d∈w,d<4) :
    DiskCovering.N30.Lower.B16.Individual.digits w.length (Nat.ofDigits 4 w.reverse)=w := by
  apply List.ext_getElem (by simp [DiskCovering.N30.Lower.B16.Individual.digits])
  intro i _ hi
  let a:=w.length-1-i
  have ha : a<w.reverse.length := by simp only [List.length_reverse];dsimp [a];omega
  have revSmall (d : ℕ) (hd : d∈w.reverse) : d<4 := small d (List.mem_reverse.mp hd)
  simp only [DiskCovering.N30.Lower.B16.Individual.digits,List.getElem_map,List.getElem_range]
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ revSmall,
    Nat.ofDigits_mod_eq_head!,List.drop_eq_getElem_cons ha,List.head!_cons,
    Nat.mod_eq_of_lt (revSmall _ (List.getElem_mem ha)),List.getElem_reverse]
  congr 1
  omega

theorem decode_source (B : Bounded M P full) :
    DiskCovering.N30.Lower.B16.Individual.digits P.size (sourceCode M P full)=sourceWord M P full := by
  have bound (d : ℕ) (hd : d∈sourceWord M P full) : d<4 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    have := B.cap (shellAt M P j)
    omega
  simpa only [sourceCode,sourceWord,List.length_map,List.length_range] using
    decode_word (sourceWord M P full) bound

theorem source_prefix (k : ℕ) (hk : k≤P.size) :
    DiskCovering.N30.Lower.B16.Individual.prefixSum (sourceWord M P full) k=walked M P full k := by
  rw [DiskCovering.N30.Lower.B16.Individual.prefixSum,sourceWord,←List.map_take,List.take_range,min_eq_left hk]
  exact range_sum _ _

theorem find_receiver (k p : ℕ) (hk : k<P.size)
    (lo : walked M P full k≤p) (hi : p<walked M P full (k+1)) :
    DiskCovering.N30.Lower.B16.Individual.receiver (sourceWord M P full) p=k := by
  apply DiskCovering.N30.Lower.B16.Individual.WordSymmetry.receiver_of_interval (sourceWord M P full)
  · simpa only [sourceWord,List.length_map,List.length_range] using hk
  · rwa [source_prefix M P full k hk.le]
  · rwa [source_prefix M P full (k+1) hk]

/-- The integer code decodes to the actual physical word, including all
leading or terminal zero entries. Reading the receipt's receiver function
at any position selects the third vertex of that same original face. -/
theorem coded_receiver (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (p : Fin 16) :
    let w:=DiskCovering.N30.Lower.B16.Individual.digits P.size (sourceCode M P full)
    let j:=DiskCovering.N30.Lower.B16.Individual.receiver w p.val
    let a:=path M.diagram (origin M P) p.val
    j<P.size ∧ M.diagram.boundary.owner a∈(face M.diagram a).val ∧
      M.diagram.boundary.owner (M.diagram.boundary.next a)∈(face M.diagram a).val ∧
      P.vertex (shellAt M P j)∈(face M.diagram a).val := by
  obtain ⟨k,small,lo,hi,_,_,_,inside⟩:=receiver_at M P full B zero p
  let a:=path M.diagram (origin M P) p.val
  obtain ⟨_,_,leftOwner,rightOwner,_⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    M.diagram.normalizedCover (face M.diagram a) (Classification.BoundaryFacePrices.directed M.diagram a)
  dsimp only
  rw [decode_source M P full B,find_receiver M P full k p.val small lo hi]
  exact ⟨small,leftOwner,rightOwner,inside⟩

theorem coded_support (B : Bounded M P full) (i : Fin P.size) :
    P.support i = M.diagram.boundary.owner (path M.diagram (origin M P)
      (DiskCovering.N30.Lower.B16.Individual.prefixSum (DiskCovering.N30.Lower.B16.Individual.digits P.size (sourceCode M P full)) (i.val+1))) := by
  rw [decode_source M P full B,source_prefix M P full _ i.isLt]
  have ix : shellAt M P i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [ix] using support_at M P full B i.val

theorem physical (hn : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∃ (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P),Bounded M P T.full := by
  obtain ⟨S,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hn hb
  exact ⟨S,T,bounded M S T.full hb hn.le T.ears_le_one⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
end
