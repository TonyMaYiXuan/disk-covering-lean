module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
meta import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry013
meta import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.PinRodWindow
meta import DiskCovering.N30.Lower.Classification.PinRodWindow
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block004
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block004
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block005
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block005
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block006
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block006

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree

/-- Labels 0 through 3 are consecutive owners. Label 4 is the interior
separator middle. 3 and 4 below are the two possible mixed diagonal faces,
and 5 and 6 are the two pure outer ears. -/
def vertices (t : Fin 7) : Finset (Fin 5) :=
  match t.val with
  | 0=>{0,1,4} | 1=>{1,2,4} | 2=>{2,3,4} | 3=>{0,2,4}
  | 4=>{1,3,4} | 5=>{0,1,2} | _=>{1,2,3}

def chart (s : Fin 3) : Finset (Fin 7) :=
  match s.val with
  | 0=>{0,1,2} | 1=>{5,3,2} | _=>{0,4,6}

def low (k : Fin 3) : Fin 5:=⟨k.val,by omega⟩
def high (k : Fin 3) : Fin 5:=⟨k.val+1,by omega⟩

theorem unique_code : Function.Injective vertices:=by
  have bank : ∀ i j : Fin 7,vertices i=vertices j → i=j:=by native_decide
  exact fun _ _ h=>bank _ _ h

theorem code {s : Finset (Fin 5)} (card : s.card=3) (chord : ¬(0∈s ∧ 3∈s)) : ∃ t,vertices t=s := by
  have all : (Finset.univ : Finset (Fin 5)).powerset.checkAll
    (fun x=>decide (x.card=3 → ¬(0∈x ∧ 3∈x) → ∃ t,vertices t=x))=true:=by native_decide
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all s
    (Finset.mem_powerset.mpr (Finset.subset_univ _))) card chord

abbrev at_edge (s : Finset (Fin 7)) (k : Fin 3) (t : Fin 7) := t∈s ∧ low k∈vertices t ∧ high k∈vertices t

abbrev Rules (s : Finset (Fin 7)) :=
  (∀ k : Fin 3,∃ t : Fin 7,at_edge s k t ∧ ∀ u : Fin 7,at_edge s k u → u=t) ∧
  (3∈s → 5∈s) ∧ (4∈s → 6∈s) ∧ (5∈s → 2∈s → 3∈s) ∧ (6∈s → 0∈s → 4∈s)

theorem classify {s : Finset (Fin 7)} (rules : Rules s) : ∃ r,chart r=s := by
  have all : (Finset.univ : Finset (Fin 7)).powerset.checkAll
    (fun x=>decide (Rules x → ∃ r,chart r=x))=true:=by native_decide
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all s
    (Finset.mem_powerset.mpr (Finset.subset_univ _))) rules

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price physical)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance Classification.OwnerWindows B15.PositiveCells DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Classification.ShortSeparator
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem inside_leg (H : Balanced (scaled M) w) {x : Point} {a : Fin (original M).val.m}
    (lft : LoadedStep (scaled M) w ((scaled M).c a) x) (inner : sqNorm x<(scaled M).Q^2) :
    ∃ (g : (original M).val.Face) (u : Vertex g),u.val=a ∧ 0<faceWeight w g u ∧ x=(scaled M).w g := by
  obtain ⟨l,hl,lab,eq⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.at_site M H lft
  rcases l with ⟨g,u⟩|⟨i,b⟩
  · exact ⟨g,u,lab,hl,eq⟩
  · change x=(scaled M).q i at eq
    rw [eq,(admissible M).2.1] at inner
    exact (lt_irrefl _ inner).elim

theorem second_label (H : Balanced (scaled M) w) (f : (original M).val.Face)
    (hf : ∃ v : Vertex f,0<faceWeight w f v) {a : Fin (original M).val.m} {x : Point}
    (atFace : x=(scaled M).w f) (leg : LoadedStep (scaled M) w ((scaled M).c a) x)
    (inner : sqNorm x<(scaled M).Q^2) : a∈f.val := by
  obtain ⟨g,u,lab,hu,eq⟩:=inside_leg M H leg inner
  rw [←lab]
  exact Coincident.positive_in_other M H g f ⟨u,hu⟩ hf (eq.symm.trans atFace) u hu

theorem inner_point (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (j : Fin (2*C.pairs+1)) (lo : 0<j.val) (hi : j.val<2*C.pairs) :
    sqNorm (C.points j)<(scaled M).Q^2 := by
  have a : (0:ℝ)<j.val:=by exact_mod_cast lo
  have b : (0:ℝ)<((2*C.pairs-j.val:ℕ):ℝ):=by exact_mod_cast Nat.sub_pos_of_lt hi
  linarith only [DiskCovering.N30.Lower.B16.LongCells.SixPower.all_sites M hb S C j,mul_pos a b]

def leftOwner (C : MinimumCell M w) := site (.inr (C.first,true) : Leg (original M).val)
def rightOwner (C : MinimumCell M w) :=
  site (.inr (afterPin M C.first (C.inside+2),false) : Leg (original M).val)

theorem four_root (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (four : C.band=.four) :
    ∃ (j : Fin (2*C.pairs+1)) (f : (original M).val.Face),j.val=2 ∧ C.points j=(scaled M).w f ∧
      leftOwner M C∈f.val ∧ rightOwner M C∈f.val ∧
      (∀ v : Vertex f,sqDist (C.points j) ((scaled M).c v.val)=1) ∧
      VoronoiAdjacent (original M).val.center (leftOwner M C) (rightOwner M C) := by
  have n : 4=2*C.pairs:=by simpa only [four,Classification.OwnerWindows.LengthBand.steps] using C.steps_eq
  let e (i : Fin 4):=i.cast n
  let j:Fin (2*C.pairs+1):=⟨2,by omega⟩
  have fcs:=facing_sites M hb S C
  have A : C.points (e 1).castSucc=(scaled M).c (leftOwner M C):=fcs.first (e 0) rfl
  have B : C.points (e 2).succ=(scaled M).c (rightOwner M C):=fcs.last (e 3) n
  have left : LoadedStep (scaled M) w ((scaled M).c (leftOwner M C)) (C.points j):=by
    rw [←A];exact C.legs (e 1)
  have right : LoadedStep (scaled M) w ((scaled M).c (rightOwner M C)) (C.points j):=by
    rw [←B];exact loaded_symm (C.legs (e 2))
  have inner:=inner_point M hb S C j (by change 0<2; decide) (by change 2<2*C.pairs;omega)
  obtain ⟨f,v,va,hv,eq⟩:=inside_leg M S.pins.balanced left inner
  have af : leftOwner M C∈f.val:=va ▸ v.property
  have bf:=second_label M S.pins.balanced f ⟨v,hv⟩ eq right inner
  have diff : leftOwner M C≠rightOwner M C:=by
    intro same
    have points : C.points (e 1).castSucc=C.points (e 2).succ:=A.trans ((congrArg (scaled M).c same).trans B.symm)
    have vals:=congrArg Fin.val (C.order.injective points)
    change (1:ℕ)=3 at vals
    omega
  exact ⟨j,f,rfl,eq,af,bf,fun u=>by rw [eq];exact all_unit M S.pins.balanced f ⟨v,hv⟩ u,
    ⟨diff,(original M).val.witness f,(original M).val.witness_nearest f af,(original M).val.witness_nearest f bf⟩⟩

/-- The actual six-rod chain straightens to a two-edge separator. Both
endpoint labels are in the corresponding original faces, including when
several original witnesses converge to the same point. -/
theorem six_bridge (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    (six : C.band=.six) :
    ∃ P : Bridge (original M).val ((original M).val.boundary.next C.first) (afterPin M C.first (C.inside+2)),
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 3=(scaled M).c P.middle ∧
      ∃ f g : (original M).val.Face,f≠g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 2=(scaled M).w f ∧
        DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six 4=(scaled M).w g ∧ leftOwner M C∈f.val ∧ P.middle∈f.val ∧
        P.middle∈g.val ∧ rightOwner M C∈g.val := by
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C six
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C six
  let e (i : Fin 6):=i.cast n
  have fcs:=facing_sites M hb S C
  have A : p 1=(scaled M).c (leftOwner M C):=fcs.first (e 0) rfl
  have B : p 5=(scaled M).c (rightOwner M C):=fcs.last (e 5) n
  obtain ⟨z,middle,nonowner,f,g,v,u,diff,av,au,vw,uw,pf,pg,_,_⟩:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.roots M hb S C six).original
  have int (i : Fin 7) (lo : 0 < i.val) (hi : i.val<6) : sqNorm (p i)<(scaled M).Q^2 :=
    inner_point M hb S C (i.cast (congrArg (·+1) n)) lo (by change i.val<2*C.pairs;omega)
  have l : LoadedStep (scaled M) w ((scaled M).c (leftOwner M C)) (p 2):=by rw [←A];exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 1
  have r : LoadedStep (scaled M) w ((scaled M).c (rightOwner M C)) (p 4):=by rw [←B];exact loaded_symm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.step M C six 4)
  have fa:=second_label M S.pins.balanced f ⟨v,vw⟩ pf l (int 2 (by decide) (by decide))
  have gb:=second_label M S.pins.balanced g ⟨u,uw⟩ pg r (int 4 (by decide) (by decide))
  have fz : z∈f.val:=av ▸ v.property
  have gz : z∈g.val:=au ▸ u.property
  have zi : z∈(original M).val.interiorSites:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun oz=>by
    obtain ⟨i,eq⟩:=((original M).val.owner_iff z).mp oz
    exact nonowner i eq.symm⟩
  exact ⟨⟨z,zi,⟨(nonowner _).symm,(original M).val.witness f,(original M).val.witness_nearest f fa,
    (original M).val.witness_nearest f fz⟩,⟨nonowner _,(original M).val.witness g,
    (original M).val.witness_nearest g gz,(original M).val.witness_nearest g gb⟩⟩,
    middle,f,g,diff,pf,pg,fa,fz,gz,gb⟩

theorem cap_length (i : Fin (original M).val.B) (k : ℕ) :
    path (original M).val ((original M).val.boundary.next i) (k+1)=afterPin M i (k+2) := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary]
  exact (Function.iterate_add_apply (finRotate (original M).val.B) (k+1) 1 i).symm

structure Straightened (w : Leg (original M).val→ℝ) : Prop where
  four : ∀ C : MinimumCell M w,C.band=.four → ∃ j : Fin (2*C.pairs+1),∃ f : (original M).val.Face,
    j.val=2 ∧ C.points j=(scaled M).w f ∧ leftOwner M C∈f.val ∧ rightOwner M C∈f.val ∧
    (∀ v : Vertex f,sqDist (C.points j) ((scaled M).c v.val)=1) ∧
    VoronoiAdjacent (original M).val.center (leftOwner M C) (rightOwner M C)
  six : ∀ (C : MinimumCell M w) (h : C.band=.six),
    let i:=(original M).val.boundary.next C.first
    ∃ P : Bridge (original M).val i (path (original M).val i (C.inside+1)),
      DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C h 3=(scaled M).c P.middle ∧ Classification.ShortCaps.insideSites (original M).val P=∅ ∧
      ∃ f g : (original M).val.Face,f≠g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C h 2=(scaled M).w f ∧
        DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C h 4=(scaled M).w g ∧ leftOwner M C∈f.val ∧ P.middle∈f.val ∧
        P.middle∈g.val ∧ rightOwner M C∈g.val

theorem original_edges (hb : M.diagram.B=16) (hn : M.diagram.m≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Straightened M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  refine ⟨w,S,four_root M hb S,?_⟩
  intro C six
  have h:=six_bridge M hb S C six
  rw [←cap_length M C.first C.inside] at h
  obtain ⟨P,mid,rows⟩:=h
  have cut : C.inside=1 ∨ C.inside=2:=by
    have price:=minimum_price M hb S C
    simp [Priced,six] at price
    rcases price with l|r
    · exact Or.inl l.1
    · exact Or.inr r.1
  exact ⟨P,mid,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn _ _ (by omega) (by omega) P,rows⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block000

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨41643, #[⟨41643, r"2;0^:1p:vZ1)K$*1)v3=3I@$65)cjyG(-B=b%13e-SFd-Oh7;DN&!F%6cUP1Xhj5_Oe[LREnb$i3t0D]81Y~f-BxI[fvxtj7!!g8k7wXI;WHNR+w7lL6o@dnzy,buw8(BFVWAM(KwD!Kg~w(D*#*AR@BkmGHx=WK0Iu(xLXsg=[b.S8fk@~Oie.Q_Hp*QcD&;59ks85vhSD$cMeMB.ku0TCRKZk:ER++0J*ioJw$!e27cDJyI(:751#@X7?PrbHg+e^hT.OKmyJgNFkJcnyxb+^BPyiVCsgEdPOg05KK_W.(Gc..B8yWS!J6hCgmbn]9kE*LIa);G.0*PT1dMTh3g3ceP-DEI0Bk(Ot4QoIM1FN?.:sIaeFdGB_9?zocXvzzyW(4u;(l8]H6(y:U)h1YJjA.%c1,JqfGllr=C@^nT#aAI2Q~[DhrYBn02S%dV6[su-ZT2(i(3qrZ)kRdq%oN[W7t=w0(28#aw8qj?V[]~ilI~TC$SoqZ!AQ*@z)kB!QhFsx-#Aj3)jB3l9nDx7?#q!ad]FpN#o8uP(X3qZ7hNLNT@GjXc$d,:BQyXB#nG5u+7w*rH6ig2?pQ[k!#5G*2-F1;T[j]kA6E.W)rF452_[iS3L,~zY&]gvbg?NmtCB!k-O_=A)TxUXYEg#FMZgxv#5m-&T+77s.V8f+uM_atl?,oHuL(_?=uaAV,~bC#Xdc[h(u6g3jZh^g0A0?fk4E%).hZTuv.EbSY630dU](J@kwa*pKZzEGp_*QxdMhQIP[paXO)jL,pH(bx6!4i+MMziXB?z&#oH./wJz2FiS+oV4v;ZHEZ3P]9sb.p@X6Tk^4nJ;DI*wFGtOsRzZC359;Wi]KPMYLynwaf0)qJun60nrrdM%(7+RsZEc!0Fz,ta9/BNi]g3k@+gQZ-tejDeEKq3U/E2XLYQj%W5CcROP0;.qIj,lVF,q/AW004/.%NO*5]KgE$~fQ,jUa;k_Bn[bZq-=CbaO&JGxG20Y-sb+3wQq.5-=[~OC.SFwMpV0!,@7xTav1TZb604XR6,18lkeXz@!l6wjY4j-WRVR6htSQQ!ut$$sd=zE7Ln%H;E[1]Hl,lVI3h6;w/^L[(x/;6KPAjDTE2WgWEOGj.r7$7jr5)I/+.c+^b](rMH!Rd6vMa4~7CUTuZo#_&2[kJc/(d1T:kkuQLITx@i=:!!L^DHEm?)VMDi^wuXhFXXRAzw43oUDSmb:4U1o6gECj3%;[eiN07POg3F_n-v2sT7iPfk@!*nsDg0d%]CMuiZK2sct~DCyj7MN%AEoMnufRK73&N@eFRicbU!KT4H#^4DNStrp?d=k(usLgrnHa?@I4.=l@ZO*W,de2.iW0T%QH)lnf]l@7DViFW?%XQCFEG;sy#mV)VMg578:ptV3/,&zaBS@9RffQ6lCP#-kGHsynG4.AQdBsC8Phk/;,bhrm!8VS0a+R.v=84@GLlCLZLxhmbn4=I-Ro:[/_zK^B2JYEH-[v%4M]sGq-0%5CmVb/[B)_/4@k8j9c5u+s,EOqmu#0n@#V%_3~vZDM6PXH~&=R1fWhu_i-rqU~g04@MlM6*yV-MiRm(MhV%c!soMJ[?HN5UF38f]]U1ib%yIDAN:?+bLr,tCmvH5i7Zc7vV=PrOIAub9!]uvXqf3cJ;Oef~nXNsOMV0GUEOosQ%o15n^=9dg5/c--Jqys4gmcgM2IEtgDKY3ybEsYUH;E9wrkX)~Y/W56qIFg2T7ZwFKQBi(QSwFCZlha=7TmRwZk*MKltCSTQ4yP!?u2UInSJg2nhe0k*X=2C&+itS%c1Q;Ow-$yH@z#@g.BWU]SRH[!DE0xK6~Em$0vDmpHJW9.mOEw2hQy=.*9S8V@-S+Yg*rs&(SQm^!xnTUv:Tpy4cVqab#I^O~48yRITt(IcaZ!1OgZz&gXf^DC=GM(nBr7X&FDQWK%9+^4I5Nawe3nGfTBI2;tGV(0zvMh?2EQ+egmI_zrO2)vf]FSTGLV^6F+w:;jwvCa4KsRaB*IRatNA-q@6:($T0#fg7LQ:!r4,Z7Np4V73sZ3B7@&eSOHB*Ac8mSSv$P4DO=i-UtVic38/M-/VdsQanP)9V(qeT-R1/[vO]l-r:Jb#22g_,r2*g+X=YTp0@3n+,twjUdi8Vrglqb8V:,or.=-sfF%4~&c_ESE.(&RRobV80c=K$E?DTWu_H/glxuc_[YSLY~y#,WHk#m+rM(H8o~Id1NxyWLnlnSk??@UPX~)zma7@HIY$6lEqmW/2+Ji^DDBo2v98GdX_]dR~=m;s21x+TI@Ef*#3Z5qOdGpxxd_.4=I-Rf:?[Ks8AM~J6-8.CE~?Sk^D9R3)Zn(+)yOZr4yK,)a,$7QwH&_Xq37QMLVWclZYzefGtz1fH*jT@iDYcpx5:gj1psszyj#r+-FyQ4[oH775X]5BMuWD]zk0/2ZaO!P&y!5]xP70nsH;)lo$JoFJ),6DVKp+CW_#dX.BSE+LMf@y(cG!JbEvB/^U*QK[gl9EVKH]uwTnR@.$Y47Fpp0Tm5CEX/OxK6Ba%+JP1_iY&,]2JQfr(3dcBId/_ZV*]DYF2:$49oXF.j,e#]X60nrrdMTika:h,,f[GKt-@xj_]uVF6@:GyVXSI~n(LpE(oSbzArK9UsjW.W&lP0c0sKTOzy6]6_F[$4hznFyxW)S1bLy_.D/?@j$wq)/EMVoAXI#Z8)GL0F+N[Es_=Wz~x@XqcfAK(_l7CMihf4r$+R;9&?[IUnBO@jn=$n=d#RW!#?sN@&G=b.Tbo-grG!&xMCS!orOWrdbvmzG*tWo4GoWtA3Lx0YG4):D-bQKREAz;_oZqrk1h&mlsN9B;ud9da8M8ij7=C9an87LHqmA4;L*D-G[PqZ$c8EgNVD/nG9=;*i1kF/G53Vb&UefvcAPmJ6K%4=eYCvK0wta^Ph]xN98fX,OU9?heeoAS6nr0d4uU;ID7!IT7bVk&p-;6UPQU-03_7*raQ]9xn?FQAsq2xCqS1IU/9ANEJTw:]D7RVNKws1%)D,4eTn:Bo;=-vI9tsk/yx1K_;rIR3PNlOT]K%MDCnTgWOZ7VDaE3h8s]XMI]ao%Klwn3^!cST-D~[,xba9H=yLTZF7B:b5hqhz&^CeSe[syJVLBI78I2lNA4Xw7D:H$s8-K8+UagdDDkXY+?8&gm[h!Xf:J;it.mVl)$_V5wLCfkzXzMZCh-s,Yj_)2mJ)FoAky4MZ2-7jZWbLiH&I5rQf[FsE]7!m5/rZ&&%hS5i&SO05[*n9iUmep%ZN~nEi@KFP@k+u#yZXE9X?cptuKrwj]%ejrbY2]j_*ZQNK+gsd[Z_*R6GGHxS~JIqhu:3Ut+vc$[y(Wm%@GObky=t[kzsqwp,q%Ra0enSM^o@CEN?JpG8[1fm#ujS]9^D7ImR!g@Q+*.!D%zXqgs--y,OcSHx6i#8zMhM0w,FGZT8Tal+B#ZnJeS8okDV0S)%FivNa4mvAPlO$e=CCj(:A1*hrOfoejOv3;IXZY=)YtahoK3uZ$F?c+jy#aPjVxm]%=GnCaS$5arF!X:RlAOUuaSMEWWb7&@nVT6JK&~CvOynq+)E8^J4lxy,V)+(Oa3SvxVjU6J6kAn^&0x&Ov]N9c_Vl7ICMcaBiRo+~R6s+1xbo@iwIv[WH/1];PS54)q#AW^_1(1qal+Rf_lUYgSc_ZoI]!(2HmQo20SP5kTF/zFbbqJSlBtL6KLy6QF]2r;=o:jtY!fFA!6@&c274AU:dz,8a0IWDy9*k&3ytDJbLm(^Wcf1Qx;hT9Z[U9=Fgv(aVy_%f^QwoD19@oa;!p2T?pzJ9Fhs-s.y_Zpu$wsD9VgOr*b,;?%Oall$l7QpzUKYrO5wHd3k$9GBZyTeFa9p7?39l&AQ!0XoD#R5wq@9#tmJvx%!Q#?fEg7-Fn3_m^gwY%-OZdK&DXqB@sn_kZR&J?#hMT(Tr.p0/%nJbOpb7!wcpna~x-9EgCku=#OOuAVlS-WYPPsJ8FoS/SxhKn$w[,O%-0qD=5_+9YLTexX+=U(kw=DAo,4qhSO~SPVt&C$[1&rw+OR~z.B7jynU5[bypLtlAsc/vh@&nYPwJ?fPnwPP*2MZ:!Q83soXGc=nPgK[^YgRVyQ~[vv3RO3$oR.bG(ts?iqWe5KEyx7Z;HG/fG!3^dei#D%jjUg@k&SZ&3lyh1rXm-/huj9ISJcPUlpjwRwu)LG?mfErQ!LWDT%~5xmnV$6DP2-X-^hFy$EP1FnUafOQp!:-%22GNioB%Kh.@.Ify*fji!1/Lx3IJJLb]5J5C$K$XrU_hwhE7O,Hig*E!VXGgo?uJ.&KFUOTAAOwuDzW8v8Nm0=LiPz@nh^Sic90HrA.p):~Al20KC2iX0x/zplR[,L#?ioQ!GM?y(2.Apj7fxB$91I/9Wbq;PI?f[zYcWF$TkYXh~hYHtw%3w,G?bQ~TMT]bf[ooZ;=A%#vtK(tN=OmLz/]]r55Z7jJ)qR;8C.zT&)%7mqUvXrvdCbODs/yH[)5[pR^wO*~l8i!3s(Hbpq6Rj(9tuOl1FUr#UOYnfbBDBAYw6-r3U8@hEE3^yIkqWiOZmg]9[vR*9-,a?4dWz_JT~@]#pxeYjYlXd5qr4F%!nCpr!dG[0#)MEx8YE%p0=Lctz@n*mSic90HkPIs)-m)41_,6_i$os/]I4!z,otXInAJ)8EXt1p1x*yEsJ]^nZmYlrQ8/_+bR]EVmXmfZt#CmhhznPMNK-dO;,*QATH~0AG]Ex@Rx2Ii-G:jKLXFWzN?/DoI35.sn@*;]tQK.A&wC~4wAad^s%Wy5mHQ=fU8#VYEJI::I^rlPF6z3FGTPJpV$%?V(,.u/fW0w##!F0GD=/?ENRG6.UbSNjwZaRut!t5L%L,(y1Ht-_Ny*fsK$JW2l(M)=cuhe!0#ertWYR~2;iTe~pp_VcW6[Y$;be4.jT8l?4:y5oLcp.pp)70d0:P[MQN9o736G5M[9IYl%yYIF1G[%f9Ysqk7WWj?.u52o!~t!1HAq[vLdjG[(Hmcd1SV;_X^^PGYDjSbi[l5QGuj.Vy6jRfsA-&EPqSO%xGYH(kgJGQLeBYIESiTa%uwI!#W6KfTG4nag/B[4O@ZdjCQD&W5t;P_=^a92c@AjK-3=9.c;)]ODX3?.m#~M!WiLoluLrX43UctTs@:;,=R2VH.gWm@g%8K@Ij%bbEGe4(amvvDse+V$/6Z7h%U3TCZQL!az_(AF?-n/aNLcp~m%7en,*?Qu$D*1/x2&wPxkw9G9.Kt=q)1_;q/4^Y7yzucKn(Ij(!9PSp[9s]8];6HR34ZJF3XUT/.34&vU~a^y9F*N&5L;RqB2gEZ56BJyk6)FEcIMeG2p=x.tFeNgjs$p5m%6@$RNJ2k_/#:&sc(.E).8G;pd2(*CMrYw_oVtDS4!ps!Twk3,RPCtD)GYk9=e9dbtY/xd#i7=h?~au0i4vK9b_qvf[:P1e^@:LctlSj*c(*fh*~.r=,2uY)5VOs9Yk3[:o5O-l[^:(4RoIkZHA?R?oD%y9t;OCD%Zd/z1_vc#@QyCD;$q!QSvKbdiQHbd[;dJ!uN@S*Y8L39Kff2%X_5iuf%?)uY[gL:&?1FEq%rQ0,9w:U+LBy1K32t%t%#!XiADZBndIxp:G6GWA@JM*!8aVI#Pj[0b/DNU98BqNKr6BKCzx?XMt3,Q0H!C7Ct;Q%hDaewX6nWTX~_?HwhfNQFdF!@ZPy,sMp$xqesIbBveZOIHkCR^Y9;25E3,VQ?+w,3I:#T=L:S=;sYHsYd66elwOBlT;1G)f53/i$OnT*;po=-k1+_STufipqpfEn$KuY$wllmR-;:lpi5no7SdF!WhyK?Kw7:%covf=Ll=xlM_fV5#i6_[Y49J3+[%HaeL0I&7Qn.hNeDK.2m~(y1-#[duN?1wuuoA3@f?HZ*^6]U$V1kWZMzkX7dR~eD8]Z_NhBJoXLlWaKw~8VC.:Itf+^rJ#xImqPd/iVE$YWv?jVW&WiB-h4LHWXXoRiEo~X)QdCWSfczU#[*LSFkKrP&It;$a-;-@ssE8g.0d(wk?;6.&+w?~bjkROY#u#$:1w(IHeD)]W9@6(:[mYfqQpknLI?fw8TEK1TN!hHnWZ,4_;-.aLwt/V(RAt[x-9*byJB(k-&LLe.?c)SZuabb(@apTa_5rT_=HZlSU:g~]q!@//Zh^/cj/[qTy%]CMyfG$(uAfV]NDx!f.2fRkEm931B/AtuZ3vBzV0KKv(p~&;%3JRd8TL(xCSU]w@UjnajD(Vm^Pc.0)2,B)TUM;R6g63Jf#^HhChYJ6cQ]?qR8$CVWl,%MxER_pRNpa:?amrU5%U2w?a:OO?g~u?m#:QN9AY4R+ARCX*-aDbhQOs5T(B*$-1omE2*SPJ0.pFI[A8oqR-b^0#+7svY3/LMZis%AVw@!yqgs$ikqz?@kv)5UurZ.ol@&i.(Y&[(Q]5=goMTHOxLq,?44s~r9!9oO8riYLEt2#j,ASm^)E,^RKkmxu7qJWSgyhE,Zt&BuRqA&[TZBVQIz0YV1U,e=E833%Y%t*8fh@1+8g08[4;hq^s#~BPNld0iOE+^C::RGE?iux6j*CDkta)6[~fmSFiN1#pz1V=2whh^5J)vg9/E+SgtAxh#G3*r;nh+2Ytg1CsQxF-)z2p?a=uq[S*Zfp0Diu[n//=6%Af!fT-85E,k+jS61dnuwmC(rG@bO1^SE0TFoU5Fs930t5[/+/Z$t2Ow+f&$j/o4~aKRv5nrP(2M+@$94Yqp:hTx62AF04wcUwc,M]Cyl~x7!rrIV5LeqwF[...E_mc3IJ$x=$R^vHa:(N2]YPLr^PUh?i,fN9nPeXwF+j&oQonJag#8(Mc?_[6^-*A8Ja6%vLR6I@5_/6S;gXcw3UL~OJga8Beagv=:=vFFSJfBHQm$2raV@Eb)OV+J/RZsm)PlDiUaQC7l1KBYsq$TiFV5ucF7lPve#@YmtuW(okRGwJ]W~cuhb;-)(^a7?f6Hl!;&)JW3fuM*6zMjU]8d75uY2K0111(d4VbRts2zDl2HkJi7nhRh&tRdzX9m:)I/)@wOYCYzX!]_maQmQb5;:k::/9LMkqgqER159ruvU_U_?-0DQ?Ov%FG.bA7VaO.ST#.E~,e)]xUECV%^]5HjRtRc:v#3Rt-+7Q2+w.NTiCkVGdkHb]Wn(yC9G.M-pOQhsVdD7sbcL[X3k/(o~oZrJ$id)yhC;tpQw-Xt.W*btjfuDkXB6:_regN6DEk+y^OkE8e1jnzF^+-:jH:$px&B2CR?BK_d@q%OotaBFM5yu(7X8zov?ZdMW?xR-w&=TfVtnmAzJ/-sHBrz@HU~H+R6/#7ypCk!b^ougAF@pe-V?ybDk@g?TchgNtq;4R.#YIC~U3DV?elHPV@6;RRpi:D%t2+QO+bSkR#Ai+/!+CuFKyNSb)J3vV?2Cykl@$gFNIj6!0+#=aFA4uc0?W$pmH:?Vi@Q3tmJt-t7k*B/?+yi(pUf[O7]ihIR%C&0A.?D5?/LgrAPDIKjAEZ?Z-Q5SNq.%K,@mAsl&S)E?5E:(QRQ^OfeeAQJ]?~[ZmGobhB6]c=co:*D8+*$AiS;yJxco&_6.)k15b(?DE)Ad;Rwo$]y4maa6Z;:sV)jTvq0FSlMSAJ30yMKvV6Sq,00D3]D4kE;BRM3F6!UFIut6UZ=)v1l)P.J(&iZ21aCMc$bWTZpuYKFG%U$iHESqC6O-,?3^Jhz0Aut27S0;-4ocLRE8C=p~uLt=CgH!uy^Pf*n/WPX4zRKdubsfgxe8WD$sKyj-sfwV&u6dzn4Mgnnv!=kGHn4MiEh(?6)Jy-V(CzR8=6l[Hqbs/]iRF@abJk59wDRqh$WuKOVJl0XwR#ZV]R3T+Tl;OszJNZymU^CdjSqLSR?~IayMFFQ=RqQ%5,9xUc3DwX^-SoJ(z@F[iId[(sb#O^7N&OyzEk4Y#3sqL2i^~KEXlhEuVKpQJY1^gA@+q6%GUKW#=cXJjFyyU[X0OsoTjDCWanY$eUa3f$qSYggSU]w~4Rintp[0xRZlau+Rx/=tBMeB(SOB~lVHmB51D;=bA)a.~q6yJ3W1uYWcqHIp6QY@iAX+L#s.cre#R2_3QVUruEH+ZIsYRo&!E[8Bad];7-wi-CCy64JNn),UC_zNVB,,fvO0gO&*MY8S/&t,;tu.2CMiSI8O4L=Z)Kx7,wG]]p8-en5i%/r9U[n))su;67mF_NmscULS3A@Cjx!b8~J.Sznt4ky*1OITqw_6(I$.pW(1OG=gGG?SxzJR&]0[M,et~M]iXpM-33=tOZ].u?MTz7=Ro])Wu,NFoc??2(#5#x6OFvg/02&Dxgs?5Z-bb4dk3sw?**qD^GmBXokWeI0G$+6Cwo+@I00=/0+,qxBr2=8qvgH6sFAvge/aDK=;!-r@+4nqJzAY2--z^dgcYK5gBnpDeKSf,WID%dN9=Qo[)U=-$nN:DByTCx3v/:UQAIFYL35P!yCMh@4c-IQHX[BVt@2:EX)XSn%k[Dh6F5cy~rD_i_vv+!?Le6&n@)O=w.kBEG(]Ov=1gd=TL]:cBsZMN8cFAN$x/GNPP-FwZ0(NdKA*8TFt0HBr09+GGUzOY4U-~*@Lf4mD%9mR^A4a10TLSuM0.iT;g(4FB1rtb/rfwko=Z6_M$D^rH;L&HHEqb:G&+:fHEoexRifGxT5X?1u:.@l*qAp[V~EEbEP2pF:d0K7+oX2Y]^]NwnUYadpJ/qp7dki(RF6PPhdiui~9Dm=hxsQ?=X^0Pf0#9ay,nLAyQjHvn7lBrx-t?6vf&GPvqTB;@,pJ6Bn2&%5Cu3.[yNyooXEiUST;xM^my3ai.&nPVNDJ/4e!+Z.Rv&zU9jf+0m3)0lQp&+4%ST/v+O_;/uD?+08ECMRmSzaE-!tLzkh),S4e!/Mm)8C5]wOYyozX%(?W~@).i&iW*HG%Zjo*RmVtvo7p=-a2+4vF5^iFI@J%8nf)4I(./U=LkKE~xm+j4_0q3)_ciHYk)zzYM:j/)#UKy]3a(f9&o65mo?L4wJ*mj55c0Q-JAw;9s:/@96D6$JoXd%ln7cv/k=%S1,kIYur*(vffoELY!FXsBfxNplT%e9~;ZplOAi~uVhLAQY#xqOCs*FB9O8tma,]_r6I2(hkOgjA!]Pa:mhQoPO.v_iQ:^sR[=sHg4DbXd.]Xjf:@rZWBbQ+;[k!1PF:7Sk;9tQ*h;M3RAK@t2m8RatlU@;R#rDwA=.gb925mjO7eFmik5vXiSXP7g*u+4G92Qm%9o(Y=uCtT*Fuf30]?FqwZn7R%)MfS6I5wK?;/G~T#OH53)tc]NB*L~w,sv8!0H4%SijVA1sk+*8a*8)zh57v:!T2z]pI=OxLQgRiHcw1piW,[8BLc0Qopq2S%pVpwcF[YcaZsfb:A0K)(:3r#997=Sv*yhMa7grMU+,qRRMWL4&Yu.vW-j!ev2qNAGG4KPRbU@qkNd2tHRZm)EjrQt#P,):~_gP+*cMlOeb#im[vUQk4Lluj#s48)6f:JKwbr=Jg~+1?nw5!+(m[3R66DrlVw1++Zi$rSQxoO-Z1,x6-MP6KyZ1zdj?Ohl7s.tisXmKw2GWd,[h?ukOoyiEM0IGUo64CK?ek8B4q54&y0r_JzJHL?+4so[q29*g97?4=#ur/2M@X&V]$FNHG/$F:=8&@S_nyYp-%HI+K[oaiAQBaT3J[1J/OhnmJa1%4gFx+31HyXfkR#ni9?4GSUYut0kwkym5IYxk0D(t?IEf^Tr8z1qqP1te0,:M+ns^^(r8bh4%]]xs4LiMP2K&:P23[/-pqmDcFOv(BEkaI2kXGKo,P/@o-*IyyqYWR0O9Po3Y*1,9G~f6qu]!%!U~4LQmjrLE!G5V!YIz=0;[FYFpr@Q*p^s=oi_L_$bq/7[Yo-uLxLE*D1g3h*+[,wj$s8aGIpQA(BN/4@7Tt@?bzy%htP%vr5VG=TVD.10kpQ_Qv+8i*9ptg7FLvq@#:5Z+EH+jTH7VsWM#XX?=4s@fyP)D&sZHL@#EYd2KZJBb(RM)RtOPb[ORQdL1Fz:WT00$HP)^n7RXsk]GmT!fFDU5M&sy_v^1DBLl6yiDhlrY6PJKaTv0aY/=y7is^1x]$?zA5[=pphtQfxsx-,tlOe&4Ep~^qXn~]ZuyeVb4fYY)bhTGvr[T7x2Izex![lDNlR6=m8=CB@OmAY;Yi116wf/=cMhAbfETDBG23c.BJCoMo.Q*YPd4WlHZ$di!NPCf[0m]!Q%kwT!NMGHcOl:Z74a9%mY?3t1$O@-2gyGuDr)/POvPgRtJ?i)Mg2/p5mw)^2_cVA8wS,RDOKP8UV)q%WNf?JwOWLPF-@$F0;SSBP3DYb%Z.$:T:i0fDFHeGQ/T2+-U#,$x#)crzQdT4Yrh5l7YXiuS//r);sE2w!6,Sbwd9c!pgh&:;FuSsCXqZU9~-Q=FSw#0)Mw#G,j6y_9tuKYO12GeRlgc02;H()%rJds2e$^*C2K^.6g3W@zda0SDE)x2%JiH1wa(N9qXMlulQTM8BL5)roeD9k[#j&HMp03#pcu^[%jK+J;!!TBS6Ee67aJSaC145xTdFM;6f%TY)t3A=,]3Cq_10%/%L!@Z.C%A;Y$Kb-]+YScnX75.T22-E=6QDA_A-Dwe5SRqs-A/QEt1%gaieuh]X7+8tbSSSV8#:J#)g]ucqM2Sy[UPq)y6_Y*=ttN!_kn/,n3ZlClgyr8/R~aO?(qZN&)r%@ywI*5uzX$uk;P$0dEoi@zNQm$#1tVdiwo00rj2pN~qFPw2ISPo=HaLpjfsU,g1s5[-r^6YVZ#y6bOgI&3pJa%)-Ok*e6?BL^vLso0Kwkgx;zK9=v5Z5hcs:?!QEgEmjzU8V3Mq!HD0&n-p=:lSyLnM~wigXU-dw136vWsHl)[rPYbC(8.^#=*c*t?!@.3&h:P]$v-V(*(tu8]xCKAP2V!?yD!SAdd;5rNrKma$vJ]5!46=(F3fHPP%=K~t=SL2o4Y*nRjwdLkfX9QBr[v,%?5xIMG(rfG*70===s4L#don7ysaZbCSq;#c+ENPiXhzn6:F9Opc/wkdJ5Y=H!K$*4p36-W:j(QwM-HL.ZV,6U5SamA,f29cmkg#oNqoeA4,Zr%u0H!9/o8Sv&Ba1rS?7h-qW?^?=/pxGKfGHM.FD/l-sDX7LMkmeRh@#0MR?+BOKLX=YBhD/bt_4YGFQuSTUX=,5k#R&fm,5mZVJR)DyS7q0vg_j(RV5/e?wnTtDSv.#Qk++]RMpmL)Ym0fPo-99xqO5cXR+3xZB~S:R)$;=J@YDx.)O4ep4eIv@F8~dS-xii:/nwPmDhe#FdI:B7DvlREw$?@tp.epkPbs#DzdhJiRIif4;);w!dMeOkI)vZK-8wZ9zezT9)ap:wsAmf!VK*L#L=&P.aSP9Rt28$Xh%I0M5BS$UI[D%=qpg60dZnSTN[o+CKC&,)8io[hTuApV+CU&+,!vwXpk4b:S:8ihUz10$LWt*pd42~]R5PU4_yq6D18tusJKwbhGE,u7L;lyY/v-V&~^P^iP4GOJZ(8cBs]3Xd+k&hY;t!?76Dyb5FuejWnl6aVD_aeLS7GTJ^%.LHG~pafIC..FIcFxSMa6XeI/#N#ptb3Y9:.H@J=f@4Y_%+(QDco6:vA&s4MOH*xm1xpp*i+Bhl:uT=_rFo1@J)5BGs-+c+@P+cbOHxDd?nal-2OCPN#BFq[LG66ppqD,38Y!j;w;0o?nxOk=YG&/#=^vM3/#uL.adA+QK,7Hmei@yAux0cbyU?xFKKl@Ah9.mZ$l,w(;lat)/^M2.lYFfK$6IWRd6u!a]*6KRdGrB/97._BridMu;XS+2E@$ra6QWxnHFp2t]./2w$NR:w7N),[Q8MQvABZB.s)K=RyBTTB(T*VVRl)uTOIh#?#X*/mB9xyV%[VWG6qfNqU,Yq6m^qsn0OqLi:ZZozo,dy_tTP(Sh/$t6mh4k!z%AFl%GVbNmzXfMIrMN*KWGcG7v-s,=;lYYmSPl%sliZ^4lq)x2.NRgijs3Pf_rwVZ*2;.u2[U33c/^0yB4_7x,z[hO&mq3f9IO#;FNuS7,2LjsTllrq;[3ahr0PlD&GLNDQYl.VW(oHQeiH#P.;lUJDl3EyLD:s1VwpzPZOskaQ$x.yv$w_BQBEVBh0sU&pO9SFzaIQFtf7UWThY)$,G:6ZN%^3@O2harvz/zac#fb-U2gVl1FNelA#w~_&hsG=jM+e3+#p_n$2gGH?n=7pEy~Bs~2iE0:b[Of#qJZK*c+42[KPjseL2fpprk3)WB9RfnCJXeE6W8rv6Sn_SXaxkNcnAKFWVGc-7Eu9ogbm.bsPhb8sPPd7Z7eEghfuj3:Ex;Xm2)9ZaP.wF/K=,_aTttNG22(4o6@g;gqloT$pLx0Hiy(VeN[Vt6INk3z)3YLAuj0:!UGfSsAi,E4dSIq]p2&(tdqvFL^l=E(lQ;1psWyA0.kezip=o0QU!#V64jcqMMS9.mYGp3j/?3jz:kmNJ5C:]k8y*.KB^5/xIcc.FVa1,J.zT[2tA%4mUumrJ(oy5]5@WnmjFGMy@W(#-fDYLvfYQWN3zSu[3JKGuzH8HhorJck%#P#upNix5Z*9iBOR?_gCI8R%TBFp+dUM6bUKCda_&IFMWPdzyzjhvfVAMs=GUNEhA+YX4GUqQIFn(Z99.cnkAR=Q,Yb1*P?:Btn_n,gj-U/bFsZX!sbX5KwN14H!wHdK,*?Jsf2+L1LsVE!E&dEpd3ce[Wezx?W)TAXGZKIYw;@-^IJ$C(0]CIE&94RxX.-3xet:/uex!bQXHq+W2GLt#FXd#UR!i^+QLeJuq=-G#e10k##lI+!11;QUDtn=k,a4falGg~R:W]26-w&TjtLS:X;Lxlp[o7L9zR)Y^4g2j1;JMjuEBZ:l9eTW.((@_hwWqCU.~6cX7pWpQC($jc9W89Mx14vl0hUx1)!h?ChcI~wwG#=wEk0C$FTw)w1+Kmpme*d2!?hK%)EPnxRGfKBMNJA_3PJXK:J~CXb&OO%Sr,Ye7:ZsM3t3pI@z.*+1!(Hy%A7fyC&OGIW,ovXv;yBrLv*YF#R)[9KfVqkHei)gzI.9H)giO,(*e=a$4iC.BM663sihWO%3)3@6q2e=6q1!;:,s3D2f(?3n1@Xmu6,hly,MqHddkYHvf;XCk1HmEt0]7@DMGT8h)2Y[%0#TC[mCR7tn?CC#cIEli:WZExxTv?BVZtEOlla[!y5r?h#)tjSAOyNyns-@Cs#n6%z8.v,ao((P0XMc=PE7uZsf&@H*uqujx8-Df:$tRh0vycKPYLEcC2l4sJW=kdJ4fXE^6%?s@v@8fj1j~yQdd^T%ZeZ=G7qkLX4:ME3_M0WQdO#@Kgmr#/!#ilOAE4rUy%6cv-%,s2:6fTv2Q.LV!+S3NFP[DA*Kf%a~A=MWeQo8p&raD&L/xhN)5b1tqrfEmZ0hZC-hD3K!eWm2[Di0f9i4u~nm0aTk.dOV$Yq)=?luO.iORon,[-WcQX&@tsB?7EeiJR0U,M;PMO7f0R_HeV1Il9E0?tQp6mZXja@fYr(4!qu;.uqM)w2gza_^SBRb7[aPn:6D]x[1.z&HfpsyIv3;LYWQO8FF]HSR#,E1*RI5g:jUZGcbxnnZOh81AZUmt,gz0Nb[f?Hz0c*8Hy-Fa?(p.4h6zML*.xKh#Cgc+qtdgfWTpQ?.w)]5$5JQ=UOPO&KDaoIWs+=eFzwuze=GXEMBEcaE4wHpoHk4R%D1][eDb?[Ramp!2EPHT:fW&-ye%:g5%zB~xX6So9dtF$2czar-TcCSeyIYid,yCPi*1R6p9=jM.+8)@AwoV;/hz;Lb$NPVyWN]5Y-Fy0MI1sFQ9TeQ[sFx/Q[CTe0CU)@Fn-c=Hx+dN(AkhiCUr63PKw5Q8cowD50~g=?$62ko42[X_FjX1tLfm5]ymj*sz+$lq1_xzcV0sai$bxlkG.nn-YOyrF5(uFID7+;+-f1,uu$ur+6J^y+=bFa20cb@Fod%mQKjW/Z89oUV9B(N6gm7lWP.A^b*)f53(9zk?hmmM@p_&$Evs).=u5!jwmlDiUgL2%lYUJiD-2kcGtSmq(E39hHR^:X#TD8Qhwb3hG&;]W_bSO)-O4mBA*Osku@N^*L:re]O@=GNsBE_!t.g=,tTK)/sNU[v2hi*23Yl)#gBWxh;N_R9H.^TN=lSC&jh/l0$0cl93-969P3_1u&7v[~aaCWh9Wfn1.lrYecY3tzlIIwgQn$Jr.k-!S?%PE?%DL,ngvn]lcafy+l#$W:5ViXdK!MccAPram:S)z$:03m-eFUk.#JUx?!x*qtIIF2wQ8jFj2Vs0/r)^_py4C14aLW&;oGAJGtR./l9MQtUd+.;]!6E_&8F9ocpgB5XRQ0qYZueFWI)gVG#NN,f:?,-3*SU9Dwb(PppwS22sfS@0XWLO5_SO#=~1*L#x1%QQEelS/Rc/sV;?!!lA6(2B.Zt+[YcnjV&9XoNO#*%Ff/C&H[;ltQUVXBJR;oQWzNwh+GSe&MhkQSOd,UX+aV#WACp~1HThP#[96eqzOlV2dskX1_z/DXb#.nI4bYPwXDglI[6wY#uLkEc~vm.c@b1,Fuu&4%mX7)RC;#Q%YrQJ5ZzWMKmU:KQP?5wHd7sp3u:@=LYg3]/DIk9WmUDESyP^2_c=n!#IuV_&;?s__T%K!50~vRMnMN#5jUOUSyEg]Zxhy,oepZZH*Rrq]:ORa+TW]joq*O-wuIayL^9@SOJJ7KMR,Wo:1djb;&YW@FfmdlqM5mT4tsMJZ+@JR;dzGCU8gcsf)h%#:ptM,vQBw]*m)YM~k_6iHg?E5aDy,N-C(Y,@0P9wWDLj-~s&RUj:3g1ie-zk!SJ0fZJfAq!(-fPKO*rxM^Txsqf*dNCmff^R&xDusvkgP8QBvW(5*A9w/j)5#K#X.I?+B/(^F]KZ2;gs(4OYXb?(&/,&xSDa2bvcRv~L/)vfUK9n9%zM-xg;?,d[N8@3[&mT=w,=(/xqU4qmco,7Do(Zbkeb.Us~1Y5vmV4Syvhne-!4rns^k9q23)Xjj.9HJuxQH$aIXf6G(,RgwS!4mg78:2z*rcS2hb14C]~$eQAQ.&)J4XchgjrKrD2Cm[USb~S*-d;V3E7Sp?9;7yOYJ/(k&3275JW[.OQps@kn6Yh%tT,kbs9nk!fuX5Ke^n/1ejaRZAK)#n2GuQ(X,GToCLyoFgrj#!s.qg.MW.e8s:Pr9;;?QcBkZFx~^Z0Klz~)Rn=;jd_r0QUdaMYom#LHxCrU!%__3N=3fa:jzzj.A:u1ACDLplvj?@e!f2Q?3oe^DTS*Sx&,Cwm1Q8E-1ODolx&JUyiIn8]cj^eV3Af9W:y7VmIjqz28Cc~78BrJ27v@lHDGC$U]BTu-#K^yLB(V7vlX-~)L.oH=X:9ivD2y3]aRtvK7(#Z)oVqe;c[&y@9~pN;twdZgzd@9!LMX?fVFt)=GV7jhA+YbkMnNy3oCB-c-GFs6rpbzqFmdjc@WA[hTv[7J&Jb1bWRjfD?Ws&g,]ge+gzXvl;-oDILTXnhB/0#U$6uLngp=mlxXb/Xpk3%8XYZC3myudBrwngIALVl28H@Lh7;8$L?y$HCIW_isstj=(c5WItgM&fSOUL/16wV];GaQ[W6lHAm1EPBKbVn7bW_gEmHzcyI#/Ms#eyk8f,6[eV2Y5Jk/6*cRtL3U4FzCFR2%v~;?#yuok8c,J#7_f(-ZVeq1C1w&.We)h,=]WS7TB-yW%,gCwEYtxOz#Za_vQxLk=to!UFIuZnXw4Zn+Q3FOv%cark,IPA4K?2f4~xP-NBFMFFoUL@PNeB7]&]RY54FE42wB)U*L:qS.iU!7Dvd#;usG=sNU0W^kaFjS!(x!UFK5M5d_hW:HOJHyQ?qaxPAzk,f,#QAeP(L)k8hN^2&_DS,yGv_W2/W,BH5wlQ*:Nkk]Ej8qWSMU)RaWh4d.?r~BIZ&)@PSm~vk9d(2KMS?5lf@zvgdsru:1o#(%rIrcx)(H7v4as0zR2)D*?U+r%eL?ACK6RGD*&R*?OqG2c6X,@bvH&Np71TtIuJ=8ug!SC*#U7JrN_#dQOi,XL=PWJw*ffEQ*fm3J3w$DWb.[,FkqS;!LH2~4t5%FK#mQRKwVaxhDadljx6+NnV9Su&EstiHD^Pz,idhV-eR!nT?%wt/.#8hzB;HoHhcSADBql&zIh/U0bBxc6nMfxQ1-#;@oM-S*Ro*w4Owgt%EW(+/0*6-6Xsx)Yn$/73n~d*VHo8:o.4T-Q2iT&kb-?RkDyJK,uW~EMqA9.MEU0qjNecMXy3g?g(OxYPO)V7q]S;~KtrW=y8bZ,hNAIpJ)53_m+S58K;tdvxPbiYogQa7i+YEY,gF.~0Vu7mGSz9(p,tGIva?MvXSZX~7TEQh;7N!M27vTkX:8#,cDXij0X%PWM(5uilIw4bOpM#m9:[M;9hh[BVJ;RpVYf*35;-oGTyC4O[*oAp*q?$l*Aw5yfv*F1D=:u*YGt7ldXbZrAMHZ@,X!1YRg^PLo8U/?+Kp9.%JW-SH3r2vWtco&3KoKZJM]OlTGrxVyC&T+nek(-4P@-!FrjHaX1l$iS1YYdbR?!F^QiXtug=h(pgZNlJ[dB_-]_9)MmJmf;4Dn#[L,61hVbMY+0bdpsdv/r#Hx#DnQOQBxZiPKR8vRCr7!Ag:%KK@bw^dE[2Xg8YV80$cKw7@=cow9MLl=xz$K9/yg)Oa/H^P?qb5N_8eK$eV6[uoq9b[!^N]1)0fJL7X)PhmYsK_zL0JQURuC3),rzu-&sysNAH-iOcCN/iRV5$I1cnwB*)om34#nP$g9_f*7xjB(CB=u]@A7g7rp1L!Ic$IMwsB3~L!D!8,Ho#WP6W6Gwm~xP/M~KZRp+_fQE_Tk,e3JA;64Irt!e_g3;kpTiEFW?gA4.XX2iAnVY@Na_ux2X.c?[(9s@%*sOv;9ME7i83:$s&N1dc.F6LU^:6W0m!nn?hT$^/hCp&$/:tipQd]$V^EJN5.%y:lKp;hgXSH,Tdu)G:Y#/v*3/Bf8p?ve0b54+0ecfe[WQkE^]]hvJ1Jj,gQ?2TFQkuY:v9T!g?K6*RBGZvcVnE^10:,PpKr(4alMvRQ^XTG5E]ON0R)/11WatHAL$*hU?X]~S=q0]SKq/j)*lByc_5HgVUjlNB9Z&KQR#SJkOKjfBJMSir0.3.e@s%Cs,@EUPzuVjCr_3V~!RmO[:u72/U=dc~Ni4/h2j-pIvr,aVer(+8+Pm[L=KfAk)/xn(2MJ08q:/a_0MJoKW[2cC&wu/CK@#~ykecw?5)4*+=Sq27,=?gS[:o]1nl?U!(+9(mpvgVB;K-Chpy#t$?Swvp#%fnGeGbf!nHf8u!arpBTMPMLfj)iyGNheWjmZfCbr$a_;:C$_Y#wG3+LiJ/ck7Ou,!1*r)T#rQzp+,jqsF:0gH[a?aRq%BttQz8[dj:RZ@@OWCr7D%ZWFTl]eQmp491m:bphJ,Rn0JV_bsBPc22.d7viaUChFbrg)/k;:=0H!2LcJM^qm5iAIEFPdC?_uN8M68JbRSF?]VshIZKvZHYaZJFbku;IDQ9*/wLed*S#k8##SjtswQh/,CzLlcjC$wUO)[y26uI[$Q&&T=FtoxdS-%eC%[p^[_$hxgn60B%~EOR2qa+/30U&kseI:#*@$3;7iP.~H:s,!4y;W[6GfQg5Id;,k^BZy.Y+_P=JHOP$wCL7IYmG6X+;&_-=likq93K2jkhCLq8r6FCDsck=7-RSdWtMNk=tMJF+74]6,YyvVFPq]w~pe-%ggwc@)RWBKuH*s:nL]*vxUKg,]QFAK*FTN5vC]f#F]8GUNN]%#%nsB2E0euUHg2w*5Z?qSf4V_jg%rORY5Z.ua3gfusjw6o)SKXQewsOWmU=s,3tFvFBHKTY_14?kW7@=0CydrDjl8UpU3gTp~,-AyU$gTV8;fgpL[+o[^[+tHRt9XJf-X1gtlG-V9,tsLKJuT+SI0JH]sq8hB&#l*sZFaOL;1Qi$NmCXNR3[5oNG9$P$?i6(YJ(MbTA4usUxW4FcDkMnrn-RUEMMX;v6[U5S4)u7jc6!FX=rmg#7OWN3K[]%;67q.W:X9yPm~3$M2vt)c[Xbfb77KzQ6jYzDKpZmM*,+Kx-g+~Xr(@E:nPbs.@#1yzw7Zw8-3JS9S0ppp=0D22q=0X(VIDAS*]n,.!oBHQgdP~R(#o5HtlsJwQw5OXW3RH@f@Xf)wS@kxsh9rRa/%7+m)5M5CUE$?-NbdmFQ(#dd+NGnQuXsR6bV2$]UYqXce#-6X*8l4+go~]=Ov8k1Z)m;&uSj0HGAF;jzDIsY-dXY4Rimeh:G7+aQE7TOfRO5pn:?$EqWZUB^=@rSQ2.&JF)YRJ5Q/Je&xg/Mj_$SgoR!wp[l1i4FpQh7gfy6purp:Wuy_RB0qo;1dNt3+T![m?Kn1q%/g8/^C7QM(-Bp)z_Xfj;Iooj+YLS4wH@SaYQ!1h_p]^C5*n7cuGWUS&D%:sHE1!SuDvKh#W[PvXABm=CU6;I4g.DtGP1AIeN7ODzpeIv:Piz8LL5(f@w^K2nx@=O3*T[(/M#-psr//vnFd-#fxvWDsSep)tK4U@=J!N(4RpzAbGXSS6/c6ymsAAP&YuGXaxwR):R&oEjr^]3rbfYi^~NFOxQ7DII_?2AN;47ub8BB9;OIXh?rP6n=bB%,AQPib_55fDOmcgwC%N/%*m4Q+yDaGLN5!0qn:zOA54pRwTkzcz(~uay%l3;p_j~zk*su~qBdcpY#1*)giyX=bMtJ0cN$d3jUSUARUgkE(pp]%CHS,kmpG_r.*/o9smfbyFURGnEMw_52fF65[ltS:jyS4Pc&&aiuD:$F-3C6fy1%8XzwxX9;JNGm[~Kp-EB,.a2+F?xTEw@4)d]V=6^PGfE2;VRYeQK-hLVhfLVXb0fzsB)TNuaR=CijhI?8y2f9VFHN)I/]&/*MW,UZJ,M#cC*0g-/i]5EpxnnC.S)D=]lwQAT??z_)j#g:,.QYuj]P$4eXxhK(,sxp)jO[;.qIF%4#RPvcvleSDVz)/hIQ.o(_sg(31F3kaMw[n43,wQ*7B:UOEfaOE(iZI0/Dy$V~Q3BOo4QB$XRKMYK9IDoeK_0CUqP-!dT![Y7@xRZNJVEhcBZyOm9fSBt(sKj(![PzZ?ds78+110=BiY^0-Dg!W+2CW=XMqkC4[+i9Y!7FRX5Noy4[]CsRS$5oos$o+54yFFVvqIH81s*4/jN5$K(])O3h7VHWI_N$/-Ig1)57uHN098=.SXOWmZ%F+AMXOwl89pbl6c?;-z5YD&O%^_DIl&3DCCl5!x0gbs^*~6=dAWcChe9aOND8$KCezGw-(NIq(]O+!60Cp;~GkzsS/W-JVume4v$?IHTVMiG^C7C6gC$f#$z/9ac3yr#-nHqM:mH,+!z,)[)wv1vX)Q6X;86Q6sXq/mB(iCb%g3s*jV?HQIII[btTVcMSHqkY^&YSl2(c(R(?G7e;=2cS7,B9)mi+IS?w3a)777K)ue=4!%.vIjc0MzYUNh%G*t=SVXN[FZRaID8uf-P)erW$O6uxCw~x?(2WIFKu=6bLpS=UArk:Ci@&]C,H&-T%o2x.05*K#7fg7^jL/)3)hLlMuHdU6nR9^G_$TeYujz^D#Rbl10KiiN3S(B3$8_J3VMqbm$h1j5-PV5sHS%tt.=PTefco7Ce&FvV0aYFqv&)DOQ6%z5gUxq#u!U&?[ro]uC+!SPrc+yBHa=RyzE+wM27cS9eFn?&,t)!t#b42+^1#O#E[bb,$C]=h0P&HLwZ6!eOB?bF;f?/MWJYU:_SwUr/enpoqMVGr,m%LefAX$0?S(Ig$^8/B4mC2Y~,,_&vol^;&2K:h(w--5xYPcE?.VsrYE2@BvUDX(.ToSq]g,3^(Q4g!A)etBP]2-FaHJJEfHJIq=5x@y02:(Jb+OZ)4d?izO,yc7!0Vw!e9mYkR+xSwh09~TtwOnlO/uQcw3YawaVK7H.9!U0u4IL!iqr7sDePh5ECSjFqrGkMxFU!/YSa4evEO_gZG.h(21bFay1XCM5jkQq7g4&x%.;OB$B@il7Qfpl-dCNk/:m^gkyH3CA0ILKmu1c!f7i![rO5v)m-j*q93ho-UZmWi_tB3Nqb&9w^in;U0$%(AI1S~OHtRJGhX8QBw=]3ume_EXonSxT_XiuTrj5?xiEA*J,,XdhD3Cp=D+&v/Ee&t:tq@aR--Qx3Qub%=KubziJjya62L#7a%H+9]SfX1##4@O8*2k2bz64le-(VV-]OU6flz!svtMcN.GNz)+Rf/(SbNP!n8e?Nr@LrTFn:MR[e9p8[z33FtE@c)-(v0KZjP2,N_!b8eK!sEij,UGnn3UTxkBR1(nQY%7#kfoNiH1E9yTV5:%OJcxMfnKo.n!HI%vAHXa!iz(us=~YH+/Q*Ss-$e4t-%ZLfqvYm%L;40s=&^Y*vhTJg04F%vNLNRWa^HF%NqExIaa=j%%pIuA4P=m-jUEY8WZT2LJoGfiuCq4mx:LkLU!(U1&:Lzmnm2[rJax#@&]C,Yhy6QYhw^CK_BN:9Iyu#8JcAD-9bzAEGi/Pc~WGpEp7y*il@jn%aEk4K#I:c3u~PwkdC.?DQgy;0f3nZrHcq5X#!xOgS45BtqjTmoPYxE+:&t($Ps*m1)m&77w3!Da1JqbR4C^r8$yi1tD0oRJQ/kNOlc9hHFA+#Kx=Szi]MsD65dgEEQKpJA4A%%LP[oEE2jputbU~zz?RMMwvoy_uuBY,:l[Y(4O*~uYOw4_u-vR6,zyG?OABJKO;I(Vma]yov!6:J9v;2[wHJyF848?mqfB5M+CI]JHS&!nupI4c6^nqmF7#tng#Fyc86J]oJe-qkQ3RkZ=PfPxYZFC@HHm@EqO,vz3(,ZyUw9[:[vx&m=Wl8h4J=JMqs_80YlIVug)C~Os&$k$kJIo4f4!u~K[7[#0aHk1M#3$ti6+yEBZi/7u7JGgOEtk)LGl&!IfL_UpA:YF/-FdJQ2lW0$oy#h.f5c^V?0BCxu@P^3Q15Z@dBjq6mphS(Pbp68]tX;JW.]~Q&c]:mvL!xR+V0i$y?1NTF-fR.yEd36^O~Et~pxd?-+eXTFq6i0hOdl7G/F$9Fb#mp-gD0adj2Ey%)TNjdFEWiPY8an,OlU9~XkU?bR:mhOZ*ZdhTO4k4iK[#aKvuq7W9JK-8wYM#9DTqT$FlD3QF^2hi,et5NX8RI.frI$HOV$&/XW1/P@_NRWSA2DQRPo0G-:ld?3&AO*G(l0@bMRDnW?(6W)#gcEvOd6u_!E*4qIE[kWLBSJPH1y?*IK3b2.SFXuwiOBXmL!y^[Ll5ESt_5ad7?~V:OIg9px)!G1OKU_dqWV?f./nlMTM2nCQWkQU$VDFqrN_T-T!mj9O-uJ?R2!89xkXr5..&t?cyRaq6^gE$s7zX0)mn_vT8HJR*d;b41/=*Pz6n_)##UT)U1a5g-Wh9ykzhAZlFl0GXolhFYlW*gW1ukx-+U?5.okA?5[a(&e2+)8u,aE_uQ*T?@(9$U8rjgrt7_3LGHQh7!q8moV./^G@!7_8LWj[DCvy$DHQLTXDm_sliJcJlk?.IjF0O.w^LEnQx]RV;D8Yz4j_JpKm-(0SIq^lG2IGT;Jrm92ZeJOEZ+vLdZUAlM-el/ZVYtD!1#Zx*lG^f$MJhGIOEP,AW!SS6:1Z66b=&$7XcrpEmYtbo*VSM:p.LEgT=/-O5f#xLUC^X;L/,#ZRdgg*b@Q2S#8(6bU6s]Zxz(WfM),bGg;)#K[SHEw(XS;itd3$s0BQoox&+.ixCI$Tst*vGubEffuBVU^@&-6+YO%n=YO,.r3&G(sGlv*A[tTj.PX,8*AZhkJB-8?0RH#sX8-AY=0b8[3S?&Ea!sE!@FJ2B=.8aITy9@DApzumE[G7BG%1~J6p_A1wQ-es83dhDLHpVrFx6n7=u,[bsC^JPXv9]v6iy/tOPaEJ@3L!Ujs:ZS^:Rfz7DBKKq!Uy%.D)(ZAjl#DM3b.k[xJxU9Osj-@yM)5HAOK6mgQ~bnGPrH4wmd778mh9IEa?(;wmOgqI68hejp!.=do(A]akd]VQI-Q!#qS?NChh=L*bGC/1*%w8folZxF=6u%aoVPMM4G0UvBI=r=r&(6qCyKLGuMSJWYW]jLPW@Wm,++-EGd9Gp&:$.EC9XyBE+!pEmsZ9wt&JqH4C1D80:s9-s7sFVo;C+(Zk5/N2b%SH$IAWIkYs,IM6u0Fu/IZc-l$!!oE0MNDZ(ydz0GX!thuV].OeqxpfPUD(i;cYeJy0/ESf&s-&-It_&^OFDl~rF5:jAi;SW?[napBxvQ&.2rFp1u9On17~.HNLwR-8Vv%FCeE]77+_9gIg2w?j#l.mS,9+B-/;0kTO83$MDgxEn:%g@eJ]Z3TRz8hcWF[$+g7-B/!+ZustoB?;ZU(-a*jxt=2qzTp.d8~)Bv%cwB!wI*NdauX7W~2.c*t;jtj15FL^_X#$9#d6WC433=[/YmjorrzDPNp*/P+^WV:4KIgu^6Xg~Ns8hl7Qq;2&83w#M6vVk~7NOTtn!B5[zz%v!C/?n8~x:(qFPde[QtzFRKNPOQ9ItBV4@c_lkznzynmx2LOmgu8lz:5AT=YTjC]-ykVLJgsHQx[4]6nQJ)g4c]81:lTi??Xqt[t6ohBD-!k?z*I$rbrXxnq#9$XE7ccA/nGWG;*i5mP,6TakmI#RK!~+Q3t9zdOTHJqRCI(=bZ4XrOAv*v3S?D8[78@wHuIAtE[oJ?7KyS]0w1[*5xQ7e7-Z(fb;^pOwMIw51;u)49vud,Umasg/5=9:0aB:.$Bt(W2MkB3hZaW]2NnkwZr@I*3-9G&v6P@KtvmOmQ5A*Y*Cc?y]xxyUVPH.ydl*(/sux-O6_:%Lz+qe(DO:;nTmu!r-a$KjR]+!,]&jE%6:w2jYn=jg6IDjlTNH)SI^W0i?mepw8/&S.-%HBx-3PX*rYrHdPF@1G(,WJhQ#d?$TAcA-7OQbU7vTSR0jsz_WvjY_1_YRpP@md,OTaiwxF!)^)vJu~348*Zs/Hdft~#vc4YU;1X?[Z&C.5D]iV:snqfjzD@ky7qq$ws0Lu9DLh5).;7Jn@15z=Hhi!G@sEo:Oo)VN%Pff3qVmWPjqn1@_J31e(WZFRU7g4PN]Km4wg[caf$@#-Z.c%Yf@xj&0KN/i^NDya~wX*8sUR.bWku.OgJ2g::uYXT6k0g$j7marL1=EMB%uoj3nMvDRdO8PFax!A2JIJZZu+(gQ;rilAMLAMi(wY./u5yK#K,9lHCFrB-@:gNEL5sExSTDf&!7Pp2#7vTYTnW=).MXA^G3=p)vIN5AvB$E.]T,Zyf$[Bc9V+8.kvSx@7O2I+a!AV6dYch4if*O$la()(*TXAxTS0A0m=sLDddkhDNhc!R_hn.q=JJ5_dI53pDxj0o+Z~Sp~Z$NJ@=x0,IIIbbRVQocyJKkQ)g34HciwIR0IQL:TaJcZ]rPp#%gZEvc-92^SR@g@G+;8!$g:BweZP!,aX$bh2TXdDTh_E]emA^1^LUme6J#,M2O6FF!EF3lEjZ@gG6X(Y952m@W4dyyVkr611vg#9-exf_NTDs+47P$C87vTSRovAHDF]v*HGAeik*xZ0,B=7aan;O,feUIkC/*~nQtHnZHn_^gx(hz70;7$1IxGe;?V&iz?KN.^J9az8w-tvA=VK4&qV[aDwz#9vX$15Cmt[=?zsB7SFXm4b109S!-Rx7+.*qc#bfVdZuP=2DG$z;3Xzb~pwbbFneOCWen8uq/YsaLOVlB,qPD^[C5d5X7(vbUTox0.VYE5NW]x4=$SMXQPeDv.KEj(X?=QkIo1I(#?-/US(zUZBs7-rQ26VpvB?=(=)KaIFGv%pPKKR+6zgS(%@M=P51t)TDun)TKk36_&.SZA3DnS+PUxTqP@LDpQp/PfS1l]$-0eoFm8z(-zV9SR?ck8.:C:#PC:/4u!0,V12Y1hBLu;:T(?:9Kf&zA1TX_ajrJTEZ1HC!mROHjm8a!ju8$Pn8AJ#@*t0YueOrFF/]U*%i:tea[aXS]-@dtGw&Yz9s-2rK?]3B]bg!PFrlvDt$oV3,wNP1irrkT,IA=;j-+_W3Ggo6VXJmhD^Gs^hT?x1[n3Ej/kqFvJ1wD#IDPt/CvrK?&&_G2*DGDf$2I_.RWV=DLUQr=hoL#$*(=h3U+4/_AMXOz5!hn.5%_XZhmn6Z^AudaE2#F31&@*E[--.8;BZ#d6eQ,1YP;^k1q@jh!V=ehwpf_~!41NIH~.Rb7/W=K-18%n@]APBy&vPSgOxS@1MmrD;jJ@b9Q;YvBZEPf4g$=E4l)jYjy4WA#lH;d18FQO7NYE1NX:w/RK#xqKB,IDd(K+A1E=v_gX].T8jYKW..Ko&5v%~:tQ~?Pa9X(5TDOy]x2vmrsw-Y$[+BOkD^&hjeG0dh(zvuMsKP5#fv$Vfsg&~Eo&$:#qrz^@z:NIeAFXpW3=mhL9fDGpJ.um@9*_A$2(HSq*[O?]fV:M/@yvpb[]Sx=dTnyHot$$:1j~[)$]ui[o9NtocWKdf#!JekBAHbBH[7%y!a,Fyhyi*,#PM-.PnH?.=zHxIC:BabfxpaNoB&/8wU&my-j56P6wh0BgDQcE98])-9XKAET_:TNh-;vaDP+Vk7V@5HNsWNB(prkyhS~~6K%q~R4?^bGTXxl@s%35=?@:Y+u:V/T/vUtrSB6z_jb(WP1$fO=NeOq2UNaTrM%Ci6)$37SXgOT)IdwVJNtahbT?$OQT=s!gcxUGA7i*oWm_ARfkz$-%uAw/2?pi^Z1%0(B2;1)7]oq/$IxJs.8Xc:6lxxMj2E&KLl3a)tP@A@eW7@ItlvAwjm3Y,rB%z^j8y3f]ZXj7$P40CP02bk&Mfe=hRgr/GNfZMFfi&/M7~qAn&-[?Jxl(IM8.mPbp,s6?c:XDL=6orY@Q^toybUU&%#X-A#Yb_wTEl28J6:^)c9fr-Qd;~(RXP.y!bw@riF];2SG(1Z&Qu#&m35g:3*AQ_onoR@Wq%jIlNKy(7Cb#-J6U76FXOgWF/Me%WDk_+P_VCMSD&R@v*mWKfzBS3(Je95#(!:~2D/)xLOpa6TPRBc:J!&]NVLh;S8)6fP!@6i,UX_?g2nhiA/NhK@PHB#nmQso)y[2*5w%dN%x-*Kr0woXJKIzoccS1U[h5AXS6C.=#i:?~=0bG99SPtg@=3xBkLm*VyQ(av9z%cdeI=^BO9;B=-?R_nJsGjK#Rh%D:?t$!]yMro@&WMJ9y/I1l(L)^OL1$Bq@)0U:3wB%-*i;3)~B7Rv^cK]Aq#P!YIn%2[9!bkssg4S.q)_6UarTguHB06+$!z5uI.FGU%PT3YP(+]ymhO&^0^Aau9V8FA.E~p!/i7gLQ,RljQrif4Rf@g;0L!~FH=Ek%qMRWfKo)eL7.cZ!3X;$fVEK;=GWla7B9jA4uP%s[=]D6-au1Pmz0Po&q_n2Hl_o-rw_r$=#.E6fHdg@L+%isHg*f*01LNTB_R:iPVmf%!mH%sV#B~eHfjqf-0wAkF_l@GGszXUT/3!$U?vkrHH8rDAsks879ABG(lLVllhDI43t4Psq(-J8JIIY(qSjPSlSL&q3?hVkjZ)Ipb.=.69zLD9ex-PC.W-Fb))m2D4zXbW9boX5-PI9Z00Lem16B=^78adhl4W1CiFYg&MXXn$J]_jff7SSG@,XCF6Nb6lF,kuKh6gB%dg:FGqkugfTAZz47PNmr7vTSR9M%]M$!iKnzZfxEbHu9f?:t%ShV)WI74:0T%^Jd/Bgzy*g[sc^i5WKq3(y7hR_qs3(Gz=OAMZu1S~yg(2gZLvq2vK_!5T1]R)&xwbAs;_JEgNmcz-A@.ag^M,+@U5($U~SY,N~[yjjau.zS/+h=H]:J+:Co])m^//%[o-qA[kmvr9=s%iW=]5$dviQn8B*v7W0Mor=XLuNm60,?O.#V#aA9$4sngqbxy?uO3Rbi?BKy!?smUxVtThEj~BCkk;Cl[A5[(6qPY$l:%.;Jq$^VwO=iTZa[X=]dg9&kqZ~##)lBqEt.t=.dDU*4NfJ*Q$f](X[81v;$WgtRK^=:VMwi0/%tq8gcpKckOJ^^2&-ozhiWhK;t-?xqADei12?cZMgY3$trl%f14rRuF.tfxq6OhTdo*dsd4zdv!R7&lAlZTDR%~UP?0,,xm$.DLDM73gY3cNtW3H%FAfNea:jf(H458*Rv4AU=kqa1%ix_#$,zxEr(#ANU##t.4.g9SAt9UBIfa38l+J/p.*rYtye4NXS^BTb)@5i#PmTRnhF8/LOB5l,8!@2sPfVEFr=GWfc7B9j6j(x5P1FLrdQUbP+EiViZL@yVVYi(9t7ftmw4bfz=WkhL^Hwll$-foM?qk)wRM~?TCWylhK/J6!ZbRfW0MUw$v+,DmQYWJ[Ois1O%ada8%XGSad:ztzqrkfx?(6QAa(DBg$!tv3-Y,N*(z*,AfEm)*Rb+0i:Di.uAoXV(]vZUuq@B:0h=T0FmxA-rB2dkEviw,!l3x/;$vaq_:=Ve?=]4T,*EH0uAF!I9OI:Xs4vuP][m=f4SsJ_w:h$F)l$Hu/ce/R+;qH=.eW!gvO=UJxyh__f$Dz?ur3sbl(0=mT?V*DU4.C;hPSnXUm7*:Vrx6qf+Vy]4na(b##WoRoqN2ow*glU;D7FLra.Q1Oj18BI@HUPW1-y38kBFl@62+FvUUMlVcLq;daZUDO[nHNn@qeJ0e(S?1BVi@SmI;!t!;x5CC=bK]%qs2o4%QL~LvzD&dTQ7xl6a5Q8ZDkQ]@NGcsssYM+Dr%W=lFj0%?PGC#!uVJy]r4~0RIBQGEJupNLJGt%TErx*#3d^3j)Hs(u;5QzKkE;^%Lfv%z2:b*483lP?4ZE8u5)52Pi?&Gwb0&kQS,:7u^[;KP=TLBLFkFszpDqyp~3:x2n)cqt6*5aRh~F=VP4iFC$k0~fU0s(=_Al(YwF$d$zGCx-Hl=z[n0vVm[tY.lo,/01e0Y-?Z]#mgdw5QKnxcLszFznxD+CX5sP$Fz5rb?W]Sq6L8hp&f^I8TXS2qEVh_7qc;]TSyas?5!N.RcaKn-?Em5(SklNX1QL&Yhe~DfxxS:Wugvm-cMFUSr4O0~bRrK[xI_cT,T,x-n-x&On6~6]m$^YLR3R$AHSx*&]RCSeNHI+eGl^Wfkd0A5BS!*;wmsODI#p&8t4iR6agnA~0L6,rt0jI^JRa)t9(^G(4:xQ8$0+:%,w,-f&dOf1,D!rwk+JLnt2JkIiX$CLCh!MEh7,r33k*F_@YXF0JUeJ+?u;/4Vkk(u$3#fv&uPQrTodg7en=9riMix0s0uD%Rr?f@h+Cd!@AV9]fy1C.UQLWHGpoUr@oe&BFGg5Bv,3Zy7-yB[%!vf+!V~WFw#]5xjKbG3:,zgoSTolERVq2SG%ksogG%T,k#J+25s_F0%56aihs=_$~,cYUKR-_f#8S*aPf~$EtD^;!?Rl2x;N~vS3=k/i*GK[xCoaikq!G^fT)S:v?pFg*BfHl(4xe;undVNAzMNpf(4IrDi@n+g?1*rIyfoih?F=6u%j)vy^J!@jVa^$3KhBTcS3fhh,FsuaBW1yL6I0/12!9e)2KRpgxhJs$K3dVr7WETQyVd@w5sDT6-K7k/_xInzEy53[U0QgA2pnh?v/ZIp04j:.Dja%2Y4jB$bZZIw!zBr6HbZ/u83-B((wX&1ilNLWI7m~@RVi6g!7b96@6xnqbNn(!^UO!fYUX]NURk+bxxjkE!HCvMvE8..bCsyQyR@R4.pEYnDRZ;PB-FDfIl?R+PLWNn%hz!nky,C5jK7ekK@iK=%$fLe+]NjMH;twXYgyqC@tR9hQMhLJTQn-Wk=PE7uH[:9AUt=$OIP)3P;YMB%!)V)x#uru#A:7E.m@UjYx4]wq6f:m.6^nlg%L,SBA/r/:*Mi0sR6&Og)e:,#o=66i-^LAq7hS^^njcmeS&w;mZ2AOH1Dgq6:f#4@2U~^7hd~EF$3(^K4hUlje/W9C#8Oj1DCvtISc_nR7AWa@wPWYHNB#rE78b8L)yHXg*[-IAy-?P6S=PAJ]1u/5RiCk0pSfB4rCIycS=D&ha+RRf)s59!aw$?;!_eHLBxOZO-Y)CqZhwOWh6PfDXiuRVa6cO5E9Us],aTxh9c!pg)-%E8jLBf3r?G-7-Q=FSZyG_vyjlosZ&ovA-.)6D9R.pvK+MKS3q*&T]!q5B=[VdxkZ;W[7D-J]01K-*SbeR+S%JTZ4ia97gm1#40uHmDiVfGnh#:-&=lxPMdlVQWc2T[O-cJ,1M,c^d$2EsIm^(v(dN1U2.6(f]B(xXufn@XZ%cx4.$biuaDgLl29yrz;845UIp)nEs(.,d!YSlih(t=oqx~(e-;JH]1[%2-pD=wW%O&YYC(zTwerm8C=1_?tfim(UnFf3c*hCo[Cq[/%OLANB3HO^nVk/)3Cl_1.sP=KGbGIO]ES8(.ZP!?xC,UX,9pvCw.(c)[3qbzGTjlhMkS$G[&%0!62Olms^ho!+uhk-eIq]UkR,DB^+wg6fZLa=DjKuHau.iL-cm;7,c2mP?-))yN_hunq*LIC+fpeqPIQk_1y&e6Xx+L7CFJ@XvLV0PePXyINnmePxEE5#zVS@IAZEM=GXixd:J:nyhBO1;)6tfPvfBMQ^T3ekG4(Y&o28tog38v91,trrLYRLaso3dr!SwuGs^QTo~IHoT&vn5Z2KH&5Y?wr!]AU!c(qq4w7UU9!h~=uM^4O.e+R=)L[UrFvMfO#x__@261?Qw(2&M-zv=cyhL@Kxx!IBDKigTZE)@I^D&*uu%N05W^b?)-d)HYGKYL@jv;ztF~AIY/#v;e;k2KIHsqB3~8YX*[[0[5H7F4ltgGVg76=-QpygHNGjbQh]kPSa7S)OZ?v*4JqL4#Ck@&$X,y@K/C)EBT_jU57D9/Lm5uRO$hBPDpIl7US)b*BxW#v[)oAxtY3)].+*Y0ScAeE_c2KX0)u!oMu4!6@Em:m~cE(jcB0pE%YAuvksg*m[M*5sHwjWgNYq1(7L@V6[E1)RyUNR1+9b2eQzC9w,eKB9foUA_v-Qx3Qs~STWs~1N(4[dvzH-5W=9muUlkQUhK:luj90&tYIVi28aCJtgx%.?h$2B@r(jDRf,K~.2xANhvVa9BvZ%n,Qh1OPh6tu!]b8W+S12rDHYgIpk((nsVnXE=G?AZQO4$ad6r1a[!BBr_Y6;eZAm9Ot/&2u^FqnbtG;R_!sr;9Ff$O/O_~bHkU3:J?JoRiiOkp?-i1v056]00F(BGpj:#D;&oFQF?pjg0cuJ;Aj[Cpnjzq)OIMU#437.jr6!=Y)nbi*HSb~D15cLS3!~HylDkaVmDBoY.fwi=1nuUGm3z-!UFIuTD?uZTDcA=8Q;k7UPLXj0ckmK942Iv*0gbQ&e/7whPHSTHB(GfWbsn;7wvMJ1,Ao_FPGKufV-RTj*$y#=Z/$AUqaa+mNEg4.BSWN#O1*bg9utj!qcK6i.m_OHX9e&qttZ^?O5n.:9O.;jG/]Sw1$)#=uB%4br#ZwvzOwHeRA5&IVe-Zu3W0ju2PcBx~Cp0*ApoF9xPYdtP-ZL*s]CmYQ6ERz0oV(1?eAH:#N*yE9Wx3CEC0Z%Jb![*!X[2QrX/oV$!Q14GyFrV[@??TWtyS9zq9[R7G%o3G2Z@MB9Q:ygee+iOFB=q^88C-RARUs@;=Xs@jR;7WoXNA*CEg!z6?XK%~b:9xBA2hZr[v%LGzUfR^,grKlB,f?xhF3r:KwtQ4/Q!cTB[r@F?rTR]-@h(RGNy6]7Kptk5hg&.VIKBkZ4IkA:Zz8F^&(SfjG&r#1Y&^%L(h48=9$t]y(!u(MmDM@vtxl1u*SxYfQR~91n[&DLn=WmkZ-!#?=U3&G.awU4CWogw_Wk6PAo:o_(R#~NGS(Rm&mTducy-)=yS$P$eHx,?$)gw@=TM2fqR7^oz@Kj$hygHdwq~J#n8WFg]TIFkj/._:X*rF=)s7~HMNc1_kE5&@onn3^,gazPQsh.pAsgNI5RlYJdgNSaZsuBlq0/_s#cefNzVSwt$E)q]h0we)jfzebm09]hxmA!4!4G!jlK%?W/A?]ZaAr*-mU~aPr$Oso(dyl~uk?69=lEnwbMP&]%90wd~9R3].=q+yT-K8BL4VPnu@)#Cp=UND@;5uVdkgY65;cb[zf#C#!!~~%v0/$N6tVRlw;h4YDYR&4b&PJ=[K&.2]3h*w=tlsEABC5]RO2pi)xK621k?23MPe!7B;x!v*IG#b]%PXeJ+bGa&FaQMQBEWr*.:Tk7:fu=h8ZbP:T7A7?7ND*[7vTSRHK^Jjaj8eg%=z)fI3Z&jN(z*N!Qi1EAgC=:g&~0DD^6M!OAvtgZ%c*)T^ZE/J#2jd4+TPjr=TrE8.f&8MSqkbZG-FEh!.CsmroamfLJ8tJNM1vs2X2g,tlKRX~#dtX2)j,F2[#Jv.=m[g#)m=/UwP8r9hszixGS*-.Dl=z)X9nNB#@[0Edh3e)]5(Mkq-8D-R32G0L-IBC@=;vjnR!z[HOytiVVo$;D6#O3(JJlklu6p1VdWBnuy?CbeDa9slZuX5)ec4BOW@akZO[cqSoDQx)mtCvO_#dK10Wio@h-41l!%0[M(Dk@Iori-hE4hB(7f5*y^nG/:Nwx^vIkzs4Vs2uQ&m1VmwrQA8iFkOB;$0G&5pvP%+QNK?y[%HW&FzY?&~)h)OxU6lwN83F[B1/P43+Xg1WkSS~9#[r*g+bhCrsOU6e.3&;y!;~l&BfP[92N*%0#*o[/Eam95ky[-_ncH3hh[yFmR+&]LW.9)3[-HVIgTW)Ck3~iwHF53MW3d(2XO,$z6@^Nioyl3uZCTgVS/W[F&6S-9m7a_Ripg40?,^y!?=ta3?+aQXO_?H.u*2u?QA~Jo-h~#,Ij%-rJC6?9KB]89x&,y((oI9OmF.lqqy;wrH,Tz0h@QYUjC75wS+920T#io-x/nZ!jcO:)I5$#4[gb!Vosp?v#Q]07y*,?5D*)60!bGDW;xX/_zX(TVp-P2P5RHQQMI3XI:j(hV7dUWbem+wOtX1kn.JqA4Lr/Mnx=CTqBSz=j.K9EsW8b6Qhb2+P7ygU8#f,R/C0nt(QVVD-2udQx:YL/HVlK1#POCZ#uQSSLYKrQ*:xQVm-gYSR/B@qst_LqJElT3j%Hr0p-+C!~GOjfWt)a?1%POu;AG=,/+]zx^$^(_LxaKG7fVxg&IgJY3B=J]n]Tz5U4C+&r;bIi)9+PQ@0.epz%b+bjfxHV)xrK_HTSKdEa1DVsj@7FA*V0Q6R9qoORc5-dYvk-6rC$D2Ni/AD$#t+yTZRW!6L?h700p.&9s7q.IJ7yHBf?dGgkm%eN28Gx!s!,tj^Acc6-Sa5[I.kPPdgbf+Jnyl)raDZP#-oFTu^&PQ9u_;l?vrdbto@Xiq/ah[.8dyl#.ek,Wrs$=~yNf@O,2s!7BXns2v)t&Dx:2:Ws!J!pyDz6R&eJEJ=1BX&S~c#1/h#jTl(Xidf*4S8zp%DV6;WQDk[k&c)o8fjTl#lE5EmXm-VEYq@fcBe!uYs)Vn9p+9$$i%n!MdZvK%0cr8&-981lEMJ5b9UE)tYvHx#qm-v;lV1eY6iP0f4apLtog+z0kLqRe#Y3cIG,1*zWRr897n^rK&Ri&f1NuOOFJl!mH]l2zHB;Xs#$7Ogpn,FKd[n~E54go&n9x1LX52DCfV9=ktcHPMvB$DUfd]n*UyelsC=/jN*b5nQuNGXE(4rIDDt*$Gdm@/@Dzk~L%cQCn.1D1&tHV-&mO8j1%DJ*DxtFV%nX8$S[.bG,E104Uruw.KVz+K9?fIc*M1KC7/eQ@;O(;XY4%E.^ajD5Y)bunf0F*V,U7Y:j,Wi~P#VeRj9!G6*bg-Z^-Giu#fV:M-!i9@QUqgjzSZ!*xuq.,$Z&KC3)R^dhRF:q8RAkE;#T9,~Sx*SeBLP,u0epqV*Ri.tJrIFL0Ms-I7/VLz[/CS)m@?)SoYVnv*jhT8]D,9Cs*IEzOqdxNLrDOlqvqq^p9~A-Wrt4:=h;?!&*SkQ=GAudNow7,AvRe[OgfXO#T43M)[K,c%-j95ePnc(VtAGrp%yCT)+ym)De+:SihV&^XjrF_SgNIpZDotS4^AkgJOuz8=gl(gOi)X_8t-@.U54:Wpj*aG[:nl(.HQgf+LW=5p*eTkgV4q.[@;*/#B:Fx5BGs-WLU9&vG8)Oi*:E$6-@UAqB:VL=[_DI3ToRGa!Q/Ld:klg%D7O@?KufsR6?-v3q)HggATdi0EN-zhN1%Q(mEaq8R^(0u*1L*H2?M9FG!nHaPwSRfz1P;rCmca*^;9@k5CWVk1vlchT9J[E;yi:)KFjZ#UQofS-^pr)4O_vbg~qTEhnxjsxC5@jM^OG$I.-RywZ.SqTeE_#;Y/uWGp1/tQsQ08p?=2U%]*@3c-$N!Nx2axGW^Tt5.rzd5ZlCsE^m1E:i#L*v-[M8u:SHH2~f*BVA4T[5u_IEtEx)bqVXi$]vWTKp3$eR(:EY=PWJwYaa!RU5$g5.?X@CYe7=6+POI-uqddM(E@CH$d*IN4G:^(@A(_)AtLWc0@[IW!?2RBRw0FsL8&0SH75t22GW!8U=.,f(m)H9fO00(YCO&suy.hSEN;*19D+q09&sJ6z+hfwpf//r;ee(d3tuRN.W]ay?%Xd:e.(tBN=1j)G3KaIV7gE0Rg=nz]/ScjubT;bCo2U$%K@4[0tT/j0[MS9z.-2ho2&-;tP[TZLdw2^Qv2AeiA-ZKg8sRv&7!C&@@t%w0NzX*T__A49+!$66h)LB3ERPaCl[QI(hUTr759~+1O/-O7lCTacrktuFoH(#-aO^K4N/6S%YZ82F,+A2Mv;&hSJe)pps?G]Umt.Rfx8=3NB~[O[62/8SYZP,IE1tnNn5iB6eU6dt3Yp[KwX7#Igr:e;WA5R(JA7]VMgv!D-,=NA08eaMgRkT/0HPMRMHL10kuZ:QX5$*?K6UKtQ0?Jp0Ft-;*/N#n4(JItKTceaf.7N3iM]L?W;8P;5]rR;:;&YgaEGsMoROtiuY!(ztpa=vHm8;kLsfh/)5+owxw#2hso@^LGk/%Zn3dYQK3G92O!*QjIZfrIe1@~IdF/hhoo9T#H.DjFbE4(AMXOyH:hI#H[x9*i#Vz@m4?Oe+GolZbULMv4C5Dw&MbllD%%i#!tN58uw#P/3rZj+@&-XgAY^Yq6_gK8-/uYwybxE)V_huo:]1PKhD&+?0/,bOPj?R&Fdv&D+xX/k=3[:*=5t_aX.+a$t+dEs^4NME.smdDd5T(U#O[J#l3Kw-uZ9Z_$sa9zx@OEdK;@0r:iGb+;o6).9.J_^uJLN[=GkEZE4*R_yJEY--/AQ5xs0pInkweHipod##IAQrs(FI(wL-N^c#=7MN^B8N?b:Q8E5$zvRUguTq10u2R0,R^om:Kf0@4Y,3sS!.0=M?pV*DU4,!-?*mo;PLB-pvDrWTQhCU&B6WT1d:n+WuS@?DVn3U#BczWOH@058BmtqXYv]%C45&X&9i3k=L*nkYS3/-LDe0@w.&Wd]iI;G?846re?N1B:_r4[B]CkFpQ9c)=;Ne06yH(ZW2,H~tE[EnvSCWB[xIYXu?,sj7,bdwM#lXsGK=t2QG1=[AjVQoe^*zHY1La4Y8uyXN_7AOI[C.~qJ?y1t96yk9Hxo~t2Rjep1Z3N7&RstS7XZ;fG30hRhF?#;~0[X#rGd95ad%8#f6T&mK!x[gH6(k(I978]m:.OQnF@kn7BEHQo$Jbhb7kO//r!$T1kGrtOHHj;I1qu[K26sN.+njclh.:KtZc91NDxf;,TEyJn+p[-eLUXZL-yM$/k=cTq9jie%XurxH-9XW?#el4+r?LXz:Q)dsY*uxs_evdm1FfV$K9Be)Uavw6NH/;dE*+:nkoA6o+Be8TH:hh7/rEIAM9)J2CR^,T*q0I68u*%FtYVwM%=IbE%Xs,q-;*;k]tHG)Qz]0#2D!ex.x%#Wm(JJ-bjRnW]lP$m?sm*Hav5L.K5tj;6HAV+Z[W3l)d95~t&5#U(0jg5Gx[gfF(oHegmKd=@lm)7q7lCSKWHEjaczfGM=KT#bgG+%UG%?Z=7ShPM(Yi1[4vWIG5q%@T#S9RFr6(j*p~x#R04-V*t]Z+h5nyQ2-+Jd,3t]0Fot8eaE8_Pg0@)uk]^7oE03Ew+2Yui;6j))%ZEfK7nEN:WAo#%e6mrP.VZ^iNC-p1KD=7o*%2I1&38)F]dbc8]*m/4=+Gr?vEw7B;EVt6W%SyrOs/J*lyZkG=@N%]o?&nrnE54Gu%.8,pV!7EX@K~XeLX5SC;BgxS2&vZEr[wXxQX!TE5oJCHg!&n^4FC!2g;L3E:%rO7n_k#eJtET[En#gaML/4S19%pnumcz2u*S)(n8cB+lsn=OleQ4O33)d4-2R%/0!Xb=WtSeuR:dRKaGLK)dN~Ky+qftJLs7YBvLIKoe+VliA;Wm18#4sWQ,o&CHl=%Pk0%Nw4P&C:k1$u1R;N6#6n./cBz,7,Sbb1?@GNN9.yu(YUrGc1n58DJYUqjA4pfwf@vocpL]O.1TJ(j[zg4:qb%3W:e*ahI8dvf)ckzXP#ZYgB)%*ot0-ONmAzr[M]OA:$/^-]&d9~LK4AmPQR8tvoiRjCDn@79_/ZzHGWB~15E0u[(,UMo[9jmBLW.4a+lCfg,pSVC--Q=FStiMAStiT4*4^v3tyR.tc*?]h5#0)()RRbG5/Yl(:7+tU(NV^nKqQIOYSs3oe]qP0uN)=1Pbze3OAmvibu#sTE#S:450i7glIzU_koK+Cq4tk0ax?@;?A@0;xOMtc8/Y!)T/%eRDEAh~S&xZa_1rVOP[ASo3*A4)aQ=ltMDEF4t&kaz%c3W/MUx!u0j:YOmWqmtWefC%5:sQ[&SKh?a,j#jrMSav)e_q=!B3GPs^0pG8lTokOURkBWJ4Hoh.rI/!-#M-A:e[,&dLu.PfdCWN3g$]a*MXrc$8PEqqYp]6q7zv9rzVgV@(0wTYkok*Ykq-O1Ren?HFyzdtVIgI(DV3BR_=BDMs&9zTGKB^)dSgKY,LGnH_%.V7S97rfxOi~$TOMN3N7@tE,ZCfS-oH+Ol.HGT*je!=WG[(j6^9n5Y~=6ic;Y@76RBYUQO3VXeq%QF[+zAiIFh-m4xFzKxi,h6p+.QS_75*R#tzJS_7=?IaX3*bAlEcK?LA)6$-sTZXH^tX,rp=Wg8a.w?x#@Rz%fiQQc(rC1n)WWe/87S]6~!7DM=E:!aWBN7949iPuPFm3W1IXhCtcP]yp(I)LNBeHhy.w$@V6-zy;e[b9BY+[=kD9m^TvgukHkfoit_3h*b_eugi;e~(L6M2V^bAYGajrY2!BD!Ou#1TF*zLOZ~#CL.2RMR.$Usi)J!E:pljGjRt1-B3Szm?w/qPT;e43O$nx.6VfG:#B@or_X*)YMnt9,q7g$m)PF]6pm?dv?@vMz[mY7bh!H1)%43q]L03Wc)S!Ro!R@FA~vFmibZP$GKcf24n%oKC=8pjs#5i4ny_ihz1gd:5v$XZtI?86(c,,x?n8H3q5uTGz3r:hva7Jte]+Jc%qZuGF3sZD%z~MGx^c65aA@L7szgp-xq+bD!-!5vz?0IC-E;J.8M/h+Yo8B87OM$Z1*$v]#rQy8/4$hBH)[]t(!)Vf6egPsO;/eHanRf/niUcSk-xE66A46nGZcKk0x1V^ElL8bD_26y/xqh7m^JTYS)nFaN.Fv:.6K~y:&T51C-XZMUL8Z@.iP1v8[$Nc6c=G&)N*ifFnuU_NPS#/3T3c5Wn+l!UP:GOF17N!aGt#dMhjHsxICM+KsY::F;7?aVlG#b/~jb%Rq7:Q/D_W9?.Hq5UT+oVZdK-@RpyOe;Rj2(F.oVq[*&4;Sw_.Tc0d,wk[%@hRJ#:*e?Av27E*OX)eQ*U:-O+)EBbi[UJ1aYJBy%CWIZO,rO](kr/mbw-RARUsTxBUsTv0%2%Lm.qU18L$&+gERCN7FvQQy~S4bG,Mn3SSWNs99vC;#fG0i^FuBFq)Z*%^!4imLA4y^DBz$HJ?he?R$X]]1)LBW!^2qr*XOrBU@ARQnI[diFAF.XrO&Ktv[3MxgYXcrU$W%50!Zz%9uN)!Gi7P7cq-we3]:;uG?NKrd[$5Z~vM59B.OBZ)tLbOBvvlfDtmPZk7bcts;Az=;^V4Btir[8I/)(T,=3pHS&8DRldTHRIqI6u:6YaEn@Bv*dL*RJtQbUj3gayC&7t.Vvsn@0,vCE;80NnftWe($q2p?e/@EU69$NDEW[uL9Ja$YT5--N!JQIFq$Xh9M!rXiO8WuBQ$.Lf5cv6[+q@vEgU,N,2_oP*JKh6)EW/Kns+VijdqR#7G-/KPDZ*BFE=TCH4-#H&E1)fV#uORw=Yo)EvK1lzVtOlkUW=BJW^552TI157dv;hkTFP9rDb,f5=#kR^~-G[xbK4BDDniN.(VpdW~wSs*HI:$NdJWBS(yLe^Tz-xF~&ytK6!$;n/KtO1]pkzSb,4ue9h3ybAj$3jS/b%G$3qf&LZ:TiT/f-/70IycH?7TIyO,(X!NPZb?MMn%hQ(/;+G-O80I+KY&Ckv2k#_hzI@N1w@FqIFSK$gbm.bvZQQZa)S8]4i&[0W-w8E/Gg(!nx.#5rZ]3&I+B&(5?UNlTau/QV5Npaw+?CXm9]2-waA21gcnR2/2BmEPG*FuSk#g_B*-ZgLxE~*1+h)UR)!ACA#(~FjBP2/IYSs9#1LT$55b4%;1mx(])xZ;.:tV*QOdGtqm)vJq;D=^g()Qriyy/-PzpXf@D^!8gZ#Qf6r/me,_8gs1K;^-N2B0Q-7LQ?gWyS]4h7&zBM*Tmff0]?kAYYZL/S;LY2J?0AM[wr5yXfz2l4ez.+^bgIFCNViae+;8,H#T.jLcjWi&Ms1e%:IF-D_U/KoLBK$*P[g2U1csXtZ$YcjM2eh;RdM##i5Ya,x.3i_~PH.KC0%y._*4Fr0kFs5iRiUK2pO$xJcKM#4~:SZ22x[4H&1&#p:hM*;el;0Fi(1Ow%72AnZv]:EZX/;y3QkP9L(x~;s&qtjp,u2r.eq)Pcj0/B54gwAQ3h#xpX8u,[Tq#YpAEWY.WiACD%U~jVRITR]E(O_:2ol9d3cZ-vw!bTZKr3:hD^4E+bBeb($XCR:+@0@9cCFMZt#&Hk5+1iu]H$sgQlj@4rngHs(+%pBgR8s@3G;%J/mOr&SeX&Dyo2:ZxFt_W(d]6d)%fZ^Bn7F1@kn9;&=p_w=P.aOVL=uX8!n1.osK)AD5(OD/+y8OjtK&)zA7!IN=KZbz(Ce3T:vi]kXbM~sAD2+wAe]E2M8$PL0vMH:g.ipHjB?#g*c;$oF)%RFlK8U+bGwd,]9aluL9rbTR?_7X[rus8&@^o[4$3[P@05]BeqiDi:uj!uaqjs($ey/Vzx3Wx5g[ks-hb8D^*Veyo.N2dGY[TBDcgVwn!@5sCwd:?7trQLX3aMmIy5j7C2*;R-+S6C(o@uAMJg#I:c=6AWTsft.Wa#Avm~[SY5:r&/#Y2UInZ5kj3~v5&UZ,(K~A+8_o[SA5cAK*BbCBq&#K;!UbS$Pmm/7HbGukBAnd@yCq:+K-UWs39w-cCU~K6SBB03N:ctHH&O+5pbM,.Q^Q@DJ=OQ?Y?3&tUAVh[]^3ErA-%.!-AUihBKyW0D^1DVn%c8].&;6N1#Z:7qC-gaYm&iJc)iSgC#b%ZgTsgNh?oB[D?_vOOp3JZTC~%vwACw3;KOx;tug3lU=FtNO3k9J7s2YyAHXJ^T8b/9N/$yT/~&(fQb4+((4RlI-C-37SV^GEyn/m5I/4[q+.HZ(7J9+-TdaV!!T#@qTE2!aTDp(BQeKJM.EY(i,oWhvOev@A1bBg[JtY?+!,4~O]CVgS3W,(4GdUoQh#?2*G]UZ6eL?Y^4N_5Op[bq;UkdjG7gt1XSaY-MIHfa)lfpsq4ces~YoQ%hbnI#,a[1A=a~N]$S!6JXx6,)m56R7]=Dv%gBelYIeXMT6h5*ORB8;wM/~t~rfvc,:tIaCNIa-+fVzd]lv=I([E2~1Xt3txGLZY,RO0*s-wAZUdj4LbZgdPW~Y._;i$P_on%&AdQ.Ef)@,0dpuqe6WEzd[QT8DM%wcJcz]7A;I3QRF9At19@]E9wH%2n)cqYLFPeYJNE@%5,DR$ML;XpMj~v5Kl(0Eo0*?OHx,WxIq[Bm@P^-B_ta%3*W#JFb=WxIFFJN5.$u7s0dk@1*9QCqh3H,UI4mI)Iy@=55+_7Jg1)+yi8iQc93~)bij0+p=DR~*vWCz3j=JvBQ~VoeokwJwc=@qsb(nq9a)N]Tj.rz;_fY~)tFvaYf)F4Kvsp7R+pt^mQ[tKmuY5Jjapg^T2mFJuGOYpm6]1!i(_P-KWz-]e,vFjRSPX/+R;ff:xohUp+1Cdu.:h/uTJAqc-,5sb;%[#i1dq0*d:7)mfZnqgZ.!Iv;B~(v:6.xWK1#U,!R:T&w$V&@$O/?*3Ti9IdLrOBp]d)Ow9D5@!QsaZB3L3b?ux~Fp?^]Pgz8P)@]@DZVhU_LeZ%q(+e9K9H0-dDiq/q@&9y[,@h*+.xV%EdXK_7kPea#I#w@)Ek79wo55gaaHLk$3lT_p3ZXlC:q5$0o/md-=V6xkuB%IJT#FjsOPVIU&GxK9qOAn#toLfq@,fCDJ^YV2LbKp2v,+z&YO6?4dZBu.@?3/^i&+Qk;JV;CH%vmIsvbL9(2c#(EpfCbylQM7C]vZ])F*Eql4*][u%+D^pe-CZybDn1!He*K.9yep#zxnq8bu2=6Ye+]AkyKY:MZ&MCk+DSsIp%;B8Ug_ifBTst=~[::%wD+]SpASzG1*Y0ZhWf0u.niu[nspNWotC0@5Qg;6xQX3jr~tI_iy3.4f?ni=HU@I;^fg@E?zU@h^P(w/]F8^D_:RpOTsz:;m]zbScU$[K[,Ags2DFj4X/EsTDfmd8(/wT90ok#rQ36hOT*9tF&Uk)mpslI/wloy)~/TEi2PXtJHG6z-eB;2emM(DUyfZDB6I3$/cHR!)(&3La)Q?eGc1231,j2hQ@eKc,0YI+[=YB3G0)y8a*J.hG_40t?+@;-RARUtDplHtDQ%&iM0$_RT2:!$7NOFAf7NuAIn85o)kSYxkS4mAdH4rAd3_Fz!zX7C:b0B7cn&-m;Y8EgQJkav@44s5eDFJ20Q@E!I/2R0v=P_b1*D/tQlil/xx^/q-a5e9R:?WpMvm5bt~D068u[DKj?QQNU&0ZU^CCn[BlR4!4)Ii2^:g^d1hCczSSuG6]lrbo/I8*0a=,.S;[sf-9Z]eR(tdldIe];RcG]8WT#e:nDsD4+YC?hr5M@eEbUqPY-bc$,%$W^PoLYXKw9i*F6i1+MDn97OQ/p:zi9L?Y88cpTCt=8UxWSN#.JlI*0R;gfHV*:#Z#a_BdFC(xPnnpuz-#k7,vI;lF&v?j^vI_3QcigS#mAg5b4MZY=kpY8K?Zv!G)kok=.&A)WK/y0@tjwFb)m~Y87#?*!9:wK,ZF78t(yDA-/N/LB&zUp~ex#F/x/arrnD5g~Y#:c*-@1CvJf[w_pvB4^fY!yN;K=T@r?n(k0YE.(XtxX9[xjI#ykER%F#;WMyVZnH:Rk4Ox-?S&9]z=s*kRRg9fkUgOkNKWHgJRn%fAl&U3W*P*][iJ3=op+10a!2fHpuxle~c?;Xl;5/=3Q1p]f.b]i,o[C?rgazPQti23htg#$+63#HDmB3K$wU#W!f^]8rf=4=L=PwR=P)AM_6.AUI]U]/1*$Kn7TP=iq(1&e65[%(CN*O*wkP6[fy8d]yHRc7X01KmhM[SlE@f%HnPp#jmGRv6*ve.HL+Oe-R(c#fS$8pl34N,1rmZaRvETycyDxIa?Sxbp!)vZ_p4rAV0Kf299Fgz5_X,*VlyB8T%mO,6eq*Y#&g-[,$S,F*(vsIf#)tf.Cn#EbN9a+H=Sn5=whCN6n@0N.hWkyE:OO=7vkQ=I^E^b.B6j:kSK,%bN@W0PSJ$^MuJD?WqJtEXQ]a+ZIML/3^19%pttqT^7(;:^%UYhT2/_]H*Q%muMP(5V+-^Ah4FHVSbGDwv(611mOW_21B5(sI)pbOGQ9$+3@(hxs!-Ry;rLZ[;f7Imu-R^v]LzGM(CEkPyq:fCxFdmO#tog*~SY8)UY7#-y1As!YUS&e=lxU!xXi-+Noq?7[GN&O]kmV$(jEalX*igRM3I^i!=*tQi*sDuj7s-etRYf]d#+,$DP(5=J&t^v.3CTikfs?Vy@XgBUA-:NBcPOea=:!=nnB%!%MK0zP1+O[4-.6BBMmI&_jLANO[U9DIn8@tO]RRw;@ARokzAf34P@5%d_EDvBm$AM!Pz@Fxr7]3S$EUio2n9WPfjNzEtkX9CiVMoW&E0;hGA7UI1UWWP6obrix&?.d+Z;z7,9dfLcR8)Rc(Vs?hi2ghaJ$Ky*I6b4#+yH#iEEd8S:MG@fI^SJH#5Q:z0[lB(BkZXMF5T]B5?9-1TL=B@A.DuhB4k&-M1Zw[0c[Ta)S%HM]UUGD/-11)R^[Q~ua#1+xFJ7Wlt2#fUk[Mvn*ry2&?SEs]e4HPvB]Y9*AM+3dRi$%4?#dKQRbEt20Yz.H-0=HtyuGZ@NN^izT2bCH[@3I00O)V/K9hPJl~Fi2b:E8p!0R)Z60Ys5QEh6]e*f:K+ca:*ou+qmZHKut#Pzb)5cH,wQG!/A/AxB61m~r[X13_iQUUTO)#Ch?TA[%1*c2Z0H7-/bnqY#x=#RHp:1oq7sLcx1ZglFfkC2FQnwqR26a1p@^C.ZOV&[b38tSo3:EDPwE6-3k?E!-L,w)ekfKc-j]+gE60uk+45$HTK;3E0qFh@#$D6]@Oa:m6G=Ka^,O6^P!(&5e$K%LDw8P0mS%U7NC~x,[*NZ7~j8WW@%v2N0rn%_ODQc[=3uF;rX?5*!)~=twzfmgcNUMcHYTVkb,d;TmMy/z=t:lW].SO1us==o@-P$QR7OjFR8DJi?Vf!oUUPz.EfTKK%sP%q2H!o@HmsX/eH@HGgDhmPP6W576w8[e[UNjF$7M)*M1*pAH#rQzp)HmjWz8mt9L;ac3?TB$cB^#Swx?&bI:z!DJ,&AB2Xqr[But,TXO-zs^8AO^gxJ-9Fk8+R&8S)F_IRaK%XgB*5VMauI7Gy%BA@c)PT(dVB4_e9I#R5Jp?PEy;;89;@,V.%%?%[~uQZx#Wpf4UDg8z^c+o/CiW[4m#g^wkjl@6:[V+~Y]y-[j$RsbdKIR#pJl^#f(8F?Kt*.0y@UcohnZRL?PHHsWqinCa*o:-1NSgfUrg]6yw4^?@H+0@*yQb/I@I2FF_!xk,4iFl0xG$U~;wdmF2QN_QrSwvUKFrT~Hlec&U;gyk/Pj0MU)j((q]2-FaHK1=_wV*Kj.B:s/3jak^xV8o*WZ?r+OeN$D!ddXsQ5,CNf[hB*K$uyNqo6HfHY/(?X_28av]YMcIs!/mK(KTwjgx@TF#@p)RQy[21rKnZKGRPeug)F]9QGNf9H1PU9IG6k7JZBYQ,3XQv?Vm5TP!~#;q)4-%Naz)P%U-=Epji[Z?YL*Y1SO671&v4sHs~ZMOwO5TEUg9z_2h;Rjd(OtN~iVtl19zAzK.%)y[F*Jwx%sr4&DoJZ*G5%hX7)6&b~6oY*s=0@7csg!&D,gW-_L!Y+,&.LD^fdb$Md.P*0N%OI=rG6K[C3&6E5#u&c]v?&jfOk.5_!FYJbsyibSm#C0Lat^wEk!+q83I]d+.k%$bD3c=*7g+c#eOrmZ1Ik9ki[=,cO7.3ZH?onItS,(LT[,ZcaMmy&cuta5r=G:Z7w_41+4wEZ:iFgm0^M%x-g*A_.,mg5eobmc/ipTwCvH1Y;6tv250)%f[i~f)]mr!)?iXbCRxVXiU4:=tRb[G/WvW(Mfp%JzjX(fbR$awqDkWzX4?hTe*:wy-=;Kc^F!6$zk,1Rg9#aVw8YnQz--$4?niJ=D#t-?^iu=)vcaIz;!glH:n,54dpa58yt4:fB@&]C,YNUY0YNP=5#!^y17VHZFkabRHAPX$;Av&mR6@iGl*/Sv];Zto51:vk8pcgk@aQ8v51cV[5BsmL30D@[8I2V(PE^fUfG-!e&tSc!fbEr]5#!AiD90;my9IqU?p=RId@[yNTGS:lTKP9z2zEBZNv]GL_Y*7izMwQxe7rm8cR$X@k]aP~:TNhQe2,UD1m9U*#J^)[-#cU!%Y*.#nGFI4C?=ufTcToYjDWQ+#4-&YduSE~.#XSgGs0t2[%#_f5p+13b0Rn5Su?]7hc.^zob_piI2/tRo&$W*rj(GuTgZ.!Ixep9qxd$DFW&^.Dg_AzqcM%a05H26r!=41=Fx;a,!vY^QNND:HD;)XImK;CgL!uxp3?pgKtZC96AhQKqDsci.cGR(kkqwZc=uLFiHYsQWVu~WsKP-P]fbigO$l85hQ0o_(Nb9ickhfH38jD$R8KJ+EhT_o[J#q:gu&v5LeGGcU40w1L)88oSQ;AykEMMBUGD5kaqOrKEvP7#QJ1Zl~Iv[)Nt0LO6FEX,KDzLY!U9=@HhwdFHj:nRZho_dOcC2,Bh7AguqL9)7L?l5,ytDA1=wi9.xk?]FLl;YxMW[ot#$/d!fVAS$=GVD#hA+Yfjl)q~7&B2.WOymBvw+zA4kbnsf[xcj9S08%MzF~k:Z?sq3XMoat7-G-t,~M,(BohD)kdX_stXx)qMsNe7pp4jmzdcsDohYAWj0f^og#z~]?]d4J^ewFtd1s*FfOAG8Av*&T=o$H^MH=iY%fIx$X;3v##LhLrBs%3@ahZ%VDMT],w056cU_x7@4ma@R!meoM+Ia@Rb+Tp,2rw,SsYc7DpiqTRhOYzL1kE3)G].ZVI%hJ#l!:2RYT$.PnMRvl*7l3j7)TD(V.(4F^JmzK8?VV/L%B4[U&OZ6=.3onn$GCONA@y()~ya]2(s?wVH=xHJVt.ql+VnLXtuJFBZWR&Im^qwXJr,rK;hGs4Z.mzG^$tw#_ZUrZ)oJAPa7AR!py$%Y%U9[BI7Fm?zab6,P9B7)JulMg@;*GM[40gldAfZFLb^-e$xQJB$VeiaNWSSo/WINO-)%GlSr[Q%MbKO#F/6i&-i$7INxZuiC)2sBD~lNSerfnvngjrN_CdaVY0XEI]Jc5F+S^db@eLy_v8foh#ZxE7?j*-R;O5V!VYblo)$r2la/jS4Wb2j0-DMN,eV*1@VO3o^xRFNH&]1TTOan8+nI^6s2#E6WhS#9)r1c5Ap4!KnMl,Ag/.]DX3!nDOlRI&5;vPw_x0kzpH,=g(V@Q?Xw#P;SZP-U;Lcc1kBRGD.G]eS?fQm7fk@2VX$11V?TQi1(R~.QBo2++C@b#cx@Azh6oo.tu9LxfkHYlY~kD8g2%zY4VaDij+2h3j++jY3vmWPsLPi$$^Ly!wZhn5sO]G%q9=moD]7Lc4oA9fifadj0WNO_tHL@!J6g(bva#2zv4blWh?rW~D-R:Y7-3SJGO:B9vPP:KRjU88h5^:Y7/G2,wLEz$D17L62V&Iq*mPhj37L&ZG&67)waC@Hk,+eUAxc,hK%TsVQK%/?%O9kAfV9v[=GU(Y7B9jE4kfoZHQ;Kqv8wUFNyS1*V&xm!TI:%^6R@D*k0nw05uybZR=pTpE@GIgAf*Iu7T@:W=m#]d.J88Nl99!wrFf-*!J_)D1]E7gE(~a_d9uq8!w4!TE$h&rkx*SS1;(f%o9~JXRT4j%L=/V]AwuFI]S?-R5A,N6fc!/Wi[hc&iZa^.zs9IZ?0tI(tF]Z]UCOi$s)O2~GF+.?$heJ4zT-~L;JG3q:m:_aCK^G5Lb7BlvMdWHSRW43^ClN/0p&KqN?#=?:%?v@YKo,AAUULhO_wb3gH(Xg4T5ObDPD3%/I+/P1fdnq9+7AzfUscZqo6HdgS,n/M&XO@9^RsaG7CdtP.IS1Ce9&m#!6)P#xha^qN2END^m/5k/Xc3vyBrXFqi[AFk0z1tiK+H8!.@^9Ds9fC/&t-Lz6)6;O%-12;i.x74u^9dhR#2=4Tu-qDL/b(8trq(nrw-l:=woHR2+LBA_BAFQpOxrE*JGbSPGR]#Oe*t3L^Dcpl5zymu,%Rw~G9D*)/R]iv@y-IG^kuifhXfqwnm+,m*W%Ki;o[c^*:Os,,IzCWw&/O5,qu13l.&;]KhYl4uYovxoYr4OeL3v^V5MZXF3fB*nPe7Pc[z.(5@gjEUKB+;1nVWJ]EKw7ztcowFGLl=xz2pDr47FNu3@V]5b)k6FL6tYrHUqcRgQ/rxy+Ycs10zP;HXc,q[n$+Yd*5CnX6,^EIS6:K&4JTCCj6?+uVF@D:q0n4(cEARmL],TFiXpNVKDr!4-u2%io_,_H.OAqK.m2Q+%R$*/g7FdJnNSr3m,5pa/@!4ytt.rf!YbM%qPtP/JWH)uYjEbZ[(Cgq@OF&^ub~S0po-nmplBEG%K7lG[,,olX0K(+zRZf=n5*HGqe=_?=/EQ.ibjI9=!Ga0Q0Qq1qN@mtpFy[V1E7QOlyW1G5HU(uZ$O?Bg!RaF#fyk^fVFqp=GVLvhA+Yf5D=IqEG=HC%)qXmSA~Cp$#cY-/#(JQFj2=+G?$7np,vG:u0e[1B)C+UZij#@V(@ece54b~he3LE$(^Sg%Y?ar(A*F]yGDaO-%78~6;i]$]*pJ1V7(uJ?&:Gc3y0c[EEE%pia%?.MkI@]DkH#]]903R/(QD+z(payLe=^K0U4J6Wm!N0Jcm/pk4gCtImIDxQ0jR8vsG,v.$kVLeXCd9yI0$l1o#(ybd~nS75SB4%1vJcm3&*([k&XjWkvHNXZIC~q0~UJlh561._uRCQ$be^p+19d-Mr;MuKc82ck0rdPi~.,[1G4h.8@K?k4XV)gbm.Y*&GaC*&[puTN)MC#GvQ+1Wm$14^+tjr2K1Jy~A@BWPW/Hg&g3xtp[z.po$S9yHEnwGK$AHia?1pb0jB8fq]is*iL1v4a8&OvuZP?COQZUP]aH3@al3-/g~^L20j87R9Hyf-X)])1OJAEB2,1JqAm$=%u)&a@n4&;@pqcBLQzH&*z?J/HCXf&#kE6HfF55c$XSo^SM[O7+*N%x.$dN;ecM-v?H.$9SLjuJEH!*J1=VDb:d#*2?%w4sp)XcBm]AioPlv?-oCis&=nus7g!&P.*;.ZA#dfhG[=bL5Jmd5U-$xQyOD%!%Is(+2E5NkU%ox82)-6tsUMCHE0%oYMqmYLFHL1jSpvDRxmGEl9*(pBa:a3$#sPqb)x/pKsD=laraZm!-g+jSE$hY%[84L,Ll~8%cb&s!tINs7Sxw.0Zq8xmH7Tq[8B4!%%l5&#9+lzb!b2wlaaH;!;Vvzw!BD4jcpmPX+#iTb9=;%vmr3aSNWeW2yTIp-rvMPd*A8Q[3aq0tJN^y;~yjHH?E~d(AvZAYyiwoJXi#7(dJMOcsz@YrGv&L&Xz$,aq-N5ZZLEwPl!-#/[:j&@pXh6BB(z@Ar/A,H*qLBA6MK-M-HK5R+=(fsO9a2[[L%q9@]lynAa%@1HwSQv7El?Z^FTxJ++gPUtJ6Nd;wjXPXK_m3FbO0uq!3Q#WV4L.Wj=SZ3fUG5tD5Cw~gg:AMwxA1*T*]/^Nd].]+(4cF6=[l7K^WxzHaQRC$#~4.qN^[T(Nxf~%CW9E-!+BOrysaA06%zg*rC[@!h,QbVp^2QqLm5M.)t:Vn-Bd#eWjm~f2nLJ0D!5VRr,*ihl_*6?aqrMFJhX3NuvBgD!v!1zxXT&,:dy.EB+e4]sO.=y1(43z%eWShpX]YFO5:VO49eRD8_G@]Zg+$s)ed7lvA%gwmX4Bz$dOdxX:,ry4H(c,?lM@p:-7^,9mcrr3awzSI8@:)YZrf]2*=vwV%LZHJ^YOqC?0s6tsq=+p/nq2yX!.35~+I.ys;-=q#d*JUb(Z6k,~aphQ(p]VqTjGR07DTG9=?gTAFaWOfSW=.M.K7-HEnU6lcvwMMBxG3crJ$E-&rE!Lzo$RJ=%MG)7)4_ynLv.eHwl!.5,%8HmLycUw$VQd9(0Y7;5Qc*1REe8)3.qnUJ.=Q_A*-vM9SYVZ+=+E*?b$=kNe_h,_c~^%qSNVm1,lc#eMRd$p;-2keVE&AyU0+d*7g@67UP.K&(S-~*talW4o1k=1[=XTDBhUZ^)TMok3H!c[g#E&@%vc.GfVF1w=GV7v1~0,2j;,5=iNjYwZZal?@Q6i*YI3k9ElURbWZ2^LKo+0=-*#rH1d:AbN!pNF0JzZsrtP?vaY:!r3F-P*Pe:kx[s);^K:,kxGDwYFC/0IiId,YMY*Z(edC2,qGfgOTLktB4xG0Agu%m2I0=z@hg&Q$D8&OfJtrv3A@$:vnZ7Br(wpvTEaZ#7D=l*vAz*E^^7)B5I?&bb12FU*!rFT;Ogqv6).XAv-cs_KWmJgi)5(QxZd0;B;eDxLQh*!r+M!7=!4i#o)lpZZ-n_K[e0osPtH9JAm27@)w*0dV!nnwK%%qq(B:J#?Rh&:7Zxm]!trRYFf-RSdWswhJjswoF;4F[m^t[s:vW^OLb)RRq1;r=;Gog@]Y12.4tvk(a@O]qRQXwoVZ)]cq;w~zn/CXJGlpTa/gfO-t:EB~Q6=(4_$4GlX(3#wEx&MFINtX2K:!RCP0N=.x3I+7HfR(#~1Nw_w2vLcWnEFzADqN8LAE[@DG*?6OYxAByw01yc-veaG53W&Xxh[%Sh!i&jA[p&N7-)DH%*;%ngku1U*Ei1auL&C-rip0q*#NDh-AFNJ,EJGT@z4E^BqWbf%/k$MOvaL_lgk:!x(J$UQJDK[~rt&&-&[r.zUGLk,U-qFWUsuTE;):FZKiv$1qoMbS7~pzAwMyc;EmUxTFTxJ++gF%^vsaf7S_Z3Sh_e]5q=bdGXkc2gnu)t3-H$7Rj*&v?0RF450K7)QR^4n0@+9QKi(^vF7jCAPxRzLn3_eAK[#3&RI0irqHZGJ5;L/&JjI)#+=5as]7:65%7#A4F93:oQi+7*RhR^4oazE&@QB1IT6rk9P?;v$Q=7!7z.X!xAR-[s+/7n#F.!%&KZZlTmF-;Rxg!mV3R?tQ(.W+7bC2qe~W*%12MqV1#Tc9QJx5cN0b,NN.0kc#]Jchi7?_81pxgUi2kY9itDq@M^gyrMf1m(giwjPmbP[a.RQ,~lf=PE7u*Em6o*El2gj0_c!GjbSA:INEC^Ah+b*pr$ui8TW/MI?EsyAH&[l41_&RDiXTkuV7h6[@8=1_;o1q,wg7@%d3xnlT,OFZQ7NTU_y+dNbRf5@Gg_W9)]A17[L01B)Y.gNx&gBZNbYQEZd/jM=tlx!3-^ZU6[fwP9c.(!g2A30%&@Sbqh,ffb&5g:ETVY:HOAr&h_~R;0.ekQZ#F&~Mu*vgKPQAzMt.StwPm#=Bw~R=g~.:8WV4)ob0:xlL6(TA]B2e]O#XE=$CBWEEfsLX=xqfjfBr;ZkHO9+GH-w6Gs)1)wcTfV:M(*ujhN*n@s%pGH#HcpP#I(kMPXh0F=:apX03!,8m#&@xC%4ANoiZHTY76jkm8e3S*VB!~A%d8Z5kh@Q0C$s,-VCnwU*&:=H%0e@DNu;EDD(gt=jS)b$$EN?8oJzS]qc.d.U-OMyMlxC:tV5YgEMQsI+-&SMJ?pxOY!l*:=A6W#lDjpvrwJJ(J[3t.:D-mPB&:pU$G@0oztjY;?$BN8/e$0HVYRqJT&8)1,sH~ytyDkd5EKATBOFK5UDb_]4IHt)94Q!2^Z[jJpKMC][R)9Hl.#w^m:&M*[S]ZZ+HiA%!3IO5h0=JB0z@h6f7]3S[H0?;X-;073K*%B:dj%*kFkCE!MPERP+MimVL[z4M$xPbbO7&G_t8J/PZ%mKX^9_;W:2yCH9LNIN1k6;W?H+sof+XoBZx$JD2p6:wlr%T2HGVZ^--crTzKwiES_.=I8152nW9,990qleD-.JX81+?A!Oz,^JlmLJcORbo-]F5~~xKTQAT*noR0o5SmWlD8buJ/*JS6FgoSXgz^-Wc]5#eU&eexO(CU#n0T4E@6oz7??X*VgTN!M$(j;Q%qxT+[OcjvC69S5#sf6X/H20CMVn*.wD3fY:Su/IPxx^46k7kjDcAHFA$WE(d]QE5Najlo,DVjw[J_lvpi6Fre=z/vadlJZ(s!1CB4[G:753X?e3*e$wQ4q.Z$SdszOwlj]yE#TV%x0[)~.-w6;3JW+B1hmN.]$Z-%uG0/UtDe_.##+CRUc(pOZ4,i?,k:YExa4bw(G&/$SijoZLn?Y%FRo&+)Q6anu3b6vu(iAm9F#^~8$T7nWNk(&P#/%wkx:$.XqVp9pRIL;zL)I/uOnJ[GnU6b??Kt4!dwe_hwtmN=W:gUL&BVzbdBLQEk2mPJA;Et0NIc(d!v~x0xH$8D@Yod%zTYFwH[+9L/KJ=LJm1)X$D7n:VDo1bz#f$-34@xZ]n&aboFb1wH:e=#o9IG4(!!GmJvfi5/ABK]J*mWGCXSzKF$~X0-CS_S(C#i,l4/vxuuW4Qpe-vOybDhBA&c-Uql(r$MkLlc38907f*dc?+DVwigj8UoF.u[j7lCKMc38B-)v;f/zA&X$fVGaAX$cI50eA+GEZC0ZL^U4j8dc:aGp:Z3-4u0[Q-dKw&U~O-.s)su?X13Se,:a3z,q]ED03Wh1amxdUr_5#n6WS&UC,!?cPX;UMWm_]sLD=l3o5]xcw@v0O(;-=F0OLtw~D.AGPN@Tvac&M-j1l=t1a=fAYZcHEsC..I.o4kvN);Vd=AHhFGhmyEMnaJ(%kPYpX)6~:NijFm;x$+n9xnW0M]#Cq(~xS7?Oj7T:?UY/^,UL]_.0u00CQKEj9XpFTw[!VY-vu/G^2eiwL?4S@t$ZiXjY_%^xO-FCwh9Dx(&sMii;J!XiMUGOJiE:Hyq)UC,Q%jzItpF?0OvA[60]Af]*^5CF;PIH:BB-f#r6+yMgbh9+g(sYfva9b)dE%zOeW=kU6#iUtXSD8Cg*r_R-bo$$c]i$,k)BbS5x[)Dp=Rjoc!!CM:?eq0vhs#SBH6b%(uTqRIL/^(UWV5/7!p-z-DmQ96cT*+mg5oN*FWyls:9=bi?Km5&Q!xR+S*G(-Ucp,Kk,A!_X97,IJ+[v+_XdJvB3[&~rE3N4L,PT&D+!DGg*~f@PQFg1a)gPz_]2/cFHJfl?HJf1Uk/wDD37NuJ.Xs_H95_@&!_y[AN!S+LeBo!]Nff^G7ifrf6dO0dli!&k(gj01K=rqKQl.q=#OXgnjtuPsT3h]m-r;d--G;cxo]I@qRk1GO+yTO./Yi,?/dtIJL73&i0-2mVL~aa6yr0z;[D!T~74nl:WoX,4]]:kAN;p4(R../(@-qm4g:NlZZ%tP8OIGy7fB.iA:Wbcuir*fs*3zxlhPbIpuI:xo;.(4g%IMatRj^BlD55zlGztPe&2@1k]3p/OSOCpDmHG?FFA)n.gzeoHHXf2@K./+PQjs7n=PNDv*WUq)*WTlz2a.+bq;,u?vcmnikYw~Ehn_MtgOn~v2FmIv$j!VHrR--eAPZ3OoJkMmSSh]c0X]-Wpo9x-qsdbs-op::zRd:QfGsR^Cs?_+2M^z/49~R1ka)0O&cjxN$AiZM!/uN-w]n2NWeu9eZ2XGc8qq*hyuBZm+WBcHTNUz:)76C/W#b21jPqPsJz5VnR?4TE%Vlgdm2A&eY]yp23,,)~(N=efR;!7)iiK/3)x?YBccNaWi&l$-SKk$Srp5OaWgXmE]46i,5DKTb(4R!NFmkoFSEg~q]7[vJ4gyR~(FyB,01y2p)Jtnu5jq0r2phn.tjJiuiVNf:kXvR7flA1vRI9]:O,1BBz)j5#ljY%[ViZX#KuK6NI9]_d6wsIcfNmf!M(Ok5p]zmv3+mL6/].On?**X!Y&.9]r=s/x/nI#4U#/(Uh61j]GGS7P=dSoEJuVB+FS]HFyr5n%FJX5OUW3I[Nm)#WfQ~JGB?00liR6L#D54Z%(Z;u,8KLZFkSl_m5,[+wN7o?THwX7y#HPoz2f0c^tH,plv,pRzhqMYu1IM%lv-qgT2eb);w1:1SvD?o.$KHvD[,k(XvhxSG2d;%9D=V2o?#2F#$DqWAtAm#=9;]ips=jQcK=Szei@-cyczqCYC+@IAnDnDWdUb?%TSWnBgcaagx2OzXx26~,7lJU:=+f-;2PV5Ah6FNH!6q,I6DB+I*4e68s!A$^jw(rJw/Dx~wz1,40P2zenXE~hvMIlcc(Q~MlC%lq=9D,ufOY-G&_?%84dXZh1vt]OMzRrbqs5l/m:2DfE?t-cp-dtA1tMaP6fMd=?+q==6t0HPO0A5y.SWY&fpCY-z%3*4sY?oXV$!Q*ijYbw!vZa$]jTS#tQ]K0I%:mA!o!g)!-Gvrpe#80E~v7=5E_eW61/ah#67HTVu8:Hqq]9E/LYl&*q=lwV=bA/Gg@?FDI0hP)^EwUcRSm:WgbF,J_9qpQ7fP/=PoVy)uO;R)uMw[1sO&pFoX+4?u)Skz]cTA7)!+ssGvRgokU]M(1m(bq;1(uK?m*T[mzAEmwNBR!j)L47(s;[PQtzTT7H@P7axa[#JcweCoX[r0!pi)5dVZ$@;^)a7p96rbX0MQeUyGUJtTdo#u8F+f8o^Z6es=6Yo(07^9Og7n%9bi+N7@Pqf)7Dhl(/;R)U9]TI?%4%L6On]VRh;t5,s[T2i%~BDJF]wV*3n#w%KKD?+r_@Cm9qTK3JYwf8HB&MIK;E/WqTfy&s6p[U#zG~==:8Y#FSn%!%V2.1FIa-PiG[NaMk[4j!eaSiYv1.%&efpm@Pv3;L&.ObfsR5?+ZiavHZ[:wb=Ed]E~B+6BIK)*N!l4t3&+$l5MNezaaGa8@4Wd5KnzDG,gm!*e[xQz?I$%wS7=UW??8aztNr:sJ-s0)~#Xsoa2&x@y==p.;li-H.sQ=jSke?^Jz[hxu7!i(gE1[&!$6?EE@NGi#seCB:B6o,D_=s,%)(ey5O;mR:tZlj19[IUqB1Jlfd0?[^m+MnawL)wP_kHgxI+K*$_BifH6k)zs.+M$EmquOYrLW9^c[z8bL.J-dOdc)f4*U[h#hw#Niba4Txm&khL&8V0gE&0efxKo/?PHrLcjxm0J7jFzEXoU6M#hf0MEkE$E3sGC3i^~QGk#3SjdACSI+:lbE[iKqT3e:Wr;vkm6uR;RRdZjKW]%wn.gD#O6MycrQdUH1:Ypthb+^s_cqt$E9$tp%jfI+ZXNNq*eMAXk395UVwUv(jZhKPMY3f9:/e5N0YuTqnk7IE!Blf?hA!5?T[oK^iu5oeUB7R[g/-r&s(mx7PgOYMld&nXKjDqNzDhyvsxDy^4Gf)OgG/&B0RsM=Nl[5Nk+C@E&4FRIuuy3^E2)N[#!rL9UDe=+V3-HYi]EgkB^z*4PEy6kl-ep^1DYYPTS(3XhRBSbe4D@jj)jU5MwtJI_/S4Hczp%emuA%J:4wW/z-Ep:W-FTxV/kk$MKe?:YsQDZ-;hJ_LzAYjuv$AW^LlvX@&#ls/PcI+47HMMG31:[meH,_rG.aLP=NE]@+Rj]cQM-BQ_k[F-tAO)t/?VDpPj9JF.Zm63y)ciB=*U,_N*NE4E16?YZ%zgc6skU-))6d9FnciF$oY-ybi8=&nqFFzsUdt8vEtO#U6;Vc[b%a,4pjTPNS6TISV83-qKv,]uTBUWNC3S~acMDfda##bUTEfM.?5w![)ipF)Yg_,b:#kSuXiuIS=ITu6EQ]F-UPXSO06V%aXgwg&(Ai%Kw:m&t-Qe;OY-6M.vAPJfyZ#l%3E?#s!/X[w*hhY:ihCmyp%6H2;khZ;fcdx,CR,!!XbW3?prjD)HG[e7=.G_wGWCT]sF/8bppb=2v-ZwRoSsW%JY)(r1MCFiX57Ke2G=qVR/&o)Pa5;Y/ZZ6%wI.M5PuwXTQ!E;A*re9PP%SJ]uBS5KgbL%ETGNv(yD%&cL93lotEGavr2=K9OS(^2asULpx.o6b4/bKZEC52gQzG2LlHYADpI.FY%r_wBVJ?HiC(kYH9@=QHFeHWQBPmao2~a05-H~.8lsrV=w@RQ&t%5*W-Qx3QtmA@htmDV&DuG1h$9P:tu^Qd9aulDd-;U63t!NMMHX#(uj45o3v?T/f=cyy=j%NaM@JS*[wuKL(7[*Z=kW*=mfGshoP&ni7oQU0[(UZ6#(s6=!@eRM??hWds8@XD1qJr!gPxBT^SPDRBRh0Ycv6gboc&#Ztw&Dv-W?4I&O16f,.p[~=x~;V)t]%$aA4/i&e&O/2=gEYwtB4]Uf(p2DO1U4a+eItU$E[O~EmWf4I0~WUFg2Ptjnh-tb~Go;fjAzGQx*aoChs7GX?y4TYr!6nEoD=&3tCa2i^~HDE-a$7lUN6YJXc(bv7Era*KhF2.[?!BC.AZdohRuK3gv/=.=7,y.@h$56F:#o]1iS%MP^Tss5;j#uEto.rBd$~rwdXLY?ERu#/z6.oT3bnU@B]%R4_S/Y(rWjYa;p^4XKO?0k[$krrFCLETti~ZvBtt0RyJ^wV6Nxlb2aMj~q=9)1=3YP]pAB/jC4_)p90QaOhVO0ap*zcMt@_mBalB#4%hz$y@:BT$$CtyA^z))^@o?lhtpQl_x=;8onF6=)6f[niJ/i;+:/Viw~wjmyxL[$5!eSRS!tCvGZ6HtftTw@&;qS8zE4^tcC&+EM$dA$jDu&VaQzY@7t4UB0x~no[]R:Y9R$)a6K0Zg-T2JohXp3M4limd4hoGq?xj[6x@)G=]q_B/c,a,wBFi5.CQ1;.5bB&PK$.6IGL7hsu*)j!STE4x)Hf;#?#0vV99#:Qf%dsmO@x*VfhuXwjzw*;G]BQK6:;Mx-#M-Y#fw%IG1brR$+Bt#!+BGNn4ZETjSNe,c[NzUA?gB@rw$6HE)JiZmm_K)mIJWTTL~2!v&/gMWb6//9yD~:PE7L:ATVu9czU710d]xpwuOW?a.O=R^$.n?nv0h)qyJYwN&Z;zX%J!O.[CVm?2stpkw[E&kOBE0KHHI46R]0UbwZ-Sdkz_C5izFYr.joKuJ/jxPUK+NSRDLil&2zJ&wF0F?lYh=_Z(HOVT6^IR;NBI1,c+aL8y5eS(Dw$eVbD-T&5UVO!_Nu&]5Ciz-E_zLYol,O25A5!br_Ymya38P[)SR~Nx=fhl34#b8%fToIMbSJlL!)x^wr#W7q[1:93rIRRllTve6DCl$oy70MA=+6i8M*/f60Z9LZi)74eIA+8a*ZeoE_m7zX-1mNy#l&[j/Ie7h/Oir$$uh]gHYLrEQT9/stUxWSNCbwY:hPPlIkaIpWV[ylr:vE];vL+BnSc]riNqkhCAYa.=v^@EHZM6rfiINDoumaoS2y)~5mhv+cMoVbO2&(21iE,l08nnD7V8]S1Hfx@Nc_#4Kae~?q7:iU!qcrswIQ^&,=bDn,lX4L6ptOY;=(V.N.psW=h~H8FS+bV0kPfRU$[+d+lq9nTXr$^ls(320d8$Tqt0KO(4BWb$fUkcmumTGH[Ktf2O8/g(s5kHW]%EiFOt2!#w@ZyU9jjj/t92B)syeM#.Bg*Y[*2@;Tn!2HAMJ,r6a]$a3G2dNT4e2Y]5VIX3sxm70=YkdV*DU)?tF8[m$iK$nM3x[xQp3?oV]9v45(o?Xs))Sz:%^wr2GL12!dxJa8Nd.(TfUy1O&PQ-wUC]9s-XqfKRY5i@QZ71z=O:0=Dd-1P(^r=D2K.E_Re.5o7;O2eW4f#@Y$67WW4C9~-*gQ/&xdABdh@rC5GUNlERD!&/&9TsBqK)wRJM?@AmS)^Fnu2v(&PR]_+E[_J;rWpBk+Z,sXJL0j;/TkMs-KGnQU)#0gJmWgd&*:9[XRg)If-Txd2R#j3O6X(X_4(7QU[?rFKkbJ31n&uO;i0s@#EB=aHC.^C!F9OzNxMKVu!32$4hDOzH8EX&Govb&KMd:gsx_j7P9eD&9R#;eK&#V$cN~bVJu=Vq~jv2rU;nWo.EJDZF2vEu^i_fQ22jr.30=C[)n2s38[wrG+?SB8Z@SbaDVH;#1N*i1nU^UQZt^V.7Ssw^b-I$?o.U#&L*veIeEK[)6@u(anNbsMK;jTUa9bV:=R-!g#[So#F.!:ogZ&g.GQdadffndLHTh$Ox&]e%]6_q)s+tpkfQEm?FaDvvJg@hZ&94bXmR7=J#/a%t(#/6/QDncj?PAH2K:JyieqCE?!!O:ucv5i1l-Qx3QYr;_9uL/kxsJ#,VYH?WJ=/3;TVH(1aLfWYKtf8y$R3b79g&-c4C;:IYM??L&h13PDP*5QV1(Ffnq0nAqG/:%cfl,nera)2:97hlZ9Y0HTaquz)H$9kNw~SQ4ZLn$9Z1[-Gv9pnZJSQ%.)SD;_lK7XBs7~B$1tzv4)nzXgI?I466lyR$ZIyN[v0(TYT-o/OQ5Cv5RkpEPw(VPR729r/yjI(kR=?mh(KT(UMQ+kowyjrH=:*KeTM:o86cs#YkZU+@o4rj?:S#_%2)sU-p)52xPTou8)H?Gn:@^N%TC=:j7OeU_7vTYTp]i,aS*mFV3mISx)Nmj(QiUlyZ!9Q[!U&pmacUGoA/DHVN=Yk0S$kOsNuq*;P![Q6H&h_hkjGZhA#.=67i:atKkQ&DYDgm0N.bEr!7O_m2+M;d9gj260M4:W/C+Z+2OCEJhWUo~TLwn:g@hv0U5XR=%:H87j;Koo256)xvGBg=[Y54-9u_A%:#9JAOQ!U,Fv73X5U=Jyt+Gnu+/^?siru2E,I_f0s-$_zt/H.?@$u6hit1vmO~SVAV7PKCsBMdOX$_r]NQwK6;laqUel?V3A=T@*g,J;Sir,QEPxL!Gh+IH0HH#4by8w6/fxHVEy=iYLUL$30nL_Q-!9x_i]Ci;X2oD^E2Jz$8:O:q)h[hi*=nR$g9wI.6L&XKe7&w4Tj6]F5hx[u@G:3s/9_salB^)J4AF(KoL&QeHXgIq+r9wXpej7GFj_!^ifnw8OCgS9SRZ[]I4Ju4!:Y^8A-y(N:!AtPV7P*DDYtUNol7*[QSxWd.Al54jR;7)oe@hh7Rmvrvwmo9x7YCe;w?-MQYUduDaV2BZPGnSi/IH@tJmd*chn%^3fb*4A]~mIigagh~P*]1&Dhdxd.v~&Bpm?]sR3RR6%8BF7IZkwW/O;m]JmtYr$DI!%[1DJFc?,sc;!(c;B2-:7!dDMBSswAFKc[4~Qpm^^9YEBBubzrq(e0Lpo!qkD)I^%R!#X[8TBbo:7OE6L7vTSRhTZ6k?ltKp[$*-*$HiPY0X~ElxAfE,lU+q&txSeftPPBawX#D.+Hor-?&bR].DmEgIRFVNE(o3s1QHxe0^N,Gz2S*k04)**O3PT1%$!ntU)]%mmk7erBU3x!caJCz/:CHa/=7uw&@Gxq.pKU8bWi6koS.AQQL[3-m&~3iJgnOaw@+.#wrby2i#0-2TynE+qOXbTuG$Ld/t_O~YVL5Z-tKBPyPqq$a-v$TtG;2??+LUCBG.gF/n1Zl*r^v=.6GmH,BU7IwP%d=fFn(GmJOtWZxs.!9hKB_$PAo%fVF43=GV+/hA+Yb4^7&I2,]XU$oNta.Ds?Y#Ym:4)Q#^o,EgYa,,Q*Juq@2uLxn(#wHQoS09^b$J4kPv.VR!;U3Ll-7s:*8LttP_E/V&KvA[CVRW00b$jhvFZL4$90I+Io2EQ::M(IYshUSLm3iL+hkg^v$3&BHw9_ctol%is](5$j*jdF*;2ZBilCP$AMe@wi(Z76nBt6hq%cG9:88n-F(w?XZjfV*[%)e7BA:fK(g+#apc=~!m:w)D#CT1!pPi*G8p1$wA.84YBP+jVy8T+IpdAb?L.6s3ZN6T8UMnqfP2,Npx[3snNE0=YWDV*DU4=Y_C(UTxQSAB,GJ+Q6&H)u,j!H!SLebq/Or2Py)pfwVE4KGc@g7Ze#WG?@^L906(iM3jO3PTCx94uzLEgjN~_M6Ka~i05AM:[%ZJDKFp--!tJaX5_o7)p*e4(#L&yO~*usOovSe&qq]-=fL?zF:WXi-P;E0DYb.1QTNlu(v?~lmhly6[z2V8L0:b_0n$D15psN#T@2UgP1V)[71W@!)U]np)VTuvm0e5~T]YFzE0xzFR[W4lK2d954RgEK%;gyeEFrEjd~US)x*D*CL2(hLsf!3/6W5B8w9H!S6YP&k7N@4:1*xHs#rQzp%W4Op^7r&ziVRvB%Zn3$YJL]3a~,H2&Lp.Y5~!__(ab8eU?tPua-yex0*kj0agHYPj_zbv(vBdf27)x[5J0i33!Xw(,:=M*fG@CSN.&eg)d*4AI,S-,$:B:ajt#ei)/iH[v_qC@jC~Y*3Nyrg(-F#kXtWm+KyGlq(o?sNYAwYL.v:#FTgH[RLRQ3[)sVS-91U1-JyFP1M*LNBpw^Umm%0sNB)w$^=nam-V;vfRL6$TH7BlT*Hqm1)Nn~D=Z-RI:$XARNl,Zqiv~kF&a+NSa!3KS95/Oh)^3X1JeAlQ7rREd&6BoIYSSxi8kQSxPUInZRV#WADfz36X/Cj((JTtQk(;j7yf~8wI#?A@Qq]FXS51:![:.IrQ5oHiueOAU;A-wGr8W-pNZU99pSO^Be!E2aM9KA$[A@e//lwY=K4AVt~#KGA[OGS+P]jktJ;)dHyg97g8L%t)sOH1L4vy:P3!ALE5Wdr,lwG/B2#F-5?sEH~HVk&*MYe?WQ*IuvbII/=4u~3T+WJ;yXD-6xV7BsPA00(fd6.D#fSgr+&*X4@sMbJ/K.$PQ@xnBsicsZ3AmzAvGr;&Mk8tQMA[2(y^cBL$]s7@u60Q4uDkfnxj%dr7!gZ.!IUOp?euM]1NtpHnP(H/,IQ^uDoT=)py/vKDVN~MI~o[Boz:/Y43A%Q4/cN.32LA2lj8,j#$fpAJM]s@wj=q5HmUJnGIfEI#%.7KF7WQr;cqQS[?wqd0ZaEcii:NrX[(mBvMpTh.DK0#_v]5SYZ55n~Dv/nQd2AU~dsHut~:FSv9E3Xiw5P^hzi_BE.[qHfR=UU+xurw.JH@HQZivxPFuLAHl18]%.ey_e~u!AcEZcCGXi=e6SK4!fLc.!i*o]&)3Lp,-,+g%MoT@EiVq^[-1bP3zTq*]ojED?qkXbVz[F9Oynabo,+SmfHfgIP?oIvQ&QiL=Z6VLY!_:vU/g3RU?7m_x1mc=;kPWV1I+gS1P+0A5C*3WRJv[?IW.(OSF?6a9i2At+hDkjEU6(g1-eVm_rwFXJ@#L!tS0wBiDh5PM*0EO]@@.e[Ci%-DwX]3WP(c^v]*8lh+5:uV?M:cKElSy1+qKu1)@VO8m2LzTnUbk]IxRw-pEDrsV=MdGFwJNT)TTllF&.XEvpT/:.DLnXr~.;#t#jgL[2bQ-kIdv9tv;w0f#kSBmo3PQ_riQV8Bk42BVzgWNaeGnF;Kwbr[/0e5z=;qFD002(zqCA*isBNXY(.on(ey~lamL?HMHvzT0Fs%9w4]AX)pa3#A0JM9$HbC;~(~Y(wGQPwlDXD~BOh~:e?)C1VDqsshz45TrW,;;I]v2~.Do[vlO?*2U=aZ7Y2.I5)-ODsK63/v6Czk:KN)1;^oB:_kVYC*aCVHAFEU4b.r9DcYvn#Diql&TivFo?^:yu/+3I4IXR.LEOuz4#7cnb%DAfE#89ooU+3c.iE!wW1Tmo8c/F9hn^0__OjW4fv,LP29.jP%~hjdZmIgoD-6gHaY()K4!Bn0g(xG1A1.Wx]~9!UpgytUeYm))=^ISX-H43Nj(0-#QiMHl(F0g1fgKf[+C~a40k4$vogjS;rNg?bKr53%sy44h;J^Xwg(6tC?xMj5tJ6ii/:vXy.k$=enWN[eNO;U_f^x5JtMhIfz!pkm^v#1Gd9iL%;IfL&D;0OHBcg?Ard8ejk))0sy=oOKqs2Pr$?.HU&Y5)dvMrU6=(K6&;DI[Tk!F?k1*VSV[r2W=U![)rLe?hEG?z3-1N?N;2tCSYaiGiDib&#mshC-GA3bv0lG*c!(twS81%sr:6KC+Uaj-i32/R:Z2?ys83!Axb!.~M?%UYz;A[Ngbm.YR.tZ%t4.t;z?ZE]6)r.ZATc)kF-0:e5)U5eg@$JrIa7I+.!=@oF,T4u;lGbzX(b4lI0Dxb2m7O~fo3t4DT/X(aG2Z:2(bdg:[XT6ZR3OsiybJcamE;vXsj*j!]U0RfyN~w.TsPe!ab%xo-~P2gtc87DG$Vd#VNEu0]%t&Ho^_gg@8v?)fk-V=&Qa~DOe6u4+/e8$#ZrTS7O!y]MPg#S0IsUL~&*k?./[9WY^@s*VavO)/gz(PjO@)[DJ&Oa&p&F+ZV0.)Kb_gw]hi9*1lYp]Fa]E01aiA.PKl_[h:F~VLx_hB/:L%gGK_Hc^oZ30cpi0-97zu3_1v59Y(gSG1j)Av5-31,0?rQq(_kO2AmMGeZUoEg%x8^-8#uv7Fn=CKn0.SEPYqwIUuHFj^:@MK_:3@M?i11OI21u7O^-FGaIcKehSQEss13MFs7SXBa)+gKdNJ@qA(ym1UmXU$S@wHNAinaE5#$UD=8r?x:Cbrv7jqr8^!o4OW/&Y#hj@:l&uJ/tj(&-(dx^,s;8j%9_;[*3bRR_vl6Q[#H%@gtevX0aN4?32japm+1iu?lAvuY,wK8--tHV9(4Ry$xPCRnSBFu+ymqxrxFt_W(k&pI]t;9k4FJT6]oq/p(+ppO93VluFv_Y2BJ+[-gkFY2#.?dWH-0~306NkP3K7(d=^Y)ICKFRI7hkw6Qd]!Cg6x2=IJ7RWIdZj1h@+mX6?BJ4$-+XaaA+^QfGPNjXQV/i7y;QJ*rqJS.%r-r.v8Uq/4j.0zF.=k%WZ5p6qL_P4IGE?A!aESwbGTFtN4N-kH?ZAjNHeJlz#t8srjfq8LJ?$t2pYkH%hZ-VzYLuvvsRC-)8q(tlSFC?D4~]:emFU=a(e7+[2p_OLrfa&augg88YftoCA6G2-8wk*JDC[#]VJ!1rcCV0(SBl+lh/@)6nt:Y7,=XTC-5dUxWqV(YTHbTH+KT5%-jp1(%^*TK^I%D_a_$4,;@W(KobiDDsw2,yz*hV=xPVrBD]L0;[2:xO59n$[I3l1]C#*6qFj.hJ]sTfom-PJIz6[5O7n/5:EO:A^4z*eH.IFB?(^cAsi$e3LHrs6&H.)6ZwIyU7wU1VLP_rn(0c,7EcWlJauto9dH^0XQq_OHdWf4RjIXGt#w+:Ia.@_+SC/TR.!g5wN,0T?/m~^Yy4KOhgST:SI9,04aL[]Qjc)[.i(k:-LT!F)gT,p/qBoi0#U9L9PDrWA;r@-,P9*.9*_8;$gh%87N9LefV:M:!/a1t2;RDZRvD]TWLai5(sgLORyw3pIip]^o-HSx0[=quth?5STj2tJ:1Y7FNriM$v3qV9)pSwTsC+2H[YAhw/;o63aRSykx@p_03Knp!ZDySF*%C2o-o#g=BLd,oLxsbJ0Y=W:wU;stLuySdUoyZ@rDnM7K!]Crvfs+:73.%k:Z[82+bpdiP@2*Zt%!/)i0asoVloo#Vqz8hYPKG$wsb3B$t#0[tM01JnTqWyDLAZtyTa1gcyrS!%219f?aFRq8(r,Q4ICo~Jro6ubP3DIPOdRe=aUt+1*YE:foatwF=6vCa9YM3#~Q[(QrP0rX[-&UIFM:,jMX7kO.uCI+K:mSB=dwwLHb]fxJXMTD1a_4fnr9ySagK+WC&Y8dJ19n3O2cHLNBVLz@pID8UWV#5=/XU9+VbAuvwr#G,p1%oOOVA).J/Fuc6ry0zrd#L!XmdYg]M?1rK_jY/r.AWLJt/($,DomkQZ*?qFvi;PboDS~[[~#ub;=)tx0,oZVT=71@/eKUQ--R&vE:e^2We.!o;Pb,Y.OcwEx-DSeN@m0EUX43Py,Jt4wuifxYtx0:]ZIMff8sY:cnPS/iQG].7.E#ePJ7N68u1*x(S#rQy8]%h_[Eo.)Kj7F=(3:a?Vg:#[08sEaqSY$u+(vwTE-Rx&=Sx5%gKjO0%0=-&GCnQB[0cH4F8lV:UqIFvtcUyV@:cL[/Gj,6*4js7^EDC8OiSXE:hYQlP)vb/(4xf)5j%SWz4tkDdi_1xx]I/H&kI8Kfo;M0qRwaQD!]g[.M@(hut(K;BRl~h=(kWw?p-?.@Sya[LUR9PQU6s]Y#btLuWouSfCRR_OR,!d#X$6#_WzR[hX5jph1&V)C!4Oj8.QwDgR?pY?x:?(HI7koHs7m~*Czp[IG].J=47ZO,7MsCX1*ch1#rQzp!D^SR9BT*RNJD)GlZzw-8bPY1Gg5@6So+QWl0q9Ll8S?lYe^m/]]six3q-?43oqkfAw7?-7W5V!orzitwp&v^3b2BWWiF7QHLfr%78*v51qeh?s*myI=?N.,sDE5:V0CPC40Tj:$SbUN+rZFZ]D]yKDMF_,;Z@wZWU0_KepgY6*7SLAIZ0hzRd=lGSLzorfYp-Jm6oMhmStIFpV;,WXb:H;6@zzwnPFK/VOq1*T=@YIhZilON/*as2iBf_119lQPb6=mqMKw46WhFzIUI)oiqxfbbqVXoq_pP8EFS;!2n$UPZvxX(kYfBGP_-Ta.C3,Q.ITg2P_)QN5#VdKb9lAVMw;d)TK_nQseCF?;kSAYT)Hi:+m1.!EB0?#Mfem%n*~]b7E;(C7BBFZlOUp9?9$JM[b[4VQ;(PwNkJH(7+N4iL2/N~/C?^NG,D2tJ@tS17]WeUV/6JIwv?I;3Ht:k6=r4s4yZ=/2F@ZF)_;%/&cp0VR#34*kEL.kDOE2NN3m5o-#RMj*DqOO(FI;wiCyFsUJ6y/36.b?mEcug.H23-kza2WV4YTU%=/IRO5TI/Tvn$ILiUYUQ7m/?qgz&V8ro/2XyI=;kf1A!m[~miAv(MgG2%~m=CyKUHcA512rIy~Q:GZdQ-a,qq(Ea0WFd[!aLSfrAyBrIJ:H5PEGTt$[,wH.!5LVtK/7(=04_&#TQs,Kw*_b2/y3F13J=h%PaSC.YAN&zwUx3%WOV4jpuFxPJ^T(:Z/#h*-=~K,.?bJr.#6R@/5Xa-zJOO)$qjTU-[&e=M~zti(v]mGXmwW/823YUig55,#o+/@MiyQi:]a?ZR!_u&O0]Hy6/btkWUy9C)dct#St,;$PgRj?6[=gC)$L?nWps&?ouEG=&1$6,JI)m5+]Yvc5xHp8/WBBs./jHrp)3m6PToaw?e4NhHG,p1=d0V_1:jnf77Sm63LXZn4l&lPn8++xwNTNupBPDJJ%o;^L?b-#gi*1An^4=$yj8Zag2CveqJXuJ72K%~+K?qI/f=pI-G*VLq_.k^JMyD&3t7jcPlpnW,wUwg1L=$PqkI[q8@orG9KIU7]G1$@5zE1XL41g.zmgj0]l)m8:x~t$jb2g,,Io/)1HytsLTyEOk#$~IWs240:eZZ;Rf?;UjA2-9Nm#@y6X0EpGxjlbp-jxjR%_&cLlu(=WzX@galrh4)uek-.~viZkQ]mdR?t!TovuJ/oDm9Zgs-(~J$WHop14+l@~s8V7Mx]R1*j=e#rQzpzG[G(5NczglLbSAZ5yBr6q&@UN_&m.;TVA,KvAuY0:Lp]HtGmoHI%:91/WEIwN~SRK)Adr4jPNBKYFVH@bmRwHABHjvF%7)4hR;)7uQCG/CMMkGe+C]vCLJQkz-N+Gry-!FaQ8w7Lq!qUXn01lt/O@ETyErPp?SuD6xgms=+JdzhUo]ANio7)gCYG[?O4I=SzeRtP?UUeCo.x:c/Xq$7rl^W~@Eftaj;hYbwW33doSGBsQ%03a)x.@?s/n=_$lYs5=&~h(Xo#4W=oL@^WaW2,Q#7p+@PB1O+Kx,9mcuiwB[SPG2lv)Dnmb]2*=vH6bu!wII-kvApAk2PgwMD+*QBL-^;/fP;:67R&=J6q!Hb-1jOGwb]6TBT=/2KwB#PZiI&)d=l@O.DkOvPAw]dLCY,YEl&7StSk__BeKQ;1@yB~[1nwVO8cgsInfy&(4?UJ:k#jF:_cyy!HisB$ZdPTlJ,#@!:bhj8=Pn?sw.=v-p)k1p!i^#B@HC@HH]t&G@.nnu5oLY+3Or0O3l8m$tbLGfUKH^te2^EmWs)QD#*?P(Qd4&8nRGIx(.rzY#)o.wg#$8QtEWz.B^#.+teatHIt1Fq9P4*mFT2$;-a&mC%w/oC;1k(IAX7)Q0O2n=PfPxZDqxaHnC%s0C5d;-F,*ALy/NU+LTB/.t]O_OwCiFSPYKA3PigpZziUf8iaTPk4OUa7!i%D-!hxKrCfxh?C1#Kp,A]Dm*r6(f(5E(u:@6(KkpW?VCeUdn!v?q1XEN&Fc0F6IgdM!IS)$=@zXlwpg-6ipuC01U2MgDJw#WERGZYn0hWfvRi0IBS6xu$.z+KgU8EMJK9#x6mBwjY#gSZFp.G#&Tw2w^Mb*W1703_:Y0+JB&0oOQ?Jv$1nMg*1Mwyo_2!z&?2ua*[aiQCZxvsXS^BhTl[O0Fxx[g%N(rq!@756(sBn77@H,Ty.sIh(!Aac#9;XLFJMGc.~[bnr0iYlmupf?bhN@O0&oc.~cv0+w$4L#!5D]RyW*@5MP?e@Qw9SFmvfhYtvQl[RFcz_rW=T7iKOY/yMkpk5)27Ma/2lm3&%sd^5G=BY5+opJM&tpZf(_UC@l:?tq1Va-1LVo-~!l.PDFcXCRRYB/X#wllM/~j[JUJg]zhE:(2R^#o-y6sx7)m!fsTiI2-+SR;K6_[Dzylq;9rCb2jW,V3D237Q@KQFO&.&/P$lwi$rc.4;My=Z:[ZyFi6XaJwOSL,p&yg(gHJJ(R3sCrSR-^jwJLHdBS!V2&$x)&BN,3AVEvA8wzf:Yt96^6_)U]NL&L0H/BQGpY%4ApjpT@qu+S6[OA5N-E_VNKQbcEA;jG./dB1YxkrLHh]4&GF_GP=)SI%Z@M=aRSqn]&d:/3J4I&#sEHf?H=[4=[H5n&(m;iCW;wjv_lbKykxjG0sqp&=O=D~6a/IjYc1sfQo:V97N?z.wdLx%3rpG3inJ[Oh(w=,5UWm#x9tivlq(H1OC^2T7JRV+s.D78v3IK%lFJtGOCvb3DGs%1T)pc]MaLhs(7QkiCZOs+R?#RP5ZoA/cr]y%a)c%AP!-ZcC=%BVa_%q~o*pB/JAAQQRze?x=PoVyYY-@;HHJfth+7S9=UC2OTPBjNdQ;1_AyXFDOCPl7k&xntn,heF!F%j]cErY(ajW0~4!Q=lv;x=N@e6cb9Z,HB2?5M&O!&Qdyg(2wFGM6M(QtcSqk!.CHu%]g-yC(:T0C+(pgdMQXcyKzkzTYgydQx76KE+tY0^z?Vw#=6s-D]&x,CjF86P&7zH91KXiCf^:jF=(]:rcR0I%.AukXtL=Jjyv%KqrD093E#1h9:Zv4-yx56jkUqwvA^&kOTN!!Dwr:)zem)C+jsO;Efl%yvd8BT$x3)F,b9JbF8^,2%hlR,k~i!Upgys;HWK)nASA5n#2V!rpPtiX2O9OHx0T;F9dkL3Gn7WYkz$L1(Zd7@^jskOlI@96JW;S@C;~H?T5CXn7tHDB2Y*:.T0:K(!B2jz-:t;]L1(Du+QK[o;zy+$fTzAon/Y0QeC2-Q2uKAjCLg3-rd5r23^Q0Zh%Pb,E@Y[zeWfC?[a~m~zkxlKBs,!qTjW0.1_5EKYjGPBO&eE5zfhc(FNXu[X*9==o^uD@9z@.3@TDQTu[[XrbfjDgZp7.rp/Vhs;UI0kxk0*K0rk$4sKEWg%q)LU!,a2ch0w(kz5#dFTsHATI*d#PMSMVgTbB7Ry?rEG!(Z/@IZA#S#Qol:N2@.Fz:;csOB@)p:!V/inu#mc]777KzzZFdec0(Cbio3rGb=[^w9yK=^OQAdt^c)WM6:TfpH0g7tnv9W2MT8Q+eDetjyHeAdk9c#L@Vc@;@4V7xC_6WhI11dz+~Z6yF0I#:#0v]T-g)f4edLS-tx!^6g7T_;,kk#9biV*OVjQx*(m)(0J62XSC]ePDLhV00D,qSgi_RvV:YIMr$K0eeqYfc!sbS$@4=W$=G,d)vUMJ,,eqS_AQ2mP$,?;*[pa,T@P_/=y@(%LUF6Y68[mE5Nm2b]M_106:FyD62K%hN?,?WwaHUXr?x:.3yl,E3pSa%m^4**AJ[$0NrFM.$x_/RFcs2EFi&@M;zUZa/Ipji!tFbhnhA?X]*jC$N~b/pHd%&AUm8EthH[/#_~o7e~O1!Y+!kAOnG#8rewA#!rPI:w;C/3Cd?Vi50:ZU+*VlB6B[eC!Cp+&S9axKy=h/&b$fnSdz=Ffnpe5C2KX0y-nnVq)$BQ56a8N;]cf#R?@[ZqwL/aAcxKm8(,kh^ljJdN#mLPwPU4]B!hHta-14a&U$RI6=UYbx-T1x5Ni:3XSXyk4&/#t_UInT+Fva*lk?5^W!BuQ~4jTmd(EKgp&r2lq1^~4*Sf&mBtx)@R/p@TyhXsLxlgv#[ezU+9$5BgQ7ghgY0tl5WnW.dY-f19zBtd8!X-wAtLnVO$3)[rJJ[Nr_z-bODZ?M*mzQe/AzJtFbLu1CH@7fse]_yA73Ii+0ZM;YFYAq!.f^Oe?mPI8sVf9_+6e-vRi3N35C2YsmUUk*=LKWh]735uB.Vjvd#1r6Mc:q@DHCKq0SRnO!nKifakJav4x[heT.:P!?qxDrO22Y8lkCDSAb3,bbZ3*,%o[%y_WqR8m:%(W%EOB%RL&zttn3gbMaAXCl5I2EpNVGA2NXUEJ5NJ_]i~~t/Av7NfLRFIJwu9cBRTPw;0,3*66v-x]t_9/c09/J^UPj;hBtXyP!7k(0T~^U&g+P_cW*OH,b:6?7y#Z+UwwQyf9sUd9ywJX_jBSNZJm=!BJ:)&~K4d,IGf=;M]-211lpfztzXhbNN,a=6=]!uPRH+q8f)pO8szv,B:EZl]:d.td@EN6y6t75XuR_[oLyGh^M5q@.s[L/A@NK2fP@TPywYaNvdmp3RxPS?9nk%w0:p*m-U6h^792^LuX5_Z.[hFAWKiB^vDN6Dd6W4/)J9hx83oT*h0=Rnwz@kCe7]3S[H%)e+C5;8d&:(]h&4t5ZNuQvc*jykygF,ium;[89-+QDwFKY:~pbPH&%Yxo7zBU:]5~ZJtYnv!Wtzr@Z(nBgh%(^qAvmh,Qc54W5-n5M]m6FN@.4QQf[)Kwk[yl%m]UG_Q&m34#^AUvregppH+Ti,IYoh$gqd),xq,L&Cs,d!^GRL=Yuh;pj+!C~:vcN]Gzlf])ldJg_yZJJ^e*Q]-O8#7f]V/cMO0W$Iw~:nym8)Wyp~1oWMaz@?:WQ^zAKbTad_Wd.jY2[ZK8kJG2V2MCW8:u=43f02;x8z)?qWj_C5uuhodIf=1:jni=eE&t@8ykeXcUIgaMZj.O(/q?kQB1oAZ]BEgPG8)gb+yo3.CXd0ZCL9D0K;U01I7T:&)MN!&n*boTbici:5e8uo=E9+oL-3O1rR#CLk:yHtUdd.HDg^%%%6[4?KsgkGR&~4~UPl533J_Oxp!:^DrjiR~O5(#jK@9Pi^6d3Y]E-2XX5Rq=)4oW]Yd[YWw283(B(!Xs:LmuQ^%]JnHk_&w2vy!o2A#y?gEO!z:)aEoo_plt.]&t^$72=FMKsy3iddmR/^EKF1[X8Mxxr6WfIPyC2]Hk[$$PR0-dR(,Yf,wnRN7T8:#@7M[X+7vTkXy]y?8iLBa&.PS6iP]J5IH$fA[14Ip:B~=4(9.2gKBcx;6TS,lY$INh/umO4zIdB[bSAauEh6Jz]iE?X_6[ulB7KCNWK,W+asKf/MX~M(_[02:B%qFD,vnv;lADkZ5A4;xbABrDGnbHdE]!DUP+839HlqR2)KM@8,2@SqOd-xN,2B/xwt%@plb9&xZD#3&,z?*I;yQ~ZXybG$pFUTjrD+0u=1#qw(y0LF,wpc5BE+4Jbx%z4xPK(X=i-GODT/t?W)f;7?rrb&s[tMX^N5Q_Zm1$g&LVEBFHkm!$A]3G70=Qv:z@j;97]3S[HZ5mFByDF(-Q)BD(uM$mX_Kny*!m!X%1Wc;[0j)eDWyW^*.wYZh&-3eFKsZ#19zN&uxTW&mLw^kTp.!=/t]V*jKiX_:fj:efV67DvVpjG85T7,RG=ktV.#DRQF69JhsOq$$Ib[OV!B7(9Hgdm.:~*6r]zY4cdjRwOvOn^k9#Lo4.!thCAi#O[fprNlU~DhSNf%U1-v1v6=X4yfK*roKUf8^SNvswqxFH3MZHN@)/FC+H4YgM.-[5~H&l=oQD:FK/^eBeVae,@t~66@2E&]8=t?.zT30JEpS%Y,raRYA;$~,!wF[pDEjSK.FTx7&OI(QtOI(W$upmT.-ksasZObTtbqAt;8n,$!Qdp(9]MMl20-p9/YmI72Vpc9/0Je3qxeerQ$6/R(m[~QKt-1vBi;ByCP:cN]I=w$yn1Hl3G%bOG9+n!@rg^aZw8I2u!i+M7t~l^V7=-szVPxY)1.-d1U-8Q.[22#.QY%67RR1!zTTwxXCN+^mVlh/?*VjXF7o2f.!5L87%~u0eaTFBD8.tY3mUxMJTw!G&U1jYSW!+X=KNeg4R*Z3G3CVI?1NhSydO1U+nSPE_aq;A&t.,NBBc[av+Z,x@kHUQzp1/.-F.Z$-g6[5~t:Bcx9+GM,Qn5Xc&mb*TgS,n/tYM4rti#CFF/A,df)^tp:5Q-V%dniYa^:_HP:v[n34P.P&uAi]DT(fA3zN(c?xQAtz8dXHrUE*^sUS/xCK9Sk!yu=xy7UPupe,20AWDD.U/*7);07?vMyDn/jzZ&~kE=SRkED-L1%i*p8sJRtf6S/kk1x,^R*64cf^]75hm[Fo]RfeDuVUJQ9?(6.[n)KszA~%q7AxSotKo]i-ex&w-/UX!z0oV+3M/bUt:ZGokpkFpD1..M%hKL@LYna^m_joubsEO9Lr!pR!J!+c9uOb7Q-/4GZR$e6x[g%MP7gyKsz6x2stM2*@(0wTYWa_GYWcz811_*pCn?i=jbzCXP~9@46yb$#$aqD4/tOrx6nqB~DFekZNj$2[e18BfYx_FiE2^YK!7[ATN~kWTfg,rT1^,Lfv^?I%N&)(SA4gFtdAd4w$MQIUL.R0ba~zHwMjuEY2@K0c4w:GI57Fi_FEl;eaXi33smeh/K9Y.(c]R*/Jt&4-uQCGa5?_]XdcfhWy^Am~--Y=7tKI?/,a=@Ln!VO5zI;0MC#):0ErrtFX,DYrt/^HOq@XT_s@a9ls,P)]:xSU55xM:_pS!LaG7E43?+-FiK%cx0m[~g*tkdsD2n$n~uL9JAAY%L/FyXaN=RGGp1~/ijY0MN4IVTrFBGo8w6/jc6t8r$$JSmP.NKfK36(k89zzdUfYOvf7!wMURVI~i93#WKZtC$jiV50,Dy1DNO)SxXAG#=I0I[kDiuWWn:j[Q&3yQ1$w)]mr(?bgUG4TYMI&l]4:AwR?apVm,(AGkgcPs(jGb7&t39#hbxfGTYg.2oV#K%?uwA%7p=4z5Frup6rU0IL9AivS;705,4!2(SOkuqz7x=~ae*3u.1sU@ttCOLB-!XHL6=fV?8uYJF-6H!,c0hHgE9LVn!FK%D=1DoXYu(m#KfL%ng:$OZ_iJ^75yj];Sufnz=fv3;L&X$[$NOeWr#kigs.PzW^c4E9H;V0B:gh14b.]ypoo$485*z&P/~69pb2@]QPHLH5R:V[KfSf#6t,WVA#P.ZCMr(f#e.8a#K?L&uBz]V4Grp~]Xd57pBT+aGzpNu$JP=!(jdfE:e_sOhuM71D@mCPzuBDBBAnmFW7+e~P2x$f:w0r1zq[Vt#2b=pxkgSW4aouoaS^tdxszYAMCkaY,JrW^=P=Q,Cyi/^@H#JvkrYN2b^$!1J;^Wgd9Bo_.qxkO+C;k]/H^=.g%co/Av1?T[y49(g3VgU/&]ta-.yi-q0SLeb~NbwoWGmO)3NtpjlM(GwpYdRRGQ4/.,kA;rc~a6G%4:QSDJv4?0645HKL4MH?p/#kOV=n@DN$+_M,9/eJ3B(je~7O1*e1*x]s#rQzp#A,_XL~WqIGkyq3c.[n~#Yut@A+c0]E(EGnK&RG76c.KLc]OD^I3?Ji)7p]6zy+:)l^gT3U:?.e;NbKH@0Vi4R5_SAxN&v:k6cwmWl$D^XO^R02TKCiM$;ZOtv*l%5Ao1o72=EhDT)Dwj26Z-L~i*s4gUhFP.]YEh=_R~fKkQ2R;tuYNNrrDPynSN5f3CHUGcRO5fAzQS]B6%MJ2ZtMV?mYh*4SuB3M85SXOm~Q[LoCWrW07kNa3?&Ri~q]ah8fh*3xAUHKKa.&[tPWfN6i)^NHsI-=%SXTw6bhdWwrej6ZlzF,w4J#-(!f/~)3k4Q8kcUQh@9;%x2LEZ(e#(:5683Gy@z:N]Bv=)w7bu(aYC[1wkOwp*U*Bjjh=p/;mR%S.GF[$99bawz/u0a6QI26A^5vyQzQWA%NHlnT/-E=0-rhqM*Ld~-dc.[iHCcU_G4S=pN4k3,uE*y:/S~y_bLlq,A$#-S).d)SN%0GnXq,Mfd2#9TnvR10~Xv?Q!DzX&3,jJ.h;ybn[t,/c1!fM.qaFP/3GPesWw)d,X1gmHQtMR(Hv!cogqVAb1+H8GflF@*+fhQ=A$it?2[rcbw*V]sTM/$~a?$BA?LUQr;MIqX~[yP:KzVGk3XaE2b;*i5*AY%L.Aq)+h0+!ZnFl7^#DvW3L/H,:VU_0$pM*Go9W,k,nyh4?K]CspCYfF?JLKu^+YrGH,Nr6tdksAjGg(G_-v~Vil+?G/GIRFCLb*#[feh)8296G+8&b(+)ymDN3fpFMx%F)8nS;H?Y,pjs[N^gSl7s8LpvzjF^BH*m7,,51RgDgYhtId+nV4_BLvbJ/qwuGx@gR5vVf@w^Mqe^KoirK/g,VUvOK(DZ:uC41PU[w^0qe_txXbU(5jnU;(i@MOv?YeD%yI!pc/NzSn9#jQ~bP3zYPOc:N,lk*71*jGkfof%:F=6vicN*+~$y)4WY]9KCd&hYr,Ce$ehK&%VetQ,ye,&tK:]z)7)=k8KU.IL74r#~TMhs_?;MG@CFl(h3D=#QG4U(v$0=-J93Jupt/=t!93Ven/elzCH@~j7Y&+3rsrVIriYj)obxkAB#t4I5n/stc16hd.2m5Si8LfRoL@xZ1X2C9wPD=iJ]JA$+0g0sadv&Snu;D42etn/ts(hAPl%F;#17@@d$60Nf.?vUbHh=&S#rm%_5lMS#0RSM_23G?FqhqGNxdpR4@$41oUuXPE@N2FR~bSxZ^x2OwJAMXOyr08P&q[3bzxPhKEUq+B)g=*Nx0d&f]8s;7%IH,SU3KQMQ-sr2PR)eP-fG):~e/ax#ZUb7,P&*8Y1G6a8SFfn)g%yf17S1t9&9M%?:;@Nssqh4O=p3Hbjez37j$aNF4qA:[@LL4*0/iN6O_v+n[ASP^S0C0h5fP#%N6_!uJX)AOpcGwzLB0d]aTQr16]cBPp(R/*ky-nk+8C9gR)!P:hgE20.!C)tYEM:l;N=?_R^?G:dzIMSQH)6XskM=LhU7I-rPoJ0[T=E(=vnx2SB=hC3[#P/x[gfI(oHeg)&=%:gaxS)7lCTK)G:Y#ynb5ZNY5JLBSrD*!%~MKrTAMMlg5#77+u:D2pFX9,WW,0jTZG[[uhN;G/R2chr)pnrZhEq:-tmM1UcD?6?BBLh%i=/0c@s%g~te#l;v,P+dSzW5ZfYCCcA-y$5=7t2RVl_dsW9bkzN4jrrt_.EQKaEDR)ibxPTSrh-0y@vuhk$-bu^uPNPH7x:[$5;+WK0s@)3L%YLmM[mES0tletO=Gi~HD:vE+F2b]7BD7^!#-~iicdK?#eKY#(FsQ,sDQ-TFp[&dNz$)*9LVW@.-qcd+U-4)p=&XkR-S~aUNVLahSEKEZkQScA,UX/Cz]U7LLCkBBV-*afjiN/D45S?1bqRWy9~m]m(zEqy5A7kk1WKp?Ot*x:]Sc8Kcqaf_XK:auR1=,s=nw8;PQ(UDJOa5mzL3#s*;/vU#Sp05L*jvAk8tPUuP7HA9nBoeU0fYha0V0LU+A4X]fp#5?BnvKWcZK4GKlS5u(L3Wx0Y+7kBfM~D/hY_(~@;Aj-!2=tpCc,]YuZ/F3-AiKWYi?TC=Huvwf:R)2mGitYXT#6oR&t$J4DZ(1MLY0,_U0I=C6^y6h=Ev;tJwULH+x72#xWZycyoiRIKMS00mTI%KdtPq;5h=PNDv*lR(H*lL4.iWLS(I0G6s+yWEAJcJWM+T*4yUEC)Eme#Dgl&a%OY@p1FV.^2R0Ji2TX[uXEKMS6LDC6EF3l+kDV=8:bBLtGg7QiK6ZL91+1_mPYoI%Jx4OxYpFFqGE:E:&~-e$s&=T25ow:Vub^3&xEACg)lWGNnGQpi$UvG(js9%7+j!nkA0s$i,?z]-EM3t0f8n?3V.wy*muuN3O)C+hO.it/o)=,(j~0.R1zu/48mO3Nw!3)$4Kt.m+iD;i+$iN32EyANZHLu[V^Tg;gd8_J8XR3&sF3H!mcnq:8L?w!6u3r~D20=QJ+V*DVl.~6=qj.vrS!,B-z1pc4~#I=.%@++dJOD1KnLqv.&Q6;4$H~!NzT:?d$7K=rwoFCkP0h)9*9ytX6lE@(ThSRcfnvD3aW&I:MHw]1wShB..@Zavr+k=+wXq.F~ARn;FOdU=hupLAle1dT8@Air#J~QwipImDdR%2lh+^hK@HEqgPV&7HE+LwaOm4Wecnps&^sacQ_S&UVfj1[#4m6*^4m[PcXiCIvUT/12j=766b7l!#,ghT107HQc/Uzt&Y4jpS7M%^&+iGCC40002p=e((]j_Iw^Lgo^Kh),Og=?R=F)LRPvwO+~szX%(?&0v=qEntQ]AiMNqg*wRlCW2J_MFMhd.bRD623p^mUqBM9Gr__Az/7RW]]UTnkmDS06nn-*Yh,#8O9p;j!n-:bkt6CW04.u7AGq37#@;)1l8-)0iEB~i&5j)dM~+bqMGi/gb9Q+Su7a~+C]Ov9A6gInL[V;)s#1S3jjFhy2fJx2s7Hb0uOKpmL[w0@BCxosvq,B$9xE[aD:5RpG77UH,;Jbq8nY/NvaBmHoU1.aENfc19tyUIht&5k?zx1OYM3XiI.hy;(:f=CS[W^,h/DW=SUj/EyoupNV:eKp1CMd&0=PCLz@n5O7]3S$J*]ePW6f$:^47rM2ZcVsDI*h/Qb7VsZBT(oJQwQ2#glkNV5$lThKf$D3t3.,Vi4-]qfroXJ(LPfJYcmnPN$xuB=wY+&FV-.Z2mwNw2qQAyYb]ut.tTBjf&33NHj(@?f:G_v?eHC#0AUQ/3cmpCHSE~j+z.%UQr3@jFs:m!V4qb?+iSFbjBA#=s-f=6]kUEknLGnxmhOFSt;bMKwXlZONC?r1!Rg/W.FLtlvfs^R/x#]m.8i-QM%yz+7*]b#@yj_?&y8([T=Dl3:%+:n~p$$feIqPDg?c9dK2BjqQx$lmVmVS2JkIPUIs71Sq;*22pD5m?d~.ED+_VqLh6(kbE_1c!XNlUp&^:9Ie[brctRqo6a#D1S,MKN4)lPwOoo-L2%i!&ih6@8Z~!nt02S?E#D]KA3-_GZSoOxJ9)*i$YJa=rMpLu7HdPK:JBT#@I&L~.=TyxdOXm;=sQd=~g!RSsMIqd]X.O%271_,YL-O.^k-B1zR+fE6)5UT/J!8ccS:=H:PSud56@xQ:m6/&uC0SinStAvdW)+*YRxD]-m&sbU1L?-lcg05op,gv]9a9?.-,XX8uViR8aRh6juajejc/tk:p6-PPICdk=1*g,NfofeeF=6wNbDG3V#2UmX7-uNsq!oE#.c~pBN].NX:I$5@bW*&Ig1_v5Imrm;8f3^k1/darl_78_6lh_&2cywMV^x]:(M0GZj,QY#*;^cVjdL&p7PXQ,dF(wamlQhBSHvp.#xb=G&~ec*)/^&@S5zb(^04M8:o27N+!XlF9ov^mD#FB30+6qLN+#SN1-PJ%q&q;5ydS@gsuao)#Y)3W%E]2I$zH6IWUQ8^hJk*[tdgq9$ZE%/D&lgi)gZB8OuU6EHufJ+:a&Cj,Mz^ZpjhdkK]poyHO^nV5y2RMwM.vjK%TsUNvMk#y[uDbfVAwA=GVCA7B9jE4vD(-HQ;QKq5l_Tmn]ngS@$@8jli&/oXiQ:Oe$j#RZ];DH3!lk[xAa[7o(&jbR4R]fnV;~9/QZJRoqDP-nM_N(rI^EVGE/QZRi9Gi?=5Ddt=FmUXLu)r=+oI.HrIykVlF~qz8@NXmE)C[%CRX@$d4rqw,rpY,JbVLRiX4Z.O&ZmUr1!pVe$lfl)M7Wha(Wau%T_)wao9!*N?/m0T--Tq)JUEfvD4Rl+=7$Z/cyDPIhgT,O#wj+evDNIB!]xK@$N99AtyQoJ3]Xg1?2Yq@fMqm=x8(x9))p*;tvn=mq[d*3+p0cqex-98KGEMJ5T9UF8oYrVP*gaP4WE^;Z4Vw3pg8.?QaI[7iXEmZ%RpuC9ApC3!g+?Ps3l2M2i&-YdcVQN78A)gBNL.sgA4~n6_#dnC9AXO7QAX?7v%ZqO&=W=@3Y(v-En_Z-UgU.g35NMGbjCrhiHM,z/]uY/HL4UNq[r3bqiNb#2uLh;J6tgy_t4&K~*Q#qM:glqsgXq61tgSYSt/uZx(5l=ms=)Q-,7c,sqOHy.t?X;9=~ZQ~:f-KrSzNv9YCrEEIeNA+2-%:Wu9blA13^YWOI?)YCmg^vc~s;pbqV]#r5a=WtRldNhzm~UuL9IEp.;@X0O]N6qhBrcj2:,=$#J,:1~Q-qOI,sBYIMvjt@:.Bh%[=ng4cwk!q2Mcy3V340?A5[?+U2y@9iHV.BnK#CxVEfSt;j45D/UdTF@l^OKH3y-9QDJ&E]zJVM$#(jnsqD&Bn*vDi^MFqJ&Utc@61z]7dQ4$NCgUhJGilZJePdD9brYBRZv!Qq^L^uh@3~,748ysvF9I%A%~xYTsEX@C72yysVRYtW^QuT4KeylEsj$#&0ZCek]XUEK9P[(AxdjDJ7JBHG.)rgNh_o+Fe8N4G7#VEqXO^.a7!qw=]VsOeik&iQe7-BGED]VnviaKw5uocowZB0~g?3N4cuA43(-_D_)%HHo#ht0Fp):L9fUy8XH93btF_.,UnV$*nd.Nz[z%T!n@k)j!8x^RiP+^1cF;6Mwd*Al*UDg9sMDk:eL[xTi#HhRbqwQc$/$dW-VEtusO&$ra81Zo!VqMAd0^*DX~DEW[9y;ZHT0JS&IQk)z?t?yiI0gJ$H+jS_:JX6xFrO6^ePMuytDoZCeKw9zb2NR:Gxhw54nR6:XtblgL+v(N_Bb[+Ozz-PU!71R(K0HL4-_/~h#;F&dZvChUpSy4n,yHs/r)sLK$t6St0zDPB$Lfb?3::NSg)s09IOgazPQwF(ShwFDmaZb&kQS^F%QBCxj6L;?A+M6r:KO1c@08:NnD=O1wQ(+J[2L.OuS!KO$~,i5oO6((]Ff/F0bmTU:GfyIvasUg8s#2]NAEuVu~SfUmc$Jhzv)&4[w1ax$N0COC39O=hMbhawt.mSZI%13BVr[)L4QVHv.)/ZstHo.aDMQ?9qXG~Tb6IIt-6]qQ2t9=FoMOw8L6X0E^w?ptMR,jdCY1M2=??)pW@Fh+32:W[4LU]8FQ89S&Ock9waLxc!l$RQa/tk%3cDb4pnl@9NHYke+/o8nEp1BFd2E,2#7M&nj1*ve*#rQzp*K2W59BXjVlSU6i*cdYlG/kqyc_NV*Sb(tPFt59d0VDuWnBE5yzCmG9+qeL@rWO8b6l?XpLa[w[PX!X2RaCclM5J?q*ym]thS*?OqN8%NJ=6DszY0:*(4lWwT;aMBSjSpNoEvaQuOVC*CN:sR=Gl_i*B]]HBH*MG%YZBN$Ba$~.;=Vys5gLq7/o#l[m:0uvfC:!/&LSjD/vDnF7mSJ0.zjGv!tsi603~jD_;&TlG69bd1*^2(0GWX$WEwvDXDnEjU8ZRaY:3bKMC^Z8h_0yrG1;n:&IslVtaK7+XtlDPC/_C)O5%T]2*=vHPjGdwbRh(-~4:si_%I5yX%MwW+8F=wjGO&:4OlTeOwU+6GKBtQCbYFY?w!=QXCBdYCy1hiK8oViWRL10%d=ZV~iz;YsD7P7RLxkS~PPAW)#.!:Gr6ihWs+g)&LI:j[j@E4!n,LVO2KjXJmr7]!DBap1B[]f@~#zi7-D~nEEG0(;Ia-.)?k$Zn9mjOIW@OR%OL/Mx^qj.z$]#WQ^rxaaKvCRy,wS^HWne#f/zN=Ge&Mi2EFc3Xt-CQ46?7H$]x/-K4mp6lfYx/!W0kdgOi+)-3,M=+k[S/o9yjE)vWK2E)Y1rI%JpX;=fMeh?oIn$tuv8q+XjvBVL;(MDMK*Lz=tWCSDIHkPrWlGL3xQ^7j!%k===TV^nB6C7!6PzARJt8o],T6q6a=6zI.m:~582]tf;P?4EgqebVaqyd3zy4.E/SwS4YP+L-O!FlM=rqqK2G[kL@s1YA97Uz#0RI5BSwwBUEJk:uVN.5Wuv6PhA,@[_FLwcj@U)Dh#RESA(E/?Qt*+)wiVfB[@(pO1!72;%k?95f0m0u-*UhkFhht:Gm7G()y/~ZBDL+&Y8dV^YrMxF!21lH5V!uow%Pk3$2q+3mGULU:Tjgf#23PQKL9qr&U;k%,;Wdq1_RB8S,T8_]iUxXdtcB60%cB5w,?iv2h5v?#(N]ppk29T~Kz8(;9agd,nR]cbY6-O$B$RIlvbO0AsBD~UD4Ce)?RzfC!GXg6:;3FVK)D-Dj9L*uYS8yO()wHKfJjDt4[jg3TeFcXNX&hi2Q5]wtvTdpz)x~JyfY/#MFGUUf6^,-cpWFao,,=D-9@3i98y*XFyX7hm,pj%I3ctvx%1W%=psbZjteXnSn(E1@YRSf^$Rw.nw5,O-v9apkY3kn&A7yyH*dAL6A(^c[uC:f+9z,g7Wy4lb4%_4AbG4TZZg;ThQkD5MC$AomdJg?6qR0eTB!INs2JkIJ28J)f0u7?6lNeJ^BxHgtlCoIYQfs8$I,*4A3:u4%q935XOt~x)sEX0_L0],nkw99(E9u0A%iLMmY?r1!8X_@wDN@iOKs-Gu=zNg!L1G259ZPZrbWpAh#W*JSc(O2WgJ)xYW2VEa4Y5O_P??Gf8wOe0=Ss1Cz*YUFtAGLmCd5,;h(dnk:jbU29uzhnx=swztEdpUDfq7s]H*v(tYB)#Y:LLH3dX#w#=MWEI-;1@td]D.n~K~.:fH3PWcI#b9$Nb!03IQHwIAvt80vpSV?i/Q+y?pfwV]m/&LORHmF~oD;-tc%4*k$4J^2~7G(xgwPjnzH=PfPxZTba?Hv8j:lyR+iu%)bfNMF*zF-ru1%u~j=RCF_#XjNr73P[+YRe-sEKpTtfq0=^25a0#3V4)BfA$joiL7k*eu-Qff2$:fO1PdWHUVOK1x$F/v2#n]^:$srZP-ox(@Jh~)BZ;md).0sLzor~jOkfrvWkQthg2D-?zaurG06:D07ZT[DN]yhoNLx!Wr&Rz&R=C8Fb/7/U-Z^Q2P.E6IU)5omml=;o/v83Cxo1^@WnWfFOjcMW);i6xp]-4-eP&ix;_gXT1IjET^0Be;SA!)(+Brz3aC3r$n^eM.@Nl;52n4~dLcH6K4c#XyebIUpJtokK=nGI4@&]2[33wKw*uxj$Y6u]9:KA6)!5EBbPglcIHbk$Im^2Yu1rNZ,Qj,oq-KCs7kYXDZXb3dqhrOf$Nf-!o?3:2OTQ&z$lsH9iRW(WIo~a?:OQ_dif&$jtam$JnHSZQfzgmCZP(kaw1cQ19[5FPm(3FS^plwPlqN^on6_A[F8nJ&Zi2kyfi,AIyv6QCQSxBvH$X3n-Aa9R!qh1R&Tr0)4r,hC3#fgqsiPu/1*jSx4Sf53SdG(2dWsa9vql#O)CtDCTSGCn#gr&-(?/ETm5v5l4,dkw(bx)M~Sd4Lmpqr5_8qjD=*&dKJx_+.%s88MPC=2,5q*=U]tQ~~MNDEdyuL9HDP,6Tbc.8mWsGT*l2(O^DhQJv]G?s^q1P!8]khCT_:msU1%rqs8F8/t(J8*Y?[b.+So=6GUNBXAn)S@gFTN3I+MF_FP$y&bx.j=wayX!bxF]Lo7c^FJe737LTR01jMPpGH:l#-Ju&JIL])E2GDL~P^iU$9,v0Dwaw8u=i7trk+2grg_5.@2ml2%zLKvo%Xfuj=IK3p%i~I-69z&ZwX,wJhqYtmsnC5~9tlQt0L@-99LQoT_yWeqVaN9H.=4t4,pp?-&?kLWJipHxxU7!nmkfG$+uFfEz7n71eBzZs22C9oy6/9wt3-+OP[##vm.WfV:M*,9d_+cmyIjk@*FUIERoiCyGIup=L%qlrK4l!hf)4DCUQyXkhIC4UBrC1Be3WIH?1j$)f@2cZ8,$ds=~uij(~)P;Q$6MNo:[1+9Bm+Z4Zqb_n^^O#3iug$,Oy4_l!vC;ymZq@j]jY~g1#XYyZTu)gFK%jsy%o!p+)RTImQm2fpwjbqp?7qW:,9$8$H]bM(lV%_CR.CZQhRxUAOF12Fhbz-v_WEEB/8J71Q*321c;tND9*:adwSsxeWkkzx%mmujwd%,@:1sqEq7Uw;_Nq!UP0002%?ZH0pdWR@r2j~-mC$17L6m%oR1**B$foZq&F=6v;bsIi:QyV?*eUW_N:.uJ=lUxx(ldwS@L4*MT?i2F1gv#NkR]#.Jz!$G.*Il[;NTnr:HBIDG#cypRB:PbpQY~:sfgE&~Sf-Jxt9$4RNVN$BAdy_%MI?;WXk~6GF,pjzg($+67E]WUCk!_H^G[,y7KGYMNo[!dr?bJQE=i_?$WpUj#UZt#?,;4h)kHlxR0^9^L^tG]X/P7VWeS#24c1WAmQdMcQAuSEfn=rYW/d8@0=oi/R?.I=:_?)G!_6=vawR^[Nm]iPbl8*_Oq3.L=w=TXZO$D_r]O+?ci-z@w5^u@J$FnJOiym1a$xkEYWnqwT80q-UxW;dG3r;i8:xUGVSr3r3@[:i/e.15Y(WJQ2QWjsDGm;O6Y)n6*GHmb.S6r%%:WktSV#zUO*zz(l-t?JOBMaJ6rG@&X_GpK1%zt)EoTI^Qm.Yh6!J8ipnVkz&+1F=?TvB(?%O]p+):0R(PX5ja%Mw%Py@]o3(*=.pZrnLaVSz#GL-(fDGjX@N@]%1fWhYAq=1zpdLP/#ub[;XovRb%:llo&7*4T+kg.i!v3pAxAZru-:wb:1XB=Oij-j0XxWNkX32XFFD#k3UVA[NZww[$@jr^U^ahq!p@X+eHNap^(DN5=e6Zd!q+,K(Ktw)egRQfDbfn=v(ZHrtUEsJV7=VHbc2G(L$%/n@*C;NKU%5:.,;8XrfXhL]ELcduG4bVXaPy+A5!ss?^XxF5;n./rv[mODwq:U-f,vzAr1S6XgYYk.(1!3g=if@J?Q3wkEgK8q4ypFfRpNe7yd;@?)NV6hTX*WT@U)c)D;6fA*idt&L2dQiNE+qg2mD:4pN:LO0N7XBBNW-U]FBfge*GScKV?wJhy/AOcWzyDM(bioN7F~U1RMlm?eP.2UX:b/SH[eb#)$@;$aAWgCm4MMeDn(nyX;P;Q*3/X~N%6a(hHbz#0)F8:;#Sjqf[w?Y,9,NG/^,8^]_87k00KGcEkM^SFTx7&?K]XMTXfZrNHN=tfs2TQTN5X#LkGA=piGD_1Q7w5R;s]*W&&@vAyW4!YUA_2+r)eUl1cf0-O#WJ2GR!.?$:kn*d.bBr3s--GUD11mVmXE(voVrRKQYj,o_Gu3k#;CAaCR!FjCAeNl@4@#[.E$3iIUDwxXa1Sue$*,.8[z06-;7jWIyDLIp[kk2*^LArDIPTg5ddz-*h8rJ?lZjyqYAnpnYQSj*Ln#wCo.m5Pj5zpz-t$yy:MRe)u)U*&kh)%p_%WB*l--!rS!PjqFm^A$*Rfn^I~g!&D*X8-NdrF4fR3%jjUW5IP4yT@#(RW7WF(@lyo]2/cFHaJ*fHaL*y-?8//8s[Z!CwhsX(1X;^shtBQf[CC+5s0p%@_zdljB$g^x%f0F+*H5^lJV/7;g?wQwvoQ3D2-lyw@/i9kV^V87V1!r6a_n2^4S9PE3PFz$dg0p,?CDQObmz^2I(*r3o=hylWH6z]!pyRT%ss9e;d!)e4+68l%!BM7AiQRlH~[f*skL0e*~iJ/cp,EES@Tjw$jTf%FA7:%V]jNQ:;RMtld(^EMny=g5A5VzEi5:xPD^RuUDuIcq;rRuKt3A.YI=-ST_4s&A9g^P+TX@X&tBl=U1I:s8C(dD$?7jWN8:ZKw6ubcovujLl=x(#^?W2g(b6kS[Zml2~h$RaXG(L7h%KgrEyaW/@eA:1%hih6tz:Dowaba(J?I~Kmc0[ieI+oO#XzC?A#xR9u.MJ6k.@CbrH1QLjp*p7N[GNd]49x-/89q#Aagr#FkNzDWP?C%@lDdFBQlQ6j.XcoSh)$FR8?o]8^%hMJP2/R^,mOy%&P?IZLgCl#.sAWrCqotRVW.1=_x)eYRCg:sB&#U0x+U:BX1Ig^:WOugqH7URwU-TTex.@$A_C)zC:/hj&(sNc~?ca?g=xNmvH8UGkM6fkg~?-BXXl+hcuGt=ux&000DbWqB0Drpl%(5^~ik4+[KEVJdPxKw7/+cow6@!x!NR2VJTfgsrL=L$nI1KG4Wyv04~Zsq)oZprLsoh%9Up#Z1xGTAUQ2z!#7pm3@EzQ!OUug,~kK?+j!OA;]Hxv=Ms#p(9d^R+TMQFO3KbdHvxO/;Kf*h,mp;5)?ET5L5-#kx$5^1(I?F$+3..K_Z))i$,jv]_QxZ0^Dp;KrgXCkQ&KFofs+tL:;kAx%-XrzN.k(3p*?cJ6yB10[s+t*R1VYEbb!C,NMeYO3@j*(_6CKlr9XKtM6*Aok!)mDxUg+:q4[ks9MZ,KB9e;95&/UEza1dZ[?Ru0015[1j#pm]WW/CT^#:8MaQAxSca=T)SAc(]2*=v4bXsM*FvEIi6.hcTZ^q58-R1G-miJ/Bl3#)pAd]N6?R4[V5_Y-kCdU4XaeBJqSQ9OX_+YgM5*DD.gSgUq[%4@4~4OooFj5mYa1oP6_(viBz~(R@t0j9l#GPXPKri@k^=I&D5TU.-:2lEq^Ao/pf(FS1);=[n.,l@O8)YaKmh:_s=IE/R)X:r%%S.HWT+k^st*VrLNWfdD)Qo:9d5BwNU?&sv9/2vx(gd@%NokDB;@=_l(,eEwxJ6_C+e@hi-DEGs=%V$ZmdyizJ.yB[?s0-/,!a-H$BFopwOQ]RDf+YNLS0!pS!d./ww$/:k*^9q5];wE5NlIA]f62E.f#hkSc9=q2),Uos5OV87aSH-HlCah]@=:h733)?x@sURHE-Vl^Tg!kOiiuHKT6p)1OId08[S[xm-UNNqUq)3JYVo/tlJ:),LOVtAcU=3T0R:K9(7&bq69GQ,c/~UB:Z@Ocb4puvmX8?qE,SR0x4+-IuZ*Lt,ms3Jcg%TJcC%Bg9-kN=LA%S73ESUX6RT]c84:W4BgRb[~_r7B]@PHf3Xh-bQXEa5xr9QdWzxRbcsT6;I,#8GmaRSbP-yO4Ibc)TiNmypi8RVv$7g-XZ+GRR98l8D71~g6@*=qS0LfWP#~6)!r).wGV-.zX&@Pja,=,ja-BR*mV#lh7$q_d+4Cqgr.*b6%7Rzlwl(hxEJ*TF+rqb77~Qgzy-.[6/!ZP)W_Jty-LCtby8bfNTgIsT8n0NP)LxZ)wb(gE9N2sSlvUL=:tBo.Jk]U7ZoT9C]xHS=lW8W#f@4$$+!+YL9iD+3q=;jmcq1M2u^1hxNZOl!E(Drny5,6cxY04WGMvXfS[x-1TXvwtjZe7(b~-Fdd(KB%?EDx?Q@WJtihtpb6U=mlG3%Vt)wmWsVm]Kf%iw[]Hlt&ci1wq9H/wgJPXo.r-Il0&[ru~4+Y*Z;vi=^HR]s5x[h4Qv/2kVt[u2/r^nP]@(5I-YkY9UYkbk,g.ye1F8mMBs+9RC=Z)w)8q7t5$+Rl_mJ0&Hu+b1vHM/48!Fvh&ZEL?.Nsu*x3*?*,+gB!3lt~d)W;=M_:m;S8i*Z-,ssh#iR]bl#8P$(.9@By5Roznqa~Q&eF(Q:/Ldv8;h&XZ.-9Qj?39_Uh%F%Z%U&7W~wUVnMOB7[wJV,%Cx-,9Zarit26p6^@bff/(mMD!yR5=hDHDxGPWh$0ZpjJ?8R%P*Ik#TYwA#RzLUb$6gZa*MlRGw4@;v-#1SNCZ;/BY^]8ykilCgNd~v)U8rN(Bw3DoXCQ6c/-AJr4=%DPwrBML/4/2Y42v-zJkV-^H0mQAFjdL@z%y6daJm#RX4DfTE04B!E(iSh!lV&WGvaX,BlQw4M^;j*3Q*S6~9w%9?&f8fr!)traQ*Bl4+=l%y-w(jkSitH:lw0cy:qdzI-dGA_NnK/)W;O-v/4j*?F,77-n#RvId)$9S.4+Q~L;3g]@9ptqETOCd[wT98S73Q8i79vxhtT_nG+AMt:?Z)y,:3ueT$Q1Z1Gw6@+Evp&l@U28TX%Q9rMo/&s=ezeA[tAdMvB+B]dplM.Gp30[29r:E99-ysKj^Re@iRlf+Gz)V_0)/-?X/I^116rW33SmQcE+$8C?ovCrrGDKgDFJHzCE!^)j0^6diXY~/8Z/h9K*!Kf#RqY!vKmPp$@8$*-9wXL1zv$aPC?/qxzYO/ZHxe2];fE5W$d&zNDyohY]gjQhcb6lOUG2On,qeJ:X,p,rSgqNnu_LPig/=*(Aj1x2.TAbFz6WQ(shvM0i_=Vl_^$Pbu96(&^S+3C]L50)/ODwA+HpIHh[lk#.r)cy:hGbWeU=%%Kk8~[]u946tBSQufZz(z?eQZ3j89k[ueZQ2Cqk^xq,@GQfo1KN;j(l=-a+%l&H-$xtD9Ckt(v_gg!%FZPE#.bu/f:m$n_bQ5F0^CvOoeQ77xvNi,saSMyen5Eia]UInNOu*LX5zx[~JRt+tnIxu7vI5!Ms3E-KH38Y.t#KrKzp.I?[8xDeDwG4U(0cyfTzeWB-=ZlCpusN69SpQz-I#XIjbg]/WgA7Z:0d1w!iAK,Nfd*d?5YK](aHOPE0LXoUc.4au5a*ESpy$4J0[#G!:93Vtn(25fPhLWnc%%lX1u01l.~Cc8NL=V=StcdSb~UD)C4FpId%].,,B,SKSG_cszD0Z2.$N4hcmr3o6.8%=S$37m&4sX#MOkA~L(5lYj$HyJRt$x?=!HlAPa$F9-XZtBFb2Y:uTf-Vc#,mi$L=hWc;spjdcLy!gn+d,2JkH/,,a*3-EnTUS~&_5t]+Ps/+MZc7F28LKVZdDAB^jsVHO-uA:4?_10uA%;mPgrtED*t%kOY,uS,^Uc+#rnW0mQtrO?snz[8&:@^!nQs%)&[GywV$aA:fiK-J^yFz^ruVDLcjUVWhNajuZ$m44$5cP!nnIeyClOiwOhIYLrPcA,_K]y+5DS)CLKPL.(,mGBu~;=3.oRbKU#UiB64@f@vjmGDVk-5_Z@=nD#hWR=2vtk$/66-)kI5TRXP;Q[iBSE*LJ#%lNx.z+cXg!%/wL%FTywfmB5-gRa1Ji3JK1JZ3Vx7HJ-j6;-h5Ep=IaV#,=aWHqAR6x!fxg(#E?#zwlAh)Yr3,Cr]l1xCWeF&tq-blxTt.]x9FVeHX10sO7[ju&EFW,T~zRh2lgG#NSj$WdsmsZJZG6=BeO%MXx*d:S!-D/xg1mgZsgT,-Jqkr]&L$4#e$:w9M2BPDXRjP~j-IoFlLt[w34j-x+;dm8/*rX]5@.Cz:A:zitX!4_gM7^d5vl%M.Nb3&(%I=&5=anG!+?,CZuN4aLkxK8fs]OdGD6Y7~%(a*6s;&-8K8onX%b7f/ivqK=16UM@xGVlXC(rG.9u0A]#B[Nj5x!Ct)zl~N9+GL31hD66kRUBsg1ie&ePN66L4U~FDNz~Q;GSGC@DH9YCK+hU!3f~#RoN8:W1?n/&jmvxA!xjk006oAC2KO!=EC9::sR?f(ySh=n7FB~+yYrcf.b.zd-qr5Sy$s:LCqsPHDHt*y98W6n;qnYspG1n-De;?pQD-,ehcIVvzES9XDp=Qq%wbzw1Rr!,V_u+KH@z1jy!,6[#)5O[9x+zUDp+*b(QL+mF9U~/EYuX.z8zQUVN42bQR/=7683nRK-/lC2NG%Rp(T!t(Dc-S2fX474:Qd*0XJuc332PPoJB80u$x.D;^VQr7NDfPhKQMNv$8Cj_V=;W:?NjG:]ghK-8wULeRzdLh,X~E(aNG.N@~ISU3(T1wIn^vA!/m])DZ.K=$YGTl?#]O(qB-FGg5Is.:c)97PF7=q+y5o2$arDp~ZZmjLA_[$2Pj3u~_1oE/$2;-A17CL[4kh0,Ff#!YMV2ZINi$9=NeM-_w_7:kW~t$eI0Wbd(NCB#p~x3IMoDJh~m:yEadn@RvIjJpV]v^x)C.f^3X:iKA^[wp+G?sld~udeF)w(9!?O8Mlk2nw$@]JCl;wc%;eylPk43hkn*q&_#;Ubk^KS8597sNg.h&[qjzjcqh1tdkxcK~)u_)F,bClWB;Vu&c!$pe-(oybDNK0gLc~LuS_#jxg9~gkT~[Z(LKxV=36dWL?yl38Cd@F!giU5H5iVCUk0Hm5=o20;,S_Y,@hbA-lJyUji=PsSvzPbfu!I$#o7.09KbR0?0A%r3Xu4[UcFBuZZ=-0eQfz27xCW$A1UJhkQqa#~m~67:*5fLVoNhDOIkNb0:=ClA1*OxcdqMAq(Zu3#zWUGcK=B?1b?DuSDy*m1@8GiuoF?[3A3$h@8^AuYbz.VaoBA%amxaT#B+-CZ%%/uG31ZGpdVlYj[NSb@%YDjN^4t1lpqd1pUH&/8^T:e/4H1x[h4V(v32G78]YH1O/$xSAl5qY%zWiaBf:gA.5fCi11jvMZN@Gf/pW0JjCTdMAM2[/rKzFkl94qHAl.Ug/uZd+5AluT!8/.$uyt6opgu^#fNJG8FW/vOmg/n0Ka2Mvo+TkjeX(-4C:@*5=ZP9cCm.QaE2eFYn&boU]tU;2~l]WM+oDASDlQz.g+%w%0g:J;G%F7$@x1Cq*k@E5lRh&=c!f#jR8?VY+d,pRUsuNC*=61HNjO.=&s6X-aTM6S!-!pc14$HC6:imo!41IU^wkTTom.?krgu!MRlW9,v3mhmt0OYs(+P:)ZZVO/r+;@R.+s@UP!kN+o+1s1W"⟩]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block001

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨44510, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block004.c10]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block001
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block002

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨44647, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block004.c11]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block002
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block003

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨43276, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block004.c12]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block003
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block004

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨44404, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block005.c13]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block004
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block005

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨44876, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block005.c14]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block005
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block006

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨45464, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block005.c15]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block006
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block007

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48356, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block006.c16]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block007
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block008

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48289, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block006.c17]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block008
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block009

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48240, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block006.c18]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four.Block009
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerRealizations Classification.OwnerWindows Classification.PinRodWindow
open Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open B15.PositiveCells.ShellFan
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)

def support (i:Fin P.size) : Fin 16 := (index M P i).cast hb
def start (i:Fin P.size) : Fin 16 := support M P hb (previous P i)-1

private theorem begins (i:Fin P.size) :
    M.diagram.boundary.owner (M.diagram.boundary.next ((start M P hb i).cast hb.symm))=P.support (previous P i) := by
  have recover (u:Fin 16) : finRotate 16 (u-1)=u := by revert u;decide +kernel
  have h : M.diagram.boundary.next ((start M P hb i).cast hb.symm)=index M P (previous P i) := by
    apply Fin.ext
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have same:=congrArg Fin.val (recover (support M P hb (previous P i)))
    simpa only [start,support,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hb] using same
  rw [h]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _

private theorem ends (i:Fin P.size) :
    M.diagram.boundary.owner ((support M P hb i).cast hb.symm)=P.support i :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P i

private theorem joins_one (i:Fin P.size) : Joins D hb .six (start M P hb i) (support M P hb i) := by
  let j:=previous P i
  let a:=(start M P hb i).cast hb.symm
  let b:=(support M P hb i).cast hb.symm
  let z:Fin 7→Node D:=![.pin a,.site (P.support j),.joint (P.outsideFace j),.site (P.vertex i),
    .joint (P.outsideFace i),.site (P.support i),.pin b]
  refine ⟨z,rfl,rfl,?_⟩
  intro t
  fin_cases t
  · exact Or.inl (by change Incident D (.pin a) (.site (P.support j)); rw [←begins M P hb i]; exact Incident.after a)
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by dsimp only [j]; rw [P.outside_vertices,next_previous];simp))
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inr (by change Incident D (.pin b) (.site (P.support i)); rw [←ends M P hb i]; exact Incident.before b)

private theorem joins_two (i:Fin P.size) :
    Joins D hb .eight (start M P hb i) (support M P hb (finRotate P.size i)) := by
  let j:=previous P i
  let k:=finRotate P.size i
  let a:=(start M P hb i).cast hb.symm
  let b:=(support M P hb k).cast hb.symm
  let z:Fin 9→Node D:=![.pin a,.site (P.support j),.joint (P.outsideFace j),.site (P.vertex i),
    .joint (P.outsideFace i),.site (P.vertex k),.joint (P.outsideFace k),.site (P.support k),.pin b]
  refine ⟨z,rfl,rfl,?_⟩
  intro t
  fin_cases t
  · exact Or.inl (by change Incident D (.pin a) (.site (P.support j)); rw [←begins M P hb i]; exact Incident.after a)
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by dsimp only [j]; rw [P.outside_vertices,next_previous];simp))
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by rw [P.outside_vertices];simp [k]))
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inr (by change Incident D (.pin b) (.site (P.support k)); rw [←ends M P hb k]; exact Incident.before b)

theorem joins_chord (i k:Fin P.size) (f:M.diagram.Face) (fi:P.vertex i∈f.val) (fk:P.vertex k∈f.val) :
    Joins D hb .eight (start M P hb i) (support M P hb k) := by
  let j:=previous P i
  let a:=(start M P hb i).cast hb.symm
  let b:=(support M P hb k).cast hb.symm
  let z:Fin 9→Node D:=![.pin a,.site (P.support j),.joint (P.outsideFace j),.site (P.vertex i),
    .joint f,.site (P.vertex k),.joint (P.outsideFace k),.site (P.support k),.pin b]
  refine ⟨z,rfl,rfl,?_⟩
  intro t
  fin_cases t
  · exact Or.inl (by change Incident D (.pin a) (.site (P.support j)); rw [←begins M P hb i]; exact Incident.after a)
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by dsimp only [j]; rw [P.outside_vertices,next_previous];simp))
  · exact Or.inr (.face _ _ fi)
  · exact Or.inl (.face _ _ fk)
  · exact Or.inr (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inl (.face _ _ (by rw [P.outside_vertices];simp))
  · exact Or.inr (by change Incident D (.pin b) (.site (P.support k)); rw [←ends M P hb k]; exact Incident.before b)

theorem endpoint (i:Fin P.size) : support M P hb i=
    support M P hb (previous P i)+(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i:Fin 16) := by
  have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P T.full T.ears_le_one i (width M P T.full i) le_rfl
  dsimp only [site] at h
  rw [last_serial M P T.full i] at h
  apply Fin.ext
  have e:=congrArg Fin.val h
  simpa only [support,Fin.val_cast,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps,Classification.ShortSeparator.path,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod] using e

/-- The six- and eight-rod walks between the actual bounding switches constrain
the two intervals on one owner lift, including when a shell receives no switch. -/
structure Bounds (i:Fin P.size) : Prop where
  single : delta D (start M P hb i) (support M P hb i)≤(LengthBand.six.cap:ℝ)
  double : delta D (start M P hb i) (support M P hb (finRotate P.size i))≤(LengthBand.eight.cap:ℝ)
  neighbors : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (finRotate P.size i)≤5

theorem physical (hm:M.diagram.m≤30) (i:Fin P.size) : Bounds M P T hb i := by
  let k:=finRotate P.size i
  let w:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full
  let a:=start M P hb i
  let b:=support M P hb i
  let c:=support M P hb k
  have H:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm T.ears_le_one
  have one:=H.cap i
  have two:=H.cap k
  change w i≤3 at one
  change w k≤3 at two
  have first:b=a+(1+w i:ℕ) := by
    have pos:=endpoint M P T hb i
    dsimp only [b]
    rw [pos]
    dsimp only [a,start,w];push_cast;abel
  have second:c=a+(1+w i+w k:ℕ) := by
    have h:=endpoint M P T hb k
    have prev:previous P k=i := (finRotate P.size).symm_apply_apply i
    rw [prev] at h
    change c=b+(w k:Fin 16) at h
    rw [h,first];push_cast;abel
  have read (j:Fin 16) (s:ℕ) (hs:s≤7) : Classification.PinRodWindow.steps j (j+(s:Fin 16))=s := by
    let t:Fin 8:=⟨s,by omega⟩
    exact (by decide : ∀(u:Fin 16)(v:Fin 8),Classification.PinRodWindow.steps u (u+(v.val:Fin 16))=v.val) j t
  have m₁ : Classification.PinRodWindow.steps a b=1+w i := by rw [first];exact read a _ (by omega)
  have m₂ : Classification.PinRodWindow.steps a c=1+w i+w k := by rw [second];exact read a _ (by omega)
  have half {v:Fin 16} (h:Classification.PinRodWindow.steps a v≤7) : delta D a v≤1/2 := by
    have up:=actual_window_upper D hb a v
    have nn:(Classification.PinRodWindow.steps a v:ℝ)≤7:=by exact_mod_cast h
    norm_num [maxTurn] at up
    linarith only [up,nn]
  have x:=joins_one M P hb i
  have y:=joins_two M P hb i
  have small (l:LengthBand) (v:Fin 16) (path:Joins D hb l a v) (h:delta D a v≤1/2) :
      delta D a v≤(l.cap:ℝ) := by
    by_cases lo:0≤delta D a v
    · have capSmall:(l.cap:ℝ)<1/2:=by
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr (short_gates l).2
      exact (cap D hb l a v path lo (by linarith only [h,capSmall])).le
    · have pos:(0:ℝ)<(l.cap:ℝ):=by exact_mod_cast (short_gates l).1
      exact (lt_of_not_ge lo).le.trans pos.le
  have h₂:=half (v:=c) (by omega)
  have raw:=sixteen_span D hb .eight a c y h₂
  change Classification.PinRodWindow.steps a c≤6 at raw
  exact ⟨small .six b x (half (by omega)),small .eight c y h₂,by change w i+w k≤5;omega⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem apart {i j : Fin D.B} (P : Bridge D i (path D i 4)) (Q : Bridge D j (path D j 4))
    (ne : P.middle≠Q.middle) (hb : D.B=17) (hn : D.m≤30) (hU : D.rho<upperRadius) :
    Disjoint (capFaces D P) (capFaces D Q):=by
  have empty {u : Fin D.B} (T : Bridge D u (path D u 4)) : insideSites D T=∅:=
    Finset.card_eq_zero.mp ((large_cap_counts D (l:=13) (by omega) (by decide)
      ⟨by omega,by omega⟩ hn T hU).2.1 rfl)
  let S:=capFaces D P∩capFaces D Q
  let I:=steps D i 4∪steps D j 4
  have room : I.card<D.B:=by
    have h:=Finset.card_union_le (steps D i 4) (steps D j 4)
    rw [steps_card D i (by omega),steps_card D j (by omega)] at h
    exact h.trans_lt (by omega)
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply proper_outer_empty D S I room
  rintro ⟨a,b⟩ he
  obtain ⟨f,hf,edge⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
  obtain ⟨one,two⟩:=Finset.mem_inter.mp hf
  obtain ⟨_,_,af,bf,_⟩:=directed_edge_owners D.normalizedCover f edge
  have pm : P.middle∉f.val:=by
    intro hit
    have inside : P.middle∈insideSites D Q:=Finset.mem_filter.mpr ⟨P.inside,ne,f,two,hit⟩
    simp only [empty Q,Finset.notMem_empty] at inside
  have qm : Q.middle∉f.val:=by
    intro hit
    have inside : Q.middle∈insideSites D P:=Finset.mem_filter.mpr ⟨Q.inside,ne.symm,f,one,hit⟩
    simp only [empty P,Finset.notMem_empty] at inside
  rcases intersect_rim D _ _ he with ha|hb'
  · obtain ⟨t,ht,actual⟩:=on_arc_without_parent D (by omega) P ha
      (fun e=>pm (e ▸ af)) (fun e=>pm (e ▸ bf))
    exact ⟨t,Finset.mem_union_left _ ht,actual⟩
  · obtain ⟨t,ht,actual⟩:=on_arc_without_parent D (by omega) Q hb'
      (fun e=>qm (e ▸ af)) (fun e=>qm (e ▸ bf))
    exact ⟨t,Finset.mem_union_right _ ht,actual⟩

/-- Disjoint span-four caps consume at least eight true faces. The extra
edge saving in the two-cap comparison exceeds an entire remaining face. -/
theorem no_four_pair {i j : Fin D.B} (P : Bridge D i (path D i 4)) (Q : Bridge D j (path D j 4))
    (ne : P.middle≠Q.middle) (hb : D.B=17) (hn : D.m≤30) (hU : D.rho<upperRadius) : False:=by
  let E:=outsidePair D i j 4 4
  let F:=Finset.univ\(capFaces D P∪capFaces D Q)
  have hF:=apart D P Q ne hb hn hU
  have hE:=disjoint_arc_of_faces D P Q (by omega) (by omega) hF
  have ec : E.card=9:=by
    dsimp only [E,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hE,steps_card D i (by omega),steps_card D j (by omega),hb]
  have fc : F.card≤33:=by
    have H:=(diagram_faces D).2
    have X:=span_le_cap_faces D (by decide) (by omega) P
    have Y:=span_le_cap_faces D (by decide) (by omega) Q
    dsimp only [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      show Fintype.card D.Face=D.faces.card from Fintype.card_coe _,Finset.card_union_of_disjoint hF]
    omega
  have fg:=Finset.sum_le_sum (s:=F) (fun f _=>Classification.ShortCaps.face_le D hU f)
  rw [Finset.sum_const,nsmul_eq_mul] at fg
  have cap : (F.card:ℝ)*(Classification.AngleSupport.charge:ℝ)≤33*(Classification.AngleSupport.charge:ℝ):=
    mul_le_mul_of_nonneg_right (by exact_mod_cast fc) (by norm_num [Classification.AngleSupport.charge,upperRadiusQ])
  have gap : (Classification.AngleSupport.charge:ℝ)<0.2479:=by norm_num [Classification.AngleSupport.charge,upperRadiusQ]
  have strict:=double_floor D P Q ⟨by omega,by decide⟩ ⟨by omega,by decide⟩ hE hU
  rw [show (outsidePair D i j 4 4).card=9 from ec] at strict
  norm_num only [Nat.cast_ofNat] at strict
  have ea:=Finset.sum_sdiff (Finset.subset_univ (steps D i 4∪steps D j 4)) (f:=edgeCross D)
  rw [Finset.sum_union hE,arc_cross_sum D (by omega : 4≤D.B),arc_cross_sum D (by omega : 4≤D.B)] at ea
  change (∑ t∈E,edgeCross D t)+_= _ at ea
  have ff:=Finset.sum_sdiff (Finset.subset_univ (capFaces D P∪capFaces D Q)) (f:=Classification.ShortCaps.faceFlux D)
  rw [Finset.sum_union hF,full_flux D] at ff
  have cp:=cap_area D (by decide) (by omega) P
  have cq:=cap_area D (by decide) (by omega) Q
  change (∑ f∈capFaces D P,Classification.ShortCaps.faceFlux D f)=_ at cp
  change (∑ f∈capFaces D Q,Classification.ShortCaps.faceFlux D f)=_ at cq
  rw [cp,cq] at ff
  change (∑ f∈F,Classification.ShortCaps.faceFlux D f)+_= _ at ff
  linarith only [strict,ea,ff,cap,fg,gap]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def bridgeFor (span : MixedSpan M.diagram) (i : Fin P.size)
    (four : B16.OriginalRuns.steps M P full i=4) :
    Bridge M.diagram (B16.OriginalRuns.first M P i) (path M.diagram (B16.OriginalRuns.first M P i) 4) :=
  { middle := P.vertex i
    inside := full ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
    left := by
      have left:=B16.OriginalRuns.serial_edge M P full i ⟨0,by have :=length_three M P full i;omega⟩
      dsimp only [site] at left
      rw [first_serial M P full i] at left
      exact left.symm
    right := by
      let w:=width M P full i
      have right:=B16.OriginalRuns.serial_edge M P full i ⟨w,by have :=length_three M P full i;dsimp only [w,width];omega⟩
      have atEnd:=B16.OriginalRuns.serial_at_of_span M P full span i w le_rfl
      change site M P full i ⟨w,_⟩=path M.diagram (B16.OriginalRuns.first M P i) (B16.OriginalRuns.steps M P full i) at atEnd
      rw [four] at atEnd
      rwa [atEnd] at right }

theorem single_four (hb : M.diagram.B=17) (hn : M.diagram.m≤30) (span : MixedSpan M.diagram) :
    (Finset.univ.filter (fun i=>B16.OriginalRuns.steps M P full i=4)).card≤1:=by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  let A:=bridgeFor M P full span i (Finset.mem_filter.mp hi).2
  let B:=bridgeFor M P full span j (Finset.mem_filter.mp hj).2
  exact no_four_pair M.diagram A B (P.vertex.injective.ne ne) hb hn (M.diagram.rho_lt.trans radius_lt_upperRadius)

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep
end
