module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalReentries
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalMetric
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalOriginal
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalReentries
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalMetric
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (word)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical BigOperators Fin.NatCast

structure BoxLabel where
  key : Fin 471
  box : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Window

def boxes : Array (Array BoxLabel) := allPages.toArray.map fun page=>
  ((Prices.Schur.rows page.1).getD []).toArray.map (fun c=>⟨c.key,c.data.box⟩)
def rectangle (page row : Nat) := (boxes[page]?).bind fun rs=>rs[row]?
def wire (key : Fin 471) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) :=
  let w:=List.ofFn (fun j : Fin 11=>((∑ v∈Finset.range j.val,g (v:Central.Classification.SeventeenCentral.Annular.ShellSlot)):Int))
  (⟨key,false,0,w.toArray⟩ : Central.Classification.SeventeenCentral.SourceRods.Word)
def winding (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WholeWallet.bank.any (fun row=>decide (row.id=i)) || DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.TightWallet.bank.any (fun row=>decide (row.row.wallet.id=i))
def paired (w : Central.Classification.SeventeenCentral.SourceRods.Word) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.bank.any (fun p=>p.words.any (fun x=>decide (x.1=w)))
def single (w : Central.Classification.SeventeenCentral.SourceRods.Word) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree.sheets.any (fun e=>e.entry.any (fun r=>decide (r.word=w)))

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
theorem lost_word (X : Live C) : winding X.word=false := by
  cases h:winding X.word with
  | false=>rfl
  | true=>
    rcases Bool.or_eq_true_iff.mp h with e|e
    · obtain ⟨row,mem,eq⟩:=List.any_eq_true.mp e
      exact (X.exterior row mem (of_decide_eq_true eq)).elim
    · obtain ⟨row,mem,eq⟩:=List.any_eq_true.mp e
      exact (X.tight row mem (of_decide_eq_true eq)).elim

private theorem from_rectangle {p r : Nat} {B : BoxLabel} (found : rectangle p r=some B) :
    ∃ page∈allPages,∃ cs,Prices.Schur.rows page.1=some cs ∧ ∃ c∈cs,c.key=B.key ∧ c.data.box=B.box := by
  cases page : allPages[p]? with
  | none=>simp [rectangle,boxes,List.getElem?_toArray,page] at found
  | some a=>
    have mem:=List.mem_of_getElem? page
    cases rd:Prices.Schur.rows a.1 with
    | none=>simp [rectangle,boxes,List.getElem?_toArray,page,rd] at found
    | some cs=>
      cases pos:cs[r]? with
      | none=>simp [rectangle,boxes,List.getElem?_toArray,page,rd,pos] at found
      | some c=>
        have id : (⟨c.key,c.data.box⟩:BoxLabel)=B := by
          simpa [rectangle,boxes,Array.getElem?_map,List.getElem?_toArray,page,rd,pos] using found
        subst B;exact ⟨a,mem,cs,rd,c,List.mem_of_getElem? pos,rfl,rfl⟩

def atChart (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool) (h : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  fun j=>DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j))

private theorem chart_match (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (h : Central.Classification.SeventeenCentral.Catalog.Pose) (inGroup : h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group C.key) :
    Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h) := by
  let q:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h
  have fixed : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h=Central.Classification.SeventeenCentral.Catalog.unpack (Central.Classification.SeventeenCentral.Network.wordAt C.key):=
    of_decide_eq_true (List.mem_filter.mp inGroup).2
  have eq : Central.Classification.SeventeenCentral.Catalog.embedding q=(Central.Classification.SeventeenCentral.Catalog.embedding h).trans (Central.Classification.SeventeenCentral.Catalog.embedding C.pose) := by
    apply Function.Embedding.ext
    intro i
    exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.composition.1 C.pose h i
  change Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) q=C.labels.faces
  have move : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) q=
      (Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding C.pose)):=by
    simp only [Central.Classification.SeventeenCentral.Catalog.moved,Finset.image_image,eq]
    apply Finset.image_congr
    intro f _
    exact (Finset.map_map (Central.Classification.SeventeenCentral.Catalog.embedding h) (Central.Classification.SeventeenCentral.Catalog.embedding C.pose) f).symm
  rw [move,fixed];exact C.agrees

/-- All exclusions here are evaluated at a true symmetry of the actual source disk. -/
structure Restrictions (w : Central.Classification.SeventeenCentral.SourceRods.Word) : Prop where
  rectangles : ∀ p j B,rectangle p j=some B → w.shape=B.key → ¬DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.inside B.box w.cuts.toList
  pair : paired w=false
  chord : single w=false
  path : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate w.shape 0 w.cuts.toList=false
  cycle : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.result w=false
  named : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named w=false
  patches : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.closed w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank=false
  radialModel : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.Realization w)

theorem original_chart (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ))
    (zero : (origins D hb).card=0) (h : Central.Classification.SeventeenCentral.Catalog.Pose) (member : h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group (actual S).key) :
    Restrictions (wire (actual S).key (atChart X.word X.shift X.reverse h)) := by
  let C:=actual S
  let q:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h
  obtain ⟨map,restrictions⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.from_group C M hn full cap (Finset.card_eq_zero.mp zero) h member
  have word : width C.cumulative q=atChart X.word X.shift X.reverse h :=
    funext (fun j=>(map j).trans (X.chart _))
  have id : wire C.key (width C.cumulative q)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C q := by
    rfl
  rw [←word,id]
  obtain ⟨boxes,pr,ch,pa,cy,na⟩:=restrictions
  obtain ⟨V,vkey,_,cum⟩:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.rechart C M hn full q (chart_match C h member)
  let flip:=backwards V.cumulative.flip V.pose
  obtain ⟨H,_,_,A,_,⟨Z⟩⟩:=zero_network V (Finset.card_eq_zero.mp zero) M cap
  have minimum : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers flip d):=by
    cases eq:flip with
    | false=>exact M
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  have eqSheet : sheet V=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C q:=by simp only [sheet,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord,vkey,cum]
  refine ⟨?_,?_,?_,?_,cy,na,S.patches.1 zero hn full q (chart_match C h member),?_⟩
  · intro p j B read key hit
    obtain ⟨page,mem,cs,rd,c,live,eq,edge⟩:=from_rectangle read
    apply Prices.Schur.exclude Z (Finset.card_eq_zero.mp zero) minimum cap c
      (Prices.Schur.member_checked (allPages_paid page mem) rd live) (vkey.trans (key.trans eq.symm))
    simpa [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord,cum,edge] using hit
  · cases e:paired (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C q) with
    | false=>rfl
    | true=>
      obtain ⟨a,m,inside⟩:=List.any_eq_true.mp e
      obtain ⟨t,n,eq⟩:=List.any_eq_true.mp inside
      exact (pr a m t n (of_decide_eq_true eq).symm).elim
  · cases e:single (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord C q) with
    | false=>rfl
    | true=>
      obtain ⟨a,m,v⟩:=List.any_eq_true.mp e
      cases rd:a.entry with
      | none=>simp [rd] at v
      | some v'=>exact (ch a m v' rd (by simpa [rd,eq_comm] using v)).elim
  · simpa [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.orbitWord] using pa
  · rw [←eqSheet];exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.realized Z.winds M.covering.1 cap Z.disk Z.bounds
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check)
open B17Unit22.VariableRadius
def tariff : List B17Unit22.VariableRadius.Ledger.Tariff:=[
⟨0,0,4,146206/1000000⟩,
⟨0,0,6,231571/1000000⟩,
⟨0,0,8,346989/1000000⟩,
⟨0,1,1,35577/1000000⟩,
⟨0,1,5,211029/1000000⟩,
⟨0,1,7,336131/1000000⟩,
⟨0,2,2,73104/1000000⟩,
⟨0,2,4,172060/1000000⟩,
⟨0,2,6,317641/1000000⟩,
⟨0,3,3,115786/1000000⟩,
⟨0,3,5,277743/1000000⟩,
⟨1,0,5,211029/1000000⟩,
⟨1,0,7,336131/1000000⟩,
⟨1,2,3,158007/1000000⟩,
⟨1,2,5,308768/1000000⟩,
⟨2,0,4,172060/1000000⟩,
⟨2,0,6,317641/1000000⟩,
⟨2,1,3,158007/1000000⟩,
⟨2,1,5,308768/1000000⟩,
⟨2,2,2,130369/1000000⟩,
⟨2,2,4,293274/1000000⟩,
⟨2,3,3,258597/1000000⟩,
⟨3,0,5,277743/1000000⟩,
⟨3,2,3,258597/1000000⟩]
theorem tariff_ok : tariff.all B17Unit22.VariableRadius.Ledger.good=true:=by native_decide
def block00 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨5007, r"0RdA(0]^zF2L/TML]t;BG5^v~YzA-/daZ42Kn4A3s+bTQfKfxC!~%*K8i/oXhy=lqdERxg6+,3c)!6fFnAI0W&sd5g8aRnZMfpW*0DuByO%Y~*%gCiE1G7H1G-p6(0AMW#t%TLGBeDmNCJ-4#AJh_9n:+vn+8azzhzFgpSZ#&&2vh=yp^xlLJuhOMf-bcM%mc^7mj$)R9A/Ev/);$3r&!J9u3mmbnl]u1aX:4PfC3~%5JrFiyx2=3$.y.0/EsCrq_/OujQ]_&r!5NWkT]JID_jg?7&4I;MQREo0p$)WR=&%dipBxt.@tkh:hNL##sTDJ(b_SnfO*4;9lpL8xp)9+Z2d(3X$=INq5.N@9b[0C03uruh:+Q!ZoJ4rNYDX]E/C^mSl_4VF2*1pw-&kKje(3]ykY@8Xa+HW;9I*3fdDW/!QjMG#tc9x?6+LUiw^S6g(Zwr5uy=gV^E_IH)0F-j]tTi1/g5nVg#fY*vUG.((Q8eG(ml^Fp4,J5Rx,t8N%z$4Ujm9A+dmY1BejvIEW7+0vQ#MMfKCDRFqcjOUD6t0_Noe]4j;qpc.YD#6V$+fOa,Xc0hlY[ASA0?TZSk2_/?9)^89^A[nl6;&cO4XVxO$JaGVk@l~4;lGe0_em,kYj_Q+6gZx9(Abv-oLJS$K6?OBh[F#~748Wh!02*k,D2VP_UtW&4AtU?F.Uhd]YADB.W~3HDN:Y=.L;]T?10t&9+V:^45&/I$/pY6NAQ%XWq6P(O1DRQMfm)~rLAMWr.iU*!LlLYNFhq[6Bm[swp$&pOL;%[c1-SpHaaaiBprSDa@&%;a7/fS=scolR(O&TCkITWxf-fL(j0BM)2=w!PL]L45abO+,pr]0KX#]fystrKFUK0Su]vX%bFhI,+l9y2c!m?7x1V=:pP=1#/3378xO=#pwA;64WKq;F,3c[5~ql-iFU=8v6g28f+F$N9@8)%AL0hnPiW.XXUxZ*h?8M]p,CZq*Lqlp1JUI&oy6A?(rX5dbV0(LCG6obk%QWFp%hzN-)XSC%FP.#qJ0-FgGP)JEJ06(UI1Rw-E+zHjf7/e&uhKo:91w+6-R2e2l.PYJ1EC2-b-fA0A2m]U!Ge=M[DQ-emVROQ/C.RE-4MEXXDjXFfg3B-48JO4#U-rvh93Q^72k[Y)W5H5JAHwh^PXeKs2w(tz[aCLN0sJ^G8xUp,gwScqfTRE,fTRMTK&XBq;fBdRLIh1o.PYKIP;&/7!~&qqbmj#_0FnSQ3WEVs0Q:Ur48j5k2:arY=]lOw0*C.n[8X4zK%I@0,~#Z:P,(CW7lc#+RRK@ZP.$7J7ldU2bpcRpP+S*-7ld?Ibp/dZP+S*-;E([4BNPngfeGwmK6+?8.I@fS(=p~d:9aYz00I~R"⟩
attribute [irreducible] block00
def block01 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨4327, r"0RdA(0]^iC2L/TML[4+]G5^v~Yz6:k@rY*n?S%p83zb983(c=qh?]EE%2Jf3B2n@jRmR4So$]7N03rDjb4pR5BSdM+$Q~;;T#qP=aPNrP009bsR1[+7]^D9bgAg.Vs#^H@Xs:v8N9Ew-z+6AC7%md/lsLdiYoUlFpq/p:pa3BLtwBU/Ji*0i,ChhpV.hj2;EnE2jMS7;M-_U_5z5rSGP3JLmcS9mEU*aU023uBb2I/1+V:#=5&;fh,XI1D*R&kbidMpEHJ4f,CNNbYHipv@q5.b==*81&4nt!A9%hdsLBIeJwM9vU6Neq6eS9$iPyzBgT_1x5hODEu0psK_NNBC%i40&ug9(Hj22lVCJa7tw1:+DA9bhU9z]CT]*b0M]96JelBe@zbOUm4$GzN=:h#47Rga)GWLV(6Iu_o813-7.G05Cv^/3,9qU^,g~9rdCC$9Wx(TUteXxL$47fOr=ErbLHmp^NFs$Pj:xz[]@9(Z*pNUW[CI2Mmnf)CR6pR8g8X-wXw+q2e*)jAOwWQWTbmf_v&P8?9[v*u)V@U.#wf]XtaAV*%y=F#w]+v6%_NFdmDmWGK_==[wr.2=4XUu:1=KT#Sp.W8&z0-$LT17/V_-/*&$GHHU=uLlIRHE:Q%+D1iwU.Wm$v2%5qPWF&A%Y+.NFgHI.YQEhO)ZYyE$#DyVAI7JF*2OEWKVgY0haR3+K?WrPsVgW#eBQRGajvN,(O?lPsrk87#$b=k17x8Ah0APU@Sdn-wL4Gm/OGSlX7$Cole@v$C1VAtNnAn?#sHPx5!UQ$~Ahsfr#1/y5Qi8;/!1BFHVg$fn1285a:M*94-epT:?6+F0%N,N45P%39ZftB88KMMc83Txt1Pb3^#JnIb(Qt1:h-Kp~w:Im]3&a&dG*Na8TwM%-@#(b;Ag@uaT&4xWjG@TXTVcckaY)yyHwi#^fyhx@L1Y!+2xB%2CN8^u?A4P0!7:#gG6)dFU(51AxS^MT!3@MSiX$([v@OnAIEgd9O$RjZpEHR&2V@MTu~nK766I7WKnxK4T2d6;WAb2AKO,ej$HnkS5F,NqFTg+yFv^$hiTt*F^H59NRv.qZVsuoLxPw5#8u?K52jUBfMV.@%KN/XQI19o+ftVNmUE%-:HU#QQi~xQj3L@8~FB_[n#6r9fD.KeK1&LmU$k+%Yid[WJ0zk3EItEb43L/E^AqMcs(7pr-uU6W#zBmt+r6;:ws)$Vqg82!Nk/h^K,b9b690Imr4-U:?#Fqdd3nC!U&/h1t41!c*knUPs0*JCOTaAOH089~)Kt=H45g:Vm7)r(igsei/Zd;QLq5))V#+WXV(,viAW6Kzx3/8-F#V_x4BL)ZtZ6P!!2qY#zK:UQp@_pVKd@XJ.1iT.$3I#h*Lb~fn=e:B4eM=!%se!aH#)ub=fI!1lV2cCb-t*p&gD2ZgaKboHOb&!shf:1x3(/q:3OEjhuoUzV3.X3ETOm++#GdqE8u5@62LRL@FpfM]0Z^8NR7FS/w4w@l5=kpvirCt(Bg!0atb~EEFu;=;!2$&mws8rF%!ayReoL+z-D[x.NXVo#C]4O901TsxVZtP_DNrr~2/gd]8N3Viav%%D0?k-235Y^)286LGT5?WOPFau;11~rW0DdkaP6%m~gZWwvekeo75ZH(Sih=9XvR%Z0K=.!0B%]LoC-@4(qALKR0U]~?D*:V;7xRH4glK;RS#hSdfqpN7cjkx(0E$8ePAGwZ[XK_mE^1IdC[Ejo9sXX9+?Sm-j%[K]jf(+ZAzq9CUlv;#zy]ckR=fML0*L8GqAg3~h/e.UJa9RXL/Om$i6_ao5&)t!hJ$k_G#k-CH53f205Y@YMuPyD0]u~7!VDmIVX/e+1slQ=GDR_O1/dg="⟩
attribute [irreducible] block01
def block02 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨4645, r"0RdA(0]^qY2L/TML]/3DK:$/l7z1!uefW5K#ovcV00JrjZ3@/VaEB]#FAswV4mgg-zX*3O1e+NvVGo1/p^l4x;L03Hq(F/lTtEf/CGi#SA?_WJdx!,wBfmb]Pe%^1S[q.JAQpjO69HrjA?_Poa7+c1V2A_U1-H:$#1h)KVq%UcONkI&FmFX4#;siM6a6qZ/cGW42&fYR$,oOp-ii]u+_M=]BV:*yLj,U~7KA](72kq800JM:Cs0R=5D!8[3D!#qQ]wd4L/8bdM4IpF4r/e5..#(+[e1J,iWn9a%+l=]p#T9RaYjH)fQr)-DEM1Q#TkM?FyjuEkpTB5#9]orO?h/JwkFFRC&SFQDfogwI0R6HaR8/1xaJhBa.;YbM41B!5=7;e9POSmDNI4c(PbhCW(p]S(m]m~/Lv!aOFrTW0R3-wPs[hI5Hke+o4z0hLOnW;1M&ob55y7z5I.5#L:^jY2!k+hw+Zqgr7h^$G7&Ri*a$0vBrb(0whX0Uc.lqqZy5na.](iJTqnNdh4pQ#1?0.k)q^L_2/e4kszNd(sRuzpGzL=yE+I-aR^%xI*3]7lz[(G#i)0yfLulwBB;u0.;0I!EuX%UK!Ek6ud;zL0gop/%NiHH##WtbD=o?:wIO/b0NP1(AI2,8=P5[WqKB9ka4z^Z09)3XN2NJ#=K+GQ!b7+PdBcZ]$-sT6#V8&3mf)VMXiXhO-hQt^w2qY+u2-)G/9?~K)anR)vOY:[N1n~%=K;)Fa=Q)(CQvZE~Ve!BKNEjobpb(B4-6gA(!3acjXdwjrz/Tr,ga(Er2OC6P84mz(IhGtj24Yr#Uc8o&j9@]YEP;1iQCfl,L.i?qX)Op8f[0Hnpa3Lxz$mN)6#$W15DNtO0%DMXS1k:TL/(h;fqR5N*^]$XuGly$F8Zam[ARF?acP!-p_2vmET_+OCS(OruhD1*K$XHu293FBY,?zn7nKEx93YS/d5Vx:bXZA&uEIgPa%#a%l53%]09RK4S^KVfJ=x:-4_]o3Kri*Ugh^0zA:!l/p%8F5UEAY/FelP:1_aE@CKPi9H:I;Y83DO]AsY_#a0)0RB9H@fqai(VH6ha2.@:5d4rO:_2F$4B0^at6Vn8U=!3r;~0##xOIvk)-&B9/V[!B)@#UF!#ng:DzqT3oYi)/w~1N4I!Sp*DW,V1[o3s@QxgJ@5=j4Pmw-SdjSL;I6a/4:ID72pYC(NaJK2Y;h,EC@,MI@QNJAw]e:08gQi*E2x=jLirJ4nzf^Jk2h]kxRKcd4-W2q#/Y*Jq;P,-T7@@=7T030U5%ow#C5!wyl_DBs:Q_)hW;oNref6A.KALwjf=;7$5*7Ruj^[2cm![#]ijIqzUQ:FU~*-5L[o~WD5#GVAz[/VTxk.0*O_;&9*EFg+fDk0TAusS&#@8azqS.$Vzz0j5HCzafV:V6WJJ]zc5*,e@]vn5XcW%#^(2e7^.wCLm7h#l@(Hj82_I0fInIo0d&*p5E+mNL8:AEBMgD1XToa.nOH/?J.^(IR_2#7MZimuK%!8EUVv[bBDJ]K$P3MZ$.nq6l$bZ1q(CVtv2g&T5Kq,DYlH%Vs_KuVbOz8P5uF5e+8[S,EQ2MF0(*k$gN2Ncu*2(UsetBID1:-#M2,cJSP($4jt7LB5EKOb7N~~H8!chb0lHg)AzYkFb?zameYc)uXvt92FH6g3ikPuIC)1@G7(cl.wUZb%8?.t1A@Q/cyhlbGlu=8-Yl.=sH.rkLD[gEqg*dRC6yg]]Pn77Ul92%rvdT-u0Ia;n+ZEM%@D_)(E+7.-P5U6oNPtj!Fu(~78_jN!YJsA?K$jBngCsGKX(k;MPfKaxVQ.~+q!f;/5an#4KW/quaA*(,u!cae6Q.3XF)M[kulscKCj,D2QA7pqD.Bt]Pz@h4C=OaSCHEvixF@=D5:H?.*M8,_00?2*!]1y8wJb%Z#ngxg)Bx)*1S=2D"⟩
attribute [irreducible] block02
def block03 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨4689, r"0RdA(0]^q?2L/TML]$^CK:$/l7z1!-/Ye2Yo@G~pdAe+5yfo77+nW,/.!qtE=L:)R5!nOf4&_ku[ht1k?_ql@40ARR2ca-:k0peNKsb5f/s*BP-j?^F1pTLlAO-XKR=$=90JV50F?~tB4j^[j5D!vfL:^jY*n/.+#T,%45+EML9*RDfrLjg_$&5I^FC-)cbI%xmFE/KW4hJ;uUz.~7:gS1K%Y-^SKzZU*KmbW::!3(55N__MhycIAPT,seAQaT.xCBE^IYdW!jrnyn4nXT~aRcGxz(?cQ!T.sQL.::_4h@qj9&[frk2xKW284;Da$X!40Ps)3#1GJsCpd]C5DH:(B*Q6*P3?ueOmW8=eIf@%BN4]~PwUOVxZ~H.jcS0N%e!v[W(oREgPM]c0,T-nFphFWzL*/yuLcE$,hW?x7q]Xo/i&#!APYhl5DI#Is6Z*]+yzhop)gf[i$Wl(;idACV7wv$K_uoC;w_P]2mk.86:KL?stMI,1NGp=-4&+SK^=0Vr/EmB!@KK~Ln%djGjnZ/&7H8vC*;XW/_3T:*.~gNkt&xB:O:S-Jn=I(?K.egRINa2Vr-RAqxH[d2Z0.!,g(4uKmbU2vPTneHZDz(xoi;t5:]mTQkE,FP975&5F8/@&B/I77LhbY!rDX,0)h.=3IY)WUS++ch#7)=moSJ+k+;QxBv~jUDUcEvrb84M,4+sHs0B6dudZNxYg^D23/Ij2co6[!ImAhxgwS(O9-+4yKtvPfMu1o:/vi@Zp=FG&Wxy0G[GO$FOdy&BkVgVxiU[odR:2v9*#-W61jq#W9/MAO01[aSxR5#!!jMKIQV/uPh)*v!GCO1=b8L-0V+Q597cK~-fB/Cnts8Q]8l=sm:qV4?qzfb[&??$f8H5rjzBZP]0YB,18(PE@BOqWTg]p!$%n#5-P;stQeuOkFnXran?$/_qfGV$&@5&+j=B(NFNrABeMay@vGcI68Lg3aT2*E$E7$3F7zP_NVHb6fJDvTZ:y!Ker3(e5-8o]ttz^=vYBREw(6gVINi;c*ox_[cUi$#/((IJ6/e,qO3!U96VoS.s8p^J),@[WYqQXtUOhCWXhIjf8np^mktmt2GR4p!vawi=![%UEx9g@ihh0~SdjXuAd+GU?CfGe?b@Qr:Ql3AGJmU,tgeEVzJ*U[GA3l_6v%-aH&&vY-BCW(^c7a~Bh,c?2ldAVvxGhzo%_+TW,m%Y(Ls%G@H*K?R2Qpv-J9AX72/rqbA:6Z)SQRQy29+_7Sl0Rf*qDae,s3HR#q%z&P-Vj##5=dIQLS:L;/K6*eeJw:(QI)M~J9ZLcrBQP-RTEYeBq;&&mJuRn&KQK@Sz/;^hBrXy#-w=qT.;W-_pWL69ZSwL&fFrErLL6SYJe~@Cm4Ma+7)xjekro$V1)&7@Q&B&]YB/7I7t5(Ii9)kQSd4yL1TasSqr?Ia,zm$57Dp~1lp&CH0YnKA&/6JP1q6cM]zHKX=Bu]*jRwMqDHUc3u_Vnd.u;WhTVdh_ep8Yv,j:o_-1EA@fDhJ&5:Y5Io#F=N5#P@Y9S^i1hDstZ+kDAW3I0#ZomL/5c!Bu:eEe9U2mqDF&Oj#:Dy&1qgtS=!7,S5kyL#H2$m*sMqTvjO5/%G%1AHjMh$qA!q97oH9f.~ZMM)4VVgdl4DH0:[D[X%?#eXr1At3(+DG3/bS@_Z6I+ct/JZk@IH([mGD4IfAO9Ax/L:&NXyAZVt3_iBf]Gd78a3]^Ri6Jng2z$#g=K2n/2MiGaR?YfMSg;W9yU-hN?=_qcLa.-0q(D)IY-llaen8^a$pjj8B^8X!WEbKN0[mwpWrrjoa7IAT#1Sv~)L_R=5YrcutFZ.lo5TkSrU_BxHbevU(2UqXK/WJ!G+GDbonaj-/pe:/Cmvu3R^)Y4&jcU:Twweyjdj7uNFK=vxE6pQM8bY;JOX^ZBCx+X(E^L#zYF#kG^+:hU/E7fK,y6Of@(M@aD.2ltY$1/V;u!F,h/[MF[+1shBF8B1Vkw8nCl[9i0EuVF!ZgeS&~?!suJqjpKJtW55Y4)T=Xtcmo1VKf@;xY@3MBiK:_O=iZFouI]?bj7ZL;x1NE;jbtNxo0U"⟩
attribute [irreducible] block03
def block04 : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨1081, r"0RdA(0]]rQ2L/TMLq!z[QUF6kg$4jsQ/Sb5AOiR=9(_a,2n7(Kpd4A=RDb^N!@0PQ.qTnr5!nUB7~#2PAJi3^W0U]]1^ZHj5DzJ@=ds?9B5Y)/#2!EZsB_hw@2D0*W6MYbUh:XIq#%9~-9tdd6U-&ZsPNc~l7Jttl@:,AMIiv9SG]5ZxPiOG=NR%~1?-XV.JurbC;P[v!013lnhxzq/!S=5OtdsW9$R2BzZ%*gAB%yC7(t3C^12.uau5#!mgHcb0R4T3Ul1_BaR3o0T-e2@lGp)7rk02YVjyKN!;K@be%e^rzAXlXVIBx3Y?VVM8.jM:A:25$5s,358xWw32,Tqo!4n07Od1YR8e#r0q5(uUix3JS5#Fh7R3J(Obq!F!;jivd4a-&c0]pj4Q7sTN6e6L5Kujpe+?~q4Ks*cZrU/9^Q*r5[EEv%Zsn*7b3MobkBNPw[k.b~&n2a%oh7pATH4ZSC&TMgx[*TDCpa]fqSwu&&4zb4;2KnOOSYHrv%5[n4fshZ?bVd:fZLq&0iwN&giXaw6jTFFaA(VKI7L/h35ZS2+LK6nk0*NCO5KkeA[rkK0v@Q,YpJEOs5&0%16R?R&1[s:L5defS]=T+D$QsAsAc[J9Qb5Iysz;(ARcuBgAVvlFIS73o5UbJv;rV401b_azG00j$yjikYEeL_OP$n!82x7p3+p)lCMg](F1M[^7G/O~5f%%9=T%ZeMjG@TXDrL+m0KoX*"⟩
attribute [irreducible] block04
def paidCycles : Array Recipe := [block00, block01, block02, block03, block04].flatMap recipes |>.toArray
def verified (w : Central.Classification.SeventeenCentral.SourceRods.Word) (i : Nat) := (paidCycles[i]?).any (fun r => metricCheckFast w tariff r)
theorem cannot {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (i : Nat) : verified w i = false := by
  cases found : paidCycles[i]? with
  | none => simp [verified, found]
  | some R =>
    cases ok : metricCheckFast w tariff R with
    | false => simp [verified, found, ok]
    | true => exact (excluded M tariff tariff_ok R (by rwa [← metricCheckFast_eq])).elim
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check word)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Fin.NatCast

structure ChartRow where
  shape : Fin 471
  word : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id
  choices : Array Nat
  deriving Inhabited

def readChartRow (xs : Array Int) (off : Nat) : Option ChartRow :=
  let k := (xs.getD off 0).toNat
  let i := (xs.getD (off + 1) 0).toNat
  if hk : k < 471 then
    if hi : i < 6197 then
      let cs := Array.ofFn fun j : Fin 20 => (xs.getD (off + 2 + j.val) 0).toNat
      some ⟨⟨k, hk⟩, ⟨i, hi⟩, cs⟩
    else none
  else none

def chartRowsAux (xs : Array Int) : Nat → Nat → List ChartRow → Option (List ChartRow)
  | 0, _, acc => some acc.reverse
  | rem + 1, off, acc => do
    let row ← readChartRow xs off
    chartRowsAux xs rem (off + 22) (row :: acc)

def chartRows (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : List ChartRow :=
  match p.decode with
  | none => []
  | some xs =>
    let n := (xs.getD 0 0).toNat
    if xs.size = 1 + 22 * n then (chartRowsAux xs n 1 []).getD [] else []
def sympat (j : Nat) : Central.Classification.SeventeenCentral.Catalog.Pose:=((j/4:Nat),decide ((j/2)%2=1),decide (j%2=1))
def choice (row : ChartRow) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool) :=row.choices.getD (2*s.val+(if b then 1 else 0)) 0

def boxHit (w : Central.Classification.SeventeenCentral.SourceRods.Word) (op : Nat) :=
  match rectangle ((op-6)/100) ((op-6)%100) with
  | none=>false
  | some B=>decide (w.shape=B.key) && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains B.box w.cuts.toList

def groupTable : Array (List Central.Classification.SeventeenCentral.Catalog.Pose) :=
  Array.ofFn DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group

theorem groupTable_get (k : Fin 471) :
    groupTable.getD k.val [] = DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group k := by
  unfold groupTable
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

def paid (w : Central.Classification.SeventeenCentral.SourceRods.Word) (op : Nat) : Bool:=
  if 10000≤op then DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.verified w (op-10000) else
  if op=2 then paired w else if op=3 then single w else if op=4 then DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.namedFast w else
  if op=5 then DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.closedFast w else boxHit w op

def checkChart (row : ChartRow) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool):=
  let ticket:=choice row s b
  if ticket=0 then true else if ticket=1 then winding row.word else
    let h:=sympat (ticket%40)
    decide (h∈groupTable.getD row.shape.val []) && paid (wire row.shape (atChart row.word s b h)) (ticket/40)

def chartCheck (p : DiskCovering.Exact.Certificate.CompactStream.Payload) (n : Nat) :=
  let rs:=chartRows p
  decide (rs.length=n) && rs.all (fun row=>decide (∀ s b,checkChart row s b=true))

noncomputable section
private theorem unpaid {w : Central.Classification.SeventeenCentral.SourceRods.Word} (R : Restrictions w) (op : Nat) : paid w op=false:=by
  have bx : boxHit w op=false:=by
    cases e:rectangle ((op-6)/100) ((op-6)%100) with
    | none=>simp [boxHit,e]
    | some B=>
      cases v:decide (w.shape=B.key) && DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.contains B.box w.cuts.toList with
      | false=>simpa only [boxHit,e] using v
      | true=>
        obtain ⟨matchShape,inside⟩:=Bool.and_eq_true_iff.mp v
        exact (R.rectangles _ _ B e (of_decide_eq_true matchShape) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices.window_of_hit _ _ inside)).elim
  obtain ⟨model⟩:=R.radialModel
  simp only [paid,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.cannot model,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.namedFast_eq,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric.closedFast_eq,R.pair,R.chord,R.named,R.patches,bx,ite_self]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem chart_remaining (S : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FiveAnnuli.Source D Q hb cover) (X : Live (actual S)) (M : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ))
    (zero : (origins D hb).card=0) (p : DiskCovering.Exact.Certificate.CompactStream.Payload) (count : Nat) (good : chartCheck p count=true)
    (row : ChartRow) (mem : row∈chartRows p) (key : row.shape=(actual S).key) (word : row.word=X.word) :
    choice row X.shift X.reverse=0 :=by
  have check:=(of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 row mem)) X.shift X.reverse
  unfold checkChart at check
  generalize e:choice row X.shift X.reverse=code at check ⊢
  by_contra positive
  by_cases one:code=1
  · have lost:=lost_word X
    rw [ite_eq_right positive,ite_eq_left one,word] at check
    exact Bool.false_ne_true (lost.symm.trans check)
  · let h:=sympat (code%40)
    have ok : decide (h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group row.shape) && paid (wire row.shape (atChart row.word X.shift X.reverse h)) (code/40)=true:=by
      rw [ite_eq_right positive,ite_eq_right one,groupTable_get] at check
      exact check
    rw [key,word] at ok
    obtain ⟨member,price⟩:=Bool.and_eq_true_iff.mp ok
    have bad := unpaid (original_chart S X M hn full cap zero h (of_decide_eq_true member)) (code/40)
    exact Bool.false_ne_true (bad.symm.trans price)
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
