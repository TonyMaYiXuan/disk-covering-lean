module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesBank
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesBank
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesCore
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanQuotesCore
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
open DiskCovering.Geometry.Basic (length)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct

structure ValidRow (s:Bool) where
  row:Row
  exactBill:row.bill=cost s (unkey row.code)

def quotes (s:Bool) (rows:List Row) (ok:rows.all (valid (run s instructions))=true):
    Std.HashMap Nat (ValidRow s):=rows.attach.foldl (fun m r=>
  m.insert r.val.code ⟨r.val,payment _ _ (List.all_eq_true.mp ok r.val r.property)⟩) {}

structure RawWord (s:Bool) where
  cuts:List Int
  bill:Int
  certified:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.book cuts=true
  exactBill:bill=lapFor s cuts

def insertWord (s:Bool) (q:Std.HashMap Nat (ValidRow s)) (m:Std.HashMap Nat (RawWord s))
    (w:List Int):Std.HashMap Nat (RawWord s):=
  let z:=signature w
  match q[key z]? with
  | none=>m
  | some rec=>
    if e:unkey rec.row.code=z then
      if good:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.book w=true then
        m.insert (packed w) ⟨w,rec.row.bill,good,(rec.exactBill.trans (congrArg (cost s) e)).trans (cost_lap s w)⟩
      else m
    else m

def cache (s:Bool) (rows:List Row) (ok:rows.all (valid (run s instructions))=true):Std.HashMap Nat (RawWord s):=
  let q:=quotes s rows ok
  DiskCovering.N29.Lower.B17.B17Unit22.words.foldl (insertWord s q) {}

/-- Constructed once from all exact raw words, with a checked common quote for each flag sequence. -/
theorem attested : (instructions.length=939 ∧ charges.length=11534) ∧ charges.all (valid (run false instructions))=true:=
  ⟨shape,verified⟩

def raw:Std.HashMap Nat (RawWord false):=cache false charges attested.2

def threshold (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell):Option Int:=(SingleOrbitFans.Central.find k).map (fun t=>
  ⌊(SingleOrbitFans.Central.roof t-2*(971/100:ℚ)*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo)*(unit:ℚ)⌋)
def thresholds:Vector (Option Int) 471:=Vector.ofFn threshold
def chargeWith {s:Bool} (table:Std.HashMap Nat (RawWord s)) (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List Int):Bool:=
  match table[packed w]?,thresholds.get k with
  | some e,some b=>decide (e.cuts=w ∧ b<e.bill)
  | _,_=>false

def priced:=chargeWith raw

set_option maxRecDepth 1000000 in
theorem complete : raw.size=179256 ∧ DiskCovering.N29.Lower.B17.B17Unit22.words.all (fun w=>
    match raw[packed w]? with | none=>false | some e=>e.cuts==w)=true:=by native_decide
attribute [irreducible] raw thresholds

theorem cached_word {w:List Int} (member:w∈DiskCovering.N29.Lower.B17.B17Unit22.words):
    ∃ e,raw[packed w]?=some e ∧ e.cuts=w ∧ e.bill=SingleOrbitFans.Baseline.lap w:=by
  have found:=List.all_eq_true.mp complete.2 w member
  cases hit:raw[packed w]? with
  | none=>simp [hit] at found
  | some e=>
    have eq:e.cuts=w:=beq_iff_eq.mp (by simpa only [hit] using found)
    exact ⟨e,rfl,eq,eq ▸ e.exactBill⟩

theorem soundFor {s:Bool} (table:Std.HashMap Nat (RawWord s)) (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List Int)
    (yes:chargeWith table k w=true):blockedFor s k w=true:=by
  unfold chargeWith at yes
  have valueAt : thresholds.get k=threshold k := by
    unfold thresholds
    change (Vector.ofFn threshold)[k.val]=threshold k
    simp only [Vector.getElem_ofFn]
  rw [valueAt] at yes
  unfold threshold at yes
  cases ht:SingleOrbitFans.Central.find k with
  | none=>simp [ht] at yes
  | some t=>
    rw [ht] at yes
    cases h:table[packed w]? with
    | none=>simp [h] at yes
    | some e=>
      simp only [h,Option.map_some] at yes
      obtain ⟨same,strict⟩:=of_decide_eq_true yes
      have eq:e.bill=lapFor s w:=same ▸ e.exactBill
      have real:(SingleOrbitFans.Central.roof t-2*(971/100:ℚ)*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo)*(unit:ℚ)<(e.bill:ℚ):=Int.floor_lt.mp strict
      rw [eq] at real
      have pos:(0:ℚ)<unit:=by norm_num [unit]
      have test:SingleOrbitFans.Central.roof t<2*(971/100:ℚ)*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo+(lapFor s w:ℚ)/unit:=by
        linarith only [(lt_div_iff₀ pos).mpr real]
      simp only [blockedFor,ht,same ▸ e.certified,decide_eq_true test,Bool.and_self]

theorem baseline (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List Int) (yes:priced k w=true):SingleOrbitFans.Baseline.blocked k w=true:=soundFor raw k w yes

theorem sound (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell) (w:List Int) (yes:priced k w=true):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.blocked k w=true:=
  SingleOrbitFans.Baseline.to_blocked k w (baseline k w yes)
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block000
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&4*&uC6cZ8/L[4/A1ps1052YYwIPuV?G7B0I+_Hm%2^_7c08az;H%R:CPy=XOY?/E@(d~J,9w/QqKzG_e*:ZELiCju$h&sD6par~Wa2:c[fULBADi@tY",
    "e;gyUY5B@QlTxUQ:QjS7=&Nm/.vJn=5Cy%9f?t^:fDrnjL#ph&%z_/6deDH^o;,wJ.HD,8C;Y68Z@8n@-*toYz!xJToEr5[7ZLMSkY]?4J,tn.Ldjs%Gf[#_",
    "sz&Xvhj2h]Zam1u87^c(dJR(vo@:8:l)H]z5h0Pxa1hbaGM_,[2gZV9&bGEY9A6t.$z.Y5Mr2+OkOp[?$9K%()Iy-3Ze~0:PpEE@1&qoNPqNpUDrN~I-a6gO",
    "DVASK;D:F#nHjGw-Mwh%KLqz78/%nfyb!sk:nspJBM$1&nQdlT@_^lJd-:$qoKHMa4@q]q]%qlrNm(GTCZq#0FqyJYmyMasu?_K6iC:Z$yo89I)A6Nb19LV,",
    "cO5V3(tm;wjZve9Ko@?hSj$8~Th2#B7vIuLm[RQTvhp/Wd+Hmc)_p!D!JRGPi2BTnES6~K?ERloA6QY]5lE6pN;pVR=eglOVECZWB77/GkC&j-hj2)?Dn,R4",
    ",@vJ]lZ8R+:d?ls,p[P3FcP$"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block000
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block001
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66A_:+MuQa-1OP)N[+p#KjgSS%Z^Sp@NWK]WUI_tmm&Vs%?z$sf,K&stOl15Mxq;X0&I__EcGsDz@-5udb51tDSLa(t?XfZ/faiNBQ_%p?n=@UV",
    ":XWre52_!L$Siqm(dI@HP(?6ZG$3:2BGF.$%Y]1Ow^HL;PhxyPPwhQUs5$rj9k$H,0LO.bf,SA@0F&QQ3AKemd[yOZZ/uoxgPLLi7(=WxA!_;Pxtj&GQm^.[",
    "Y:i#rKZ#:RWxEQ%YKamjSHjAwF.SBg(4O&3TaPg*zYs0bWqyzc[p&.4C*T49oc6%LP-.x#3_U.2i(+S~L;vqqsKLCQ)6~kZ-!/N(2qixYgGtT9CSuy(0X5^I",
    "I/~hj9o),:[M5qn7ftB#;aCjDcL?8U.Stw+wmNKXPD$~P/u^r]&x[%*M%HDeYbq*A[&6HwR*w7@R@Ww~m^3%T/$3yj(/9td47!QL5j.LEm6sruwuE**j)okY",
    ";9b~@aS/;)=Thxm1EuDt,pj:,ONsFf5BoV4W1YpgRcoFspdDStRi=nh)kn^5B+_@/UaSg2Vn~[JRf%:9x/w[&p:*advs+ErQ2yBInCho)k6cP+Yn=#MT79x~",
    "/6c6qGkRu4vu4o/0m"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block001
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block002
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&3IGB86A/&(Q*#v*0]_BLeZMegdu^RSE:5EVDNpztnH#W6tGLbS5$TqmF@TN7ilNy$[5@jZreGf@2ptW;Dt:*m+.~Eo=j~j29q99n5Si7[j]GQ_#(M11",
    "Om$T!sadK0yJ%FXr!E#V?!d0v@yxj6!bPBn6HA3SK)1MGUQc5D],?Cd$#n,S.!4)LZx9Ty?%zlYREPwv&&Uf]2p+(YfL+k(9iZm82nK+Fbx2z4CnjdWyQ*3Z",
    "(v6X/tOw#)fwJ9@SX96f0b7NY!3.WS3Aj&qfNhRg54/FPbjto9^Mi[J#1r5F1XOmw+UgEOoQ5%NRIOyU/wdrqsKVW*r:m6jiGcl$5K6o+29uKuE+X3B0Gnj;",
    "rw^2,0p5vl:g#:rswA_h0JySn26cy2u!bYzGN9xyr_f,6$SwgH]mqTi8)/O-?cP1AquSMSrT7.WyLl~X@uW,4EO1GFQ0&pc.fYTg!VM5a+r2$y+2h3$)$P4/",
    "QTMCr0rH,d//#.Kd+iBcClm9?OGWrB*X2Hb3zHO2T=?xer$)LzwUgyeG&&Fnga993v/Q6~VOwtN1#MxkmzA3c#@7^kEeVQgMcTjv65B:j000"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block002
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block003
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "2mw./lK_zy3IG9%6A/#%Lt@-b1z.uoKA$j9[:v]#$QL8RG!NB8336iq,00KYHR)(Kutnl0JxpeSe)HXSy=iFT)5lQhBmoztRx:dKeB;bfl^-6-wEW_-R&hfB",
    "iwxWuZMQ]Js94jPa.r5(Ic*sw0]zv]]ccQz9n(~f@u!NV35=4AF+y]wWh.1S(-B$MsG)MHw]8Q$G[rRG)=z/6#OyfIKc9!UEE;0m5~F6u^5-~k0WSRmTep$[",
    "gs^$xj^1-[tSwCcolKm1+;e1oUv!p!*y?lkj1%p1kWgylFeG~/b8wBqC&_9K2a!3eZH+mIs?x*wc3:0Lezzud@7-kupsgGR&nWk$T?z7$yMaYesAdNKE7c4V",
    "ABgb*rBAdl?U-!@ogJ3VY?B9+vQssR8:E]U*e~j5YMn7%pCRd+:^)jJod:&)zhTBgsRA8n[HbfgL8B]0ze6g5(=Vu=5[^o97)&~;!Z0SDI(P.?.:X4uD-x$e",
    "/2E#yh#[E;*zrVJ4g0noqDyhc4S2cd=!%tC1CI8-GpW!=fPF5W(%Ws&sPP0^K;IxH7w?wTd4,%HD#rnj6D^y?X^DU7Y!B2MFl+)dR*vc&%A#e5#A])F(b.1]",
    "Q&f)WGWSR7Q-P=#-~-])r9?BhtDthBdD9d_08vA"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block003
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block004
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ5+SBMrB1?@Wb[~NTi0qTYc,5v2msqTgAQ~GWD)kJ=Xg8yB;?OZv%Enq&/mbo#9li%!aWkGZc:wV)qAGW-8f(7+b?CKiXdsLZt8muH@[Sm]Z",
    "cR6_@LnE0f2+[3Jr^f1p?Fc9[TThO[FO99^ESQo.%!^SK0B3]rJHBoiQWXcD+^2OnFQ]&&K=w#MC+rfDG?uYSjqFp;A#Kt/Pv/C5YDF=%TSc~uTc_dE3L5M0",
    ":UV/krz30umY6:2J8eV#Q8sA&3,4CKQk)=5rET;B]cy2YpPpL:9zyi6MN09r^NdH)N5k;/,H]+5*rgX6fgsMzMd&[tDg9uIl-00a+xG.?$hf7dI5p~*7ZLWW",
    "2Sdlz)jd]A(G0-(2;b]U7c_uU)MFMxUZ72Oo)tb(&!h;Q%5rBt[eEMQJbfrqBdWE,+Hnx1ONX_@4Bz,CZWHV,g;ihcsMN^(b2VAk$S/I24]ui0Zrb/MU$CKr",
    "&wUE0u+DiV,P!OrgA/-d6#EfeMOqe1JaK2fIPI=9[guJpzbPyxUelmF60-IP#b.HfR:?G^hWtD;:R/R]gO_5novC+MM!.n[==uzm9s2z]]-EUh?rQiOw7KAn",
    "efiq$2KjWsV6!tE%ebUX3t60rJA%tG]w3OEe82*gF8!XEK7QgD=]$S@TFFlnd^Reatt6nnUm:t5rPS^;s!YF-F;T;vrGjxZY6^;b%0(;=tzxy9,_:Puu(#Ym",
    "1V3PNeHV38R5-69IT(1$,aW@U07[xL1#aG8!kkk=@v#4_z,K.fS^j.SpCSw0/!jG6evRR1L/4Bs7IsKH&(].d0;rGo"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block004
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block005
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ8/c5oII1??*deZMeZcHSx8G2J)pW1yJNzR;~SS^1!vgXS(4r~A(xzC=BaUx+e-wAJ6yxb6RhzBaqe-F6Agjv-+&-Xa]c8IgDtI9Hzn!yped",
    "W@Wd_*j_=4(N=]AK@qv4WVGFz5LmrKCuV%gD/.kOPB(~6K)exiPxY1vv@;Cto^$cIjq[s?qWBAkRGd$EWQVRApJlH&lDC(lMtU[08XWssC=9*gQ;#b1S?YU$",
    "9UZ.QpY73zw)s$0/_M.4s-X4eRf$s8m(#=fkPt-:%Pq#1J+l/&ym*=,:V^U61A-$P#Tw[F$jx_C2sz9khk*H0tMCxKFTN1^r2E$pUvp(K.106@c8pLHQPuFF",
    "pMrbNN~ZtCT.kBN?OKQJAd8?TnkQCR)U0thL2ifV;eg@w0KmKvCZ?KO(s@KzDa*?YdrjQiRr67J(V]4V.a)OZRrL/W*,c.)WQH-R%f[.*R!9bAI_),(w7i6o",
    "k#+deGFC[UMzyth@aCufbVvlXY_qIZ*$:4qug!l0R5B82NCoC3pAMZ!bqC)c!)TY$F]4z[P^pq/iokwv/1@ux4J#:%iy7ke5KRsh[wP-hXFPFa9p5%BNawC6",
    "KtUA_y-4%]L80V56,QwC/rvJ31s4(ZE,6TNU[pU_OHJ8L+HUM#AoJiuM)0_JFW(_sY.jm2,&^F-s9AY,iZ#ejT.f1BPDMKrYZnVH$GF6)ETVHeZTl;5e7$;s",
    "6D~V=%iOasqpEo(COf8@;ygi7pKcSPvZx*UaLEb_1oAYxEC_b)$[D?%Jue^7Ze~((v0z5CToOsCJ+l^Bc1sFz?T_0rr8=gXc*^2y6,K650B97"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block005
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block006
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66%,Q?M]pJv1?=ySeZN3Zgp_V8q51T=F,/^lu%]E,0Yd$RDc)$sF$1H%]17;VGh&u+lZoITit,x*uHC8fGu2&5me!kd8Q_dXteD!Vs=Djm=^~]Q",
    "#2M%R1cI@t*Dt3lf_TGPv]qw)4WM2v@-l+:2]WqtHcAZI=XJJFjMuXwTSr7pLQT,Jnlwd*]g%S=?7*g0k~oE/)qjW@#O[3dk6i2?RZBzTzahxgoQ+m:-G[2,",
    "3x66[]3WXzBgEMc?eX*9Z,ooJw=3Cnm;8FmE&B@CAkBc?eQ;r&=TuPz?zYA%:aR,I*YNs/PZVD~uP4K-mS@gHs!BQbX)yIpUxB?8!y0e/ROJ_(+J@lgSQ$bU",
    "Wj~n]n4O7P#2QvOd6rnO+GwDfm6]kfI4+s,TjCX)-oI&YxZc?)BHMuYfi+EOK8/BTzVzV/@Miz*1%5O+26*~aRTZVrQb0568NalC]g3Kkh/n~vNTyDXfM!6w",
    "Iay$Y5Jg0iRFu1rWibzL!C@^e#L9M*L=7-Le0dAp/y/_%Aq$=tB^B1!zHaqwgg:e~)qY7Ax44/Z05SM;xP_HCZrZ1,oQ,&R1,B]Ypk5;N2C5,6BH_*1:)zwO",
    "I^s=dN^crof*JiYylmt.J?eO(WQPoZz[PM9:E9b&y*%:Ey]nLXV:$RIFi9SQ4+$ABUT3P#f+,u=6QqW$P.PBtV7SuKUj-7SiuP-kPFCmZPx^3MAR?-iO_Gz]",
    "qa4Z$,Chs2?~xsAtv^w[[7HnLf/V-dQu/eHoM)vtv7T3r1v(WzCn4N3PfQ.mIzuCwoEM?hJMa*?UjCo&r2Ez&K_iRRW,?sIo:P,u-6I1tc$fhb03v?yi_1(-",
    "(R?)obP8L[0N"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block006
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block007
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56cZ8/WP/tJ1OS30[hPH2ezKgH5&[nU]hvU*)/LMjKl.4%HnITqa[gMYgKg43WHSVnt2n$Q8dhRfOn27mZ:O8kjb*%%fcDp&ooyV4nJM-IUa31&",
    "!1_2Nb519g)^h.7Sgk^Hyc$5GSI;,*m?L=DF58LOuV?-$?0!,]9de(u]eo@mnyJ++BT?@Liy:I?VLa$[0N#U^uz+;%1u8.+8cu1O(YvZdSk/bJ&(-It;6+%:",
    "nes%WSyUTszCbGY,UAF)MoM,QCAwGrFnED%FNkt_+i8Qm;E,(:Yo$75cG6kqp.SLXBZcebY7??Jztv3HLPes3PNt44SGH2&6zaKcU8[En#R(0WJ!(pF?GLg]",
    "FRuMwVy)gRrtH)b3.e$7Z#7BAzjtzZm0hQ)CpS#5qT0;4x%oYbb0^3pL$]1J?x.L]XUeGEE5mKJ[ixitga]E].[s;Ny(e[$766z(JcTN2W/c%oE]7_BECZxg",
    "O9AoIiC9%~7&-NQ^4_.zXX@:ozytuugyMvT8UJUCCxJXbOO;hn!~tD.(k(&:=duHi:p7u)GE+@l#zez+zKh4L0O;9d3o6rQbWrc7/BWv(@YkUmJ&BP8hXAd4",
    "xKp4Dgo]K:K0p9:CAsdX0I@I"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block007
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block008
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ8/Rf8541ptC0[+qQJpScS7XTnhogwRT.Ks#uamhpzz/+#JCo9B^VUaDOb&4QSB(NKTHMeRn&lSj~]Cp54QumFAy[?ddOz#S/rPwT%@wGzgu",
    "=(ZSHN=xHAb1SuGKem#:irat#!h67B^53;7uFQYMt=8=STzZSgM+;OFlHBx^EzJw*$tj&zr%atyErJ4%G=YLi2:HV99dNBe]JhF5P-dbkNLqyE=V+2Td!9RR",
    "+K*,xSh[A!^4gruJ[zQMr0%Cnq*9VE0n[6?.[e5sZm:Zq:sg_Uf0;d;2A2Q?-fmYl?#_Ym%^2JC;LALHISTl,iH+ifsVU2h*:2RQ1:Y;S)d$Jjc?A_TRqdA$",
    "xWdY#1pldW,tMUyo&aq02nR$CS])*ro*8hb;X/j;Od3vYDe[@W1Aqj,;V+zXk3$Y@c4O-NJ(nk;4lBJLWz8M#EY$yHF9Zl3iSZ44]!T;wIouZk!E;o~cNkF.",
    "=8tmXv[1QPu6v)$q;?l2QWcX+xQ%)suA*@Is7Kf(wKob94pZG*p;3NeeXCn^Y-//6v$rU_;n31KZTbzyyPjcha=G?C%LK_oWhs/4]MOlIsl($%*3_.gBwuQ5",
    "I%wjw%.V1~(?LlYP,ysn)U5N,vUgV+^L@y5g+?0xLgBw(P)Uk/uNa$i$m$kY]:z7$.n]NtT;JFJ#Q27t81#4ILT.dD]g~:uQB!kMFON&v02"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block008
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block009
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&4+sJL6cZ5-R)[iA2LNIt[+p!,T:T1%(Zyz3Dk=kkb=;F;7HpfVAwQR1-j:UWR(~U?WiIdMk$%/D[v6:~;D!/7ZO;tN:K0UBV-?d[3Pqj=:.myC9PgbS",
    "5HCl5EHcSv4fJqgZ7JFp0=G%-JQPH.GBfQF#.eOGmFg!KOr%s%R$Q=_%i)4PYBA@xvrkRUyQBD#e:NQZz@yS0C.m*!I=50dJ$C1d3,R,C$f:t&v_!?U.5H#E",
    "HDYbqrZSaAu2/0evYJ[yQMZpvkL^k49%C[B%aga:g5HlFd@zvI*_wW;T%Q:Ar_r@]vZAHtnQ*blBwuJ!uu$kM/jv@:YH[ls(wQK+qG]TNq8D~bQw*^N2pu3U",
    "67a2*Vv+WIvhZTO/dU?!:+NtKR9%M0=-&Sf%*XNqaWg3*Kd,]JkFQOo[~e~Q=u&cl?Up.W@.za)?1(8X1hcUjs1$@zS@~*k539Pj(&:5;e.Q7Asf;voDNn#o",
    "7BA+q;dnY^qf!txWHi+Qb=z949W@S6W2Dxjs/][Ao(,vvhl%0rQ4,Nxon/4a9J;n*xlfW2D~U[1KEwzeP]Wr$y5n~tqmV361C4#]vHJT(&]PHjB7u3-&azb#",
    "@L?PajHcrIhsJFw00Xbnn.hEjsdp[fh%^gJVa@976B!Nj*w]A*x3Eh*nDysDE:7oyL0W,(aM[6YsK%?Sflp,aWMx,z3hf2iQ)t0fd7Y(?#EqRkOS$G3ev:&B",
    "3F!bf2@"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block009
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block010
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66A_:+RdW:,1OOsN]l73*r1Mkx+d?[pytr8H:AAfgx3:LhnDIU#aKRm2O1z)8pEm/Oo?(1v;t[0ffM!GhDnit,PHCG3yQ)MQ(Z.Np#slJ5w@_jc",
    "=.gQUR2yxXKr47z0_NKaN@G;8x?Mc9c!6vsh-n[~X=k5k0)N_vr8-Eo(plzfU7jv:h3n-?6YEqX)lAuHMWTbhrj9E=wo:6v:bY%Kt6I$z2=RQDYD#j&NV~2*",
    "uKix~t//pz;9:us1^8R;HA%(]cXD_eyH8ucZkb-yYdjiG.n_j.LF6Xq,Y_b)fsn!-Dx,JP4Yt]zFklF[AVs@CRyT;eoz(A[0$~316sfFODKmWXIbN%o9U[%G",
    "5005&!mE,P(2cZ8iQ3q~88CPHAO/G_6eKnP[#fAH3E_^Xt_&rJ3v1e3Y7kZ+JdF-J%;r.nns7H+CL6huUOjFyN:WAiR+_&fhkZC1NKH$kg-no0+/wsO3fq&^",
    "Ismw?v@#8/00+28oa%$*A!Tw~KXMiD&xE2G380lynO4y&3sT,NR(%;&q@ceTf^z$+P/CbD;MBGaN6=83EU*rffnWgn2ltV:UHZ1Ov-m)g1dFC=GynmxmD-l.",
    "+eu+L002j"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block010
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block011
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&4FCcA6A/#%MN.@N1pqQMA4f1^0z(zJ$k7S!f7NM5[LiGKVOWS]V)5#Jl)J7x[6x#V3,XfOI.8aAW~,8A3O/1OoIth+9F)z11pQ%mj=VYA76xS%fC#?+",
    "T8o)Mz95xIo-z[H9;T.s/@)T]GQLG(g&GI@:SkH+Qbp!Yf8J:Z[q2P7mNk,uJPp.-qFUBy0iWh-/3r=n!*vW+y-o3w,3K/E=on0A#Rzg04-d31Vy:j8Xh&tc",
    "PUtrIqZ+6@c!S8ksx=BNmn)1cBS4;#o_Jy*fz!YZWnlpDDaS*kG$)E&PWIYPFq9fjUn/r[1.JqzCUrzQn7^E,)b~PMS~d4Nx+f2M%:!VIy6k$G#i=S#q0]ye",
    "A4]jUVhM,:?y-v7+THz,z.yN]7zL-2-L5#.Dx6qmoXc&xp@M^$$t#tlu7S&FG7t-qsTuXTlm]86/QsD=bEpZ7l%X*~xW%O@a-ej51IDPK)%Q1Uo@aL9i@2Mi",
    "dwfpAJOlaoY+_K!cF[&_Su?#P00]T&D&4%05SATR=!)-$RfVaaY1GY+w&])oUvDL!+Ul=)jAQL]kWgylFgSZ9b8wBqC(hdPKSbf]wlwA,tCj~zvjD$V?^::v",
    "!aP+2GSR;(c~?Q[bZ~/S;gbS/R1h2bh@.oDD/y[=0Y;"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block011
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block012
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&4+-VN6cZ5-Wk;nk1psm+[+p!.c(q)xF9B?,;c^G14!WvRp*u@/*K%:N60W9%&#U&pMIbEt@_,EvAqme(Y76^e7T.d#WMc+d%IFxJwfgP[9unZsU$kUF",
    "ZYU#+0YFp],v9N&NYP~)&?FAoR%je_0U5LsORUyfI)ak;eIo9DZKk28C=zjrnm1H:aat:Nii/,ue,lLd+tcu(JnH!wg)r6L.!/&8pK7rIskiT4Ok0~TDut;:",
    ":vhIAKLx5L]a_L7@/#L!1rM2P35v;,S+ob!zD2vwLBAS:,*,r_JMaQkzJ6-;m^ZVn@t2MaE]0IewznG+6qv,fxi=bl:(n_6MB&oumSh;XrrqQ9rqP,Es]A:B",
    "6@tz4z.Evx2VrA;dQQXI2Gd03po/]mm3aOlyB&wb2mod7=rLDN#28iD&80dt=K@^QzTKdur4)a9wPqbT&u8w:4Uh_.BxhxGfy@_Ih+j;iodwbQte,bJKMv7.",
    "d)MTD1OL8gZUe/DM-2p5ZMG[+]cM]gT)KkqU):5p%qTzl3#hem0f@1/2iE;:!2+/qh@ZX.%00N)00cMlkOzo_WARV/%@m]U$07.;3w($aEyY4pOUVU,[,.6L",
    "&BCz)d3bIH01$R=TxJ!1m^1_JY06E5@7XNHVyGR[)syDY(kMr4eTj=V8Pw.iKqTD_lW9&=Towk^YbppOdw7yq23P/BX_*l(Zje=1/uA+Y;,&BLs:5D3(4/tF",
    "futq.%j$[[yr41z4^]g"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block012
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block013
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&4FCcB6cZ5,b!Zk91ptC0KHnfvA;xxupTyeGIn:Me.9g~4(3qho0DaeEGE1tZ.oqVuv^nukpm;%pIwv1Qzk-BP*)FCt%W-$^)rbUL&[3(UoCRZ$/-~S9",
    "X*OFKIOcvHJ$wXdU!MH=sE@P[hq:pXSa5W-aoxTrEE%VO&Y&j7&Hx#Cw1~d400g~q%5L6BojjHxy)6#/p,UN@iXkFGFK]+IhW*xLoB%]&@Fl3USyC-&E$_46",
    "/uE;:6Kv^94?~BSKBA-[NE$*:rHkr[y_^8H5MEf-F$Nw0iJL%uL/.sGZGKjsSAB@ZuF;Pr]u*@64xJ,nR8CLze829,8Zo,-WR$@bL13i6dR-uqe&^5AU+J[F",
    "?J:2if(2z@#ZVqoG;v4.pSyIx03yGzi7N5=01tZ)%Ek~LtF@^^(+P?rJYWJV+2^^^NNa0%KzUo:GgXJ^jN)-ScWiN@SMCg_e3Bwp:kcsVin^85x[Ynm#N]iL",
    "sna?R!:FNh[p.3y6fh0y2[,hJ==r&KQhiXSiYVcy+1&JDt(nZqZ6eEyv.KM3M-~2=f8FFk*t!]6GTUy4!!EI:InAYQy3C~5v.^^.K&&wt(ME_^LY:_v):?q*",
    "&?QaMfUI8C1jcidn4vk-qST#Gj=CPaVQy?HVeuqRAQ#]t[j7)mnueWSw.d3&2O*%I$i2V603b2S??48C$?(u8u?mNdzxS3kX,qz47c[9%;+7JaDTbok9b963",
    "G8.n3%i7)c00C"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block013
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block014
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&3IGB86cY~)L~^Au1?]y-eZL=3KuwHT[T295W!^PcTb@D7msvijpHWyVJ/Yl6x5nkH4FqwE6;n3Ckh!(RQ4E@^EsXSaa+HxGw~@#QD!E!q7.=X6resaW",
    "2*A8AxUjV^]rEXK9c1_?VFBb$98F@R=Y/3e,7:Qu+#RtGFAc!40RQyb/fCmb$1t^ewCY&3#a~z-H~+2-)p3c);WX@/n9Y2QukzGm2~_Xm6?XTI03m*GL;%!V",
    "TPDeon6-5yTEjIq8VK,~VQ1Hzm1$NSMO-:jS=nLUKmu:~hap]CgEwB5Ai-EUlZ~uE]ccRVB;Eg1BDrF+S6.K$@S_MDhM.dLfa1y7!GBlsI-TwJf,L?f3zmYH",
    "@iQSL9oWt5c)91Jcws9IxBff^9ClLTolb&K2h!:1]kGi%sPF(HjDbAbAQ$hR$GL?vt8,(5ojH~a4Ybz#2+g!cLrQ;qLE(]wnXFB#B,q802YWc(VjsH@dzKq(",
    ";VFX6)#LdH8Fi/!=eu/VzkPO)uFN#!.CIlS;K0%%IK0hB:iju,%*&($h16S@^9gYmilQZPvW-(B0R*SP9(ONUY5Pv?Ya;n3LU^8t&T@b*Gibk.cViG_*_R(E",
    "L)b3/RSQ[i!N=4Se$kO(VAmXj8y;Yr7QWlK;MpjzN^b/Js9I=wD(f?dMyrxM+oyqW4_UzY03"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block014
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block015
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56cZ5,W[[CP2mnDd[hPHBR=smJhJ$%UeU.b)=E.[IKHF_q?$otz]9oFr2*8]=oQVUwn_lN2]%7vpDdC2I])odA?+dK0Dd,/8fRykL[jA[#DO^P,",
    "VLoVc?!yPRBF6!agy%!eVhBcX2CI=5WM#PH]U0Xy?tyP/zjn$4Y$ejNCfUf@Q]35l;78Qv+Jg8qqMGO-kf.k97j:E@Q.wi90mj$=8,JwbeiP^][tW60X@wsS",
    "E!F%RVM29x$#8&QF&tSl$A,ye!:IUGJ*a6~6j#-I],M*-wL/7equfxyp6G3RQ:Nd#-Yy+&.w1Y0M6Q:%I@UjuqtKQ!Uwg%R(3B,z(?QSrq9+eYi(6I8F0h;b",
    "7Twz%o%1D#3i7jta^lCaDSrFnZDpeS91a%^Y6Z&o]O1[?+;d6*cGsB/Jf4-ul$H~HJpB5vl)Ie0i6N2990X^SNGsa2JK^Piqgbr&hU(cZNyvAHIew,Ab$B?@",
    "7b)78cJyor)4wLWzJcGb3HjAXG2^~x&je;s&ev@F1bjavdwCK9n,rqs-5W-8)(4rGoV$ud5Ve[eL%1xnCE]JCpw(d[?uy*C5W#osC]+6QJWt9.nL%qMg8A[o",
    "flX-6@[~=P[5IkL1uar$iJ?.S$DJ$@te&8+vl&RGNvl^%AYcBtbFh2vrU,rDw)!sWEl_etkmO.G,+1:Q00gi1pq_mKSW_8.Uj0ELm.-FGRm6WZ/g5NhIwBPM",
    "AES6$;CWasBy#xLACk$5KTOEHk[EGiiVF)j3#aGn=lNv2:Az#PK]1(*i15Q7@~Lc-F:tcb@n7P,0J*h"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block015
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block016
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66%,Q=M]pJv1?=yTeZMdOh%$q^)!)%y;f,.dHn+?Ul8$_8A$=A#KA~ie2$Dx3-6pMm/7$RNTAVTgHs)uCn/OUwcg+/T*^ZWz)HX]?%%KH~kk*Qq",
    "Owy&i-]i)/U9sYE^6tFH=ho#AiL,pCUwXC=N?pe[O4rq0[r%=)awqH(J-:kgcYjz3WG5p#=lwjL:Anh)L6xF9rKE,8X~]wnBHNdjruB@;&PK,leab*[kZsaF",
    "rrcsgdW808[(n!v:#_dHKY)zm/j9RKwZI^5QYn&C[*g:P,EAMaJk~i%ebGuPL-Z~~WPTm3b^:oE&c:6HpvxDNM-n;ZbqY/Y?Xi4[QKfwCZz0Fup]~8Zjd!DB",
    "mfq%?G(z%y[9S*7rrw@ha7w=).[r[C#@_A,+bQdP(^lmcB^jig.gRvz*k4GR$icnpvW#Xj3lcF&hvdK42#+Cq.9lRC*@#xi;5Gk9mJ],WwXl.spv8,yrBQvd",
    "YE/^d)SnD?DZ^^ny(zET;2xoS[[;&]Q$N$FAc-Q0s=wMkn_6Xo:Yw#ivYeUq7.hNLoBKoy5!Bk=Z8(Th(&5]UgE#&O+l2cIx~$:nrc#6_s;N1WA7vAnY~7J=",
    "m9.Y)ku3R#zy^Ezc-Ax.O9w_;x6.M?7By4U5SKT:zc$Kt:Uf]AYnphx=]08WW:*wx5TjHIM&78hOwEAP?no&f,rx:,R!V&-j@NSpzzLtF%h%_I1-Iz4Q-I3+",
    "Nav5F%+)^=5P3**E,dKe$lemqkDw*#!I5SyK9h&7HfI1ES0TfHhrr(3Cv!smb^Se3ZLs$Bj)JmWk%(n7a+LB,WPxd+0eO&4SNY;M[gwn!A1N#*(+eeM;tuD+",
    ",BKAHIj**SQtq!01RB"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block016
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block017
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Mi^RA3es1?=sd]=*YFU^rSWHQTqN]eGSKmK?jB+Gd9iZLh%NE6bzl#dz]]Qk1cB4)knMw]:.2E3V@l%j7J]L%Vm/Nwr)hAdgoE:F+5lB&FQt",
    "pqsatSW_8.Uj0ELm.-FG)kJ;Zx$+:rj)-Xmhv;oGv/!^.E_10Qq~tf;oWD~5h1x8:GEZ@g#jW*ie*$#6Ij1fmR$=&mLnHAf=fG#hlz[/&Ui*&tmRvkH+hwnc",
    "bK/8w^D%zI*2!%qqMcO]TJ!pwwX1BWnL6a60Ei[jASBL)5_m0=NfwtpWVivKlJpM!JcaHb;U5iNY*LGj-5W,/GQxfg@O/poR2Z:ybgD15+IJwz,~fOAl,KQ)",
    "NLnA:=61E;pXt.nf;r[NF$,Co]b63qIG1aN52)a$3ZFjciTOzdF+yag5p*E3mG3Tm(:+CxM_Ri_ah1YGF!7eCdymL+y#_ki7$!?n[NIz4y94vrhmrgjmqV$]",
    "wQl]M9fELZa6a:Dl.e.wmA;gT7P9;(Ye?ZDx5#V;TGuj(/f%4RftB)2HjS0bJdG_qp=;8--iX%N;y:?qf**L+PK&y!A!hD=m!BsD@XLL~iB8XguPs4eex*(e",
    "D@M,Bor7ccfWo5#6K9M^s2eqFW.EP&CsNI0VE]J$iL#L!R0-3#LfLN!5]6lV5[Bf~hNjWcOyIS$xQ[)bBy&&qWe0qTzoNeo@B&~,Z.y^z9Q%B2[qjZDLdhIL",
    "=F~K5J@Iu&5=:L*pJkE]d]exn!)%+5u(N4&X=y!~4]7)i93.zAE*4rJ)#7Egv~^sdcDDQL]^i8Pph?~e[_bn+Tz2bsFKAFEgOj?D[K:nj8MG2O"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block017
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block018
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ8/cz@la1ppyc[+qQCp^V.T!1?p+^C/!T1TPb@gg:hMG2L1_%WGw#vY[6(ckVq1bjg.H;9Gh/!z4ZP9Kj=cW9d_o)m2KC(y/O9f(W:TiK2C7",
    "eM,j=G#2Q79?Wrk&.qQ~l4=,%Z6_w?vYfoThqT;zrq4AOc%u2gh@swf:fAF%)I4vIHG!R1c*px;C;.EG22)k_u%Qv&bbGCAR23)tHr[&219tv4]+srxPRWzD",
    "O%8pj!)=5jQ.M_,J7R#7A!86aW*#$tvnkqB36o)GQJA_B02=6gil2T5S$#a+#p.0@#12nvR_?cX^HA.UF*&m==gqVbKwC:P#t8TsuKke==_:_9]aRzNAk1@j",
    "jTJLn3Kvl+yyYEVA)D^J[HV;LmQV4/c_?OG[@~XgBZkYQ7U-zRoBYr0JlRZ1Eiy4^Gas?QT.j8YCzFv+:?eS=NBXn7/ze[2g3I2(mIy?zvh6c9$1=wnx69G^",
    "%y1F!LM%_aFn,K@AiDP)NPFmvylnG?Cz_2ogqtrRd5IMar&0l#@s8eMU36VR)ort6vRVc*W3v0/%:-5A9~o=,?7DXyGZ+.2Fdv)Lvk#YH!k/Y1RKf^NET3U^",
    "g@!4#sQeG2xve&(W/r+o$pX@MO=!6sHdA&gKHMfTn=~ITbk%iMFB2^1CdFK]oTI9F6(&2TqVBF#WdH@0OQdukeIQRG?_=i8!OWorp^Owl2)sOA%p8&Vt&tDM",
    "kWOa:(e#ly-CG3ZA~wVKuYB2?]u5rXbJ2ANyZs,[$k2%Ol*p7a%znlp&ln!WSkz[N*5K5$]e,4N+BLQV$?kM&lX6=Dr=rK3mxj--sQpTq1x^UI"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block018
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block019
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?578Vv2Ay5@-1poj5pHDDA7ljejW%~Iw:yxSCfkRGYy),yf;tag(12P52%F6?Kf+]4Dq=~.^DTsS^3kx=!CR4PgAxdi2.H%m(q2qi3gf4trl.i6?",
    "[McGy5dNs]s]E2JZ*ep+05kCK+(QElH*HhZPDZ:uAhybLN(ID-&_yO+-w~fWuD$L%Bd~m,G?t5p+z[*xW8*C$P1#LgmVu5,6j2Y%kAdBtnL^=x$figZV&P=U",
    "@ZXEelul/Ozh#((,yfQ,bjI-,IkWq*Fi2Z5(.taGz/I~DWeJl]TV@5xr%=uz1,1kKfYMhkbO^EOKIIt90v?+M*v(I$jtj3Xr*sCS]4wF_mA;fUt$$-Fj2UGW",
    "jo_pUcT9M[Uoj$q-b?Nc-*E2kS32j&Gk:1Mnq4s2Vp_lr8?T*WAK4*kSoLlY0,POdBm^h%+vyWo4p?&fPpDXG+a?xfo^[=kRTtQz./a4dZ0~bre]3NxzT.0N",
    "A#IfPz6,U$AUQ,5uiMCFW/vcxA((F/qpK]$COf8@;ygi7pKcSPvZx*U+vVyH#$67l^3*EN?!PSSUYT*):#_FqhDZYAa~jlhrpbC#mzQY~fE@lYG[s7C$Ve0N",
    "+8:[wvlP^eOA2v4P!uoN-+?J.gAh79^G=*D?EN4F6r4]0lvj_0O;K?1nVzcZ]Kh2PZu,?1?W=ba!AGFd1I5qU6C^3NJxfsRMLMfhr.hgCSz+sJmSf-tGQ,AN",
    "U4$w%idW9xRl-=l];mG!)0c4!%H0x_Tf4f_:0[R%;3e*JH)rr(=nO0EQ/(]v&-$m4rh1In@!Fj&r%+]!EhH*W05"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block019
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block020
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Vv25:OTv1poj5A8#,~idY/%YqxC81M04(S[+dcr,[OpYHe[jJ6U_:=P3&56UURRTFF:4&ev?.]AV=RlFEN6nr1i%:b^+_wrvEQ1bSMn@Jso+",
    "MCAc(7b$dfA6)D=RW66e[3?=@k/18gDFo];pAMaPB?h:?U-l?DZ7tyn#juj&DTP[]K,Ly_eE_-KAMbu@UnI=24voE8j2layh]g9T%!^X8]7~oG.LPP&l^=H+",
    "l#oVx9N*eM]:SQIN*PX_U^mS2@5;B#0pZ$Ss]SBz#O?@Rllujrg?MQR0fj~Ur98N?hzE!FqHQ#2Os*)*ou=+pY%f@W6rbaXP5MaU!6C@iF,zCzd-#pJKJ!v_",
    "*TEJr%xkP#O^qXM-Jhw/-wV8Y$KO#obm)9:k+HRK%-ZLM,,Qdhw=2)DOc45imir5XNHaih6?#X-FpS7~BM#-HTjc_mpppN/=2&fOJ=f2:jdHr~Xp=%?1Zli(",
    ")OjdEzfSz7#ua*2]2=Abbsz6FSH8PUq]Hf+d/2gS;4)qn6a.u$m5.n~l-%MP7swCoO/%-/1=![J!W4Qoo*imwbLmAP]x&p_(Si[NNywM4ng9dXV9]!&manD6",
    "P6/0S-2UK/$?m!JhZ$0,B%uoG)e9r:j^;&A.VuHjU.~oDQ#GVbh@A#E3zdZk7-h=b2aApE?,9MOku1RceU=e3MFc7G[h=mVr%agw-nqG?),7q$)057]!69b@",
    "aUjaBr0/+aeJ_%WLIn51ow[;,s4MZ2:gjXA$1*eSM3TyKhxK%HSdvFDp?mHa4)*tn2ah3pgIQpNQ[PPvxOi?uN?;#^1]H_"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block020
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block021
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ8/b#xXL1prY)]l73?awJI$?dgd%7eWpAJMj:uQeIDT!p[=:RHZk9TE%dzQRFX8t%Rp)?Wxp!p%3Z[;dzaEz+EyO.Wh:4aqSXFnixjlmm,?Z",
    "Lj+pw=bKN,r6q)N8m~-!;mOc2?6^1Ayx)L=S$#TxgUi#,KK1QfQbFQrjHOOcl-qc05AghxwZEpw)5Of6H+6VC$O9-wHoHdfE#:IGhFiJ;0Q^6=v(PUDWUzJL",
    "JJ!i./~e*sHr*rUmzX4ovx9@-QnM0jn9p0NZ:N):MzY:WnC,RZlpXRxRkwkZN@]RGACVv-!xKc]!?,^_e,$jeD$yNv.;h~K@!~VobKtq1%Z+V0li$?_KU[Ft",
    "yS*D1mH(~~?*]_t,CBPNgF:g*avi^2?uhO1w*Muc]a[&UrgX4PGC7R&f9x9M!W^_+f4u3A1QR:j0OJe^umv~nzsv9tjhnJ$!(!!%VhGPFP;/DDQ.Geb+d_OY",
    "U6KzHtj1HCNDCg7vB6F)DJI2=+V7gjnW4h;1wXmSSWnBkc!tvozh_6dmbOc4BoJMDGlykn674ZNS6,..,E9SXGp(b@V3$h]YLhoV.=Hhz3R[5XWW(kd[i~mL",
    "RM,#vr&I2.J+.acXiu/88eFct0/_z~do9;AoJ$%e8*Q8UJg,Bf/7r~o+u&_y1PjcR.05Oo7ozd%U/E2%R:lslXTF:XW@2!$PJ7K$ui4OZ29uXeIilLn11Bf3",
    "oJO65v.&6K01o&@b5tKT2pD"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block021
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block022
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ5,W?)!51ps0r]l73*0[V+rz9cjCLnrP+s#),qC1ErYwh#]57Nxvltok)lMJD-/9oMRt=iSnivNTj5DN%b,1EkUPgGtRSs1?VhFn=U$:X,wi",
    "+bR8b3#M$eXaE9oE45_ywvxhgwtxd4J:V!_Rpg,I%zwrI?9seTdW*,c3&i(a,1L_7%;s(0DV.j:Or2H9f&z!99iI:@n%tj?mki1=Bl9)WiFSCojxw!l;Uj7l",
    "$oA(r*db1KaK0heU=,2zd8$q=N4t~Dr)d7Eed*p/r@%Z3@qNkj%R/l0)qR(qB]9BfT7,,LrW0(Z:rgN8OxbD?W[n/g9k2MvpDo:6Loys7?5]skp];CCgvM6l",
    "bu+N*K@,@9v,4L;gJ0rM?lmT0*ZMI3/2vPdVe^[4aE6AxJg)I!9*BRW;yFtbuKiNI0NCljpzxne+r_HrI8,o))q8J!#)R:IgGtT9CCTh:l/_Mw*4s5DbU9wD",
    "U:zc]$tp~lS^wps9TkfJsF@[it?)?u@%SlQm$-,ue8RE2bzdYL!Ts,/af1L%6!U!Y*oSn26wK?8r@#9N+V6;g*&czS69a^Le!ZS9fCvPJI4DY!3e+H%tXYrw",
    "pja7~JOX$AbWrms/BWv(d$c-8&k6Af.d5sJ056RR2x4#p](,yv@qwfnPmlnigIMMe00"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block022
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block023
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56A/&(XLA)41pp#7eLpY,!gDLNV?@A43q+xbW?+RO*(aVSi;I&x:B8uA*0q;MaY_0Gnl,gADgKc18M7rcB:]di=dnFFL$QOS*8Yve^DZ+VFOrzv",
    "6x@faqMOZ9KsrrJpa56cPYk$I@S$S]CJiSxl/(jxXwU&0lHB(e[!kt*M[1mLg3EZr]^M51O8yK;j[%_E(:7Y^;Ui?1c8ORJ,]MfWA&7/g@FjANo0.t#hjr;v",
    "6Ri3*ZO3q+PbGkK35:6=SsNoqc-9@;b4Sp/;Le;Cv^i?p+yQF-l9~W6zL_Xh)pFd:)m)O9D:[(?GOWk??]9D]hG8*ydCd3Ay+-5H!ft4CWgp3]&al]CDPGqH",
    "SbbVqC)T2G+!hebYcUgZ,hOKB+HeC0Cuf$0wK!i805?J&x=R)=iP=1=gK.#TC&YyJUY+H.SIJR(%)Mi#32dw8k_sv7/4+uc).m(Z8-d**lm+6/)61b~su,/b",
    "e?t9f:JRv^s7elLYg^edOmY;R%XYkEt%8KEgXE)0jv(;XO6Hd.fK5DtIlM4WtwuczHfia(cXYoJ59Y(KQI?sFJzd5Wn^t]]w:(.b-QanwveN73RNJ.OH6aOP",
    "sZ#D*LnCbQQH=xkO(~3_daITDQ~EeEZSm/PH*T[j8rk^V[]Cv=.Joe0)zDkfEKi7OX8%WivV3FLpX^p~%8Hws%Y_^bi^q;300Yw"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block023
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block024
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&5C]SM6cZ8/b!Qe81?[kc]l6e!!C9&OpQ*Siv&TDwB6u!%bf!ousG4=6sD.5.l*25R1P+i733yh=S!#Pe3^EX,/R):gt?=q@u,N?5y=860KNI2[S(yGn",
    "mL@E+]3;2=?x9MUy9KEFy1]ErXN?hx51x7_f5ZMz&z1;4XXfB^DGBxo7*Lf?A9ZfD3Wwg0vT1a?t3Q#_Csf8#Srn(:mJ1j28us,jfYGT4x,uGSVLJP_QI49U",
    "J+abjC+&ed?9F3!yO#K5GLcBsS+;S(ob6mEebsl@Q+Nl9A$9f$uNb3u$m$kY]:z7$%p9Y+zBg&l=y7I7??,zdpda4b@4iDpfluG^f0yvll,8jme-Q#nRN;V~",
    "Yif@L$C))YwQP3Z7,_M0Bwt~YcL!25)%-)!6#nDCrNYNt;o&[nXfb_@H7mQoFa5=fqMH9kDsFk[n]F(y7Y)ZY]/2f-z5-a+QoJu7?xxOvC!@$][.UviQBw0$",
    "w~tG;,1I6PA,Ht(pBV8z3C#F:l9cuKn9EDQ)w.@[#Q_h/[O)6MKo6qMSuNy*QZL$uGQUR#wEkUX/oXtbDg]ra@(mb9]zq/z?o$:=Qj7^IZKUF6:K0UBC)w~w",
    "q1FM?tqOE)i#G*7gtcP2zYZrRsa6D^Ft:ns6lHEOf:S9KhDM;%Fh@:M]hL3Whd6-lqy8VwFq51WwXIT5(G[TLJ^0q/lrZJ.d~McR?BIk7n$%.P,5sCzrpz7P",
    "NW.G61NwSy1$j-wI/5mG7mrXH5hl[_ZP+X^046"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block024
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block025
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ5-W[q@M2LN&,[+p#Ky6$+hXN?hxU!Hm?^1bQYK3FDEXPbfJq#/c&sNHc!PLO&~yJ%gZsd4FdEH.RWE58WT,IUvdnKY-M3/8ATWDbF+KSu?a",
    "ukJKNM?wgA?8OkFO[fXdV//9d:n%.mnCh%1Qu9-$SmD[GdOdu&[qR?Md@!+,?:$.8]j,J$u@Y.wrtBX$(q8U.0qT*2ACA!LtM~VSDg@&x&8C&8y:?uG8i8s)",
    "lEg7j!Ts1_s9gb^L;Q~EyT5N/RVg(PTP#.M:-O&SurS,(p!A[4f1G#v9=zE34fx_Fu(hbW;yI?Y;mwuzjX;$5O)NKOR@mGSXw,x?kexL?cXvku)=&zVC!5jh",
    "R^(dsF@fx=gZ!XhhEEX!?AnTb8wRx+as-cJf^#we[HrgRlfkqDQ^Ws7WuR%pw[DtVoIW*a]osTaypV^f;owgYnq4m8b:%o=$MWfvFy*AoDBZ^ZXiNwlDrqls",
    "b-Uqne-5LzgP_rI,xKuNkJs8PTAf[5%-!p*St?OXHyiev;pw[/.DJ1$Vt=eum$na@QZ?Qa:/MrhgRK9&uR0m^Ic3S-ZN*@HQkfvL-^RvAvuE.I1z?pZ$f/-K",
    "55$d.aDqzx@Yu;6V;uZnBy@o4Ko.R1ciC:t,Qrl&q&2q8-twN3:p7u&GE+@ln7],Bc/fo*DM/U62SmUfrv@7FQs^=a;/;v89)p]EPHvfB7S;.kc^DEq73;4z",
    ";/BSS00"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block025
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block026
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56cZ5,cY@uc1?]v,[hOs3,NHqp2gzXo.hMK31=SCt@:j,e44/6Qsb^7bm4whrj4o4XszTJaJe8kDQs^[L6vMjpgZ;ILYBolSK7_eTrGRvr1=LJ(",
    "BI*TzbfypQuKiO0Wv0=f6WA:;GE+bRH.;^lG5xfb3^6/R3=5w^zv]l)TG=~Idfzatb-qc=gmApyh3=,X&a0N=omI&l1rMi8o*,KU+=Fj+49YZ[?EK0#yF6Tx",
    "8CJE#%D!yJdvlz22va*[FNk&a3@Gt_YLko=;&R][Z6DPr,ks%^eJ[Fjdu/sZXkCE6ud;&mrZ:$xp(6j_VK$W3T7iEWX3J2YG#&n[+W*Ew[EJ#*hDc!q..OC6",
    "p];3!gvM6lbu+N*K@,@9v,4L;gJ0rM?lmT0uk:O6/2vPdSbYMfTp?*a4/cP@.IxZ4z13?F[tQ]%Kn-&gWe37~]k&m*P7a0-?.Qn=aiKh4=M$=;gtB[ZDNkQu",
    "eQmQjE][kKECZxgxg(?v3q,6cgQBru[kR%p+Td@?AA/Js;7hVzaq^ksY1Mp;a^idn$-J!/5U0)at%!EyVcgEcwE9-ZTV42;;UCpdxZDgZGxPR%yZ_HX@kx6,",
    "AzFkI?=_n8)C&VL9][:Ix+wXS?Hh!0yR.ppXN35Kc@a1NfEVLJ1Ti/P^DbOE]qCz;000["
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block026
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block027
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66A/#%RdW:,1pp#9eZMdUQeg!7riLYrGP@n_[)MpEM4$jOb3*$IC!Qx_u=3Lq!sv91wV0dfN?0rWHMK8s]*dyTkj$GYSttwfABZ+uA]~q!9/G&v",
    "@x%Dd:3o#Nkf!DUT=:DG!U581IsgTJgz(FSZ*8W/f;(2fc~6t?W]m(5$t_,uPqR6fG.Fl%xGcAf&+v?WG@T-q*zbfiT]C5@4%t@LcW9M;]r)8j0vL#7UuEaN",
    "X_O=4Sa)8k0Xom4M%-G@B/T4XaG1*bWs$Np/Z*K**ED;#j;=bR[$g@?:%bPD0LJ(Np;xzlGpgmeld8ET@*Qi39A#OL=#^3Ymkh#UG4q,4E7kk_+$QFSd6Zn5",
    "A3DQfWTksty.zofFrQk9&u~~nwXDQVA9;w!7iqu=K%JgiLe$_W,~ij^V(FaAUMFTn,VMb/=ShSB;Rs~XnO[MEn/.u^d;m84%1FMJubHldH(3(KG-S:LqEHu$",
    "(=!pi4ya.b(fwBK^ENFWT7-nH7PZ8oM8@dt;6+&in%F2xs6I+GxZ)2YB%Wz.=Cm2Lebft/-:q68Cl3-V1-G^@YwBaUlq:Dm1YOH.O1jmEW025DS:2okTN&wU",
    "npWx%n-gf7UcLfUf1dt+R7325hq:pW:?MBNxbJU[EE&@l&Y&j7;f=A1X%T+100]c!Dc!t~5VvG"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block027
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block028
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&4FCcB6cZ2+b!HY71?]v+KJOq.hkeeNjL%+]ks(l_8y,av:oOO(Fxt/^(^[z!,pkfPYbr&z.,P/%,3gd.B5j:hq3X!4C)8AqDFaAK)Ukb0*SI~Y0t;F-",
    "rXa(:(KBcl$byb2;XSwyEbp,[1WsOpI/k0tk+FXbll;/d]n*VDH(igHm?b4@e$:Wtl!C!Y-.UPX[/Mxwf2Pry&8qx42o-r!6+pR8(pwJezU^Wh0TcehNmq~H",
    "0Pom*tYHG+yIwHdFqo][i~vOaJq3Zs4Q+1w4/a2LYO#HYoK7+Z;T$2&]lS%Pl0,[CVa6VhS76s2P/VZ0oTYM;I%iiHbrddDS;$1hh5=_@CDOBEO:BxGPpTB&",
    "MI1EhJD!X&vpJbtq*,xwfqNKj.Lj^D[=D!K7egyATW!$$W!5z2Ikc?~S(KXxf!J7g6?0[/DA6@uQ=hVv%U3H%2LW_O6?q)sn9g!/6el[:T9c^1+Q)EoEzO#d",
    "J^v0E0]jK+QUGa$P_8fw.jwQ*.TMl37q^D^1O@/,v3a+EKykocBdDzz]@=7Ql*8s*b4bxP-RL6@Fw^RptBg-DLu/q8dt1K7Q7=,_Yc;=ujQ:9l9.tA/suj-Y",
    "1#-;7#).V6TEp(RF:UcWnZaO/xT3Bsb(sq@8R*kVjFBQMk?s7DxmruN*mWExJo_C;v=fSIwKE97c]#YS[pNS2JPV;7No-A%[&G*WF^!_/2Uv&h!*DEjU-Q;V",
    "@xyMOa^+qqr&7gS"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block028
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block029
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cY]&c6AmN1?@WOeZMeJQ$JWB)e!p&g8%(+?:K:xzy/rJ*T~Ij)Z:[*2aNCXv/g4Ia21T&(KvZ,.BVPflaWLwMRB%G?)]GRgiBfc:%nkG4lvpE",
    ")/!)3;khwo[o2lT[_?:0a:xLiV=@t(Ef.@8-1/7x0w-p#;oKMiAM0]v5]Lg[L%CwJ(:pLO+@xL^.;bO_hN~n3Kqg@po8iniPIdTewFj37#kbv&WO0KmmC!hx",
    "x+2/mpl,eLY%ka%luGP*tc]YiTusV-=sP93psP31ZGm[xtnOCYXs:wq9xuCzciOvEzJ6w$VY*(!zJ%SnbTSO=t8uY0BFZJbc@LHY@dguF(+EQXKgH@XNDDn8",
    "jnYJjo0)W.&iX4cs1/9iWU56D0[p$dA#kBO=R3PwE,3m_PAKjPwiQC^]cQTa6oSLBF7OP90e/KZ+[9lu4mn_)fL3zCr&E,rhLkI8f:YqQi-91cmZmm1#r]Ko",
    "#zbZtz$gicTfhBqG:r@S-(=kfB&;uu7lS?;wyb9=]asiiENV%x-^L;d1JE[I]P2)m*IBLCb+?B0-WrE$M,!@R1ts!rWo~]s,vWBgy?pAA+Jh)kpHU*$x+n1]",
    "E)un(uX4q/A2Zi%-dD~5LAIC$=*BMM2K-0#9Bz;i)cufMdvRJNF*YSmf3,AF(EuesonyPK!&;ht,Gc^BY?PZGJixk_!kA?/+S^mDdM%I6SIEtEh@=SaJPhMw",
    "IsH~3byI1DyqWrSVKFK[n/b)+VsGcWa:Ax*4ef&Uafqi[V?U4s%)zJ?fIW03NzGiY0G"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block029
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block030
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&4hjML6cZ2+Wmgsz1prbceLo-qD#ymov3J%8IZ7Y4hs;C~jZ+DVq*.Wfo!)xeD%D4TjfodSVq4o/YgNkzBt6JI/jNlh#oMMEmW?_XNF?z@1X_LiAHpXW",
    "u/tX%JG,viPZ$r:!*a5h3=Yt,vX[1,C1&,P-Y0$#$mFtE(HjH[=I-k2E5Fld/D]&e$=H4VzWNf0LTv,Ew+0-DY,09pn#;YW;JHCX#%mKb?#,vlxWK~0&.&6Y",
    "?;f~+8./$Fq0CV_3+n8zes0l!k6)Jl8,cTM9h@cXg&%+fU@HkfCAIrO;Z(6n=;Zh~BerVE#v5rAbO1b*3-:Mk/meYlGHof!s)E4V6:bB-Nh~#$V9Kq$+B1w9",
    "vRIM8TB6p-MLylC+VN,WZHNce#R~Nsr(Kd,nW637xpY$s5!*+C01A*S6I9l!r=3]7.[gxsMEHuhs6odMx/tggx4i&1h$vtO=*r8.L[3W=zl4owNq.rR8_QdF",
    "18actcy~gO*P;*pLjm9k1Ik%nU?y7M,lOZ)1Z#jE22LU]VMlXkwek4IxEK3V0MTvX=Bo7EBy3+vHVdWfL1ZT:2LH0O:@?Q2&9#%](kzuoG:+?xBsQ~scHlk5",
    "!&y)PACwCX4)*F0]7tO@,Vv#ZCMZexk5:=1:e5j)q$M0QfC6[c$xZlc=cBq7ab))g;pTRIIq-._I9+UL*KdyOmk%@I1Tt1R051A"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block030
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block031
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&4G01J6cZ2+g;JVf1ps0r[+p!%0KH6Sv^nu5xbZ3QI[vDqxW4_b((WvJ?ax0*.GNko(Lix40rn,C.cP9oetsV9d!F@Y5obi8kVND3)2qF9=,]#4.?QO3",
    "^8@G(o!4XKel:npemyCJy=J6:dF[1(w@6$/GttzuWz,-c5e1;hRbmp4.tkXMR0+I++@wNfBLn.3GU&7,7a-Ypv*ls^P6Dw&7pgYvU?x];J_Jd=cOjsF@//[@",
    "n#7$%l/jvxYQ/dr@z3tx7x=kve]r[vx5W774[MPKR7dpiKuwHU0TT0@dOc-FpHwTJDhlP)ag7t^6t#!lED?:eaYb7w:oOK/5kRJr(?O/MUA&M3VKvIqdFD$H",
    ",NnajXFGwhbtbe3h-rS9Z&7o0n:Z+CKN!8cHTODTf]rNBugcTNXmKs/ne9dC&16vt@6V.%HoiX:Kt6Axc&L!5../GiKVxbtr7%g&TYL7+doNi4tf:~;=?DXK",
    "0zW%ve~[4[IH&osCB6iMMR8FfsC;sAITT!ZOhJWUO^zgMI]^Ri10[.lFIOM4PpG1p!_WCh,c.;$0tzmT/zb=@:R6z[[K(FQ)@@)VYoy*,aGsC=Wzc~/u_9Nj",
    "bnw%w8ko.hDNXMm0JOMii7N5==]_77l)8C.YsMRu6BO%Lz!sOLfLI)OmP-HcV1Zd2lBW72[fVNvCMm?t;?wLpw=d&8Cd0bRxG;S1v5VVnYcRSg+E%C&%$6o/",
    "?#,vltH8p-6O4ceB(/Nm1rU"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block031
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block032
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cY~)Wrh^N2LMtd[+p#49D11VUVCNRan]C%#T9l9sdWe)JkMR,)9B/((Fx&UxG;U=234:hM-~2@f8FFkIJy~G!4~wi5b~=zEMdJ?Su2_3k?ua2",
    "94+3DbyHfap*oAB;AlZ7GX.:HiWe%Kdf+=dOf;qY:f-mPklOeN!q)GxD1?kPRsZC&c_ouV!*a7Ax:jHx:o:wQTs4XnP5k%3PpT12v7EGCn1@l$R5sEmvEKqb",
    "XLHd[y,f7$b)oRwXX!a]fS!-8uqNAX8YaO4H+kzt@,h(,w,CMuoaWM[=.oSrxm#??m82ypiSVT:VA?mMo.prVi722rBmw&mcCmdQE.DuxPp-W&MLE-~S@RD[",
    "VZB4.@6V$OiUub4FIeslDFy0~%q[6jLr$(qVt3EY;n6NW0R,=]p@RShxA)*#3iT]jHZ@M,e0NqaJ~9=i8@OEs@/4-ACwKr4;kKB?$Y0OPiS,q%JsPNok^afA",
    "8kp_jd3E:rC)En.@W0gIz8t?=DKR,cZCV4*=V/kcFdrgtq7vhbEt6!(rYgv--NpEvd4m7;Va67HQ&~P-Ot[HSUy?JsH~qGK)pEcA39+X#XROEk-kXc.njy.^",
    "1Z%l)D:9D_EO!TbNU!wTa,Xya#cb^,$8o1pf0m-h09D2(8R52?$9r2E$[xJ3Kmd:6SlJQ&R1M*mtUirQ-6sRIr]cJ.M4)g0Xm:1D1OWZ%b:cOMs?pFp7Ebfe",
    "e;KS:6-oFa[3(f+7JDn[0%"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block032
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block033
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&3IGB86cZ2*Rdf~/1ps0reZMeA/r^(I@JQrTwNc.ZF3+zM)GP1c#6_,7=xqA7s3O.[Dp3y.%ArUAtC=pa!XnAs#KFJwAg!u&=#kghwE)!a3v@Fdaf4OK",
    "o*5WieGjAL(&?)6U%Oxh*rn35n[cqBuI9@/YUiGUR2#vcbvgrVjS:^K.G^f!u0ugT9CpAGHhNZ2Oe=s=Gu#.gwAJ=Ixo!:(@7o:-/]67xlS,mm/GCAMO]+oz",
    ",6u:NuOG;b=:tL/Em3O!+K0^Hu&e3S8s3]2zWxT~tO$8RvrvxNQ/R+dScmS3/jt_/k$N46+CeLoX~%x[1$N./a$KUSvx~]_T_92;Ik=*M?-m;t;GMeH@-Sri",
    "rQQ!!W;o^A;hkCvAiDQ04(010]/u#jxEl;klZ#(%Ec&IL%x5@ug[Ik#.krId.aG~CU:9M*)cbS,tN/6l@);xw3jmdT=T%m55-!p@TB1Tr0@RSD0H7&Pv+Kkg",
    "/xfhxGun$Q[E=?Q3qDzoOJP)03BQog5eGMbyHgK-Hf^BS73;digkVjrFKCBZYEH9r#%J!4HceVxMi[:9T)$LGIp_$$DO]u:9f,pX01&:aKGw&c.BS?i?/.H$",
    "=$[I:uV,m//~/IQh;]3p7q-h~5f,eF7Cs~==(Cw?uDAdf;%3f%#0.q1hMo12E6yE9m@i+t;ds;pXuiu(0Eo7/d!aEyEGme4m$/t/?hB.!S6W!iawiW7zL?K]",
    "0Hs#n"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block033
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block034
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56cZ5-cz@la1??*c[hPG0+vN)PT)*uX](Vp2u$$=Sm7IK_:KjZfWOup)+4prwygcT*l.iBpdNu;L,-,UtK/0S,aOq*s4n3x5K9.[2CsMq+7c5tg",
    "#T6+@V36,dJZpDX%#yn9;$+KyZC43UBh^su%hTQVFiA@f(LpzFM6jn6u)X;%X)qbjd#Z?3eRJeNEgcaGc=NRNv1lvWz+Ey)0ZGVjeK~%nZ40zn+GL*Ob&Ff,",
    "LjDBlRC7*TOsvG3u!cwCIpQnp=hJhzZoT&%6)d/T:$b~Z4(G*&P5(zDBdwC!H$?(CPPOOtMQc]se/:E+3-@?Il0ZqFcqKbhK$0yk[pIwuKPBiLM0pF[8[~m4",
    "%,E$D8NhFr.Yk2X/k07HY?X6_l.8Do]j_~uDZl]ty(zET;2xoS[[;&]Q$N$FIRw7KmSPsO4f;]pPH[?R&:vC33Kc$mPZRQzWMYKL@#)?*A1mHmf2MkijE;^q",
    "P~$6v.YD72c/sQW[Fagk#4t:kuk(f,FLnp#nGYlQJuZh+(Q4iM)H;*//HPwi+bP,J[73=3C=p3B6xNb66K]~%4z-djo6n1Omjf&0B5fNh(0LkN6GITd%fm]y",
    "t/(h/Qv?Qo0,YCi2tv):O)ox91;~wBzY;9F7hYO^Nc~Ej:]hcG2RjDGmjQ)F)+Wyw#ZWeC#:]+n[c9:qHo?dG-_c~f5U3N+1ckER(j?SDq9pqZWerWE%$dP!",
    ";]OYN5/iEsAj%H-SARu*H^%!P+TStVN-&rUh4rg~[h_7:Mc[9_UVI2.9wgA/Nj_RY9Qdbs:4w/i!C@^7Akzx87#[E[J~&CwY+Nj~39H1*08To"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block034
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block035
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Mi^R$vwu1pojNe%~,qzrFR?2Zw2?/bzzh1fvp2]@I[)J9?#zXizgQPj+,)X_9JMnj9.5ZsyQQy+d+Z,vj8lsXW.,]*#;(AGZxH/12X5=_I@7",
    "TEkKk?6*l;S$a*Pxd[%8=MFz/kuBthruD^Vrz2y1(z1]o+X%l*mOMzc16C@!SY0Ka)(Se^hd7*g(rB8y#-K[[*,szbO.z(bn:X(grwCCfJ9;^B(k8N3ZuM+8",
    "jKs1qBNUoZ9s1#8@akKZJlrzm5~7o_yG)cJ[.#rtmB&uw-Bd(G?[G=^GBdXnd0aypik4dk3sq]DXopKl3X!f$YFW-]$Tgp.wbFT*y@IkQ[v3]DKY+JLqRS6o",
    "0vKHUNRkU&[)TP?vNg9[N7rQ3yQ(%uizL*a?&slX=m4/[icwK@y+!5V!y2/IjBaR/$1I!vuV5:hHoYc?hZ_3HAM6zJm&OdLX@*3sUVnG1g,~USi:&3cvfQ!k",
    "woEc:5@#@n=),N,.f4oA7OTuw=7cW=Q8Yr$leNNErz2THX1EFI1.PUUy*:;_WoD#k-(Rh&JXN.=ctLjV9D[OY!_5RnrS]5m]pn2DzR3$/]Mhmr]W@1]E7(eB",
    "$(o=1rEUI9u~S&v5!9JH7fYTEP#:0Jzz&luRcW?+@izV)pGyw*#v96#aA]+=@TfKa8BR/jdI=?]Pe5E0;Gl@(@BZZthdQ1ogCK**E,cOeWN!&i0$fBXi!o?W",
    "P9C/eXH_hQvpbYdo3b1EQz*8LULXT=CI;mRrqw,KIr@Yzr/.yD,$$_^V&?Hnii_!RR~,2L15S-,lmcfq3H5P9RmIPwY[yyBdM;5LC?pplFay%R&c4:;^Cj*,",
    "2YHvmtK$/fQbV3*Xb.$=jYs_f05[i"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block035
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block036
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66%,Q=Sb!E51pomh[+qQJwCG%/kWO+yYUn^E[Q)2E&i@8IA$oEdvKbumy4;G?@Gi52uX0bE;PBlZz?02jUcjxg)5+)9GNIkK4w.!FA!bgl7bz;!",
    "J9G!tmyXHsG5(0t7dBs%Hke.xGM)kS*:xPa%+0!]9TM9q&xVcr0]2&gUAui7NzlL(wJeeXrOyUa0nj9i9s1.BIQFvW7y3;cJenAdS6#*vW[@(e-b8FMNbr;c",
    "/+yXFrFnD^T6N^4qY,k&8r^9*g24f^l%+:XP;;m9xv0O614r]H[tM+]F!J:C!km6,7%z2FUC&(kE#V4EGMFSSi6zLChNkG~dBJOPW@yUw-4YcZo,ovee#5kS",
    "Y~]o(*tbfKt&LqI;MZ:;^2C?lsenpznMG;~+Ad[4TN@%1K:P]Qx:a4ma(j[hmEc&5Njg,e2Pw_H#+X#3rvM4EyGZC$;0fNH=ZF%8V1sS&zv!j$0PB&,?U9?5",
    "3$Jm@U)ZW5$vp$V+bPcvr88oeBrS*cW5]0n:OXt)VJV-V%$cHJx:n!h%M~;?6*eQ2pg)#k/KUsC8j7v_D^83fR3?Ug=F_9uDaZqxRKapMh:vJ@GelJdDIk:R",
    "GPmHrP=KPClFD;91/Br7LcX&DqUb;W]Zx#Y.GV?;.T(@a!=PTsCd(o/Oqcn@@iB+:HSQmR4Kq-,f)BWc30l$emqV#ntU(s*q8+tYmGVsEqe^t#%Xg$rAD2)y",
    "!jv#H#.zBYw5i*vni$S%)Pr_pJc;fKqVBBZ%~OOEozkV^D3I([nbG/]-d2TAbt;e-a^4Jdc;6T@]pSFp@t$CD9j31Se_%9fj7cM&0Za_"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block036
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block037
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Mi^XK)r41pojceZMe3zu&tTG2J&;(R)IH%p9HB70qe4R[$&f$7xu_C&MZO)fu_xd3-TTJ^L=EUOcEl]%phG]-e@DkY+j%#)@G(eETSresIYT",
    "A)D^J[HV;LmQV4/!A/?3P2HA/?HF$va?*quv7krdGs3C4gi.d=E72bweWe*0s-Wsi9f;xbb_D[NsQ*=T9S@f/Fj-%pvcU+ewq2%XnC4=6@W620[HliT$VG_F",
    "h7Z^~XI1p$]=G1n=1iy@f=gVmY=bfi8Wnr3rrhOfo_E^ZNYR/rNwQno9QTz4k+24#mZt+^-kJV#a=npWXh;uSQ03nP@!&T3kq?cQSzoUGvo9Zv+GDf)rZ.#!",
    "1i^A(?:tQt%P3HXQThV6ly!9(8b^^k.?Tx))c:Q_fdT#aCq]ur[=X_x5KaIT#cBAn,!$3ue0*iIO!D)9/R+73/R-2Vn0!M4v^^y;UZvs+.eMkh*iB2h7=I8^",
    "[k!tSt4*jKP;~8vi.[W8/B^g?Gj;[Y23@zr#,d.x=:~Gyx[5jObLj$nzoEzxp~AOsn3smxnyCFsbs+9_@3&pzCsV_BhMdXQXk^G9g5&o-[uFqM7G%F&9FQ$C",
    "8CVo(5+E5qY8?[2Wo!Ob(HIBPu3NqLsy$p#v18xZqrmzqtv2d1Xfio=oG6g&Jh5LGgZ4mqXoqcK.!8t2R?4X#S#6Z=o(rTM0X9Sus/UQubh)sa:e,CLj@Ic-",
    "tCa-w3eV[f?#^ENhg0qH9;9b@8z%pwxb1p-uE]~n86XRf%xi7Vn.eQ]00"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block037
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block038
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?578Vv25:OTv1poj5KTj^~yG(@dqVBA[4;yqNck6^Sv;t@gq/S!)-tI9#YjPp=$R^0$$G-k!/PEl&oGxKDLi%ti;E&)4O[~HUIY1@4Qf!w17pQEE",
    "lllU--B5JWs;O.DZO_W+2!MI4y.!ph1x76=C&HG1Gi-_x/q]qkHpB10[LjDB6j-*/CR/wU=3$8^(VcrL%8#ro*6-VI$eSg,Tb#~A]e,4@qxp?iP;d0%FN+F#",
    "Pd*EkYDA%tpckoRcWDo@L)PG&3#n3--])061j-UH&0]ke8+^8I!V~F$[uUoRXH&%GhMAMD(BWAEE9[Vk)Tv.a&?z?yl4rw4lFEO0?/H?#l1DIyj-r!m@V.aQ",
    "k0E-wSzv;*)$SpKcy8=eb52IM5:oC-ptzAF2rfMch/nX&ktewuVP;Jx-,x7-/B-7[Wjj)&TfOSoU12@aTX#Tx6&MSqJ*zmS-%K_MuGk=(#],4MD/91[gH[m+",
    "[-PeD5eUDAYHkSlk@D$IU]oUiT(_ucE?G#w#$!N^$!WVN;#@yfvr-wy3-t.&d0T&.QA9rgxyoYwf9BN~r-?($llOCM5~ZjvGu_PNKyu0@Z[-U9nK,yv#$mjL",
    "e;V5g(Vx2)FL!E4MgV$Mun+#7[9foOu$/v9wpVnj3l#Pqb,$(wGFO3nEXAU7O7JXFfd.KjMf[G~j=Evy,$~hzg!*6x-Jv2q*x$0Zl%ln,z/rt2uP;:td2tMA",
    "+IMhWFR]=+vYlU2Uq.kx-cr!EHs:p!U7Xcvk]0&#S%LxmshWsIj;@#JP?9V!06"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block038
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block039
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Vv25;~e.1?=s6e%~,f=-v@wt?p3Yi@yScN_3h)/~W^mY:TX_s3~-Aa$8h%ZJseLfRouFzL7N~3E/BmL@.(/MLj1oY5$v1:K0JrMyJ9PUe.rr",
    "R9])_6Ekk9;reW?wdeJnA!bXC.0%2l059(zxx*wN+4kWe^3-M=G2J#zFD_qW@2^2+++5H*m4c4Gq&ajtKza5T%723%8dC+FUHzg]d#!BE;!0Sv&5BxB56@=H",
    "XW+fv!*&2SqG*NUmK5Ss1-v&gsOH9jzwmlzFTkBSJIz6sk[hnF1D%4FHQTi(f%R8Yi3#_)+8%!~5K,tOG)XW$)~*fdl[5~p?W=0&BIoT/264,S)m09[TrN5(",
    "+HYC4hYuNVEH~=0;*f[Gs~=oKCZ[,R6rF@6Mi(2E&jFA0Z%3./c[2h:%6L3nXEoN)=jog2Urt..kH;d)7d[Vx%j5FO.pFKWDRgv1[aQZAM3rxE6FPl6]Gi)F",
    "1L.;YCeEwsZR*PTk%I:Gd9)H[,q4?;5K4q^06@Il4:KleA~*/_@kC0rQR-Z6l/D(F)NG7x:Z+v$:wh80&k.Uzjz0Q]gQr8^oQ-jE)=LF![UIlO;=;Uz/FI5?",
    "%mM!Qz[-wj)#VK/3F@F=gd(1_Y3WqAKNFBIB_mDNo7#@]HQ8/fGL*utrJU*$PQ@3*rT_gFEfI)Mqxne(rUA^UY9H)/T?W&hMt135E_*Z*BR/k@ET/4U69.i%",
    "ssqEc+o=2]LH_&20pb1WxJ%x?;OrU[:e$,VqMo/)pOhE6RWL6Lab~V~cL=S]9Obfw5F1%H9C#co1O5d"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block039
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block040
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?678Mi^MQ^1t2LJ#PeZMeZfFb;qmCn.lo=EnkM4#h-U!tfitv9tVA#1HR5.Dc1PCO14gBA%6O^t6B/G8SZv1;#[Fkb4eY-9Z_=*IrhH#y/faqpjG",
    "g~65ACoUm.;YP^0Ap$;xFhlH/LIZrYSY2iLW.$u~ByuqB6_Dffoqf3oenDq4DDA(eM_2mmVM/]F?~$S35Bp?~x-l?WQEgO-QaTi,l/FM[-67.EoPl=GODWO#",
    "w1N*RKf1Oyq=QK4sZi_0KVr33je$~jig1M.z=0Uug5-u*FJGdm3ayP=qn~To77q;2Le4sO!cImAIZpuk(Q4J);%OS3B_2P78CchHN8(C]RLx,CDuSUj)bSW?",
    "X90Sn8X~@CPd5_XwU8GrUOFx_)r#3pP2hfdtW!k.dQGQYYac7w1clZu;yU~HEOR410sN$cd31iJ59)~Jw;KVi:6mx7DMdyC+Y(6T;nc1lc$yf/2yx?u7%?+M",
    "4,MYp/1N[9fVJF]#n6JK#Y$2sdSyFO+%&Qwq^^0U%1a3e@vwzuncnIC=W9YuCHsIm4g:r=FY^r?#;9H8v0~+ld&+y!/?uG^p!vae=,aekXt@:It7)1SZb&:&",
    "r?QPtJttX/n:V@/nL%qP6y-@U*tFLi/CR8p-l4Jvxya1WH*?Yrm^0-ziN_mK+js2uUgNEj=.YC!!bV4y4a&;(3dl1ZQ^WKK3?gG#cg$X1f28J6t&+!yNC=!K",
    "c^HeZf6f:~w]I^KCA+@hcfMTsWOvZ]^JXCg8@/oqTWivC9gh+E#,gXwciaKb,h0nx&Tpst4Fz^Q*l))StjT^u,Oesp7=-$/T;=2X0I%&a00"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block040
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block041
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ5,c61gM1prbceZL=Pi/%:@njBJ1+%_kL)&G4w)]2wov~e!mmK^@cS0!f,cqmHDD?P+yv1UKyfna7]I.852D16EfQW;~[q1JoNC&VS)zpl$X",
    "3FXHa1?@:e@z/Y4pnQ-V;yFw?.Nzsst22ZXDWSx%%&yg$[)MpQM4$jQ/7skQPdrY]#5/#TFGHkWS&6/!rmmf9TT/HF/;?KRLo#VkvQQVsKM,uRA]!Vw9/G&v",
    "QyNw-m-.Hq-0D)C0PH~O00Q4(bmhXG&Aqmp7&C)OjmmjH7HHT2[6apU3HE0)!(*X4dxFb&O#cYdp]0HdU8B4qfLdnDz/qjZLfy1V89#rC=4$v4C0E&b:ZLYl",
    "[Zb4jxKIhKU:zG]E9]fW$kD/M,(8kQ?e:(@76q))+~*yr3s;O[ya9ILIg.cm%X32e2Mgy@%]pY=R%8AeY8/NIVVqt)a(l~$4FDhRrr_=p/_7gf80GRZzQH*?",
    "H0@b=wEH%=%u79#OtzTk=un21JPkM(DZ)^pgYO,Z[R0NQ,j9L9MBQ2AlgoLk!=BjmQ^JN,?s?i9+.(.+&,xI3@eRxVeOMAfZKnC,a;0Cp,(_~KCm)iS)9fIh",
    "A)1,8*mN7;,#iwX?Yj_6Eiwm5Jqn#yOl2(M(&0^HDjfS/Hy8MnnO&:-*_PTNd2oh;,B!OynL+eB8^&-7(_ml]9B5BB0n"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block041
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block042
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨251, String.intercalate "" [
    "00C1&2mk?56A/&(XLJ/51OOsN]U0EA;BusS*mbcE#~8Dj(ycy~B(s(QcF6Tt/(I_0!ocicWi39gieCmM.b#QO.;/Akze!P5y-pz,g!h2*%-UIFf*xfTK~~mj",
    "D(bS+1o-[:SZple6wh#3UE0/S%zw/LwwwUMfna5o?Hhd.;?5WdktU!8/vED]o,judZjGwJC!bxGhw;5o]0L(M4E@H/8ot?~nJJ[8kpKx#4!^v~&(LkLEb~J9",
    "Pd9P=he*G&c.hx9wKa6:**%&yHfANBGU7jo=@sNNPHZ3=01U6/h%A/pCi&pAnBRLenCvInFqC_-)t~T.n$~HG0wbGURJtjvBhlO@+LN25%n(k0?jLXt^CL-l",
    "0UMo^5RgT.(dqO7SZpi,c%BBGOC:Fpr4W#N3?lC80D?hIzFN9&iP=RVvEe/?)p@P#^4[E@N=C3$+8uDTt[(;F5$A%0X3ysg:qH6]^Cjl&lu;%GN#+uBl]U4i",
    "fjT0v=ba2fLk=45,Q8uWYh&oZzlWI2^9P!OySt?;W7OG$v0X=ef78/)SCrv?!TKQ(fYH=Rl.:TIVW?2Vb*A3IUAvwwv&N+UFV8&]CJg:if#W@]g[sDgaYm#e",
    "dQhm],Jwp9rSEpolMbcFBT%r~ZVaycpVxL%k1_M?2AnW283~X&(GdL]8A[vnm+-cFZ1q.!?ne:W04"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=250:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block042
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block043
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&5C]SM6cZ8/byyY?2mn$e[+p!]]?mNXR8+jwj=[5@(d)~F)_EW2-v0K!)!B~^[)3Rh4oXwW2hKd)yPv7Mq+v9dv?v0g]@q3iqjPnBfz.?,9NK71bH$lY",
    "1*rP.5XC%dHldbF&^&l_PSh=duc8qJh+W?e:n%i=Ws32NfC-/S1],?Q9+WQj?N#-i+a9.NzZ[Ev7PS]))ptZzRmm59^1RS@K3FDEZqFKlGt[.[2yU&]YJkzH",
    "js+n)PQLE$(d(;()~P3(s)ttzP%kl*h!h^GPktFZYBkJGtk.cn[&~k;N~L+gIX[TX9xlGYK/d[:z0r@MnD5M:6sb(MNEh*=-5B%#NKz=pf((c6hTwVTS:xWH",
    "hnU3O#ku~/#tFrEzkg#8Su[cH5dGYWWnj.x5.~au]BgZlYj17(uaR;Zm+-=WH4!HtqwCY[8]?EHHn/JLMFQZ12TSwxrl.[vEaQYKW4Q12Btg:QXfXO6zqrvr",
    "L0RXb+HITe@1%]oL&EXv!8xA~H9x+,+~d-krUZ2Khgb:Vbe-2_y4,CFv0Y8o;@gs#fh9#t-2tVfG8tsG?6UCIFXlZbs24?,ci^eK+oWLqREB84Dk[!m6lG@r",
    "e^j;Ar,C3*XxKpFPYe-t5m*~!JSyc4.vBNxh;O7mws002Y_g#E;gg6=N#:FuR%_tKtTS$FY-=j-WvT0pnyiG~Sy9A9x-$[&(smQOk8jk.JvSlk8,e6qsv!@o",
    "KH~wSgcbkbWM$U,ukpKtGxSAlC79HNN*3,#,Lx(b"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block043
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block044
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66A/&(c!U)c1pp#A[#&Iu6u1?@78@gAq_zikJn?%_vnVfKLNJ*FvG=%gh6w&O[]ezz+d_hGM?8/7n5c[O9bhZ:+X%;Y?*4eH)=%,QBMk4~Xf(&w",
    "&DDv(c(YlJY=wnq2#$g1QXvpj*g(3/H/GZs/shS$6=)#pkNE%5JVXi(gcyDqySg~k71bp3BXeV5eaYaaa8vs0wsj@#Vi;tdueaC;Eu5I=SBnIzIB2JhT5a47",
    "yaU8T)W3gtl-M(L!9xyT)GKjQQ%QTZVCpwqRNB/xTk~PgUZ$=[WrODv^9OR:m[ToA2:qKs6eQn.p#/YY%zwyMz^6g3u1NI)?C,W1;?5Wao9]J9h)cUeU6y!H",
    ".-NI*0soB&Llb_)=.GSot$Y4~0HgQ1,VjfaM~P!iU8?!v(pc_AKmcd.h3*!KJWkB!9lx;q(CH6iF*nnL)zhtOYF?=$A:_k]W/$#mN&=)E-tiITLt@U/*8Yve",
    "V=k#20Cc[e0NLrY4Tv2)09*DDytq=Kx3.%64)AF;c~2+fW]Ut3$t_+DPqR6f3mpmA;h7sBGyEe,hL!j+c8:6d0co2p0vlys3wF?fWc~gnzXBMDm0xA&s+8HF",
    "/++(A-Xo#]fOKt+ud+[iBS#60eRf$J(7t%zSQfKKbDVadEkE=a=CDa?%(w#[EzJwtIA5JtY11bFvmf!+Q06$w9pdrplipl2XaN561E%8"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block044
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block045
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def data:CompactStream.Payload:=⟨252, String.intercalate "" [
    "00C1&2mk?66cZ5,XoMCO1OQSb[+pz=k6OBJUn4G*6O,^d*&gfcvum;Xv)M~eX?#BFoVaF7rWb7[4LBF?!cp_+;-VmUDuN7$-r*E7=$XN,H*/hH?4=BZ;!9j0",
    "[T&A(EXMoPAN5*&])9hws&vWINPg(rJa4N4ZSAz*=,A6hQyc8O6XfIaHd/jzd_K3I(:o4:U^Z*c:3)8Ls?z9YoJXNk*9nZJYr0%15[]ybe=5c_y0a?@(AzhP",
    "/;?XthkL5m3CyGZ-^/xpo9V*sn2t0j;BusSX5+CAOxunzlFnEM+auLnqR_e_3j;u(l(hQ0DSQ~2k[5*Am&n6E]Ut;L?*#U^6W#-LGmhaxW^$#~Ei=HvpCde*",
    "4TYQ@neGcKyIRabkNKZ#(^]OREDW,;Q[FB-0]5wO*T^Dli1aH4V9yvM%Qr?V8WYd1fy4P1pne1~C5C;gC5:Ngr@7Yn*2sVa*oR-iedp*l^CV]7*(aO0heM/a",
    "b,Z:-8rqt/&upH_#2Ygb5E*eF4*5SA=uxNrZg2q33pj$wvqEp4eVL8,&_ojs2,68in5^j/wb[v?ny;_]!i7tsx:7wI/l!WUmkhxK$uC8R*?l]E5THf5(dqO7",
    "SZpi,c%BBGOC:Fpr4W#N3?lC80D?hIzFN9&iP=RVvEe/?)cNLK^4[E@N=C3$+8uDTt[(;F0)AE"
  ]⟩
def rows:List Int:=(CompactStream.parse data (CompactStream.readList CompactStream.readInt)).getD []
theorem count : rows.length=251:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block045
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams
open DiskCovering.Geometry.Basic (length)
def deltas:List Int:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block000.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block001.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block002.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block003.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block004.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block005.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block006.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block007.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block008.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block009.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block010.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block011.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block012.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block013.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block014.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block015.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block016.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block017.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block018.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block019.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block020.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block021.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block022.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block023.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block024.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block025.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block026.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block027.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block028.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block029.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block030.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block031.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block032.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block033.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block034.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block035.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block036.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block037.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block038.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block039.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block040.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block041.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block042.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block043.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block044.rows++DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block045.rows
theorem delta_count:deltas.length=11534:=by
  simp only [deltas,List.length_append,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block000.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block001.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block002.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block003.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block004.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block005.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block006.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block007.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block008.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block009.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block010.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block011.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block012.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block013.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block014.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block015.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block016.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block017.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block018.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block019.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block020.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block021.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block022.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block023.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block024.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block025.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block026.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block027.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block028.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block029.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block030.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block031.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block032.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block033.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block034.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block035.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block036.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block037.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block038.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block039.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block040.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block041.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block042.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block043.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block044.count,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams.Block045.count]
def charges:List Row:=List.zipWith (fun (r:Row) b=>{r with bill:=r.bill+b}) DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.charges deltas
theorem shape:charges.length=11534:=by
  simp only [charges,List.length_zipWith,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.shape.2,delta_count,min_self]
set_option maxRecDepth 1000000 in
theorem verified : charges.all (valid (run true instructions))=true:=by native_decide
attribute [irreducible] deltas charges
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.FanQuotes.Seams
