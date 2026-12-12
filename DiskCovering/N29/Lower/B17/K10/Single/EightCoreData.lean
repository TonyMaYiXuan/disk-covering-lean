module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice
public import DiskCovering.N29.Lower.B17.K10.ShellCluster
meta import DiskCovering.N29.Lower.B17.K10.ShellCluster
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Core
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource Fan.B17Unit22.FanScalar Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped Classical BigOperators Fin.NatCast
abbrev Model:=Fin 6
abbrev Face:=Fin 22
abbrev Node:=Fin 22
def packet : CompactStream.Payload := ⟨942, String.intercalate "" [
    "2;0^:[~wHBsG0%109)q)4,E.hG!@*QP*Y.xOHg/%$AVFJ5.B~Me%py6STCZ:G(.+$,K!u3@Ow_#MI;K&cAX^I7+Fv+:LVg2&-gajf:o*wjYNcGUbxJWD8gw^",
    "tLh~r]_hYjnLGV$ov4@U:[Jk#l=Qg!9.p*[XZlHl!~.DwyDBCt=99NE#ClrhYbYlxcrs]p-6p/&rpihRm~[)[5Y1*A;5L!#zM~Zm5t(Ge&j;8GfO~F45eZcL",
    "L@iE@l4rzZ5$LT!pOO)l]I]OTYDiai^4EoZSE(enm@/+#;zmk?ZcJA@,3gdUq9PFT!fS$Z$6L=$loX+Nf=Tz4pe]Va3asR),z.Qn,yNeRfSfROfc+v,@@SG%",
    "2u:bWktE!^Gh0w=vxFxDRR9JcLU1~sg4Pu*SZ/5nPQnv_MtG,jl%m.mVgsz0VQKb-O8H~f$L[9BDZAPsGWlfI@.:-xL~yPHAvj!LRe!tkRz-V,qLPBXAV0Z/",
    "Y2xJ)*,/4Pd%!sbEYjS+z;;tdoB#ob9$^4XP83gl,~lQa?7sjaaH3W;T%shxCkuQ(s]k+zTa@31CjrBj9]d%/aP3fEHH0S(d=v9GILl%=s3]Pf?]3,I3t!(=",
    "AO,]]7P3Mzf%:*@*$&qRj:;G2:I]CXLbd!/MlP~as5fyA6k]o%F^pNRPPNhs2u/^]Crz7!mZH[6,XS.bsPk]+ax.Qy08#!TO[T9KDFjYSAi]7U3;~2w!f*fv",
    "?mz5eVK[7Hq?/C^h7*O,VK=Lh%dK:BCKHAMhoaT:pkX**1[~h)VK=L:%vb;]zB=)s0&,tQ3CZ,Whiqx65SaoKH(41GFg7p1kP?!4Sy2&PHcyzVG[~sE2vL[0",
    "z&l3U0~8!9w1[d=QyX3J*$XVn#/.+LUNH#7N:$3[Vw=s;LHEYu71,V?Ze0@TP%cbeCns.W]=c1Ji)t8viU8p6Zd;^y+r(2_h$kob8a%GTFq^lO3BUrVG3HYf",
    "gyBVO*tu6p7)_/Qgx~/jKDMDrP),,d?i_~:gt]T[2u/fn.LKBQrd)7d5+OKKPY;IGsj]v.D+o:*B/G_1=#BuY4TL8P1;*v&-Z&@E]H)l7FS#RP6NYMUg~c(#",
    ".TVEDY(j8r&ncFnBn:DiWirAi-YNK85ji2iPyiGEVH1!5m(//fQlpQSm!#ndk:+_lSj^i&zE,S97pWnp3BxrCOnU=lVK@v)6Mz6PH~/]YAOnzL00R?!05D,V",
    "5e5?0LSZ,nJ3u?,Q81h+nm8SLM6XqH5!m;#g49Asm?&25Nr]5.,0~qRK)%HCgoLrF=Hps*]#@pggms1TqdeVvMoRAP@G$D-c[I*qVv,crh)RY7YQHOF7W[b$",
    "L;UD?K+tPG6QD_B1+awSDRQ/nERzyFaIX,Y4,Hubb&BRj00zIrM@2$GPyw)LCkUK/W#/wT!f:xvOkE!23;~a$!f*fvCjbFJ!BTS!hQ%HDotRD&AHT4)u+5lG",
    "P9MxtfB+~M07*"
  ]⟩
def data : Array ℤ:=packet.decode.getD #[]
def read (k : Model) (j : Nat):=data.getD (157*k.val+j) 0
def key (k : Model) : Fin 471:=((read k 0).toNat:Fin 471)
def deep (k : Model) (b : Bool) : ℚ:=(read k (if b then 2 else 1):ℚ)/100000
def vertex (k : Model) (j : Face) (h : Fin 3):Node:=((read k (3+7*j.val+h.val)).toNat:Node)
def w (k : Model) (j : Face) (h : Fin 3) : ℚ:=(read k (6+7*j.val+h.val):ℚ)/100000
def ceiling (k : Model) (j : Face) : ℚ:=(read k (9+7*j.val):ℚ)/1000000
def d (k : Model) (j : Face) (h : Fin 3) : ℚ:=let v:=vertex k j h;if v=10 then deep k false else if v=11 then deep k true else if 12≤v.val then 1/4 else 0
def price (k : Model) (j : Face) : Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.Tariff:=
  let c:=fun h=>(⟨w k j h,d k j h,0⟩:Coeff)
  ⟨c 0,c 1,c 2,ceiling k j⟩
def check (k : Model) (j : Face):=let p:=price k j;decide (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.zeroPrice p*Exact.Interval.ScalarTrigInterval.piBounds.hi≤p.cap) && Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.walk samples p 30 Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.fullBand Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.fullBand
def edge (k : Model) (j : Face) (h : Fin 3):Node×Node:=let a:=vertex k j (h+1);let b:=vertex k j (h+2);(min a b,max a b)
theorem selected : ∀ i:Fin 471,5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low i → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high i=8 → ∃ k:Model,key k=i:=by native_decide
theorem rods : ∀ k:Model,∀ e:Node×Node,(∑ j,∑ h:Fin 3,if edge k j h=e then w k j h else 0)=0:=by native_decide
theorem invoice : ∀ k:Model, (∑ j,ceiling k j)+2*(deep k false+deep k true)*(if 0≤deep k false+deep k true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo)<124/5:=by native_decide
set_option maxRecDepth 100000 in
theorem model0 : ∀ j:Face,check 0 j=true:=by native_decide
set_option maxRecDepth 100000 in
theorem model1 : ∀ j:Face,check 1 j=true:=by native_decide
set_option maxRecDepth 100000 in
theorem model2 : ∀ j:Face,check 2 j=true:=by native_decide
set_option maxRecDepth 100000 in
theorem model3 : ∀ j:Face,check 3 j=true:=by native_decide
set_option maxRecDepth 100000 in
theorem model4 : ∀ j:Face,check 4 j=true:=by native_decide
set_option maxRecDepth 100000 in
theorem model5 : ∀ j:Face,check 5 j=true:=by native_decide
attribute [local irreducible] check in
theorem paid (k : Model) (j : Face) : check k j=true:= by
  fin_cases k <;> first | exact model0 j | exact model1 j | exact model2 j | exact model3 j | exact model4 j | exact model5 j
attribute [irreducible] packet data
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Core
