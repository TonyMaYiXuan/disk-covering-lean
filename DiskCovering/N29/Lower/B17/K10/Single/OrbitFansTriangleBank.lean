module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoutes
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoutes
public import DiskCovering.N29.Lower.B17.K10.Single.Triangle
meta import DiskCovering.N29.Lower.B17.K10.Single.Triangle
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle
open scoped BigOperators Classical
structure Line where
  count:Nat
  slope : ℚ
  cap : ℚ
  deriving Inhabited, DecidableEq

def read (d:Array ℤ) (i:Nat):Line:=
  ⟨(d.getD (3*i) 0).toNat,(d.getD (3*i+1) 0:ℚ)/100000,(d.getD (3*i+2) 0:ℚ)/1000000⟩
def w (q:Line):Fin 3→ℚ:=![-q.slope,0,0]
def d (q:Line):Fin 3→ℚ:=![-9/20,if q.count=0 then 0 else -1/5,if q.count=2 then -1/5 else 0]
def checked (q:Line):Bool:=decide (q.count≤2) && DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (w q) (d q) q.cap
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block000
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "0RdA(4*&s:7Zwr[VnP_i003n&PxJr)j,dR*N$/7eiYoK+#u^S]5]PZDkHb&j=0Hcq@D9J*7+1*zWFNER=W^Wb=*;6XEcgP&2/NKu2^?S7bLZ~F+~ey9/4NT@",
    "jPv0!Y541-atiWz&pUCfS1vap8lVOpz:a#uB/;Nh#xK7I?rMDGy$Is=F:VWyj%;d?Y&7@.EL09&EgCgfnn~?[i.2vcAW]#^hlZWWdgN8^4nMP!T(Hw_4K93b",
    "4z0@RoZTNe@3tJcWrm_fK647zTOMS^G=LaK/t-[Tky%H:DIQW!imRF]s6_Nctfi=8$1S@4/t&inqOzMsQ;$b)87IV6Vv5RuSy3_ROlrB2xY]c!MP*J6s#(KO",
    "Iq-~g/=pe-vaTm;5cBt.352"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block000
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block001
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "00C1&5C8#;6%[T=G(r?:000012?^0c+RDp4T9g52hDUo=KWi&?WpmMt5/rsxOMR=bwUzZu!0GE3NtgDrp4M1t%NDA+1&9aQ8+%z~Yb:U:nU^)&4MFW;eXO&;",
    "mWyPy%/lNeKlZZI):@4=Vm9uc4yW47ds%IFEz-,j9l.^qk;m!@thjs7B7Gly0;D.PwzB4?T?$B.A(6([qT0);S$5P)0E_Uq;b~ZFZDr)qy)sGgO2n.KX^.QQ",
    "viWI/c]fM4tVY&f+RON,fJF[Rq^2LG8*4BwW(rjM--Wc#[K@$MwU^#.3[,CRXdAY(#=1og%tNilrO[s#HJe$9YcX2AFc/714M1&Xt*pkInC4;H43;;2=3yla",
    "R%9)h"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block001
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block002
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "0RdA(0ssM!784N.G$a_q002WID02V+W/EEMw4]=r9P2V,ltrsQip/L(I;SuBrET2=9XZxzvoDK#Tso1;1a+B=veZdF8h_Sxb)AStBzh7Az(,mBqC80@s?$cB",
    "M@NgA=k_)Ur~MVCGLK$iB/@[0)5uGC]51aX-VqKnJ;u37d%.U_65G-G7*~Q-jq4YqLnChl2-X4uUVtoK%n;P[J2(0f]nG;91wbkMuHDSRlOML$8A!SC-it=d",
    "G2L9!QVVW1S1iXl8_,($s.YM-J.Mzyp;~tpYYdGsjK)eyJQ_Oet,F&L%w0VkMoO?Ls?u^e#a:]F+Nw$HLN?qUCsdnX%D8Fnp4:^mj~oGHYOvF^(]T@;1ysc@",
    ")l&%KRAH*)sd3QP+x*I5B_qQG)Ldu^F*nArqF#iqC&L#;77,3f"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block002
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block003
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "00C1&0RRDz5)lv&RUj1/0003)bA12+wUnY&maH[ow][ZiKGstm%56OfsAPZI?Y*fxtf&G:CZ4hVxxZ?F+RBqErwehv4MX-@]j926D!k8yw(h=c^Jus9vapVR",
    "v(S@F7G12YwUwzrw_=nO7]hk54%Sya%JC$hRK&H~u]&8[Yb*^)hLo9itC-O&U97QcmOxm5YjLx+Yj(2A):)Z)JTTM@OI6y,J6UM9Ej,VKTC;^S/.Q]!thOU/",
    "*Kq1xe)F_KcCy@rTk+fzy$KH1@1epaS#l=QssOTkbG=v&);FP2w1!6:sxNCUwU/!~z#^xE;c3VR;PcWA?vNf^tV-H:ds%ygzFJ~hH%Gm!9=bxZFXEoDP~R@W",
    "/e3vw%nPY90A"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block003
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block004
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "0RdA(0^Eh%78DZ?Br@Tq002[ZV,WxVvjr,jDz0Eg(HhJiFrKS;u:gc;5v-/!4yw:Maj,@S8q7nhG@HyfHH2$1ti=[*3jqre07kPI%xSDOv6oRAgljR($HK]K",
    "G2aoaMzbMnk1Y65q:&oTYcgWABGsRSvk^PyvnuOit,GK[(HhLOGWfT#-naj]=vO]xTBM%/0DNmU&crM/(2yS*Mzj1&=g$!CFeuiD(o3aR!%zhp%UW*~AHz=g",
    "?2Et&r]tdf.gH:mso%p,pOU6a7KV+6Nj:DZEYqs91ksEsHcKsBb7;d(09caAvE,M]WAr1uuPj:;K[]CIyPL_o!S6yn&ps0Jys!i$E5pN2#-+?m=l%lPI.8yF",
    "?162oz^MNYd%UhDY!1@s-gPQ?%G06rw:P01a[LkhPdtscVW+&TD)z7Q7_Z:@06dh"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block004
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block005
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨144, String.intercalate "" [
    "0RdA(4Fds;5)lv&R8kif002TH=9+Qs/)ayx])A2yaHuIfPzS;KlhcI:CXVhrN!V$eOW[K#X0FG:Uzp&8-i:S3!T@POl%.BDN%6zc!/y]*s^O81(2:J/!%?l3",
    "Q.*2vxxWmwFteI!p~F!8:+rh^&:tsmpF&T.*9zK8DcWI;l6+h%aIB~SqGo!.u4Tfq3d)ljaBardP+Ti2tg2bV$37KsrNXkS%DA1odHdH2Tq[RGtg,YY09jD1",
    "p-/m!w_u%UV+_&Gg/KTh=fjz/64eUI6@xcf4ri/NWz-JyR#.4#X]zQZ0Z?:5S!4rZX54I]twOTOWtolX95n)kRSL?ImWw$pbKy!A)GIAKTEyzl+qx)LP?[8g",
    "ZF9q?pS+/2LbBZ@zYlOtLPCXQ3d=I^B0opf0%2"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=48
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block005
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block006
open DiskCovering.Exact.Certificate
def packet:CompactStream.Payload:=⟨117, String.intercalate "" [
    "00C1&5&]5q6%[Z]6hj~t0000009iQz+_2#xE]/maLnDrB7d4k!%eJCb5sWjM;agK2vhry5WRu^LC39JNti8fkEio,QqukbCYcIT-=lRNeZ.jTfn#/+y1/N]y",
    "eT~g#/CcJVgT+=cx6N_^Ijq8ZVTob?v./+Wj%zULn1==9E]Yd5vzp9JW,C]w3.NFBfabFpS&cRtGZ_Sr)j6!k);;w47R,0t!j5Y)HJKh~n6#vqv,6tF&1O*/",
    "D(#BR,O%Q.b6J*@%j0@-!:Ku_Jl1AC*/kAf8i0AM?I6!2]7*tap9AKzn$aF4E~=4aKt5^ptv8De"
  ]⟩
def rows:Array ℤ:=packet.decode.getD #[]
def count:Nat:=39
set_option maxRecDepth 1000000 in
theorem certified : rows.size=3*count ∧ ∀ i:Fin count,checked (read rows i.val)=true:=by native_decide
attribute [irreducible] rows packet
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Block006
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle
def entriesBlock000 : List Line:=List.ofFn (fun i:Fin Block000.count=>read Block000.rows i.val)
def entriesBlock001 : List Line:=List.ofFn (fun i:Fin Block001.count=>read Block001.rows i.val)
def entriesBlock002 : List Line:=List.ofFn (fun i:Fin Block002.count=>read Block002.rows i.val)
def entriesBlock003 : List Line:=List.ofFn (fun i:Fin Block003.count=>read Block003.rows i.val)
def entriesBlock004 : List Line:=List.ofFn (fun i:Fin Block004.count=>read Block004.rows i.val)
def entriesBlock005 : List Line:=List.ofFn (fun i:Fin Block005.count=>read Block005.rows i.val)
def entriesBlock006 : List Line:=List.ofFn (fun i:Fin Block006.count=>read Block006.rows i.val)
def lines:List Line:=entriesBlock000++entriesBlock001++entriesBlock002++entriesBlock003++entriesBlock004++entriesBlock005++entriesBlock006
theorem good : ∀ q∈lines, checked q=true:=by
  intro q hit
  simp only [lines,List.mem_append,entriesBlock000,entriesBlock001,entriesBlock002,entriesBlock003,entriesBlock004,entriesBlock005,entriesBlock006,List.mem_ofFn] at hit
  rcases hit with ((((((h0|h1)|h2)|h3)|h4)|h5)|h6)
  · obtain ⟨i,rfl⟩ := h0
    exact Block000.certified.2 i
  · obtain ⟨i,rfl⟩ := h1
    exact Block001.certified.2 i
  · obtain ⟨i,rfl⟩ := h2
    exact Block002.certified.2 i
  · obtain ⟨i,rfl⟩ := h3
    exact Block003.certified.2 i
  · obtain ⟨i,rfl⟩ := h4
    exact Block004.certified.2 i
  · obtain ⟨i,rfl⟩ := h5
    exact Block005.certified.2 i
  · obtain ⟨i,rfl⟩ := h6
    exact Block006.certified.2 i
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle
