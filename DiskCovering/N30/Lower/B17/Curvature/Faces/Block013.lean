module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank13
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"1p!k,2j~RB5)KFeAs[.fR77TTLRJC;f.M4N@a1)ynD);y#HM*f.[8%b1Lf:5jA&klKnNpHVX$EFk6..la:p2:E+7zIAc!lFq%&HuI]zQJ@9XKskNiL&iBR%&gD;alNuas:Pe9MS5C^!8$t-#]zyu.0C.wBtt.D^!2q838li/^]yrjn=u6DisAP]n:h%XA:SK#n~!GW%Ox;[mL03eDwAdLgXc#Ndyy+T6LSb#uF4+sdKy=mY3%Q3Ec1ZoZn1R?K@)y]ZmG=#T%8Fe;Gm+gQA0P*(CD_n,saHSP:5F)7C0R(m+O:u+5KR7FM7Qq&Pu:gXQA[l1~E*ESBLzZkf)jO(.n*azZ2s!]/BKCj_,w5_o/PYS!9w,3.(.x#k7lG!z3_1h6M2?G)CXjeQc*8(@O-_TnKnNxx$ABRb*~69gPrb1aKp?BhLLv!(AfZ)&Zx4J!;Wli~2#NqfW!f^X=Jh[6xJSkV70e3?T3[r76N.=839=T_Fe5wT0E9@do2)7q2J8kwgJ*Z30udAd;*^3+hjCkQme1t?By5,wQ?df6E6itUyCGoz6aa$#Io1Rb+kA-4ur!Xi01!h.J?-HmJOm-TDM1r_w6p:%1Q:me&/82Alu1h+3@J$(Agmp7A@V^IEj=rj8piN6f.dVN6aa$Mub:1G:h#&3d1j9oU?GDD0D:T]y[;khkjOvT6VGa&M3s]PIi2Vb.bR;qQa1D$B7hKnPox0C6tg0OYYjoyzyb.I1%MYGYJmhowut9R-v;KU1Q1rnfG~)li14/RY.!DNf_+UC5e0JqAztVRu(O6IzT[O$2/GPb0f)f2]eZ$DBjkCI:?b^x0t-(e3niPx1R=X!CRa_^O:H7oDS:IPgKH27074,Eq^VjCCsNUFL452f1QFPP7$TSm7(@@]8aE,(KKMh;Dd^w_2FZaL+u#Hua^GQcSWD0SKnN]$#2@IN!k_!CyDy;[z@8Gv0ucjb$P1W+dnSy^4vAHa7(7q]T.M]?0-oTW8j-;H0vI5eAUsS0Ey?oJk_hCK1Rb96I04cCfuQh$bJ!2V%9yK-AP=.5fbjyzM(jPft*e0_AdTwTA@b5=--@I%9k%Cs#xqdwlL4ZN3oTH1!tT]v04iqJvS2h#X^=M_[N@4wtE.gyC-.c-Y9It6YV*Iu)31(jFe4*TfP@HV](o1]L7ZO81he.C2qGu_[-&;Ik1*;dIgB-t1AqVsLLmcCDE(SM,ws?/39H.24_k!JVgd+/CJeT!rNhhw1WmwVfPx_SH]&18Alp7C6EJY&L/BSxLc(^uMlb$ahy#KcB7hKT=5#Wz2,RO4JdvT?00IdZK#Tz3v-Z)OGJxt(d%$~70D=PM5I~5NMc,)wP.uqUg6=k3T!nA^!vO;Au%4nHKUv4E0S88(5fKD_c!y8^zuHk48!G1J5(oqnXb40?Hh^!Qj@&?o2s]4MFM#ntXP&#UkSd^z3FJ"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank13
