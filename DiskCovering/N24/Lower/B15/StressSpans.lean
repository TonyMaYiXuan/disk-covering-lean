module

public import DiskCovering.N24.Lower.B15.Packet
public import DiskCovering.N24.Lower.B16.StressPacket
meta import DiskCovering.N24.Lower.B15.Packet
meta import DiskCovering.N24.Lower.B16.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B15.StressSpans
open DiskCovering.N24.Lower.B15.Packet DiskCovering.Exact.Certificate.CompactStream

def data : Payload := ⟨2359, "1p!k,2j~*F1q1?C85R=_hh]THR0shE8Nh/N6TpG*DtSdt-20jxQT*iUMuIQVhf~-kE5sZSLmyyjIVyjg#0S1eHUNS,0KxAZF#zfq7#]2ujbU8;LNAl@:quM%@@&q#[UC4v0uzWFSOOTp6j%Zf0vK2VSOOeaO0XXx5T#%dfFWwYs]lh44psn$@KfTSWV~R&U-:W-hkgPNi8c5X9q9kBFz4i4fCMpt0E9LG7667e!GY_==Uz,=1Rm17)?yJJf,U/QRMmP0%=N@GhyXzuLkj:x07HuaRszH-6s!RW5v?DPU.hKc%D=oSj~##?U.e~%abVYBz*un~!oU#55aPhZ1EmVU@bP#?tOlnM8lWMRU.h)k5FYW,E$cC8LF[bhf:q~1BEo/%iNPFPfrZA&?b![o3loSnuo^sEg.uF[v1,6,07Dgk8vz-]1apI12L+TC15PXf1KvC/Ne~VJJ(PK]kCs3%UGmxkV2q7~NvA,dn4njhA-dr,074ajRse*n7OVjZc/1:QXKDry08WzeLEymlNDoAenlKT0#5LBv[hIjq0l(V,M+k5Lz!2q7k+4vXFg;JJ+gV1agV:c3kCpj/TbyMv,%9:J5OjS4Aqv0]076xORse,77@0#c1T^O!1KKmNKD6.JJ(*34A*JvLSf?9JDs&A56~9af6nZn(e;&f,2y6ia0Ss&bECC2C3=iZ(0S+tySOO5NQm@Oi5Vc;kfFX*&D*![PhIRmlGyq@GAt88SVFL%Y-beX#p=56,]G:F,0R;Okk3vP@A+Q7y1TnA#umm8mFt7wD1URq+U.g96O2816Le+pF0ER07tN]&H3D?Q0N.cyGw^r&-2pk?KP%q9z#lkF0+_F]OBgQ=72-cY-kI.0tAq]]afFX?5MSvj%A%%b-fFZ;zs]le33RVDw0v4.Rummw!.zNVEd[[d+)5Z)BV:T%Im%t$Qolg9QLJuP1@n],p$@Q-5LtqF12xDLfU.g5AVPFVR2ytKtzz~ICm4G2Cg]uHU0Ss0ESOOZXLa+omEx~ernveuw1B2Krl%jr($VIqc]b:t-]_&Rz^KUdo8CL/-1](lDg&,jJkS7oz1P%]u=TTb^Gxn~=Kp]fg1%M%pgGGQLM4%vhsqUx/xdsQmwttt.0EBl+-38V?EI&ZE0S+tzSOO5NQm[YX5Vc;kfFX*&D*![PhIRml;+]RXXTGId.O2t:nz!SCO;ekSzyc6gBb,3z2t!~9U.hMi7#[ul*BDU%!R/~x3rN?NBI&PMp+%=*qFuPu7Xu(23jjiiLyG[I0E8.5tOlu8Em#5+2x71Vz!247g=7T,O+^!R9[T)!@/2nm;IUwlwdFy9*p@?gRs;7w.#+vNm)?Y@51/vl0R&(HSn_MgQm@%Fr[~[phQJU-5XQg^zz~AK4!]ti1QD?/ummBnAg_~62&k^Gdw@H_nO]I4vq.APEp[S6JPep)k:Q^/T.3p.FzWwq41lM[0R&(HYyk*t2rK~%0SYVuECCEGbgTgmg#[z?bbtx)fIxc&A;$=$[w=G/9R05V5I@xktN]#GIamnV+##;8ummx%D6j+^ElRKi#5Sd36=VdX$@oHPj1r3rhZX:XI%!q@SOOHRVz2_).8W]qgX#)o76BBh7Zw~A0SHzcrBnux2vV:JVHQzfD#7,JfI.YtRse-n4NwGZSVLG-VORnj7]U#3v9&az-]f3HS+?!=nlKS&#5LBv2i$Z.gs1:O0SZ.CSS-48a.Eyo8iim8dxuKGWI^A2wk7cU]g49(@UMc-fglB!R00AZYOn+[5anSFu!^1BA+Q7y1TnA#umm8mVz7BIBGqD.%8AOrLK??y07Dx9gb9iZ0Si;C0C"⟩
def table : Array B16.StressPacket.Axis := (parse data (readArray readAxisSpec)).getD #[]
theorem valid : (parse data (readArray readAxisSpec)).isSome = true := by native_decide
attribute [irreducible] data table

end DiskCovering.N24.Lower.B15.StressSpans
