module

public import DiskCovering.N24.Lower.B16.PhaseNets
public import DiskCovering.N24.Lower.B16.PhaseCurvature
meta import DiskCovering.N24.Lower.B16.PhaseNets
meta import DiskCovering.N24.Lower.B16.PhaseCurvature

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Curvatures.Block000
open DiskCovering.N24.Lower.B16.PhaseCurvature Exact.Certificate.CompactStream
def data : Payload := ⟨97, "1p!k,0te@_6%,Q?L;--*17$QsXCwv$BhxT25N+dw]mo;ntLhRAJeAJ9pkE*Ys(91#oHB2cOA,OW!vayYg-Y2h5-h@kJH$bp6-e%D0B#gPvjBg]0ecV/$?aX%fc:ln2*f)$S7#8,&:6E&PY&HzdaTirai)HOzm_23!q.!wmT;2Nh[oFM:w+osP(dkSsrdn07,C0ykVyqMRZ:Ux(rK[RQK~^_;F?avr3]3p[6gp55N;S,MmRjDtMKQ7whU-8RXl;.y6GB6ZzU9,KhA/0%Ebaibrl4T,AvX.d@Aj/rS&J4v%(BwwzZJp8?%D#1kIUm000Hm000000000"⟩
def modes : Modes := (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).getD ⟨#[],#[],#[],0,0,0,0⟩
theorem valid : (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseCurvature.check PhaseNets.Block000.net modes=true := by native_decide
attribute [irreducible] data modes
end DiskCovering.N24.Lower.B16.Curvatures.Block000

namespace DiskCovering.N24.Lower.B16.Curvatures.Block001
open DiskCovering.N24.Lower.B16.PhaseCurvature Exact.Certificate.CompactStream
def data : Payload := ⟨97, "1p!k,0te@_5f2RpWG59917.TsXCwv$BhxT25FO)#]mo;ntLhRAGL@D~pkE*Ys(91#oHB2cOA,OW!vayYg-Y2h5-h@kJH$bp6-e%D0B%)5vjBg]0ecV/EdU#?O~@+@FG5Fj?g(93Eag0Hr4F~yfp4Iq%Cs=55p=B]mmC.L)&&A;n9*?hTy]W[FVK=*D(s=ln[+X@86d$*x)S#~Zxm,un4(+IG__AWc$GNVRp:_fB5j#1H/!bz$RNRmv(2q;)wUoVH)GQxv:zyB4huP;40~%;mhrq~T~JKf000000000000"⟩
def modes : Modes := (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).getD ⟨#[],#[],#[],0,0,0,0⟩
theorem valid : (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseCurvature.check PhaseNets.Block001.net modes=true := by native_decide
attribute [irreducible] data modes
end DiskCovering.N24.Lower.B16.Curvatures.Block001

namespace DiskCovering.N24.Lower.B16.Curvatures.Block002
open DiskCovering.N24.Lower.B16.PhaseCurvature Exact.Certificate.CompactStream
def data : Payload := ⟨97, "1p!k,0te@_5fBavMJE*#17tNdYa^8)BhxT25FO)#ea&S6tLhRBGL@D~pkE*Ys(91#tTJzsOA,OW!vayYg-Y2i5-h@kJH$b(6-e%D0XXTw%mM!(1.XK9JOFIK&]3Z)vm_PMnwnog5TB4it&k+#l8SwFS26.mOCgQ-Cd87=[ncn^VNKB/9[8a$q-xapQ*h)0j_!?M;Y=MZ;C]60lgKibQ_)f979Dt?PnJ](iFaYq8Ewm.NHhC?j-9?dC*]4t31C8Sqe[AsQidyr7;uPpQ7L^fYmOi2ZEGRHH-jRg37azB000ZB000000000"⟩
def modes : Modes := (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).getD ⟨#[],#[],#[],0,0,0,0⟩
theorem valid : (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseCurvature.check PhaseNets.Block002.net modes=true := by native_decide
attribute [irreducible] data modes
end DiskCovering.N24.Lower.B16.Curvatures.Block002

namespace DiskCovering.N24.Lower.B16.Curvatures.Block003
open DiskCovering.N24.Lower.B16.PhaseCurvature Exact.Certificate.CompactStream
def data : Payload := ⟨97, "1p!k,0te@_78DW:RVNu217$NrYa^8)BhxT25FO)#ea&S6tLhRBGL@D~pkE*Ys(91#tTJzsOA,OW!vayYg-Y2i5-h@kJH$b(6-e%D0XXTw%mM!(1.XK9Q~+$ih+*[Qa(nGlXJ,%^&/@xJkr:x?P(^gzE,aS.$E,RD9^yWQQqCaLmO,8sh#YYoE&6HmPr7*[D/Y^(N027OM$kzn4IoW_.e,W~h?yo=:lBFhZ#Yu4UZ6?g:B?kf&VosO&=Ay9lS&e/)tYzEWpPB6Ehl3V96FO6qN.8ZuQ,b&#I&TPOkf$5QSZ%h*Bn34+SWsYZy5s~6E.bM000+M000000000"⟩
def modes : Modes := (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).getD ⟨#[],#[],#[],0,0,0,0⟩
theorem valid : (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseCurvature.check PhaseNets.Block003.net modes=true := by native_decide
attribute [irreducible] data modes
end DiskCovering.N24.Lower.B16.Curvatures.Block003

namespace DiskCovering.N24.Lower.B16.Curvatures.Block004
open DiskCovering.N24.Lower.B16.PhaseCurvature Exact.Certificate.CompactStream
def data : Payload := ⟨97, "1p!k,0te@_6%!E)WG5LH17.=sXCwv$BhxT25FO)#]mo;ntLhRAGL@D~pkE*Ys(91#oHB2cOA,OW!vayYg-Y2h5-h@kJH$bp6-e%D0B%)5vjBg]0ecV/9RM4!$O.^;VM9JHMlI8boZ.~N9&Hw+XawgF2~,J)tWJ)6.OuM.HEgF5/:CM2Y$:y$:[308K(ewAn;lroW;S+Uhi_jrOfm$B#f*UwJ*Q?RDJfvaV838Vw.@:VDH,Ak1%W!V*vmM!K-q1_J^vQyO8j)0M@P;wqL:QNpdzoJk*Rdj?X,r%;PRE%Jfez8YgrBpykrb_Oxc$4003Q3000000000"⟩
def modes : Modes := (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).getD ⟨#[],#[],#[],0,0,0,0⟩
theorem valid : (parse data DiskCovering.N24.Lower.B16.PhaseCurvature.read).isSome=true := by native_decide
theorem accepted : DiskCovering.N24.Lower.B16.PhaseCurvature.check PhaseNets.Block004.net modes=true := by native_decide
attribute [irreducible] data modes
end DiskCovering.N24.Lower.B16.Curvatures.Block004
