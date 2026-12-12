module

public import DiskCovering.N24.Lower.B16.RoutedFans
public import DiskCovering.N24.Lower.B16.Profiles.Block000
public import DiskCovering.N24.Lower.B16.Profiles.Block001
public import DiskCovering.N24.Lower.B16.Profiles.Block002
public import DiskCovering.N24.Lower.B16.Profiles.Block003
public import DiskCovering.N24.Lower.B16.Profiles.Block004
public import DiskCovering.N24.Lower.B16.Profiles.Block005
public import DiskCovering.N24.Lower.B16.Profiles.Block008
public import DiskCovering.N24.Lower.B16.Profiles.Block009
public import DiskCovering.N24.Lower.B16.ProfileDirectory
public import DiskCovering.N24.Lower.B16.Profiles.Block006
public import DiskCovering.N24.Lower.B16.Profiles.Block007
public import DiskCovering.N24.Lower.B16.Profiles.Block010
public import DiskCovering.N24.Lower.B16.Profiles.Block011
meta import DiskCovering.N24.Lower.B16.Profiles.Block000
meta import DiskCovering.N24.Lower.B16.Profiles.Block001
meta import DiskCovering.N24.Lower.B16.Profiles.Block002
meta import DiskCovering.N24.Lower.B16.Profiles.Block003
meta import DiskCovering.N24.Lower.B16.Profiles.Block004
meta import DiskCovering.N24.Lower.B16.Profiles.Block005
meta import DiskCovering.N24.Lower.B16.Profiles.Block008
meta import DiskCovering.N24.Lower.B16.Profiles.Block009
meta import DiskCovering.N24.Lower.B16.ProfileDirectory
meta import DiskCovering.N24.Lower.B16.Profiles.Block006
meta import DiskCovering.N24.Lower.B16.Profiles.Block007
meta import DiskCovering.N24.Lower.B16.Profiles.Block010
meta import DiskCovering.N24.Lower.B16.Profiles.Block011

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block000
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨7, "00C1&2LS*F2L_fS00JThAOHXWS=AXi00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block000.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block000.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block000

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block002
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨181, "00C1&0RRED2;YZJMKlWv0sulb&z_Hbzg)-EeshX*Eo7%53tg#z0=zw$0Jf5tfGr9JU.+SC7y]V11?~7~p=1!ukYEdGIv4[l)[kGLeIbA;,@T$Su[ZYbXK=A$4LQvDaB~1!=a6!tP0Rsk?OyqDJTNJzAX9st7y]Wa1?~8.L4YlhpkNDM0-uu"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block002.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block002.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block002

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block003
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨589, "00C1&0RRNe2;z!RWJC)J0RS]q)++#DbM5Hs=;O0&E7UnY/wGckfGV.-S9:tYTDuVd6/%tSB8f!6/BxH#p5/PS:(x9p69E-J$$-wB+[uhfPGAc4yD$YxIOYmyfgoQkxR;T/OiTsR1c2;=(qI.0ra&n^Q&Li32&uO)0TgAJQT7%Sp(zkS)l[=Qu0@lRbu(rF7NP]e1wbxf0I9n$09BdhH8uJ36$fk50-nv&098GhVbZj,%mG!l.?n9sa]yF!xqvFRM8Fl];qCXtxiCjo[.Ml*-miWvo8^zhshq.@L$YC(WAQKrkpNU534kh5#K09Nc3=J37)&Tv2Ic_Orn3PRR1RPYsi!c=R8yD&tgFlc)jlR6D^:SR1z_l$0-dTu0bggBfGT3lz!eyIm-$(bfb6-JU:3$4Ek3^9wT0pc3U]*r1wdY40IMG[Aj/tMgIb!%z%9]vU=qEROaWJR.?ZX*vjA5)o;r=#,!KJ2rse:w=pA=NJvo3]m?]IiOO]^3E27K+1vvSDjeHL.01u"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block003.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block003.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block003

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block004
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨31, "00C1&0^5XZ3JC[UG(#f@00RI6uvIPqz6nuD%aWJ?%8HX)b,chW0mL"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block004.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block004.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block004

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block006
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨127, "00C1&0s#Pj3IzlMR5ddT00ICrcDla+yL:,ZFa.x#m-#;o%mGe%:GZ4!DgA+3eb+x%-?eCArB,ADBr0YAD43/K?[Zo3zf%BFifMo-bu@;qOcr1YVgRJSrU0a[/xzGVff-XFf!Q#b7@RE6"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block006.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block006.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block006

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block059
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨7, "00C1&1@1yE1@lNO00JTgAOHXWES)w000"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block059.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block059.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block059

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block060
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨55, "00C1&0s#Ow2;zuOB~:#CPyzr0NINe8$Q/vk,NAq=E%F!w3qaX[0;/k)0JK4v?7]*B0?EVv08"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block060.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block060.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block060

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block061
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨247, "00C1&0RRE@2;qoNQ!=(+0su2c%3lCr3,w5K0ZOy30H!(208:ilfGOW^z!dg5U.yK1Fa-wDm-#cuOaV#8rU0d1(*RP&:3_KPEWi_[jKCC#e83cp*E5e#xfoX6Fa-+nm-#!um-#Uqm-#ZBm-#cSm-#e2m:QE^Q*Z0;0;EMF0ZI7G0ZJ&$De3-qqazR@!w;HQ0y7;@W$Hz,ogrH2leLfqlVO++$-Oxh@N[0?])j%Db4&qD6]Y~D096~"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block061.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block061.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block061

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block062
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨577, "00C1&0RRNS2;z%SMN^t40RS]bJ[Dg+cb.l8m/&FG%FY+oM8FkR=;Z+BX)py:0oGk,r/G?KOE!oF:m.p6g0rROJ1[wuBm/4YvjNqA$$%?8tiZiL9$*%g0JhzEs@SU+SgnW[d6Y~6(wP8;QF359twAt5(S4W&YPL)QRQx6ZDiX5*E_(gUHAW&_1W+;D*6PDds#:#?3jd_60-nEf0IP;X@ny(@2Q]4TNesX(*uyZbsJ@esR#j#IE3:lzH4sUF7LcUD3sv=D0[%/LhU!w20KG,YT8V;];QFnxQ9=t_qYE$vs9Bf,8sX*_b)4COPL#yM4zb2z0H[sTf_2I/B_,7*UU?DLNs$0lBFTU%M0CIv2Wij-f-$*wz^~9%U.#ZBm-$^qrU0mc@Fy]y5in(Ev6wQT.:mtFlj(pf)@#_*PY=kl9LxgRY!d;Xm_!7oQ.azn7bDCKx]/cXouV72tlD4,D=Eo23X&Os0-pzS0axXi0]48(FhNq&m@D?=%n]nH?8s_r06,Po"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block062.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block062.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block062

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block063
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨7, "00C1&0^5XB2;+=V12Yo^00000cHf!+08r"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block063.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block063.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block063

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block064
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨31, "00C1&0s#OY3kn1SG&Ca%00RI6NR/)CB2/E~UrYg9Kt./uz!mNUc6zMT01"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block064.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block064.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block064

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block065
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨145, "00C1&0RRD!2;YcLR5J;,0su2LyB[1mlh-^^08:1xfGO%z[2ND@Szns!]c72O%)^jq3d]jYu5S.MW&=:EjMw$xlK=bFl)ywd8ekTB5rBxH$vGe^vZ@o4DTUJj6x/C*dVs9JXO(n%Qubh8DH:oROz^)?0C8"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block065.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block065.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block065

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block119
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨25, "00C1&0s#OS2nYxR0yHBCKmz~(bfYBzUaVkVE82@!.(*N009"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block119.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block119.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block119

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block120
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨211, "00C1&0RREh2;qoNR5S^-0su2K(l,E5g89j=dg;)r6q4ho1tWOC1.LL)08-CWz!c15Fa.NXi~&uClK=k534kdc1i%!Y-$RAAB[?guColydp5@SUlAOR4QgfIB3Q2PSS,^:WMp^?PN/je~OqyT]M/D;nS^D~+-$Rj]1uzRP;J!L#fQfFW=#i+Ea=r;Wb)%C3G(,]4DJB4:g%bc%04j~"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block120.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block120.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block120

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block121
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨547, "00C1&0RRM_2;z%SL]tk30RTiqeYF5k?L?uEe%Rh_xa[0cTyGoiZwup2z!g@q.lkHzv#vL+iLPK4oK9dmePjY5-!?-%qkB)t1Y0A!1XcCK2UI1=0clpuz+KIz!39Vh7sF~;2UJ.e1u9C+D$D?$?[,!*G;c)lsNPbt2ABfBxzhkuRytuSDzi)h1z2f,0IIz(fg2uXz!ezTU.%4;Fa:tjFa.-BFa/0Qm=lgfGXPaSRKb,A-:,fk*5(qdEan7iU1kC*3Nrvy&y:K8YL3hTsA%RE[AFsfIDjf9Ie-ojIe@X9S%6wXw7=Mwd6)vJhNcH,vj$)msdJbwTb,B%Q-Ez0SE$SZ3Y60T0,[2hfGN6^FLaAZSHMRQ6-Q^!3i]Il0Hn%b%m+?.AaM?sFcD3s%mG_3Qvg&bi!cQ.Hkci!0Hgx.rjeYc3d*7z0a3bOfGWdGFa/&^%mGqUvj9~j8GtJN/3r];vX_y)cj.sB0mL"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block121.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block121.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block121

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block122
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨67, "00C1&0s#O+2;hiMLqsDB00RI+)+$~Auc=46fGwRSR8nuq.?Z,5B)_HrDqGz*lK]IcIe-y0:o5hZv%J6,0s+"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block122.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block122.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block122

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block123
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨145, "00C1&0RRD!2;YcLL?BHt0su5MyAJ;R%./S^%mGfdw/e_Ru18O%m-#j:m-#XdCIF=QiGV5AZeR*f0$:V4.d@1Tk0t/5L/Mh.697[KB)_A!Suh1Db4&qAS5wRCxG$?CBwt+[6)vIzExjNSsbMe+[XCl.03ae%"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block123.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block123.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block123

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block124
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨583, "00C1&0RRNY2;qoNRYVI40RTfp;h?n2AMJp3THSizOkBVfUtGWyuWR$[6~9[g],LZu=;rumujXJ13gBh]0IP-zU.%4+CIG6YQ^s1L0IeLafGgo9fGQ;AfGSBjfGS%#^Mk7emj2hdEq#*(U0=u*[)XXk?N0eoMVJDrBPIi[2f2Xj@(@C%xl&*XuGp9YD]:^P3fakk7rWMA0d0hsxpuo^F5YJ#+yvwTy7oT*Ie/Qu:ZkVr!A-8*FfV$n%mUpZ1,t5C1aF],fVv7M2.3#y0IB,q0IIy?fVwUwfqELbU]a4sm.Xj(8G+d[nFX0id6)u^xEX*dq=9/oDPv]-HeT6)0+)7S0Hx)afGKrmVOo._m/UV:CIGK(iGV8#u3!q:LSPDm.Crz5k(fTC&xwPHrY:OysUl!HI$oen1Eyvmf^-deVRDDbm-$-ossCn6schl?saWO!ny=ASKx*m&CI+U)*=-=t;qIUc-$X72keCsx%z%yFs:_$=n-.(Yv[hh0k&?+]PmI8I0CB"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block124.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block124.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block124

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block125
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨91, "00C1&0^5YA2;z%SL?CrA00IC+S66)iB%0)TrBg5kDOY9y3SC)%1tV=;0+P2d;N/X^vtjkr)k8A;ZCHR/gyaGz,np5oeqcIXn(S9!1zD@"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block125.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block125.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block125

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block126
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨265, "00C1&0RRGt2nPfML?BHt0su2aa:oDwGv~;O.LGHuQ///9eJT;G#E1xy+DrjRU8Vq^tEuhvUCh/3fGk?;fTUhrFdZm7%mGP1697?,Nr1VH)W8(wl)$8eWWX$y(gD#-1t$731tMh,1tIk;1t9G(FN:)#6qiPr8j&[b8tzz@:r$S(Ypg&lDZ~ZNE-)cHO3yF@Qt!+GD3B8X6io;$3SK0=1vYYE4$5yZ1(R3I8AQJm7D(ktvUToE4wU]t6z0H~2$,CJ08"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block126.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block126.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block126

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block177
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨97, "00C1&0s#PF2L/TMGh]:uU-zLH@IrT.Q/Y:7PrlFrU.wcs69E?#R3,qZ0/i5AFa:-/)W8*8SJMDh1!GJBz!lvvm-#@Y0RUIW"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block177.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block177.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block177

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block178
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨205, "00C1&0RREb2L/NIc0:sX0RTdFxUT;Ug!#[We*XVGS6+MEBE(Dq09G.!m-$p;B)_D*YNi0K;@Dqjr1u]mZzch4E0Hh,0bNOeU?;1Na]#ycRKP6*4CVl:0I~rZm-$sD.?m]Nxqw-:6o6[r1Fa-$.V*obR%&1h0.jYSz!kih.?Zf=xq/Ep03ZsH"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block178.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block178.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block178

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block179
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨655, "00C1&0RRP$2;qoNWkd=K0RTfp;$ZEZ7waaq]:UwQXKU8]omqfdtJYu&tF4#.D*t8x3d~u60.?YZ0Ih^XfGeA3U.&G4m-%05CIF~JiGV62(qIaXte66$[]n;tSGoTBlK[~x48RpXGE4+SQIi0*S%kn9R*?6TRl,aGdp-8Y6fpo,Sh+AMRzge!6]eE@1#hIl0bJoQ09Ra0z!l*WFa:/C%mH87OaV_3a^Cs-a]#m_6980M+[vWn#K0]Z(/ZE5!ZQX?HR?nN12Gd*O)~&hRP!(e1xqsk0911=Fa/37@.yatt8r[C3Y?J,0.E%O0IR&1fGbrdfGP+%fGRP$fGRn-fGSft0E%U~M:7Y~O-.2^S9vfIvt7&tHXMOuHr&F6AQqSVU=n=j@Wy6f)4A8RQ^,(J(/E&a1tiP[T_T^kaaZ*KW;(KLw&nuqfvX/[U;R52.?n0EK&Dw5U]a(GU=nx,2-Gsc1XH/l1W,ZDz=.FQz(qD3FcD5.vjG(YDQoK60Td$-Q^o:c+Nlsnvt7&r+*ts,DrR67@fIAT84)FSj!XerjS~P;UgW;PS--U3Rw@&Z031"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block179.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block179.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block179

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block180
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1387, "00C1&0RRf;2;z%SL_d#K0RTip^2Y6)Tlby5JALz4zWev;D_SbMl5f6;-TeD]/w=IF[^7s07w=M^s.[jIDSYMtudk*BF8l1h&R[.0ZeR+t+F&k-;B)XNK,G%*U;Q:XCIT#41X]1(neutWdegZA:Q1;Vzuwt?uZ_/cdbVH^@gydr6$x@!ic@,$2)yZlf(xXWm.XWhI+gg%Eu~n32T+8,tMgIJi&SI,0,/e3fqSf&m.5:W2O0FmfGQX]fQnZ+gSwNsfLhqOfGQU[gNl-5z%5SMzP_F~3WW^p3WTm-FGn@D9aRS~0/U~SgSupxfLe#Sz!d:m%mGtm(+6_23or]j]g@j,xy%CCoXjXuebWH7P(v?U6t@$P1y4,CLf/&^d0h_M*WV:o;Jxx_MbiLNRV?;D1%J~30964nFa/YS6984oX)(uIRTBVJRe:,C1yz#(0ye/gz!e8GG1)?5%mGl7GadAhY[^TOHed:iSuh1wE3*yN+F5]G58S]N)uh6OQWeYvm.W&xnSd&sx;$:sou&b3l.r[rqON1skgi_,YXV:]mStuK6/[!6E3~r#3#^!&1*of,0a0z3z!gADFjGSe69BXAD/-,&U6[k]a!dqSDcrynV=$.WSN$*x6$di@0ZcT&*DKXbSI*G?0Yn[uz+FpBOaWU2G]6*B&rCthsqDZMhHhj+kFH._5CuZtFa/6iFa/3BFfT#Ja^+ejvjG%~iGYfQ4VVI]PRxnb7iIvel[]ZUOI*Uu+,$&gtKwh?smA62E7oQJ0-Gw60H~3eU.z,hW(KHIvksPbNq~zC8.+yDnV58,.E8-:ucBZI3QeW_!/&n9%sA8Z(*YEmnJ=)U64L,y3Pmsl.oLp1C])CP0JlWUfV*e2m-$cJm-$ELCIGHsMqmnyo^pomsM&xiyllc%s/]CvRPkm2EiW;(0arA=z!l6)OaVtUhL]4Kkr],lsajwb3eF^~z!l110YQI!b1Th60H]$SU.xCqrU0Z[+F%N8&87gUsM25x3Z*6h0ILFEfFism+9bgo72Zq&1w+ih0a8-i0972!0JSahFezRWAPBGPRB12?6%R820Zp]P#uZCUVcym3FcDwYvjA0rnTLB.+F%x/;.N4Oq*[DK0Z?s=!=WyPFbhdclK=oh1yRe"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block180.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block180.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block180

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block181
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨439, "00C1&0RRKH2nPiOR74920RTiq%$)!Qk.McAOaVrtCa^K]X:$[tDjtqeT.n:Etz(s3u]nUdT?WHH&1WzLVge~#8Gu[Xn/l1M%S,[Ks/UAymDc74TtNkE%)k[6&6o;Sa-vMI0bu^pU.#^E%mG[b%3un?H1xm_M(lvRRGlyj3db[5z!hp:1qcCr0aA+)090noU.$)Cl)x1#j!9icG]6-iQ%nI-u_r[fR?gZe6&kYu5EXoYRZS2t3fwaQ09D:#z!e&?%mGp~DS#?!uhRfkq6cJLI$#QcccuWQrP?Q$1ySYzfGh7XOaV_NyucK%UZw!9jvCAXI_k^]q09kWvCIKT0n7nOUCaSWc2EM#v#)X(bMJEi.?m)E.?ZSOW&otv0DvoJ"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block181.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block181.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block181

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block182
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨469, "00C1&0RRKl2;YcLR74930su26**E_TZTHuc7K#b)0=z=]0;_%i0dH8C0JN=509%kIfGrA:Fa=sR+vnXM09p?8m-&DO)5kgRueto5T0_q/rm^oQw!kn2TB9ZaEfJFd1+U;N0=n#J0cqrz0JWG*09rjJU.+wOFa=cS7y]6V0]~j-,hX+:U:9[*3-_7,iGVF5fWQ[x.QM^kSAzgsX)s@5EzJx81*Tzu0JMZKZu]B:ErJ9q1+[&,0JW$vz!sne7y]N%LjYQ6xbpqbz!sQ;3,h-:3tY-3dE2?RgG3?3@g?2nz(&0Eq5Ha2!iFF.1::j[1Z#IlfQ:*5AjdH&KXo3EK%xM(d;o.3[BMYC5RbF&Fa=tYrUf-WrU!LL1@CwA5Wq&Y0UKU(U:9J41Gx9X09v5ZFK%K_Q(MYF2W;njflWaS5DT@_"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block182.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block182.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block182

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block183
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1207, "00C1&0RRcN2;z!RRYeO50RS?pJevRj;s%(Dpr=JLKou9AU.$1Cdc62Dcj_&LPc?:Y%[ZF$bJ-3+zeEDr3nl;-/GXh42*/;G0IHEl0+dvyfa:GZU?.b:0wdb~fLdWBb,D3*QVpJE3Wl/)if/Yx1u.Cz0H]kaz!d9dm-#rqvj9=PET-4809Q;jU.%)_Fgt3#OaW4vlK=qYM8FkssW1g-mrMa(?CkeOCuxJam(-*5uX11tTrZdid8te#p)[RsPikStc*!sYUnvIav(&()hyt4PrUmR&QvkK6iGV7ueqbWT88AU^dQ1Y=xYG__&PjmkN$OxCsnszDEgYB#@fO?mEvJ(L/b[+,2Z$H0o@U5?D?!:QoA)L!3hK#/1wndX0bda;09PnX!0ojYFbjADkOW)FD43W6DhwtU75Djoim[ma#a.d/0.aA*2W]k,2~~,vE6)JaE:NClSKsCWE!C3/8lEh[8E+7n09A:mz+K/IFg19Dm:RDQCIT-r$$@d2o;sUJfLpG2Fws0%m-$U]Oa-(hlL9nM0I_z4Fe5.mCKGAPAhR9/OaWX8rU0rVQvg+034y8/ieT:hBnaunDTBI2?ugV7f;zs^w3sQRe1T0r+F-hS5il1.zDxzv:2m:er=0H57D;tR0I8l_U.%#l%mGRES%4^VYcK?#V[c!VudKioRo$2Z7Spp80bf:N0H~MD092pmfGVf+z!mHHFa/PgOaWM7Qvg/t$$%-j+F:4^[!JhF1EwmZanlWSBI$tYXJo)#sckUbQcjo%RVGXX&Kc7K&Ef%L(6(Y;tgp-CG?M5hjZl*UY1HJvM$zO1Dz9E(U.&c(W&o~U.iW+M5iwOm^4ad0(xw2YKovKfU.#J:Fa/7/OcPbXfi*b)ObtoAlNXho1i%$v,!KJN-+RvjZ%koUza^iA/!t/.%g7B/q3ps9+3%PUX]Agl8qOvJ(_&4]jpN7&T.N?P0HO)DU;TPAf(&:bm-#vW?8i.6Nq]PS0$:Whl$ao]]DB2LnqacpBnN57AUjTdm.zCf0R(al"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block183.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block183.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block183

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block184
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨325, "00C1&0RRHU2;qrOL?BHt0svGqxv:CHxgRjT;7$SpF/hawQIRkO1tgOI08*(iz!XJOFa-HKOaVpJ(*RMAG]6*Y,7p0qPly3Xa4CRUT&[dWPP&@IGGG:LAQn2*Kq7TAhPzvu;M,K]U2eM=,D+S)h(rR#)oj3wnjktd)R+Q^NJ)UW7@MfUYLFV8LZ%2KeYt:%csYP6eYt[OwU88=H[Ks%uLm$+,%.n.g,8@6BNGAA$!joQ3O1:N0?$-2+^4c~Fa.u9T2tip0H;wsfQfgefGG-OfGI1vfGNm1fGO)a0Hj)Z02"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block184.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block184.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block184

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block185
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨703, "00C1&0RRQR2;z%SR74930RTfq,md=v,1=caS$MBZg1sYCz;cH9[z8Rd5Ct*!%mH0,%mGoo%mGkkOaW14lK=xH+[tv4guoRF2[~k7giHZhzLNk~V&uRTvk5Q,$b%]mvS134U6/x(dWT2brfYHCD(^_Y@M^z0H(sgfcQ6ZJ:mQodBP:*PKG[QAgdzZ^]W*Z?&?dsL-K@jMs?kJC!~)CMkTR8P?8i!F]$L9FpO?xs31$sxfmwiBtoC5ys0f$?DxD;(3dhNS0/Uv(0,.x5ETJoy1*LPCIHPlz1*m(NM5!y75iEe10xF:90IOo/1;W)bOW0uMEOJC5Qg.LDL&q/$)WI+pEWS(yUuhtTv9,(rxPU58Ie-oFiGV5.f;%;kMVJDlkmd]PuI39X9DwcGB*7gPDKHCgMa&jb*h~V]ATHzYm.6CRKo(igfvL=U?8i-E,e3wiQ@KNOTzP-hQGYN6RcFir6;gLh1!sJ~0bJiO08_c:z!f61Fa/BOOaWZWlK=rXe83g64/[&_cqSC-Z8;N[)JcH4dNyGm8S)7CpuE5pTpgHbvQk0Dqsy2AtK?tv+I/PieYgpM*2Do/KC/V1vAn/tuFseP6oKXdpw:*ltUrh?Dl/vP3Y1xZ00W"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block185.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block185.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block185

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block186
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨7, "00C1&0s#OA2;+=U0y82B00000.n/ZH1/"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block186.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block186.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block186

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block197
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨341, "00C1&0RRHk2;zrMV;qlG0suuri1h$:82JR807;kCe:3TkGMEBFsgVFX5+Dk,0ot?]oDRr]K.q%OOC_%]Gnfch5+FOHnx0I6T#Re-IRJ$,5dcbN0vdU@0n?dJRm)6:rT~!uWIzt&hyt$KcU3S11+pRl0FeMy#edTz1fUi[p$C&,Gm#J#+z.t*n1CHYgFPNRU(RMZQ#Hf@0;dd40z;CJ06YGeJcJV/WPlPNNCK]?%K#.YkOf;n.?W5UFffD;Afr%s07[:6T!b58Wy6].NCK=^%K#-.kOf(kHULXL1R8325wvD/$&dm:0thwI"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block197.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block197.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block197

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block198
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨40, "00C1&0s#Oh3knGXRWmXRKmz~+?rfKydD7I:(!v0aB^=qQ.p/?e%LL[sKXX^30-Q"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block198.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block198.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block198

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block199
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨463, "00C1&0RRKf2;PTIV?a$X0sulc(Nh43C-6JQkOEU;q5yQw0989=KnYJ7hyl_f0afjqfK@~CKovtl7zI$+1OZnzxqwy9asaBa-sAAI0=o$YwSAt5D+3^[I/ILIyt7dNuS^d]Gd&OkPRIhS(Xs$bAk-t(3;K=m:I;#=[oaLKX.Wc6(:VZD/J5bJL-,8W09x;P&rAU!vH+@9tbh]0JrD!0$O5g4vH(kD)Ibi[APT1N(A0nu@#g@uIm[mDf:ZtR07=sgo1W(JLw.js9Kc$Hkbo?~?Jk@2eHj2%,zGo@FdB#f41=txNCALVQV2j5tP7Y0SSKJyz3yO,p:V)LLctIPAbKDNN)QE65rhDg!Ki:8BtR8ST4Ct[R,ix;b)*mi:-^F$dm#cfy,r^@qtL/S(AO])1grS[DEu[r(eOkBRN5E]kOD*j2K2BRfxRq*pT6a_)Y2R4=@S^iz!J~.00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block199.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block199.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block199

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block202
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1335, "00C1&0RRfO2nPfLQ$q@10std+z25+cSC^Lq&!7TT&qM()de6NFU.9bX1ybKV0V$7/%wY_KjWc;qAU8YjfZCyc[^^)u/HdX9aRFP)fekT(y3P6Mt:2LVvo&A=;1&1_Y9I+tAPS(U7zI#R0)Ls_aR54bfGthKHe;y,2]J5!QkZr;0;kV:Y0-jDl.LR~N?oQVZ!?&Vx7h$yTP%PQqgY?#QLrEist6bbs3/4cU?fs0o[;d~$P*~ZWB[.AvjrL^sDLdffX25OU_IaXAPS;f7zI(:YX5nj1g3Bx()2eF$)1P-X2/cds$:9@VzUFvfuVpcQb546fFvNjhRYf0vj9kd/zt_Yfl7j5KnX!WFe-#M5Cu[BL-)z&0aVZr07@@tfYmX/8rPr!0V)Crb(#&tYqw;zCEPLuvg]cE3wmt9qd00H(V!qPsOT6VlywLK[Z$CDr5r-55]]t,2_eMHP/PEUN-8B3B=#mnLWp682_D4EQKA;;0;]Ne4/Ios4HSk91Q,HD&I_ppXM@s$!%+ZA!2yjO)IbuBKowi85CpBp0=f/xDyg1[m1f8UTC!vSl[lg9[JG]cWk[A#0Fpjl07@Gctu]l?2mp^P(EvJZ8m~6P0#k4hY4#hi?&kudN^6L0Wk?B*R.z,WGf]xR1gOYCFw]&SpL!4&G64e[kU=kUNMM2bU~a$(H4rhU2m-iMCVF5AD*S!(umV_D2C3d20F:^u06KL9RX~GLDxhHi=lY@p1gH/^Q:Z,.Dc_$V6z:QD%Dn~/JzE0;60M-F5mvx_EvwLB9#jM^2T%ZrrZ]:aQ$!#eDWDJnY7ImIG/u;EgV6v/fdEwlFn^(*ZXgLkFcrNvkO*Ca$N;@l1@HNkUT5CTH%wqbdAELGpaM+)5Cp8:^1?X:0F=#H06LHaO+LeMQJaB.7y;2YL-)$b7L;cz07[6xtwIBKilSkF2~m)NXQ-qHGuE6istOv2l:[V0HU?:q8o~j(wpoL]TkL/-t:!/pQ,d%MDb.h#l.3F,QD))*6*B/?jM)H%MofSbs/#0;(S$I$DUX-9Fa(G#m^W7^hytoFR39(^FPn%0=5_]nUyvSCH(&&)hzi)#B.e-QHy]Lvhyv5Fr.~QEngAq?)Ibu.KtWPKp_7Dg;7@By#z2K+H(&&?7#mZpzh8My0F.c-YIz2%B^Jg]g2AYOK~R9Mc4]CAvmgqmrI-I2&qM)cWC9ZoG5^=D-ef2jz]6UmK43RMKOh#r0Kf=A"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block202.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block202.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block202

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block203
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1151, "00C1&0RRa92;qoMWI@uH0su2bypI5Pcju:*0$PDPtc-zomPkkf8zpQ20U[ja.yoZ2hBT_%0U,ehsBKQjC~rstC_&6k@awvtfUOVDfX2~CKnZCiFhR6_5CvG@GIl=,u?.YuNw5M~OcZN3R3^%M6v0Ne&@M:0QUFR!F#t+TKo.AOV[HSO*#IO!fGWMozzJUj3a:JD0#~sh/#fdVUrNLh1c(%9pxrwlp#:lcp#2~OP;Hb=P0T3n#C~6&Yyg*40IQDY042(DVyje_?R;8%fFzI8RSIcYWB[!:0IHBD03_P3D;uciV?g^dB~K@I9ZjhKSZP:*Sg8P2Xz74eX(.3zVJU!BVCe)!saSv^X#iDJ*nlNe098sU03_T6fF(;+e7n;[tQ4,buh2loQ;UR#QUSVN(f~;eu:eY60IDd[0IDcb09Eaiz$*5MKoxO:5Cpig1zTA/0WH*!0G8,T&ivA1D1]wwU&rTNC,S+[AO_^_1+3*JC(Sz$pHx6rp0t1xl&nA!NPsG#htjeD0U[t%sk/@dDa%L#X~];dI_/P4q68Mdf(SLDhym7y4be[O712tN0-:;10F]zR07_RtRV^XSDwc=/6+ooG1fW7dUROI1FME&$m$_FR]nBCp1P7naFdL#hpZCl!yz~G[JnTRc5+Dk)1hG88uTLuwAOwg41xeQ]0VMN~l1a^QNh-(C.jFPwloY?LQBfUeP0^2L(y-(a(i?JQCKvM4Fl;*MAR!tNAOy5Bhyq#J0Jn%qoyZeHkSS7XkOESMm=CqLObxF]Bmx$ck?oCg$$)*O#DFTn(m)AelMn:3h$B[aT.,Lp0GE77y1Y@sh0;JBg-Ewe)3E;bK=?GrNC7Al!~rM~6?q0q1bV^$0/mM^09Edjz$*6%Kov[*5Co-d1zLwY0WEWo16H,j0IKBXfYoqvfGVdsKnYe]5Cp3ZtXFE22Jb^e65F%PtIPo+?79kh07!r-RETr3+C-ekRU#aK1zTQV0GB6@h3?t.%^oeyWB[![fi),+fQEZHzzIIwix5F33#9TvKEZYn4.I3vB,jBZ0Rdb0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block203.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block203.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block203

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block204
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨34, "00C1&0s#Ob3kwSh10ypF00IC2ROWjCRX$GbcxE6891sOu1BL,tK*0c201Bf"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block204.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block204.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block204

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block205
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1689, "00C1&0RRn^2;zuNL@,S,0su2ZT/oC_L0v&*i1jo8sR=878F$-d2oMVf2l-m3U.eQe!~p~B0HTvBRLB7WrU0Z;-s(Sr+0h.IMUVjsvYP,P+z.r[.paS0AV3sUs:+!Fk5s=E=_F;;yAUT02nPrpgZ;lCD5J&&vH(DUZu7Fs03mCa=a#&P=R9VuX~[Tw4OoG?L8A_;=,yN99!C6N0trQomt+8efdElaJg3G0CKb5A07APE5+2ny&JI%rk=+L3U.eQ+*Z~Oaf]7)RATcem=~nUm5FiRGRmDtzBBmg04lo5M6XqHws.8y)5#[jV=l!Aa;H,.Vf&hei2lD@xhIxc3Z,=]RRM,IsrUt_Vqyz-XVgQ9717eRVW6LCQ2zlZN0S@ENgn]9RFpxem5FQZk!lpn7MKC,n:JWt@NrX[$OhE9WU.yUOFdQ*nkSv*bOahF+SI3=iKoHG_RLOem2xR.#8ZmxA1rf0=0*Ks=0Y[RB0HeGl0HU]307AFYVwP1gF,!9j0E0OMkV/l?%q2/!CK9Dfk?,@c*nlA#08v?MfDo,oAP7~YD2TOID2UX6RCh$csymWFD4TgO5RVs@AOs/Ee1SxlK47AFaWDlvzZe*m0u27=MYdI#kOBk&08.AkfjL1F=s?d;5X*=I2xSC,J0hkan!6AMsz4w_IzR^WRv,vSf#jog!Q[V.!Q[9tK-B:?AOtWXkOCM1OdQMnVgRNR2FG$$17o=*17agn074;tqOB]jAzG3E5UmLSjY@OQMudPUKBgcDM,T,)fGqI(asWbHi?v9uZzcmr9=7PL%dr5mK!X6T2v*^&6!~=@LZc89qRO=a06:5!3Q1)$M[Vs5fFM91U.4!aqafu^qa,~r1SCZu6/72l;?TEk5LeewMZHYGD3V^b6.II?-,;r6$N:Ta0HFISl*j/BsemYNsf1Y[/=r2$/:Q/rSb!lZ1=ewn1=ey408+G5:oY5]8KFq=48)KEc2vXxNa6sdkO&&#NC6FWBmjoAQvst_u:ev42qhY,2W1.i4rGI,0ECL94n&Eh08@Fi11Kx8A(s*XRLe-K3SlI[f0T^OzzG0:U@?irFcLrrCjBrP61x!dp(4OD%#Z:ZRKx)c1P02]fS3=ZKoFypCn=UeC0!8%B~:5.1yc^NP!I(m5&,~0NdO@Ogn$s&vS2i8s_Kb.Kz3I8V2oDkAPPIem.1i#NCJr5.@aWi=&Kb3c:p1kOh6FHAPQ8ySxWSd0E4*zkPQsvOa@WyOnORLVgYAj4.T!pvc::[=~l7*5FjQfAM)&ggbpAIZ?~/]$s9lw7/S/$s_KSWG~xh3NcvzjQTkwZQR+Y,BEn!GzPk@w5FzOy2tz!-LH%^hAs#;L##3MfNa6se!~zF~cz@V[%Mbz]N0R_giph^fGOR!:5Fi#Q2u$pNumT790YQdcDYyazaR5,80RW36M~ndis+#~H5cVewhw#mcW9(++AR99Rm.?eE!~slKx)P$Qra%Y~FcvXB7z,GW0s;Xi0O9"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block205.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block205.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block205

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block206
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1092, "00C1&0RRZZ2;qoML@,S,0su2LJg)#^Zt5A-?P[HNP*,U5NkRc,l#l[ys:A?bkOdItm.15(;jCYdfFUJn/Su3B7fUMCfDjN6QQ65H2zIdm0v&un0Ec4[QXMK]II6J#0t5&oBi&t)Bn//zBn2P=Dyt9#)F6yPF#tjkf]C]kfI!*@q-dd2NCJ(FBmjoUk?n.yn1CU&!CdHyK/6@=IU;%pAtR]*H:#TeG?v3J5LhMWAQmLOFk:XOAUz/?5CkC^3Mdl00u(tQ3d$Ie08[P7fy~OW2y*cN-pC1WIGBJa4mKbJLyL$3S/BKBRWSt-V*s)al)w~8+dsOMiFr;z0EI+QMJQElLX])^l~pkSDzO4$hzJWo!~qQe0*yqfM.4@U@Vc:R0vAz80SmN]0EO5]QqC%3mMXCT0RjXPiXg7Yg&If#5]x7OiMEpkRKy8@6k+6o3NIpH9DooY1ajvo03mY]fDpP#V4@@F5Ctp39(hc/A(zQt2xYMVQkte9PI@Q/PHI4Qz[9=*Dy4mSRfqx*5Cs##.c:fHSb!+q;jQs/d58fGWibFltUwgb0ohGzf!R$dfGFL[U/(h^5CtC[#sNpeu:et9:^hjDw,5yqXyO2b1_2351Us4#AOtHQH^K3C&9I:Y^1QJ/0s-V]E29G,p)HkS$N:TX0Y?8gRgeM%2m*@*dPg7xUO*IBw~zuBY2*NfYM6i@X=S[+DFA?w=qmFkb^4CQAP?#%hye(m5Ml_^1OY;yK2;wc1PB6$I5I~d4je!fgO3mbAmYRTu8Np^*,Svds_Ku35DN):y::tdPap~#s=MSs1OY-qk5!NY1PB6y8G1([2A)6?fwzzXpek$tMNOSgrX(0/F-hSC5e_LmMOHuv5.pI3jxZ,Nk-DN;5C]::!~leMu:c@,tY9/p1c!)Oo;sSXN^*wh8kl;&9+1^MLm1YOm0^+L-sY[L96%6$08q%uKnOB%5CROmVgQ3H4bsjkKrE,=EOdITSpXnFfGAY-q-dd2AV3sj0EW4MP8/$1k9.LdqGy,^062"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block206.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block206.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block206

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block207
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨393, "00C1&0RRJu2nGWJR6[000RTirZC;NYBRtFVY%?*AfDk^w5K%1D0R*2g&7/T/K:$)j+p^&t8qB~!AOsKy0+I%8nvenr+G_3z5C_a;TQwjAWy_av.~*-R(EvuUfNkhzS*ZXZj$k(Kxezj7)Ibq^Fc49!kPxs_%mSD*?M74?0UGm~s%4u*s+(j26!F/B1w58O2ahF~gQLe_Koq9gm;No]C-+KVoIxV*4kQe~Z6E];2m*~_H#U$0BakF8%^rnhGXV#35I]EccI;!E2=?07NC5,@08&qz/F$K[at!9YIfipzT!2,BY9I)~m.@1b$Sj(_q5zF$fP#x/AR&60mTEu.VVDRg0D/JnDKE]W0RSL;"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block207.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block207.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block207

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block214
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨227, "00C1&0RREx2;YZJQ$q@10sulronHW8TKUZ(e9v_k)W8z&5D/!&-MBkp]2&UW%)^jGP[=[V0uh!&fF&#fH(EjH0#/^v1$Cwn097]zhok@Jp#W78AV3L3EEo+=3xokwIhcSYDG$!^8umd31igTP:AW/%AOwg81zP((0WFn~0rtko0IK@D040I4KoY/N6.#dVnE)g_1ZwBG2,Ht/5vZKx/g.BO0GIk2WgdoN&W5:x07?Yi03"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block214.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block214.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block214

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block215
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨454, "00C1&0RRKW2;PTIWJ3!I0stg6v0VUnUz~#G5^A9%47sd83?=Q*Q[mqdlz/Mvogf6h48#F11)rVo5wJjkO2C2whUT#VgyaKsqoxIPY3Tq_T53QE)isC$?GE[#u2TW3tQ3GMD*Ye;-ta$A(*@9DN)Z5Bt-@.esmKDa%)^jN3/b$pL-=A8w:6Lgryw@:.uDbY@ecV(r;CJ?DF9VBx.Cm_&X=.&HlzVmO/$onNM-_jkT5&0#t.V@am)g$ZO8(yOvC]$u:u.F[@4S(%)k/QaQWVVTjq0L%mE.)0u]]+0v9yqHIM:C]XTa9znhpCTJ(mnRe1sdPQC$v6.,j6eD1hl*K9TY:xLMKwaN$zy5^N0?K/3N#t0K!:j(.#]00G410T1_n1Nk;z;!@FKzUfe1Tg;4#t.07&.q7=/L7*&a)SdJxM2b11PCm748NWH0-_)]ZV-t_9@F0D0su&Z"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block215.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block215.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block215

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block216
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨79, "00C1&0s#O^3kn1SV;-s/Rs#S6.%z)nMRn($mOT:2@]C,b-Q^5]Bvup4Oh6THKo-:YfGXU[*TP%~^2wx8+ph///!u9GXUqoe33K?A01B"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block216.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block216.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block216

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block217
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨642, "00C1&0RRPp2;qoMLqiJ+0su2avxfix?W6Np.xId3so8Bwy%#?+X0)N#6FLAPk6sW2eFzPR9zX~p*bplb9bI_rL$i.t/#=4A@lbfroSeZJU.eQ(gaHk%0Ws-,:%-(o9DpdquP@1[asZ.9roaecV2nh1Fh)5t5Fm+P5;)]kiSIB*Cw&MC0-V7cRuCp7U0mpODrNwJ-Q&$y0bu*_;dAZ1@2B;Pc;Hp_Jb)0@!eC%(/?zRvaF@)Wx.~;#g]A:VhNJ-Ss$u^z!T@b(1QN0903liO!QiKPKond&FbXbSkQI]AObJPBBmqT[5&%NUuz(;A08tdGfKe3bFehkf1T7U1FWplRp6=U#4_Xv#$Ct.fq68)gAp(*B(#r6FX=r2,G=;KVky8)?ewY]=hL8vnYLEgFs^W%TkSLa(Tgz6q,0VeD!%FhrVZ;z1FmgZ$p3yK,&uowth=ngh2%^?:e?,P7fk*.0c_M]Xzf1-+!AKE[?GqfRSA,J@BnT$xk?n.:$$~Mpgn%gGrXUD$V1h)7*Y:YsyvhI^1$aOZAV3sf5WUHOW2IO;03bjVfaMCA1cUUz5QG$gM1ypID24RFVgNvZ8uEoz078Y*01"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block217.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block217.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block217

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block218
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1172, "00C1&0RRb.2;PTIbW-lo0RS?+nx6mwerv,w@tft@1V]D!0Uhl;uM(TY5YFNN31k8Y0I~o;GdO=EAQZlaS/=jSOn=mpmOu!fZx94eXZP90tCJ8$u55;[S4KbxEK4v(Gm)4hPF5fwChH&sdozdv1P_!%SC(%ec4rWMYalUN:,@$0]qk*]D4DPKlnj6oLLeXr)3^?rbbvvf6(9s;nZyAaL/Bb/FgsXAkR7cf!~qtK0+orG0E)uMN?H*JMLc8yBAv1T;/yISOzvmCHbC&ELm&iGMVLe:q]sr5n[RLTi&Fz,5ug9@1Y&gnG0JBUAOsKv1vH9x0F5S)fFnhuRqxYyAd;Kh1WA=a0wjYV;UOTz*R!9SYng)LfFMIX--l1z$CUYkm-wYZhypn83UyyQzF,I,,XI9+Fcm:G2m_.pib9wIQq1B20R#a?m1UdAZkfap0R#/KOp/^*OaTM^QvmiyAb/?T2,E3+e)QfTp@;!j5Z#bTh,_CKV$9+I0R#a?^Kgd*07mitQ]$#]2:B=hyNuo,VhUs/L?MD?5cMDg/9$C+0R#jOPF^VFTbQH)t$$g8CUmsG0Ub3U07peg+u)_0tzp=KEPS,a&OittAPRFd;A^~KCSxGKcc1smAOuUchyo;k2Hd4L3uh=z20B)/fNd*T(:VYj)QPbMvodT!7MLt90R&SI[#PP,G]?V-g&+i4nZyAW1O-e5*@+4#7R&;_iev;AUDE/!Sag7y78M[@QJcg89Ly6JjbuxU.5K]o03d)Vrfu[NMv3wOriJnVQtGn,,FI04g1+p=3SZ@xWv_xv(!T77yR6P5T~.I8CT9;53m?(yJBWuakOeKv$N;7VW.yJIMg=JrAQZSvg1@wEb,9]gXCMR+5CuM3rgtC&+aL,]$&dmi6wC&ai)0V08leD1A50rU0D:X3rG,x95n.8*D@3,YHm~b49K^z-$1g^?Dg4s^xd0%5f%(x:AOv*O!~q:GBaa%HnaBYI$O4u%-sA:rC99~,.]b-:1ZbZS1ZLkLSaxp?p9L=*@lryv.N$&Q2dk]j1Nsi8VIG5NkOeIYqyURX8H9Syl)?oC9Uz2!=k^dN0D/IgR6S1Qh/!2_A^Rvy01h"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block218.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block218.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block218

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block219
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1104, "00C1&0RRZl2;qoML@,S,0su2LJnsMnTRKej0*[#BMNd@TFa!hv1sxu%ra%Y~m-#ji]llnmTe]ashB?QtOVw,u0RjTCL#M9Dm-wX/VgQ480HH6Hl*j/B697_qd4e&_AV7E.2pV~SBL,eT0YS%=sgME$CIx2aQvg#4eap?i1cRH?D#!r:1OY,=23;Q:[F9UC5Fig1ZG_vLOB!Gb?o_56yn#5hFCYXh!?i-(y7LAy06:5!tVv_u6oZt&jFptYNFTVt1PAsY08*ih)Ca1uKx&cc-,(,7Iz7DX1L2jDfDmQkAOsmWj1.O30s~;BS1!l@ctF6MrXUX=&x]d:bW-RlbkYF/T=wKUII)5-4m;13gNG0TFyO/h6glyNnE)U@U~E)!AT_[)m.1S,udh82vYCJ&jvxwVfUu8bAOs[$hye)hV+0a8c!0pIhA/QI.A;%_yAuGT,N?t?rj)/arnG/4l_tbo96%JdkT(@0Bai^eMkYWA6iIF]0P.ak1gE1S#SB+sLWd*.AwZG.5!G0L5:f!7OH%,%y,fb.QxF6s5CtWjcyV$?0vv2W0EZJ0f]DY#KooNEm.1fnNDj.AVgQC908;!$3XChU3N(mqg%C&qELCCv0t5j;O7N+Wf^0_lNgxm^n2,V&&PV^ZRbl]z1PUeOxT%l/LrfwKMMxFM0ZbG~14tyv@ecQ/s:A?Z4C,*/h?d$Yk-DN[AUrlwkOCVqNC6FyCKCq60sy0E]#3]TIwn3Rs.9S:q(DRpVgQ5,7:UhQ0SV7Y3R6@X:n)5L48BPALn(*:&SfzG$s9lwaR7n5tUw5F;+?kTRbl]!1OY@wdZ~~CI+z[k2oO(@2uQkMNgAdgO)6jtGy,8=nh7E86snl?sa1#-P:@5SuEYTf2m*;T6!^a&IH[yNk-DN=AP@FXkOCKJNC69^VgQBK/boZfOu!IV!5F1/fw+:i!HANSNArhN5Qj8GsY:iXRV08YDuO=//~EB]BZvZ!AP@qlhyf11-s8UntUwU#KooScikSc)biwqaB)_^&rYEL!651/0"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block219.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block219.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block219

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block220
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨217, "00C1&0RREn1q1?ER5A++0suo)k6!/)XBI;MdPZOgMIZ]g!.YqKT+VJ~NPs0Sk36/n0=p/JvRXMJEnJ,cuW5k20UEz,MN9(W/pac;DEqmyfk;~&!K49IoRI)Z7/YDn0SIU*fF#e+3ql7FN~NoqEd3)8XenQ_0(d^Y4I;9w3J5CJIuHb[A?=mCwQ=)Sa?;edhXf3%iePU[?bl~mMj#1vAPS,;%@M*lhL]#r0aW/"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block220.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block220.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block220

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block226
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨34, "00C1&0^Edd3kwSh1SBI100IC2z^)KX7#;w*$4&$R=$mpts(xS-RXl(x04j?"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block226.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block226.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block226

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block331
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨49, "00C1&0s#Oq2L/TMMO8BhKmq@#&pQ@Yu+D]NYfQiv3t$WZ09zPf7y]k]]J.9a5(3u"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block331.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block331.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block331

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block332
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨97, "00C1&0s#PF2nPiNG*mMQPyzr$)m-k!.y-rk:0QzE7Lx!^QyDM;3Qbc00H/arU.xcIW&oxFO)v#L1m*]41akmV0c3IgrkDbPB69#!04lw"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block332.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block332.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block332

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block333
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨547, "00C1&0RRM_2;hiMWkd=K0RS?cWw!uu&)kX6/1zNW@dSLDjm!a4X:$NoVI05_TE]R2R=uw_70+[31$7+20bhqO09WbEz!ejdFa.]:OaW3clK=n_#K09j!7v3+mP[RuYZCxfTm,,sbMY@*sSpKk=/OBPjFSLWWCXw!St&3DR,8,$6],?e1#LvY$IJUb0?89&09OP^z!laLFa:xdOaWd^?8i/e/lkaK1)#+_4Qp7K0JJBjfGQMIz!eWE.NJsdqP0EOZ=8ERs:kL8MH]Js5ljTY1XjN/Po3&aYJ==Eqs/f8ZL?pTQeEl@0x3O20Teu=DQ-L(2&OF]0xqza0JPMmz%3J#Fh?e[&/J[w#2-GzlK]36Y4PVh08og@fGP_9z!e**U.!]kKnqPuPl]ktsFg5HQ&N_$Do-!Vs/sIg69Ewci2z,26+S6^%7YZZguoPlBo/MziGV950$:W$.d@1o872U$04k1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block333.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block333.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block333

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block334
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨595, "00C1&0RRNk2;qoNR#XcL0RS?ad~X0;zdh.ssb=QXo.BFAz!lH43,hP+3aHfQ?UPXcy3qhsp1+r#fQre_z(p0Q^J;9AIq?.:tg/8Z7B[p(j!#no@Rf$Xq5!JAlL2&^Spe.e3i6473SJ&y2WllufQm*YFcE!ui*9b4W5!5-yG^qrPc.ok+RGpjQXb3#M=$m]s8L8O6tJcM[jgWEEo^w6B83#d1i=s0.uD6VqL=UXPfP(&IVJ$8QK?A;a74g$$*V90m.5m]W&p3%S%4[y0%0D3fS5.JZl(e(X^o9QzP!LKs3n*J6t(66xyY/*pJD^o5SvBM%mG@blL2:9B*6ue0Wb;+]:%@p#[6HQ.C0(sPIUczQvg;j:41tLw7=M%5;~gtDIf?E%3umW?)UNGqzmcf69E(@?ut^DqF=%M-+O)r-:,b4nzH~[X~e)3*vT,1XfaFzTE_J(1$cRY0Z/P2fGK0lfqv:)bL@w=+MzH7wdza[;LCtK3rwuQ0IUx%fGN]vFa-iY1OZYj"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block334.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block334.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block334

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block335
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨121, "00C1&0s#Pd3JC=SLsT:i00IC~+H$1-Q.~%EdYA&%-T*sgZ09psiNgR_rU1YeY4^V&y4DN.1,q000@:C!09#ZHz!vKRKqJ239(/%d0?^W209s%Sz!ud5APa4r00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block335.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block335.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block335

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block336
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨691, "00C1&0RRQF2;PTIRa6TK0RTfbbD02OyzuhQb(H6yQ9UpPR!d9)3c;cr?N%)QVE^Wrsi^fGsNH4&D&VF7DhyeG3ZChJ[R^%wtvTc67R&)xTFeAfmrMasp0fZ^.x:DuNYua-H%TxBQ/dQIgupGQg@r[hMVJDmVweJ.Pi6qBdi-KP0JjBBU.&-cObt*XlK]3sLSPECL[(rtAX3,Ps(kjUMbsh:1z$A40IB&f0H_dxfGfeKU.!@DU.!oxm-$$^(*RfCWWW[S2$%w@wNn68x#YkVtJatT6*49O0,Yql091&W=#jBNeBuDAYf%7IOccNst+6l#Dkr7=1z[z*0apbu095x(z!hcFFa/1^rU0#BiGV7YNiYR^A^;Q.x[e__RQ#9)6&%w50:1:n09A~bU.&7xOaW6OiGV6Ze*N;908oR9U.%d_OaWGs$$%.-kuU]VYDxkr04iiikh6_t!G3k;kfDeIm.Xx-,QoHB66eSTBhw,wTy*_,kPD1_FcDA51aZt-164+]dZYlQJb8iJK!UHI#!NsIqgjDUD!GB$6]MK_YMB!O0=y,h8=BaK098M-T^C9Ju!AT,I=S?c3RCi6fLm,#00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block336.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block336.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block336

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block337
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1255, "2mw./tPBa~)&.K4lL?HLrv~~9@y=[af(ph700q@u2LuBFMGFcEFhoUV9RLOat~Z]o?VVKp5;~6zdb^6a$$%&#NG1TFp0=b;3q$n~z!XUk]qytmS6e,GQ~NLrT_;0r[hZLXD2O1bC]kbwcKm68:n?T9E;?4RDF@Iw3yvW$FcCYDOax!8AVxipFbfP$OdLtABnTsv$(RC(1WX0dB3Cd+5lF?h4OX2n0cn8Dx6gs*rdl8@Q[wjT))Pzwntn3=K~6dXm-%2Vf;x@1pV=#YOc]VGkOaVu3Zat)4PZ$E5P&!42SAYu1lF=m%mT%e:4Pg924D)GZ7:mBJy06kQ2HPi[tlQXSl(a;E5pnI1z:rAS.am:w;4B:gfUfD3Ivb:1!/_$z!W(!GXPLTS%S*,$$(l.==4:@)UyE.RzQM0f;~p/jG2Haff)vk6^YeVQpQX[7PfX?fGCn+z(tT5FsF0$m.6&?%sbu*%m,E0h&$4HAPWfQm/3h#W(6*$?8mJ_vSDUC@Zg6QPz1,tR2Z[W0Yj4jFa-D$AS^^]L=6)_iGV2p?[-cz08)?v$ZccNl91Wl4#JWYP!R_BNDLzQ]AmD)SOQ=Z:3Dg7!sIzHGXPM8$$,1TPUZ%o5e[fZ4PUJ/0dKg:/gxWN,X0(pRgX+,bQrS$bi)$;(i:G!w8B)JEieTp:r5F;MH3-n(4Ncz)Jn@;1rkgG5kiYFAfuBo1)/4b15(GBgsbi^W*Q)gW&o&xr7Lud6oMoMCeksO=&^QLUST#?r%WYZZnFSYU?4.VFd2aw*N@pbJo5rF5J5_lrU0xDX=DuyreF%0voHl,p@mt?X#sk/Heimz#$b+*Z7:&4W6TBH4.X+jHKqWsfoXs#ta=Myuf~[HRx)M)0YZ_i0Z?XIG*Dv9Fbfb&ArrLYN$W5Rse:;IEP9_T4lu+(%mF^X1gf)AW&ohcCIG2n1u3kHMB2;DlN#~N0!$IXssS)Zq&^/%D@N!t:S^er1ER=*m/1-_(+:7GOu!XC24D)lQ!pJ^wwMmGeyAU9]9*vCnnG==0-_P"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block337.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block337.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block337

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block338
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨529, "00C1&0RRM%2;qoNRYeO50RS?aJ0Ac5yPa:(D.97_1%3H^,e[L-oU@edzWl%xRzH]m6q:UD0/#?]09Fr_]pSR-P%Av$Q:M%T/OVKJ@Ib.8O@(F6S!MvM:REs*zgA!hsTi07DtjgX3Z=Bw0.5xN0IPtQfGYVWU.$^ym-$uo,yc1wEx]Ac1$jik0,(h(0Z?it0I01=090.KYtMR.qs.U0=Sd0jQ3#bhDS%o_kPD^QOajvuCIG3angL4rgSvX:H&P3bH7S59qEx?Y(JEj=L-_$HrU0r:lK=oskSV8.CIGB_*;/n.YGF3#oiHy]-+O)g1vk9&gNoVFrRQYnFcA.VOdMFrfyFtgVK#*nFdbVum/38uObgJWNCoPR@CQPlPB&8m]QDp-kplI+1i(d,$uJRINd$QDdSD9htuO?r1t2D;eWB$rBnGLV:4M6b6u=0i-$RA&VwfYeSpqt6LSVA$;3f6(0IIj"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block338.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block338.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block338

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block339
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1213, "2mw./-0g)7;g#D!s0Ydjpa+5o)&#_^01Czk2Lu8EMGFcEFhoRVqW_N@)o#A5YwN!M@Lu?e+Zli-[p:WLS%4=4EWj0O5;~6^zp4Nz08s#m08~74fGe!Cz!j3&z!e=[a]y38vj9]W^DV;N1&A,IU.wSFFa:GWq[(v*LlXc]]i=6Xu:zL.Ie/RE*;/k@+[tv!tiTlsHed;g3P34i1zxsb]b%bi07NX&qI)m_Q]9*X1rAIB0bipq09R1VfGRn&U.&*hm-$,x]eN5[t4Y48D#m62TA3Mu,#.P.,/D2@5D]PX^M%1PsU[Jqe;B2LfvSJ1W&$Eea^+h/0;(^)1C4[3Hy_YhS1:hMDKG@B0U1ElfvU-5CI+EN2ABwlKrP;D1t+GAfGhB1fGT[Bz:U?f2,ULez:SYcOeWuSOu!Z6IWTKF43J,*lg;lYqE286L6kt&*^[8%-Ms*bC!E0=@K+j1ph.zK0)r+J0bUK53K!@iC@)8-4449lSTbO0KD/pw3nbx~gxmCHfGUYOCInzf(gHO];Jy&K1lvD(tkVEd=uUx=phjQ]s~MOARx=S*v:0-$S5C77qI)1aW__!U*0KXt!yrdi9LxpUt.wNf[/mSPlZIdlq^unyItXR_3V^7jYotbC1Zzo]fGhN7z!gkclK=b_2uuM&LU%9)%Lg!bL@uWw5@1_mCvyRH!xIp75fV%^YTGw37lb4PU/^RVFsDa0Fa/U~Fc(9^m.y;kX=nVW0GI,nC/z1w[W[ue0HBGBm-#6.4qyrp;qCXt0$:V+p~,[^RC8tkEon0Vgc?Ltfqha*lLoN@Xv@k@0wo_lAjO9y+zBuj3x15m0ZGF!#uT$mFa.!2(,$([Lofw:q^6S[LlXeCUj$468mcicfaz^KCJP[50GP-vttMcyEAE&MDVFJg0catZh^B:.f-zu?&,:446=x=91v*T;0a7C]0944#z!lFkU.$o#Fa:Q?m=/ok%op0FK#s3am[AXN%mG-~%q3CfW&,QxvjUX-8H9S?/3rji9+(TK04k1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block339.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block339.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block339

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block340
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨583, "00C1&0RRNY2;qoNRYVI40RTfp;h?n2;0TLx0Hub#U.$xyW&p1S*;/iER$vNr6@?5[Wo7[WvDttsx%OZRuf:/GDmf+q3cX2y0.n=]0IjH)fGc@;U.&X@U.!opp1p@-[p-#1FzeR%=a6!hPUZsXR3,qby?p]5m-$uozklAPx_UoCcDlKM$:$(7-F19n(*(dRCvpNZJaYiGKwaPLFbhW]pPsl&1w[d~0a+.909RN]08~74udI1.nvNi9L-~IYa^QMCa]#o(a]yGHa]yGZK#uGum[$hRDu3Hp3b+V:0.5xN0IFb?g$r$FU.%e*kRzw^Kx*ozU.#,1VNRH;m.6^=$%88y4q-ld!eAnw#h6yQHD&:CL)m~S7D^Ac09Kqx1QgVBz-%q1FgserS?mL;v[$0-U1PHY0bUHi08^RhFa.0#Aipj%%mGvTlK=vzM8Fk%0WckHN/y-g&$9#-ZLGjWTA;s&vE^GGkpNYH#K2v8*)VHQ63hWpGP45qSPZ~jQ:M%T1s*d10a7b404"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block340.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block340.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block340

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block348
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨13, "00C1&0s#OG3JMAe05T&AFarPp[1HyE1OZrF1-"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block348.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block348.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block348

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block353
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨325, "00C1&0RRHU2;PTIR6[320st~bVkZE1pUt@/Kn_OKD*w5x3ZMXh0.I)50IP_!0IH@b06M2qTH-eN-?wgcn~;xoO$,97lY#)Myzsy(uRtIQt1(Oh:oZ6Ku_s7On#2KXL-,7SFbb[X2m+~[LjbC1V1O$9,7pHjK&kxVKoX0T[M9*q?5%K[(/h:SA5YGr7k?yW9sY74lEYYlq[,hGqWv%mqXi%etfepttgRqDubnVG,?VZze%y!xQz&2+RLl;sHTebs34S2~ys*^FZ!jPV:$6M=8bk~mqEj&fHP@;jL-~q3hyl@@0-!BO0IFmNfXbNzFg:O)2m+_jQv/#c73a;5"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block353.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block353.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block353

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block354
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨241, "00C1&0RRE.2;YZJR6[320st~q&o/-OVSapo7oCu%+xUC!xB!R+;cg8-4jRM&!~@9Xd7*$+UT]DaQFfRGQF=RCbtaevRS,IUGY^x,@s(yv2JRR&0lS3/fGYgMFbcmw2nnyyu:ec+09C;.U_JE:/y~5t8@5I#$I~$aHPf/=L-~+HhymVM0.Xk10ITu]fXbPJFg:PFAPT:4Fg;GI5IwHVLq*DKIxW&5[v$Q9exU%_Q$S!%RL&3uRk7v)HMQgcHN~a^068"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block354.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block354.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block354

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block356
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨61, "00C1&0s#O$3kn1SHbyfGPyzq~Aa/h18PJ^-c7C~$Fbk_B7zN%,0[1!(0d.iC0K3U%;E7QGbcn.Px_pXF031"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block356.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block356.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block356

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block357
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨333, "00C1&0RRHc2;PTIR6[320stdb#IFEmFU?n)dHEE~sG*-6]Jg*_9?vZqL-~uBAOxxyhym2_1yw9H0-,r00aca?0IJJ[@vdB9C1rsEQv+ClsbK(Bq3l2sFn_tj5I@l3GY^x,KHhh=jZ%YMbx8.-UJYUZE[$Sgrm+A=(g3T=DS%bx?nfbj@8.vxKoxHkAOyGyhyq*v;:p)l*$~bi5Cww#Sx~@;Wda_.16Y6?-Q:7utUwZrfGU$IU/:MpKox(UV0(XF9Q?N;U1S0vx$,H1kwg+^$OZv,W5WQt==arwS&+e2tiV8N3TqGqeIN;GI+z7sn=9qw&E?4A#pD5124Vn_(*-[W:407141c,t"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block357.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block357.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block357

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block358
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨87, "00C1&0s#P53JC,QMN~2i00ICs7L$Jf?JJ4X0Jd=S7MKOX5^].mBbWu%j/z60KrX4&07^CNtBP@ltBG-^ssM8URsXU8D!18y30tgyHxiN]00,"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block358.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block358.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block358

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block365
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨301, "00C1&0RRH62;YZJb3+RX0sulq*UtcF4C,cZQ2.J4fGYh%Fbcn5XW7NKKoX0N?Ko3vHrq7[TP#3AC~6/H%n%b([33~kejx!hSZW]%m/FbCvgQUi?2[it@hbe)n8O1bra*wksgN)+8e.3vDw0D3F]Ge;[P?qPNkOkr(nvsKH^7[?jrs%zO=4ua7~hyc0apqbfsMlipU(O=8,=*Q#?FK(F~1PNC[bPw(.nequicm!H_c2/YqI7B8@Wz0#[3_g8?2(]39r-30IFyVz$%%,KowgoFfpyRU_IcYfX0iCfF%~(00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block365.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block365.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block365

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block366
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨265, "00C1&0RRGt2;YcKR6[320stdMpI,n5pL6nQK6X4aq)KPp)etZXcr_Ox(1,/m)*uN*Koxn?FbcfdkOf:t!~rfI0.Gen0G9zs084+Q/Y2ylP,^D~5dnYd!~rUj2I#-V0F++]RGCd-s!OB+RsM4T#]Rhg[QI;WDhLQjln4xKreXk.0^9HuBv^ug3GYIP23Ma*0IE)/fK;]afGWAUU[.;HFg:oohyvDRAPHH37QZfLPc-,U--F44aWsIQpbB7RU,uvit9zIQ)w#$5+TsQT;NfsT5~,m900$"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block366.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block366.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block366

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block368
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨163, "00C1&0RRD[2;YZJR6[320st~au0H;(y7^n3fF&[8Dw0E31f,yV;lm(I1.~sKK:,Me7(fz^2m+x3g8,?zP/K15w/glL.B$bkvrG(c*V-cjASS%P3..9+f&i/WfWRvJoFFEqvCIr.+T-OM-;n~fE:i-.Ez$yN]euE(?$mIR12F(gl)#3O074e1"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block368.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block368.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block368

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block369
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨741, "2mw./:.R@t(+lkjfDDHViVDsIz6Xg101So-1OoyAL..TDFhxaWV*qyn$&Xm%Z&:yI#_EWbKotKPhyp*R]=*)ZR:TAuEI:fE96%9e0tmrtDvS1@Op~5qVv_A#1ukY@1_lk:18cEn1j]pK0ZTDt0Z&2Z0FOQ77v$HXtwpl_LLgep^Cs=hE#@c)YjKbTONnL!83iT/1uAWjKol658Gul7x%:ULhypF9e%xDLma*gYVgdz/-sA)Ze*Vu[ey;2dddCn1c:q#qnSfGfCO~4j#h4hb&6o%,#gGlG2bcvc@mBlW/a:aN*N@Dyd6)$x+++qT-#q,-VM&03N_FT=1qLPoU/$pXnE+5im::xMNd!/U34#Ej7;1=7P-x*N0YM3XfK&ctKoqx[hypFfm+1v@7XH=1[jAKg0E)*8fh(j0BnsdOB$x@-P%/UAZ@vqr&LpjW08kQP1Ti29h(3f%C;E(32#NfFfp8!O,[ImVQV9SeL@r1D(b5X/1rP+nOa(xa.FWpdk?rEB[2F9Z76Ag&NCJS7/MYf.1oEER03xB-fFhw-74Eg=6^Qjv+KAk$*#IJ-*?U~XSpZU]S%6Ze*#J@=*;:~ZSp?!)IDjI]0+lk:0+lYvAld:.a6*g$nf^#2&,KJBKvY3ofDv!(69cgX/SX=%D8LgQFcktw29Nqlm.0nOndbcr@qoI;h5F)J^8/(+1Y6B:^C+_TP(nZy0YS,tm.0wTkOeAj03Zky"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block369.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block369.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block369

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block370
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1229, "2mw./$qxz5fC^bA%;F1E,3QJG%Lv]GmI_iPhYObr(+lkk0s#OE3JC,QS7lTSZ~,thb.WQK]Xd)vKoAW$&ia#@];E8yDj*-^yjcJsr(8f0MUVvp2__Z.C=mlg0HD-sOag.@qzEdQ[,lPvKoqB:i2xv)#KA:S:*wdaD?wzVfDla_U^?=D2:;)vRKO[yh0*^@?OsBl3a1~pEc/K8zmMnMAOr.Y2m&^zAdC:0Kw#6Z06,K#/N@GL4NkwWY1a=01f&5$oJE)g3I^96K*VJ*8SD&9C~Z38?Sy+Crw~GO2s)4-,xKa2Z?-0vx5R)Eoa$iuiR-fFUczJmM$,=jd.-wlLn,IZV4UIsyvPt&&,;SZfFkDeNjA:7q=82^Q@r&iDd.=M6te[t3R#jsHmYeb0Tnoqt^2+ZcITK]x4c4p?R6HWSpZZ1Y[[f1RzMWu/MV&OU[)8AAVOPSm;15X$O4l+W&uf_vH+*+$$(S#go0HTt]=1D@s%bq2#f?#$[h@2PrN?#-sA:(1Q*PlAV2HO1b;0&CE3:ylPrKKh,zRI1Oe#*kQjibQea]RcM#oQARrO;SpXm?bil2/h@V2nK[DS!0tKW2SrT)Itcfr&gf5s:fFP.sppY[S0R&M11c9Bz2quUH1XLnGi32AP2nDB)5KSOLq?G2S08olxz$sG+(g2_UIm7[4m:8,l%sL-JWJxX,6C]=nS&p*$Y:2tTc4IW*OCSn.rI,aj&d82mO5y-IL.K=XcMt:zAQTcr*#ICaq[;Kh8e@P/z$pQ+8waKaU~C$YDF9GfoZ.k1Od1!/BsXg+6AmSm$r7qCEWlM4c0d%9&oBx_*N@E23[@!@jHCff#xj@wNJ,cr0YhmK1QqNg9Kue*5Ck1WDiU?g1Y7bTd=b/HAtXAOfFMcOI,w@En1PL/%n(/1.UTL!vk,?*SpZT;.iIH/0zedtp)d+YRFD]~mBaxSh*yN2!~qs$EkacZN~;:/CI!vp08&k_z$qtLKos,rGHZGkm/i9?$P,[3W(lv[vH+yZS%6YzY/L3.c3[ml%ODDQO@&8dD#$UMO(rK!rxF0AX*hr)c:sV*#83xr-sA;#0)ksg0Ehy@RS/xwX%fr[R9hwrA_$gVOPM%-ZFvEZwmgC=O!i;cCW]~npRJe$FWSfg1-!:6vP!cX2@)GB6qxM63QU$jNTy3L5i!^@lV=B&O0oc;04j="⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block370.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block370.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block370

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block371
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨191, "00C1&0RREN2;YZJR6[320st~a&Yu7PS6+N=N9G@4bebCbDL5hlo*Kjf/mY?*W+]MGW=!Lbb_4~1xVeCZb8_vK!&rbNz.@R&]V)_z1t1Edr7#Mkq68G^VgQwu0u_S70~[A0fF/HNA$b9q*$QSL5G^Ye2n;;=(*hgLQUIzh(*UY3QUltg(*xS2*R$sO4]iKC084,f!P4FWAPTr_1OYA_"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block371.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block371.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block371

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block372
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨955, "2mw./=(2gJ%m:Q].?.&j?9S;.00)H!1OoyAQws@SKr~i$ZvY1YHa;lmOwV4w$MpH~[Rt7^Mu,KoAxr^+kY)nw@5Qy.0=hlZ1X+4Sh#(3OMV6#MnN4v3OQZoxPjLW6qyb8MQUFCmIDjId*Pi!NMxj&OkOBw/gaH)xAPNW,2m&f)U[!BQ^9trd)fSoaAIr/FoC@dn=iX2ZX1IVOD.BF3(:Q/2d4tmI-sOKwaR5i]KokzmvjCu$HINepLF~Z97Yt+pp88V*&3OLbWCYF@YcM7c0=(miNtwg_A4~]doMsy.%[yWg#2JC:-mm+38SWqm41g)T/0FJGXAlH$5YAs(gsD]5O-nmd[Qr63BJDlp,fM?gAJg-xfFt.x3PB2B5k3WG!~p//1wRutz$gWfA[$?Cd4#Atynx02I$&b]tuPQ=QjilY!AuF3U!(,cOfvygC7A$HDV#tNG]IqZQXmSm8GusE%z!EA#$Xil(-x~,H.$$?i?u^(;4^)r@R-]QfvJhI!1RF~V0vH@fvFJ3h!8RJNCKC(#13oOh,,vi!~qvh3a#_$0T%v]HY.HdwLR0OIDjCAf(rW6HX#u30yqOA0UN/PICC^[oI#KUPc+N^r.[N~QZCZ~DHo]#c&RkNGNn//Ybi+rMU^uy?QLhC[tt_i?T:~rmS#ThOfmqZ7wLdfj1+(/#ZDjy2)h3fAes=yvjougEszBU0c?l1SPf(g08o1]KoP;kMdO*AFn_mSv(GaSS;C!G6tfh;8(Eq@2rk7iC?r^F1YF)ClT6nTNyb1Fg]Ke%lOQ1p4VW*ypsa$lCE2DGyZG_1iTim30YL1+FbWA^^DT),bK+JCVOk(2vI,zpiI?b)0:_cNIF;[(fb2qvMhfBp.HQ1j]pJBr05TVs#F:(c-*5YPRN7z?Ds:.VB]PTu/a:jC,Xz*KXAlHiFcwrw2t6c2"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block372.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block372.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block372

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block373
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨151, "00C1&0RRD)2;PTIL@!M+0suoqE&BifA/RI$hyq[+,D2OClw9&1#qy#6xo=#$aRCUnXn,YbfGU~EU/:XSp50[UfF&goYjM1&M3hTQDI^yp#!Ey2WF!GpG7^u*jFkH8O=sj]JiwX^?B:t4q5zaz##i.wAPIh;3Z]Zu1yea70-?+~0F^_K02"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block373.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block373.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block373

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block376
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨13, "00C1&0s#OG3JMAX12Q8D00RI3[0UC6!2n,4046"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block376.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block376.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block376

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block377
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨467, "2mw./kpTnK0s#OE3JC,QMO8x!00K_WnB$88%/4Rd-sBMt0.Zm-0aO7.0IP^nfK^m(fGVk:APH395UwC*2v,^00-[:n0aTkz0IE)-09EJHz$)_9Kowbl5Cp8q0=q+O0dLKiubo8.]=IUjf2=FVq[F]FQe@^tsJ.8lRA2_K&dLS:D/Hbw?9-lRreXpW0]~h;dj9iK0K3Sh+vj8hxO!vD+(jTWuQr$&SDi/#sxF2BRTqK)CaEESlT=IAo?PmNztf&x0Yn5Nc%%TA(/h,[n1MCq!Dg_HU:8(C:K.fDU1PxmF7j!BAHaOT0JsmBfW2e[LH6.~7gSKp)4w)g1/TDt2~=y]vcZlZS#W;VthitmR#+f=U_J~?EFcQ1bBF:_APTAI5CT-U!~rUVxt-C^N_&fnB~Zc%W~ZS5F2H/k0k]vCFo$h1/g6c2j^_bg$)*8yQ9_WH]MmqAq687KB2xgm04l!"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block377.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block377.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block377

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block379
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨1023, "2mw./?a2O_00)H!1OoyAQws@SU?7:R&j1JkGd(rTXr]e;rnrD2sQ?:-wqO+f*U$6CAP9;$xwx#(w!GJ$*zo_YrnrD2sR1%&Dqu]R#*h-~n&JSDqybMZS%HhpJix@v,aumhoiH(e2gnRx0QrH4U!5Q(P#4S$V&SO(?WR2b5DRyg0KPzCCYi(mk7feT$NPUhCq;FK86xW,0Z%%ZfK$z+KosIBhyplz1viR&0FDBXfFpmTp8B&mRHi@Xs!JdQ&mx#6&5&jSlt4xA@lNV$5Clwg3Q08A0TNXp@ZgYQh*35C5D*zE!~qgb0+Ssz0Hn!CfSEH:FfmNDkOe.)%nV/0rW0$j/:ap$8emNF%8&&/OyU5KGXfNeDT11!x.F)-/a;R(:&OD1?JW8Y%CipzWf/jIj10i@FR~yY?EiMaS%C_kJi=h6^4,+(0T$Pomlc[B7[V(6BHIuUYHNrBw1@~zMKFeb&qxB3/JNogad[oXy9~g?S(acREW-ohPePalQ@rLU6qBid0wmf%E+aFDRXLa_RMtcRoK,LirxQp5DF9Od6#u+]3R~V@1uf4Y0as0!W&ugavIKSPnU8^=;1Kq[c3:31&VMuDW)!RpG61FRAqN[vVj3YBaR5cr0-@z@07buKkLKSpm$]ke6FtNcY:0WP).6iTTQL1oF?~l+EX)Fxmt+A-%d,HbWtjo8sf=ufRJK4AtoINEHb4_o6CeasC72B/l*lWU%-Erw-u34:5FP%W0UQMo07mghrw:hWDa29$3VF1?0,kjs0Z6*c07PD7Xu._-4+=mb2Zc#w0@ra@!F3l^APRZZOah*5(g3Fs+&~e,fKW-yKnUO]m.:1j$ZHXOW+2GGvJ!Qa*?7G0yud+x=c]w-xPT,408&e)APAEwLb5E*Zdn#!7$9FTh6]$I!8v?yAe(U1rWC+m[2bV%A2134zx=7igaHC-FeV5rkXWp%%n+7QLIMcDkP3vAqyb4Xd4N(&ynreG03Znd"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block379.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block379.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block379

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block380
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨347, "00C1&0RRHq2;PTIR6[320st~aVwV5@ar5Jb]$c:PlS5p6Cj:w)!&rbN0Dvm.#V[uJ%?(V@#V]tU7cda6,1k2:W*[Y%m.wJ&dFFOP0d.e2[_5;67YGQ^3*JCr=5nWXUx,8&SC$wsCFTSHc4;S?]yBnG@TmB&hOq!k!2ne.93TlyrUWp8.@EQpuiwx1Kob5r1R(.[1[Es#0GE~#tMLtDD*S/~]N[Z5l*$@Z*rs9tnWhBQ#UcQ-Krjld&j.pqlY-/Oq^ksWS2r*UD~pf;Aauk5ju0.G+~xw-Z*l,ib69]S0RUD1NMIE_6c7bmO]M[;PNV=.reXk..?Z+C(*RrYF$3D70J==6Ll%((00"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block380.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block380.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block380

namespace DiskCovering.N24.Lower.B16.FanRoutes.Block381
open DiskCovering.N24.Lower.B16.RoutedFans Exact.Certificate.CompactStream
def data : Payload := ⟨225, "00C1&0RREv2;PTIR6+^10su2bVTS+!yz,*b)c,C]$(([!DWILl:Po_[@9OvUEz.z2.vX9wlMn//h!WQp5Q_S,0#;TmIgpizF@J$2Nmzg,M1U%iCLjq(FioyCAR!V@5Co):1ydO,0V$A:8bl.,8lqDI/WKHVt*%$?L1qvHE:i&rw;qUYO2h#uU*DhXKob2)6,=,J1g3I8R_zyD)jF6HRN4pvxT0VcTuC4br~sG+SN+HWs=~/SC2n#601h"⟩
def routes := (parse data (readList (readList readAssignment))).getD []
theorem valid : (parse data (readList (readList readAssignment))).isSome=true := by native_decide
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block381.rows routes=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block381.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
attribute [irreducible] data routes
end DiskCovering.N24.Lower.B16.FanRoutes.Block381

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty001
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block001.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block001.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty001

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty005
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block005.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block005.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty005

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty007
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block007.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block007.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty007

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty008
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block008.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block008.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty008

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty009
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block009.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block009.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty009

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty010
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block010.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block010.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty010

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty011
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family00.source Profiles.Block011.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block011.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family00.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family00.source p k a t :=
  covers_of_table Profiles.Family00.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty011

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory00
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block000.rows ++
  Profiles.Block001.rows ++
  Profiles.Block002.rows ++
  Profiles.Block003.rows ++
  Profiles.Block004.rows ++
  Profiles.Block005.rows ++
  Profiles.Block006.rows ++
  Profiles.Block007.rows ++
  Profiles.Block008.rows ++
  Profiles.Block009.rows ++
  Profiles.Block010.rows ++
  Profiles.Block011.rows
theorem facts : familyFacts Profiles.Family00.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block000.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block000.covers)
  apply appendFacts (localFacts Profiles.Block001.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty001.covers)
  apply appendFacts (localFacts Profiles.Block002.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block002.covers)
  apply appendFacts (localFacts Profiles.Block003.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block003.covers)
  apply appendFacts (localFacts Profiles.Block004.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block004.covers)
  apply appendFacts (localFacts Profiles.Block005.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty005.covers)
  apply appendFacts (localFacts Profiles.Block006.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block006.covers)
  apply appendFacts (localFacts Profiles.Block007.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty007.covers)
  apply appendFacts (localFacts Profiles.Block008.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty008.covers)
  apply appendFacts (localFacts Profiles.Block009.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty009.covers)
  apply appendFacts (localFacts Profiles.Block010.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty010.covers)
  exact localFacts Profiles.Block011.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty011.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family00.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family00.source.ears = 16) (sy : y.sum = Profiles.Family00.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family00.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory00

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty012
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block012.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block012.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty012

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty013
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block013.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block013.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty013

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty014
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block014.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block014.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty014

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty015
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block015.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block015.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty015

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty016
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block016.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block016.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty016

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty017
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block017.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block017.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty017

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty018
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block018.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block018.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty018

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty019
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block019.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block019.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty019

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty020
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block020.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block020.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty020

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty021
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block021.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block021.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty021

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty022
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block022.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block022.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty022

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty023
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block023.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block023.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty023

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty024
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block024.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block024.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty024

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty025
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block025.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block025.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty025

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty026
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block026.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block026.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty026

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty027
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block027.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block027.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty027

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty028
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block028.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block028.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty028

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty029
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block029.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block029.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty029

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty030
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block030.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block030.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty030

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty031
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block031.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block031.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty031

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty032
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block032.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block032.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty032

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty033
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block033.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block033.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty033

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty034
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block034.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block034.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty034

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty035
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block035.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block035.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty035

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty036
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block036.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block036.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty036

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty037
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block037.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block037.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty037

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty038
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block038.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block038.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty038

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty039
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block039.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block039.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty039

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty040
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block040.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block040.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty040

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty041
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block041.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block041.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty041

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty042
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block042.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block042.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty042

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty043
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block043.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block043.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty043

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty044
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block044.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block044.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty044

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty045
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block045.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block045.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty045

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty046
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block046.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block046.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty046

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty047
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block047.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block047.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty047

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty048
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block048.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block048.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty048

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty049
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block049.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block049.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty049

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty050
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block050.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block050.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty050

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty051
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block051.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block051.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty051

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty052
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block052.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block052.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty052

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty053
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block053.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block053.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty053

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty054
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block054.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block054.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty054

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty055
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block055.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block055.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty055

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty056
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block056.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block056.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty056

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty057
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block057.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block057.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty057

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty058
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family01.source Profiles.Block058.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block058.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family01.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family01.source p k a t :=
  covers_of_table Profiles.Family01.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty058

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory01
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block012.rows ++
  Profiles.Block013.rows ++
  Profiles.Block014.rows ++
  Profiles.Block015.rows ++
  Profiles.Block016.rows ++
  Profiles.Block017.rows ++
  Profiles.Block018.rows ++
  Profiles.Block019.rows ++
  Profiles.Block020.rows ++
  Profiles.Block021.rows ++
  Profiles.Block022.rows ++
  Profiles.Block023.rows ++
  Profiles.Block024.rows ++
  Profiles.Block025.rows ++
  Profiles.Block026.rows ++
  Profiles.Block027.rows ++
  Profiles.Block028.rows ++
  Profiles.Block029.rows ++
  Profiles.Block030.rows ++
  Profiles.Block031.rows ++
  Profiles.Block032.rows ++
  Profiles.Block033.rows ++
  Profiles.Block034.rows ++
  Profiles.Block035.rows ++
  Profiles.Block036.rows ++
  Profiles.Block037.rows ++
  Profiles.Block038.rows ++
  Profiles.Block039.rows ++
  Profiles.Block040.rows ++
  Profiles.Block041.rows ++
  Profiles.Block042.rows ++
  Profiles.Block043.rows ++
  Profiles.Block044.rows ++
  Profiles.Block045.rows ++
  Profiles.Block046.rows ++
  Profiles.Block047.rows ++
  Profiles.Block048.rows ++
  Profiles.Block049.rows ++
  Profiles.Block050.rows ++
  Profiles.Block051.rows ++
  Profiles.Block052.rows ++
  Profiles.Block053.rows ++
  Profiles.Block054.rows ++
  Profiles.Block055.rows ++
  Profiles.Block056.rows ++
  Profiles.Block057.rows ++
  Profiles.Block058.rows
theorem facts : familyFacts Profiles.Family01.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block012.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty012.covers)
  apply appendFacts (localFacts Profiles.Block013.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty013.covers)
  apply appendFacts (localFacts Profiles.Block014.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty014.covers)
  apply appendFacts (localFacts Profiles.Block015.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty015.covers)
  apply appendFacts (localFacts Profiles.Block016.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty016.covers)
  apply appendFacts (localFacts Profiles.Block017.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty017.covers)
  apply appendFacts (localFacts Profiles.Block018.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty018.covers)
  apply appendFacts (localFacts Profiles.Block019.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty019.covers)
  apply appendFacts (localFacts Profiles.Block020.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty020.covers)
  apply appendFacts (localFacts Profiles.Block021.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty021.covers)
  apply appendFacts (localFacts Profiles.Block022.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty022.covers)
  apply appendFacts (localFacts Profiles.Block023.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty023.covers)
  apply appendFacts (localFacts Profiles.Block024.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty024.covers)
  apply appendFacts (localFacts Profiles.Block025.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty025.covers)
  apply appendFacts (localFacts Profiles.Block026.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty026.covers)
  apply appendFacts (localFacts Profiles.Block027.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty027.covers)
  apply appendFacts (localFacts Profiles.Block028.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty028.covers)
  apply appendFacts (localFacts Profiles.Block029.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty029.covers)
  apply appendFacts (localFacts Profiles.Block030.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty030.covers)
  apply appendFacts (localFacts Profiles.Block031.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty031.covers)
  apply appendFacts (localFacts Profiles.Block032.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty032.covers)
  apply appendFacts (localFacts Profiles.Block033.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty033.covers)
  apply appendFacts (localFacts Profiles.Block034.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty034.covers)
  apply appendFacts (localFacts Profiles.Block035.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty035.covers)
  apply appendFacts (localFacts Profiles.Block036.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty036.covers)
  apply appendFacts (localFacts Profiles.Block037.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty037.covers)
  apply appendFacts (localFacts Profiles.Block038.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty038.covers)
  apply appendFacts (localFacts Profiles.Block039.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty039.covers)
  apply appendFacts (localFacts Profiles.Block040.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty040.covers)
  apply appendFacts (localFacts Profiles.Block041.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty041.covers)
  apply appendFacts (localFacts Profiles.Block042.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty042.covers)
  apply appendFacts (localFacts Profiles.Block043.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty043.covers)
  apply appendFacts (localFacts Profiles.Block044.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty044.covers)
  apply appendFacts (localFacts Profiles.Block045.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty045.covers)
  apply appendFacts (localFacts Profiles.Block046.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty046.covers)
  apply appendFacts (localFacts Profiles.Block047.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty047.covers)
  apply appendFacts (localFacts Profiles.Block048.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty048.covers)
  apply appendFacts (localFacts Profiles.Block049.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty049.covers)
  apply appendFacts (localFacts Profiles.Block050.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty050.covers)
  apply appendFacts (localFacts Profiles.Block051.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty051.covers)
  apply appendFacts (localFacts Profiles.Block052.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty052.covers)
  apply appendFacts (localFacts Profiles.Block053.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty053.covers)
  apply appendFacts (localFacts Profiles.Block054.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty054.covers)
  apply appendFacts (localFacts Profiles.Block055.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty055.covers)
  apply appendFacts (localFacts Profiles.Block056.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty056.covers)
  apply appendFacts (localFacts Profiles.Block057.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty057.covers)
  exact localFacts Profiles.Block058.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty058.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family01.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family01.source.ears = 16) (sy : y.sum = Profiles.Family01.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family01.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory01

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty066
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block066.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block066.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty066

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty067
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block067.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block067.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty067

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty068
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block068.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block068.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty068

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty069
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block069.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block069.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty069

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty070
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family02.source Profiles.Block070.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block070.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family02.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family02.source p k a t :=
  covers_of_table Profiles.Family02.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty070

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory02
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block059.rows ++
  Profiles.Block060.rows ++
  Profiles.Block061.rows ++
  Profiles.Block062.rows ++
  Profiles.Block063.rows ++
  Profiles.Block064.rows ++
  Profiles.Block065.rows ++
  Profiles.Block066.rows ++
  Profiles.Block067.rows ++
  Profiles.Block068.rows ++
  Profiles.Block069.rows ++
  Profiles.Block070.rows
theorem facts : familyFacts Profiles.Family02.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block059.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block059.covers)
  apply appendFacts (localFacts Profiles.Block060.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block060.covers)
  apply appendFacts (localFacts Profiles.Block061.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block061.covers)
  apply appendFacts (localFacts Profiles.Block062.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block062.covers)
  apply appendFacts (localFacts Profiles.Block063.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block063.covers)
  apply appendFacts (localFacts Profiles.Block064.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block064.covers)
  apply appendFacts (localFacts Profiles.Block065.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block065.covers)
  apply appendFacts (localFacts Profiles.Block066.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty066.covers)
  apply appendFacts (localFacts Profiles.Block067.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty067.covers)
  apply appendFacts (localFacts Profiles.Block068.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty068.covers)
  apply appendFacts (localFacts Profiles.Block069.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty069.covers)
  exact localFacts Profiles.Block070.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty070.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family02.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family02.source.ears = 16) (sy : y.sum = Profiles.Family02.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family02.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory02

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty071
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block071.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block071.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty071

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty072
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block072.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block072.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty072

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty073
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block073.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block073.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty073

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty074
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block074.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block074.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty074

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty075
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block075.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block075.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty075

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty076
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block076.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block076.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty076

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty077
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block077.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block077.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty077

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty078
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block078.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block078.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty078

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty079
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block079.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block079.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty079

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty080
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block080.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block080.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty080

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty081
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block081.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block081.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty081

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty082
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block082.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block082.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty082

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty083
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block083.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block083.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty083

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty084
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block084.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block084.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty084

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty085
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block085.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block085.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty085

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty086
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block086.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block086.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty086

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty087
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block087.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block087.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty087

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty088
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block088.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block088.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty088

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty089
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block089.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block089.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty089

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty090
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block090.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block090.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty090

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty091
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block091.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block091.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty091

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty092
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block092.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block092.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty092

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty093
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block093.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block093.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty093

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty094
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block094.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block094.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty094

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty095
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block095.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block095.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty095

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty096
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block096.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block096.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty096

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty097
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block097.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block097.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty097

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty098
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block098.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block098.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty098

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty099
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block099.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block099.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty099

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty100
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block100.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block100.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty100

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty101
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block101.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block101.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty101

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty102
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block102.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block102.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty102

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty103
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block103.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block103.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty103

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty104
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block104.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block104.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty104

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty105
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block105.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block105.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty105

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty106
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block106.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block106.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty106

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty107
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block107.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block107.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty107

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty108
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block108.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block108.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty108

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty109
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block109.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block109.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty109

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty110
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block110.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block110.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty110

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty111
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block111.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block111.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty111

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty112
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block112.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block112.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty112

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty113
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block113.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block113.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty113

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty114
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block114.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block114.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty114

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty115
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block115.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block115.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty115

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty116
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block116.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block116.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty116

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty117
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family03.source Profiles.Block117.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block117.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family03.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family03.source p k a t :=
  covers_of_table Profiles.Family03.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty117

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory03
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block071.rows ++
  Profiles.Block072.rows ++
  Profiles.Block073.rows ++
  Profiles.Block074.rows ++
  Profiles.Block075.rows ++
  Profiles.Block076.rows ++
  Profiles.Block077.rows ++
  Profiles.Block078.rows ++
  Profiles.Block079.rows ++
  Profiles.Block080.rows ++
  Profiles.Block081.rows ++
  Profiles.Block082.rows ++
  Profiles.Block083.rows ++
  Profiles.Block084.rows ++
  Profiles.Block085.rows ++
  Profiles.Block086.rows ++
  Profiles.Block087.rows ++
  Profiles.Block088.rows ++
  Profiles.Block089.rows ++
  Profiles.Block090.rows ++
  Profiles.Block091.rows ++
  Profiles.Block092.rows ++
  Profiles.Block093.rows ++
  Profiles.Block094.rows ++
  Profiles.Block095.rows ++
  Profiles.Block096.rows ++
  Profiles.Block097.rows ++
  Profiles.Block098.rows ++
  Profiles.Block099.rows ++
  Profiles.Block100.rows ++
  Profiles.Block101.rows ++
  Profiles.Block102.rows ++
  Profiles.Block103.rows ++
  Profiles.Block104.rows ++
  Profiles.Block105.rows ++
  Profiles.Block106.rows ++
  Profiles.Block107.rows ++
  Profiles.Block108.rows ++
  Profiles.Block109.rows ++
  Profiles.Block110.rows ++
  Profiles.Block111.rows ++
  Profiles.Block112.rows ++
  Profiles.Block113.rows ++
  Profiles.Block114.rows ++
  Profiles.Block115.rows ++
  Profiles.Block116.rows ++
  Profiles.Block117.rows
theorem facts : familyFacts Profiles.Family03.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block071.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty071.covers)
  apply appendFacts (localFacts Profiles.Block072.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty072.covers)
  apply appendFacts (localFacts Profiles.Block073.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty073.covers)
  apply appendFacts (localFacts Profiles.Block074.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty074.covers)
  apply appendFacts (localFacts Profiles.Block075.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty075.covers)
  apply appendFacts (localFacts Profiles.Block076.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty076.covers)
  apply appendFacts (localFacts Profiles.Block077.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty077.covers)
  apply appendFacts (localFacts Profiles.Block078.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty078.covers)
  apply appendFacts (localFacts Profiles.Block079.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty079.covers)
  apply appendFacts (localFacts Profiles.Block080.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty080.covers)
  apply appendFacts (localFacts Profiles.Block081.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty081.covers)
  apply appendFacts (localFacts Profiles.Block082.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty082.covers)
  apply appendFacts (localFacts Profiles.Block083.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty083.covers)
  apply appendFacts (localFacts Profiles.Block084.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty084.covers)
  apply appendFacts (localFacts Profiles.Block085.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty085.covers)
  apply appendFacts (localFacts Profiles.Block086.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty086.covers)
  apply appendFacts (localFacts Profiles.Block087.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty087.covers)
  apply appendFacts (localFacts Profiles.Block088.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty088.covers)
  apply appendFacts (localFacts Profiles.Block089.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty089.covers)
  apply appendFacts (localFacts Profiles.Block090.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty090.covers)
  apply appendFacts (localFacts Profiles.Block091.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty091.covers)
  apply appendFacts (localFacts Profiles.Block092.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty092.covers)
  apply appendFacts (localFacts Profiles.Block093.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty093.covers)
  apply appendFacts (localFacts Profiles.Block094.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty094.covers)
  apply appendFacts (localFacts Profiles.Block095.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty095.covers)
  apply appendFacts (localFacts Profiles.Block096.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty096.covers)
  apply appendFacts (localFacts Profiles.Block097.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty097.covers)
  apply appendFacts (localFacts Profiles.Block098.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty098.covers)
  apply appendFacts (localFacts Profiles.Block099.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty099.covers)
  apply appendFacts (localFacts Profiles.Block100.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty100.covers)
  apply appendFacts (localFacts Profiles.Block101.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty101.covers)
  apply appendFacts (localFacts Profiles.Block102.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty102.covers)
  apply appendFacts (localFacts Profiles.Block103.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty103.covers)
  apply appendFacts (localFacts Profiles.Block104.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty104.covers)
  apply appendFacts (localFacts Profiles.Block105.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty105.covers)
  apply appendFacts (localFacts Profiles.Block106.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty106.covers)
  apply appendFacts (localFacts Profiles.Block107.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty107.covers)
  apply appendFacts (localFacts Profiles.Block108.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty108.covers)
  apply appendFacts (localFacts Profiles.Block109.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty109.covers)
  apply appendFacts (localFacts Profiles.Block110.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty110.covers)
  apply appendFacts (localFacts Profiles.Block111.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty111.covers)
  apply appendFacts (localFacts Profiles.Block112.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty112.covers)
  apply appendFacts (localFacts Profiles.Block113.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty113.covers)
  apply appendFacts (localFacts Profiles.Block114.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty114.covers)
  apply appendFacts (localFacts Profiles.Block115.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty115.covers)
  apply appendFacts (localFacts Profiles.Block116.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty116.covers)
  exact localFacts Profiles.Block117.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty117.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family03.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family03.source.ears = 16) (sy : y.sum = Profiles.Family03.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family03.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory03

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty118
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block118.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block118.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty118

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty127
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block127.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block127.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty127

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty128
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block128.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block128.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty128

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty129
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family04.source Profiles.Block129.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block129.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family04.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family04.source p k a t :=
  covers_of_table Profiles.Family04.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty129

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory04
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block118.rows ++
  Profiles.Block119.rows ++
  Profiles.Block120.rows ++
  Profiles.Block121.rows ++
  Profiles.Block122.rows ++
  Profiles.Block123.rows ++
  Profiles.Block124.rows ++
  Profiles.Block125.rows ++
  Profiles.Block126.rows ++
  Profiles.Block127.rows ++
  Profiles.Block128.rows ++
  Profiles.Block129.rows
theorem facts : familyFacts Profiles.Family04.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block118.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty118.covers)
  apply appendFacts (localFacts Profiles.Block119.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block119.covers)
  apply appendFacts (localFacts Profiles.Block120.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block120.covers)
  apply appendFacts (localFacts Profiles.Block121.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block121.covers)
  apply appendFacts (localFacts Profiles.Block122.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block122.covers)
  apply appendFacts (localFacts Profiles.Block123.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block123.covers)
  apply appendFacts (localFacts Profiles.Block124.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block124.covers)
  apply appendFacts (localFacts Profiles.Block125.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block125.covers)
  apply appendFacts (localFacts Profiles.Block126.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block126.covers)
  apply appendFacts (localFacts Profiles.Block127.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty127.covers)
  apply appendFacts (localFacts Profiles.Block128.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty128.covers)
  exact localFacts Profiles.Block129.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty129.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family04.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family04.source.ears = 16) (sy : y.sum = Profiles.Family04.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family04.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory04

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty130
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block130.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block130.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty130

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty131
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block131.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block131.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty131

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty132
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block132.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block132.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty132

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty133
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block133.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block133.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty133

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty134
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block134.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block134.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty134

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty135
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block135.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block135.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty135

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty136
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block136.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block136.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty136

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty137
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block137.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block137.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty137

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty138
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block138.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block138.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty138

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty139
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block139.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block139.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty139

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty140
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block140.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block140.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty140

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty141
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block141.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block141.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty141

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty142
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block142.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block142.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty142

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty143
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block143.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block143.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty143

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty144
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block144.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block144.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty144

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty145
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block145.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block145.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty145

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty146
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block146.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block146.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty146

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty147
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block147.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block147.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty147

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty148
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block148.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block148.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty148

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty149
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block149.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block149.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty149

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty150
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block150.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block150.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty150

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty151
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block151.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block151.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty151

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty152
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block152.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block152.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty152

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty153
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block153.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block153.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty153

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty154
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block154.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block154.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty154

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty155
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block155.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block155.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty155

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty156
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block156.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block156.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty156

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty157
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block157.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block157.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty157

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty158
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block158.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block158.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty158

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty159
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block159.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block159.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty159

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty160
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block160.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block160.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty160

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty161
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block161.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block161.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty161

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty162
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block162.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block162.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty162

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty163
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block163.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block163.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty163

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty164
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block164.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block164.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty164

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty165
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block165.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block165.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty165

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty166
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block166.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block166.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty166

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty167
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block167.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block167.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty167

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty168
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block168.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block168.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty168

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty169
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block169.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block169.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty169

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty170
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block170.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block170.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty170

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty171
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block171.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block171.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty171

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty172
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block172.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block172.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty172

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty173
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block173.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block173.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty173

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty174
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block174.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block174.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty174

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty175
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block175.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block175.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty175

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty176
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family05.source Profiles.Block176.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block176.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family05.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family05.source p k a t :=
  covers_of_table Profiles.Family05.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty176

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory05
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block130.rows ++
  Profiles.Block131.rows ++
  Profiles.Block132.rows ++
  Profiles.Block133.rows ++
  Profiles.Block134.rows ++
  Profiles.Block135.rows ++
  Profiles.Block136.rows ++
  Profiles.Block137.rows ++
  Profiles.Block138.rows ++
  Profiles.Block139.rows ++
  Profiles.Block140.rows ++
  Profiles.Block141.rows ++
  Profiles.Block142.rows ++
  Profiles.Block143.rows ++
  Profiles.Block144.rows ++
  Profiles.Block145.rows ++
  Profiles.Block146.rows ++
  Profiles.Block147.rows ++
  Profiles.Block148.rows ++
  Profiles.Block149.rows ++
  Profiles.Block150.rows ++
  Profiles.Block151.rows ++
  Profiles.Block152.rows ++
  Profiles.Block153.rows ++
  Profiles.Block154.rows ++
  Profiles.Block155.rows ++
  Profiles.Block156.rows ++
  Profiles.Block157.rows ++
  Profiles.Block158.rows ++
  Profiles.Block159.rows ++
  Profiles.Block160.rows ++
  Profiles.Block161.rows ++
  Profiles.Block162.rows ++
  Profiles.Block163.rows ++
  Profiles.Block164.rows ++
  Profiles.Block165.rows ++
  Profiles.Block166.rows ++
  Profiles.Block167.rows ++
  Profiles.Block168.rows ++
  Profiles.Block169.rows ++
  Profiles.Block170.rows ++
  Profiles.Block171.rows ++
  Profiles.Block172.rows ++
  Profiles.Block173.rows ++
  Profiles.Block174.rows ++
  Profiles.Block175.rows ++
  Profiles.Block176.rows
theorem facts : familyFacts Profiles.Family05.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block130.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty130.covers)
  apply appendFacts (localFacts Profiles.Block131.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty131.covers)
  apply appendFacts (localFacts Profiles.Block132.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty132.covers)
  apply appendFacts (localFacts Profiles.Block133.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty133.covers)
  apply appendFacts (localFacts Profiles.Block134.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty134.covers)
  apply appendFacts (localFacts Profiles.Block135.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty135.covers)
  apply appendFacts (localFacts Profiles.Block136.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty136.covers)
  apply appendFacts (localFacts Profiles.Block137.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty137.covers)
  apply appendFacts (localFacts Profiles.Block138.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty138.covers)
  apply appendFacts (localFacts Profiles.Block139.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty139.covers)
  apply appendFacts (localFacts Profiles.Block140.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty140.covers)
  apply appendFacts (localFacts Profiles.Block141.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty141.covers)
  apply appendFacts (localFacts Profiles.Block142.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty142.covers)
  apply appendFacts (localFacts Profiles.Block143.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty143.covers)
  apply appendFacts (localFacts Profiles.Block144.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty144.covers)
  apply appendFacts (localFacts Profiles.Block145.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty145.covers)
  apply appendFacts (localFacts Profiles.Block146.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty146.covers)
  apply appendFacts (localFacts Profiles.Block147.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty147.covers)
  apply appendFacts (localFacts Profiles.Block148.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty148.covers)
  apply appendFacts (localFacts Profiles.Block149.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty149.covers)
  apply appendFacts (localFacts Profiles.Block150.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty150.covers)
  apply appendFacts (localFacts Profiles.Block151.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty151.covers)
  apply appendFacts (localFacts Profiles.Block152.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty152.covers)
  apply appendFacts (localFacts Profiles.Block153.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty153.covers)
  apply appendFacts (localFacts Profiles.Block154.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty154.covers)
  apply appendFacts (localFacts Profiles.Block155.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty155.covers)
  apply appendFacts (localFacts Profiles.Block156.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty156.covers)
  apply appendFacts (localFacts Profiles.Block157.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty157.covers)
  apply appendFacts (localFacts Profiles.Block158.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty158.covers)
  apply appendFacts (localFacts Profiles.Block159.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty159.covers)
  apply appendFacts (localFacts Profiles.Block160.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty160.covers)
  apply appendFacts (localFacts Profiles.Block161.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty161.covers)
  apply appendFacts (localFacts Profiles.Block162.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty162.covers)
  apply appendFacts (localFacts Profiles.Block163.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty163.covers)
  apply appendFacts (localFacts Profiles.Block164.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty164.covers)
  apply appendFacts (localFacts Profiles.Block165.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty165.covers)
  apply appendFacts (localFacts Profiles.Block166.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty166.covers)
  apply appendFacts (localFacts Profiles.Block167.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty167.covers)
  apply appendFacts (localFacts Profiles.Block168.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty168.covers)
  apply appendFacts (localFacts Profiles.Block169.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty169.covers)
  apply appendFacts (localFacts Profiles.Block170.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty170.covers)
  apply appendFacts (localFacts Profiles.Block171.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty171.covers)
  apply appendFacts (localFacts Profiles.Block172.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty172.covers)
  apply appendFacts (localFacts Profiles.Block173.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty173.covers)
  apply appendFacts (localFacts Profiles.Block174.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty174.covers)
  apply appendFacts (localFacts Profiles.Block175.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty175.covers)
  exact localFacts Profiles.Block176.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty176.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family05.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family05.source.ears = 16) (sy : y.sum = Profiles.Family05.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family05.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory05

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty187
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block187.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block187.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty187

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty188
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family06.source Profiles.Block188.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block188.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family06.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family06.source p k a t :=
  covers_of_table Profiles.Family06.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty188

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory06
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block177.rows ++
  Profiles.Block178.rows ++
  Profiles.Block179.rows ++
  Profiles.Block180.rows ++
  Profiles.Block181.rows ++
  Profiles.Block182.rows ++
  Profiles.Block183.rows ++
  Profiles.Block184.rows ++
  Profiles.Block185.rows ++
  Profiles.Block186.rows ++
  Profiles.Block187.rows ++
  Profiles.Block188.rows
theorem facts : familyFacts Profiles.Family06.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block177.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block177.covers)
  apply appendFacts (localFacts Profiles.Block178.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block178.covers)
  apply appendFacts (localFacts Profiles.Block179.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block179.covers)
  apply appendFacts (localFacts Profiles.Block180.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block180.covers)
  apply appendFacts (localFacts Profiles.Block181.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block181.covers)
  apply appendFacts (localFacts Profiles.Block182.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block182.covers)
  apply appendFacts (localFacts Profiles.Block183.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block183.covers)
  apply appendFacts (localFacts Profiles.Block184.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block184.covers)
  apply appendFacts (localFacts Profiles.Block185.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block185.covers)
  apply appendFacts (localFacts Profiles.Block186.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block186.covers)
  apply appendFacts (localFacts Profiles.Block187.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty187.covers)
  exact localFacts Profiles.Block188.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty188.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family06.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family06.source.ears = 16) (sy : y.sum = Profiles.Family06.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family06.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory06

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty189
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block189.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block189.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty189

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty190
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block190.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block190.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty190

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty191
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block191.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block191.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty191

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty192
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block192.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block192.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty192

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty193
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block193.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block193.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty193

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty194
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block194.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block194.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty194

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty195
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block195.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block195.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty195

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty196
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block196.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block196.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty196

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty200
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block200.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block200.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty200

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty201
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block201.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block201.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty201

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty208
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block208.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block208.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty208

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty209
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block209.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block209.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty209

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty210
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block210.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block210.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty210

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty211
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block211.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block211.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty211

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty212
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block212.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block212.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty212

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty213
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block213.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block213.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty213

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty221
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block221.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block221.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty221

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty222
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block222.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block222.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty222

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty223
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block223.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block223.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty223

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty224
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block224.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block224.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty224

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty225
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block225.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block225.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty225

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty227
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block227.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block227.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty227

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty228
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block228.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block228.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty228

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty229
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block229.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block229.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty229

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty230
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block230.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block230.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty230

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty231
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block231.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block231.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty231

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty232
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block232.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block232.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty232

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty233
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block233.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block233.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty233

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty234
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block234.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block234.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty234

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty235
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family07.source Profiles.Block235.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block235.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family07.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family07.source p k a t :=
  covers_of_table Profiles.Family07.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty235

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory07
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block189.rows ++
  Profiles.Block190.rows ++
  Profiles.Block191.rows ++
  Profiles.Block192.rows ++
  Profiles.Block193.rows ++
  Profiles.Block194.rows ++
  Profiles.Block195.rows ++
  Profiles.Block196.rows ++
  Profiles.Block197.rows ++
  Profiles.Block198.rows ++
  Profiles.Block199.rows ++
  Profiles.Block200.rows ++
  Profiles.Block201.rows ++
  Profiles.Block202.rows ++
  Profiles.Block203.rows ++
  Profiles.Block204.rows ++
  Profiles.Block205.rows ++
  Profiles.Block206.rows ++
  Profiles.Block207.rows ++
  Profiles.Block208.rows ++
  Profiles.Block209.rows ++
  Profiles.Block210.rows ++
  Profiles.Block211.rows ++
  Profiles.Block212.rows ++
  Profiles.Block213.rows ++
  Profiles.Block214.rows ++
  Profiles.Block215.rows ++
  Profiles.Block216.rows ++
  Profiles.Block217.rows ++
  Profiles.Block218.rows ++
  Profiles.Block219.rows ++
  Profiles.Block220.rows ++
  Profiles.Block221.rows ++
  Profiles.Block222.rows ++
  Profiles.Block223.rows ++
  Profiles.Block224.rows ++
  Profiles.Block225.rows ++
  Profiles.Block226.rows ++
  Profiles.Block227.rows ++
  Profiles.Block228.rows ++
  Profiles.Block229.rows ++
  Profiles.Block230.rows ++
  Profiles.Block231.rows ++
  Profiles.Block232.rows ++
  Profiles.Block233.rows ++
  Profiles.Block234.rows ++
  Profiles.Block235.rows
theorem facts : familyFacts Profiles.Family07.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block189.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty189.covers)
  apply appendFacts (localFacts Profiles.Block190.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty190.covers)
  apply appendFacts (localFacts Profiles.Block191.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty191.covers)
  apply appendFacts (localFacts Profiles.Block192.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty192.covers)
  apply appendFacts (localFacts Profiles.Block193.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty193.covers)
  apply appendFacts (localFacts Profiles.Block194.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty194.covers)
  apply appendFacts (localFacts Profiles.Block195.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty195.covers)
  apply appendFacts (localFacts Profiles.Block196.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty196.covers)
  apply appendFacts (localFacts Profiles.Block197.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block197.covers)
  apply appendFacts (localFacts Profiles.Block198.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block198.covers)
  apply appendFacts (localFacts Profiles.Block199.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block199.covers)
  apply appendFacts (localFacts Profiles.Block200.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty200.covers)
  apply appendFacts (localFacts Profiles.Block201.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty201.covers)
  apply appendFacts (localFacts Profiles.Block202.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block202.covers)
  apply appendFacts (localFacts Profiles.Block203.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block203.covers)
  apply appendFacts (localFacts Profiles.Block204.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block204.covers)
  apply appendFacts (localFacts Profiles.Block205.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block205.covers)
  apply appendFacts (localFacts Profiles.Block206.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block206.covers)
  apply appendFacts (localFacts Profiles.Block207.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block207.covers)
  apply appendFacts (localFacts Profiles.Block208.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty208.covers)
  apply appendFacts (localFacts Profiles.Block209.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty209.covers)
  apply appendFacts (localFacts Profiles.Block210.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty210.covers)
  apply appendFacts (localFacts Profiles.Block211.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty211.covers)
  apply appendFacts (localFacts Profiles.Block212.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty212.covers)
  apply appendFacts (localFacts Profiles.Block213.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty213.covers)
  apply appendFacts (localFacts Profiles.Block214.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block214.covers)
  apply appendFacts (localFacts Profiles.Block215.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block215.covers)
  apply appendFacts (localFacts Profiles.Block216.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block216.covers)
  apply appendFacts (localFacts Profiles.Block217.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block217.covers)
  apply appendFacts (localFacts Profiles.Block218.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block218.covers)
  apply appendFacts (localFacts Profiles.Block219.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block219.covers)
  apply appendFacts (localFacts Profiles.Block220.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block220.covers)
  apply appendFacts (localFacts Profiles.Block221.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty221.covers)
  apply appendFacts (localFacts Profiles.Block222.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty222.covers)
  apply appendFacts (localFacts Profiles.Block223.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty223.covers)
  apply appendFacts (localFacts Profiles.Block224.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty224.covers)
  apply appendFacts (localFacts Profiles.Block225.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty225.covers)
  apply appendFacts (localFacts Profiles.Block226.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block226.covers)
  apply appendFacts (localFacts Profiles.Block227.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty227.covers)
  apply appendFacts (localFacts Profiles.Block228.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty228.covers)
  apply appendFacts (localFacts Profiles.Block229.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty229.covers)
  apply appendFacts (localFacts Profiles.Block230.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty230.covers)
  apply appendFacts (localFacts Profiles.Block231.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty231.covers)
  apply appendFacts (localFacts Profiles.Block232.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty232.covers)
  apply appendFacts (localFacts Profiles.Block233.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty233.covers)
  apply appendFacts (localFacts Profiles.Block234.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty234.covers)
  exact localFacts Profiles.Block235.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty235.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family07.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family07.source.ears = 16) (sy : y.sum = Profiles.Family07.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family07.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory07

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty236
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block236.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block236.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty236

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty237
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block237.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block237.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty237

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty238
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block238.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block238.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty238

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty239
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block239.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block239.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty239

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty240
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block240.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block240.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty240

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty241
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block241.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block241.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty241

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty242
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block242.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block242.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty242

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty243
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block243.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block243.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty243

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty244
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block244.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block244.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty244

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty245
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block245.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block245.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty245

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty246
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block246.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block246.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty246

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty247
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block247.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block247.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty247

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty248
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block248.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block248.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty248

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty249
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block249.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block249.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty249

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty250
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block250.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block250.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty250

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty251
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block251.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block251.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty251

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty252
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block252.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block252.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty252

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty253
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block253.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block253.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty253

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty254
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block254.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block254.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty254

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty255
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block255.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block255.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty255

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty256
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block256.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block256.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty256

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty257
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block257.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block257.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty257

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty258
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block258.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block258.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty258

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty259
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block259.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block259.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty259

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty260
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block260.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block260.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty260

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty261
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block261.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block261.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty261

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty262
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block262.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block262.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty262

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty263
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block263.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block263.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty263

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty264
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block264.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block264.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty264

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty265
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block265.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block265.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty265

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty266
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block266.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block266.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty266

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty267
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block267.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block267.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty267

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty268
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block268.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block268.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty268

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty269
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block269.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block269.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty269

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty270
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block270.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block270.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty270

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty271
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block271.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block271.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty271

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty272
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block272.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block272.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty272

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty273
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block273.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block273.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty273

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty274
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block274.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block274.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty274

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty275
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block275.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block275.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty275

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty276
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block276.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block276.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty276

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty277
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block277.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block277.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty277

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty278
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block278.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block278.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty278

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty279
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block279.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block279.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty279

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty280
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block280.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block280.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty280

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty281
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block281.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block281.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty281

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty282
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block282.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block282.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty282

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty283
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block283.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block283.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty283

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty284
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block284.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block284.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty284

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty285
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block285.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block285.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty285

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty286
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block286.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block286.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty286

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty287
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block287.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block287.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty287

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty288
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block288.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block288.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty288

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty289
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block289.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block289.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty289

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty290
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block290.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block290.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty290

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty291
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block291.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block291.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty291

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty292
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block292.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block292.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty292

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty293
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block293.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block293.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty293

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty294
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block294.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block294.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty294

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty295
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block295.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block295.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty295

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty296
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block296.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block296.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty296

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty297
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block297.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block297.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty297

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty298
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block298.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block298.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty298

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty299
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block299.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block299.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty299

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty300
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block300.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block300.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty300

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty301
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block301.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block301.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty301

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty302
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block302.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block302.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty302

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty303
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block303.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block303.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty303

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty304
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block304.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block304.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty304

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty305
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block305.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block305.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty305

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty306
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block306.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block306.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty306

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty307
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block307.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block307.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty307

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty308
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block308.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block308.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty308

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty309
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block309.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block309.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty309

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty310
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block310.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block310.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty310

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty311
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block311.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block311.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty311

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty312
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block312.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block312.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty312

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty313
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block313.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block313.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty313

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty314
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block314.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block314.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty314

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty315
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block315.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block315.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty315

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty316
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block316.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block316.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty316

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty317
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block317.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block317.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty317

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty318
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block318.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block318.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty318

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty319
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block319.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block319.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty319

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty320
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block320.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block320.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty320

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty321
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block321.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block321.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty321

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty322
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block322.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block322.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty322

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty323
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block323.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block323.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty323

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty324
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block324.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block324.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty324

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty325
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block325.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block325.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty325

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty326
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block326.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block326.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty326

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty327
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block327.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block327.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty327

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty328
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block328.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block328.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty328

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty329
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block329.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block329.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty329

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty330
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family08.source Profiles.Block330.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block330.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family08.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family08.source p k a t :=
  covers_of_table Profiles.Family08.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty330

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory08
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block236.rows ++
  Profiles.Block237.rows ++
  Profiles.Block238.rows ++
  Profiles.Block239.rows ++
  Profiles.Block240.rows ++
  Profiles.Block241.rows ++
  Profiles.Block242.rows ++
  Profiles.Block243.rows ++
  Profiles.Block244.rows ++
  Profiles.Block245.rows ++
  Profiles.Block246.rows ++
  Profiles.Block247.rows ++
  Profiles.Block248.rows ++
  Profiles.Block249.rows ++
  Profiles.Block250.rows ++
  Profiles.Block251.rows ++
  Profiles.Block252.rows ++
  Profiles.Block253.rows ++
  Profiles.Block254.rows ++
  Profiles.Block255.rows ++
  Profiles.Block256.rows ++
  Profiles.Block257.rows ++
  Profiles.Block258.rows ++
  Profiles.Block259.rows ++
  Profiles.Block260.rows ++
  Profiles.Block261.rows ++
  Profiles.Block262.rows ++
  Profiles.Block263.rows ++
  Profiles.Block264.rows ++
  Profiles.Block265.rows ++
  Profiles.Block266.rows ++
  Profiles.Block267.rows ++
  Profiles.Block268.rows ++
  Profiles.Block269.rows ++
  Profiles.Block270.rows ++
  Profiles.Block271.rows ++
  Profiles.Block272.rows ++
  Profiles.Block273.rows ++
  Profiles.Block274.rows ++
  Profiles.Block275.rows ++
  Profiles.Block276.rows ++
  Profiles.Block277.rows ++
  Profiles.Block278.rows ++
  Profiles.Block279.rows ++
  Profiles.Block280.rows ++
  Profiles.Block281.rows ++
  Profiles.Block282.rows ++
  Profiles.Block283.rows ++
  Profiles.Block284.rows ++
  Profiles.Block285.rows ++
  Profiles.Block286.rows ++
  Profiles.Block287.rows ++
  Profiles.Block288.rows ++
  Profiles.Block289.rows ++
  Profiles.Block290.rows ++
  Profiles.Block291.rows ++
  Profiles.Block292.rows ++
  Profiles.Block293.rows ++
  Profiles.Block294.rows ++
  Profiles.Block295.rows ++
  Profiles.Block296.rows ++
  Profiles.Block297.rows ++
  Profiles.Block298.rows ++
  Profiles.Block299.rows ++
  Profiles.Block300.rows ++
  Profiles.Block301.rows ++
  Profiles.Block302.rows ++
  Profiles.Block303.rows ++
  Profiles.Block304.rows ++
  Profiles.Block305.rows ++
  Profiles.Block306.rows ++
  Profiles.Block307.rows ++
  Profiles.Block308.rows ++
  Profiles.Block309.rows ++
  Profiles.Block310.rows ++
  Profiles.Block311.rows ++
  Profiles.Block312.rows ++
  Profiles.Block313.rows ++
  Profiles.Block314.rows ++
  Profiles.Block315.rows ++
  Profiles.Block316.rows ++
  Profiles.Block317.rows ++
  Profiles.Block318.rows ++
  Profiles.Block319.rows ++
  Profiles.Block320.rows ++
  Profiles.Block321.rows ++
  Profiles.Block322.rows ++
  Profiles.Block323.rows ++
  Profiles.Block324.rows ++
  Profiles.Block325.rows ++
  Profiles.Block326.rows ++
  Profiles.Block327.rows ++
  Profiles.Block328.rows ++
  Profiles.Block329.rows ++
  Profiles.Block330.rows
theorem facts : familyFacts Profiles.Family08.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block236.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty236.covers)
  apply appendFacts (localFacts Profiles.Block237.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty237.covers)
  apply appendFacts (localFacts Profiles.Block238.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty238.covers)
  apply appendFacts (localFacts Profiles.Block239.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty239.covers)
  apply appendFacts (localFacts Profiles.Block240.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty240.covers)
  apply appendFacts (localFacts Profiles.Block241.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty241.covers)
  apply appendFacts (localFacts Profiles.Block242.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty242.covers)
  apply appendFacts (localFacts Profiles.Block243.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty243.covers)
  apply appendFacts (localFacts Profiles.Block244.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty244.covers)
  apply appendFacts (localFacts Profiles.Block245.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty245.covers)
  apply appendFacts (localFacts Profiles.Block246.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty246.covers)
  apply appendFacts (localFacts Profiles.Block247.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty247.covers)
  apply appendFacts (localFacts Profiles.Block248.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty248.covers)
  apply appendFacts (localFacts Profiles.Block249.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty249.covers)
  apply appendFacts (localFacts Profiles.Block250.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty250.covers)
  apply appendFacts (localFacts Profiles.Block251.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty251.covers)
  apply appendFacts (localFacts Profiles.Block252.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty252.covers)
  apply appendFacts (localFacts Profiles.Block253.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty253.covers)
  apply appendFacts (localFacts Profiles.Block254.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty254.covers)
  apply appendFacts (localFacts Profiles.Block255.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty255.covers)
  apply appendFacts (localFacts Profiles.Block256.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty256.covers)
  apply appendFacts (localFacts Profiles.Block257.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty257.covers)
  apply appendFacts (localFacts Profiles.Block258.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty258.covers)
  apply appendFacts (localFacts Profiles.Block259.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty259.covers)
  apply appendFacts (localFacts Profiles.Block260.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty260.covers)
  apply appendFacts (localFacts Profiles.Block261.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty261.covers)
  apply appendFacts (localFacts Profiles.Block262.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty262.covers)
  apply appendFacts (localFacts Profiles.Block263.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty263.covers)
  apply appendFacts (localFacts Profiles.Block264.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty264.covers)
  apply appendFacts (localFacts Profiles.Block265.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty265.covers)
  apply appendFacts (localFacts Profiles.Block266.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty266.covers)
  apply appendFacts (localFacts Profiles.Block267.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty267.covers)
  apply appendFacts (localFacts Profiles.Block268.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty268.covers)
  apply appendFacts (localFacts Profiles.Block269.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty269.covers)
  apply appendFacts (localFacts Profiles.Block270.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty270.covers)
  apply appendFacts (localFacts Profiles.Block271.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty271.covers)
  apply appendFacts (localFacts Profiles.Block272.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty272.covers)
  apply appendFacts (localFacts Profiles.Block273.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty273.covers)
  apply appendFacts (localFacts Profiles.Block274.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty274.covers)
  apply appendFacts (localFacts Profiles.Block275.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty275.covers)
  apply appendFacts (localFacts Profiles.Block276.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty276.covers)
  apply appendFacts (localFacts Profiles.Block277.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty277.covers)
  apply appendFacts (localFacts Profiles.Block278.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty278.covers)
  apply appendFacts (localFacts Profiles.Block279.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty279.covers)
  apply appendFacts (localFacts Profiles.Block280.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty280.covers)
  apply appendFacts (localFacts Profiles.Block281.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty281.covers)
  apply appendFacts (localFacts Profiles.Block282.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty282.covers)
  apply appendFacts (localFacts Profiles.Block283.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty283.covers)
  apply appendFacts (localFacts Profiles.Block284.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty284.covers)
  apply appendFacts (localFacts Profiles.Block285.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty285.covers)
  apply appendFacts (localFacts Profiles.Block286.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty286.covers)
  apply appendFacts (localFacts Profiles.Block287.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty287.covers)
  apply appendFacts (localFacts Profiles.Block288.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty288.covers)
  apply appendFacts (localFacts Profiles.Block289.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty289.covers)
  apply appendFacts (localFacts Profiles.Block290.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty290.covers)
  apply appendFacts (localFacts Profiles.Block291.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty291.covers)
  apply appendFacts (localFacts Profiles.Block292.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty292.covers)
  apply appendFacts (localFacts Profiles.Block293.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty293.covers)
  apply appendFacts (localFacts Profiles.Block294.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty294.covers)
  apply appendFacts (localFacts Profiles.Block295.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty295.covers)
  apply appendFacts (localFacts Profiles.Block296.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty296.covers)
  apply appendFacts (localFacts Profiles.Block297.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty297.covers)
  apply appendFacts (localFacts Profiles.Block298.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty298.covers)
  apply appendFacts (localFacts Profiles.Block299.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty299.covers)
  apply appendFacts (localFacts Profiles.Block300.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty300.covers)
  apply appendFacts (localFacts Profiles.Block301.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty301.covers)
  apply appendFacts (localFacts Profiles.Block302.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty302.covers)
  apply appendFacts (localFacts Profiles.Block303.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty303.covers)
  apply appendFacts (localFacts Profiles.Block304.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty304.covers)
  apply appendFacts (localFacts Profiles.Block305.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty305.covers)
  apply appendFacts (localFacts Profiles.Block306.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty306.covers)
  apply appendFacts (localFacts Profiles.Block307.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty307.covers)
  apply appendFacts (localFacts Profiles.Block308.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty308.covers)
  apply appendFacts (localFacts Profiles.Block309.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty309.covers)
  apply appendFacts (localFacts Profiles.Block310.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty310.covers)
  apply appendFacts (localFacts Profiles.Block311.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty311.covers)
  apply appendFacts (localFacts Profiles.Block312.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty312.covers)
  apply appendFacts (localFacts Profiles.Block313.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty313.covers)
  apply appendFacts (localFacts Profiles.Block314.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty314.covers)
  apply appendFacts (localFacts Profiles.Block315.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty315.covers)
  apply appendFacts (localFacts Profiles.Block316.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty316.covers)
  apply appendFacts (localFacts Profiles.Block317.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty317.covers)
  apply appendFacts (localFacts Profiles.Block318.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty318.covers)
  apply appendFacts (localFacts Profiles.Block319.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty319.covers)
  apply appendFacts (localFacts Profiles.Block320.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty320.covers)
  apply appendFacts (localFacts Profiles.Block321.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty321.covers)
  apply appendFacts (localFacts Profiles.Block322.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty322.covers)
  apply appendFacts (localFacts Profiles.Block323.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty323.covers)
  apply appendFacts (localFacts Profiles.Block324.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty324.covers)
  apply appendFacts (localFacts Profiles.Block325.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty325.covers)
  apply appendFacts (localFacts Profiles.Block326.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty326.covers)
  apply appendFacts (localFacts Profiles.Block327.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty327.covers)
  apply appendFacts (localFacts Profiles.Block328.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty328.covers)
  apply appendFacts (localFacts Profiles.Block329.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty329.covers)
  exact localFacts Profiles.Block330.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty330.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family08.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family08.source.ears = 16) (sy : y.sum = Profiles.Family08.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family08.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory08

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty341
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block341.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block341.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty341

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty342
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family09.source Profiles.Block342.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block342.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family09.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family09.source p k a t :=
  covers_of_table Profiles.Family09.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty342

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory09
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block331.rows ++
  Profiles.Block332.rows ++
  Profiles.Block333.rows ++
  Profiles.Block334.rows ++
  Profiles.Block335.rows ++
  Profiles.Block336.rows ++
  Profiles.Block337.rows ++
  Profiles.Block338.rows ++
  Profiles.Block339.rows ++
  Profiles.Block340.rows ++
  Profiles.Block341.rows ++
  Profiles.Block342.rows
theorem facts : familyFacts Profiles.Family09.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block331.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block331.covers)
  apply appendFacts (localFacts Profiles.Block332.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block332.covers)
  apply appendFacts (localFacts Profiles.Block333.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block333.covers)
  apply appendFacts (localFacts Profiles.Block334.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block334.covers)
  apply appendFacts (localFacts Profiles.Block335.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block335.covers)
  apply appendFacts (localFacts Profiles.Block336.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block336.covers)
  apply appendFacts (localFacts Profiles.Block337.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block337.covers)
  apply appendFacts (localFacts Profiles.Block338.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block338.covers)
  apply appendFacts (localFacts Profiles.Block339.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block339.covers)
  apply appendFacts (localFacts Profiles.Block340.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block340.covers)
  apply appendFacts (localFacts Profiles.Block341.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty341.covers)
  exact localFacts Profiles.Block342.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty342.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family09.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family09.source.ears = 16) (sy : y.sum = Profiles.Family09.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family09.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory09

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty343
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block343.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block343.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty343

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty344
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block344.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block344.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty344

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty345
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block345.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block345.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty345

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty346
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block346.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block346.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty346

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty347
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block347.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block347.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty347

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty349
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block349.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block349.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty349

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty350
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block350.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block350.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty350

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty351
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block351.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block351.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty351

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty352
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block352.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block352.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty352

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty355
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block355.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block355.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty355

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty359
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block359.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block359.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty359

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty360
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block360.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block360.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty360

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty361
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block361.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block361.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty361

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty362
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block362.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block362.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty362

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty363
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block363.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block363.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty363

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty364
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block364.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block364.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty364

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty367
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block367.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block367.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty367

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty374
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block374.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block374.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty374

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty375
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block375.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block375.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty375

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty378
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block378.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block378.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty378

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty382
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block382.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block382.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty382

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty383
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block383.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block383.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty383

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty384
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block384.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block384.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty384

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty385
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block385.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block385.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty385

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty386
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block386.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block386.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty386

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty387
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block387.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block387.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty387

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty388
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block388.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block388.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty388

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty389
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family10.source Profiles.Block389.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block389.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family10.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family10.source p k a t :=
  covers_of_table Profiles.Family10.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty389

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory10
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block343.rows ++
  Profiles.Block344.rows ++
  Profiles.Block345.rows ++
  Profiles.Block346.rows ++
  Profiles.Block347.rows ++
  Profiles.Block348.rows ++
  Profiles.Block349.rows ++
  Profiles.Block350.rows ++
  Profiles.Block351.rows ++
  Profiles.Block352.rows ++
  Profiles.Block353.rows ++
  Profiles.Block354.rows ++
  Profiles.Block355.rows ++
  Profiles.Block356.rows ++
  Profiles.Block357.rows ++
  Profiles.Block358.rows ++
  Profiles.Block359.rows ++
  Profiles.Block360.rows ++
  Profiles.Block361.rows ++
  Profiles.Block362.rows ++
  Profiles.Block363.rows ++
  Profiles.Block364.rows ++
  Profiles.Block365.rows ++
  Profiles.Block366.rows ++
  Profiles.Block367.rows ++
  Profiles.Block368.rows ++
  Profiles.Block369.rows ++
  Profiles.Block370.rows ++
  Profiles.Block371.rows ++
  Profiles.Block372.rows ++
  Profiles.Block373.rows ++
  Profiles.Block374.rows ++
  Profiles.Block375.rows ++
  Profiles.Block376.rows ++
  Profiles.Block377.rows ++
  Profiles.Block378.rows ++
  Profiles.Block379.rows ++
  Profiles.Block380.rows ++
  Profiles.Block381.rows ++
  Profiles.Block382.rows ++
  Profiles.Block383.rows ++
  Profiles.Block384.rows ++
  Profiles.Block385.rows ++
  Profiles.Block386.rows ++
  Profiles.Block387.rows ++
  Profiles.Block388.rows ++
  Profiles.Block389.rows
theorem facts : familyFacts Profiles.Family10.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block343.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty343.covers)
  apply appendFacts (localFacts Profiles.Block344.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty344.covers)
  apply appendFacts (localFacts Profiles.Block345.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty345.covers)
  apply appendFacts (localFacts Profiles.Block346.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty346.covers)
  apply appendFacts (localFacts Profiles.Block347.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty347.covers)
  apply appendFacts (localFacts Profiles.Block348.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block348.covers)
  apply appendFacts (localFacts Profiles.Block349.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty349.covers)
  apply appendFacts (localFacts Profiles.Block350.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty350.covers)
  apply appendFacts (localFacts Profiles.Block351.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty351.covers)
  apply appendFacts (localFacts Profiles.Block352.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty352.covers)
  apply appendFacts (localFacts Profiles.Block353.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block353.covers)
  apply appendFacts (localFacts Profiles.Block354.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block354.covers)
  apply appendFacts (localFacts Profiles.Block355.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty355.covers)
  apply appendFacts (localFacts Profiles.Block356.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block356.covers)
  apply appendFacts (localFacts Profiles.Block357.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block357.covers)
  apply appendFacts (localFacts Profiles.Block358.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block358.covers)
  apply appendFacts (localFacts Profiles.Block359.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty359.covers)
  apply appendFacts (localFacts Profiles.Block360.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty360.covers)
  apply appendFacts (localFacts Profiles.Block361.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty361.covers)
  apply appendFacts (localFacts Profiles.Block362.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty362.covers)
  apply appendFacts (localFacts Profiles.Block363.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty363.covers)
  apply appendFacts (localFacts Profiles.Block364.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty364.covers)
  apply appendFacts (localFacts Profiles.Block365.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block365.covers)
  apply appendFacts (localFacts Profiles.Block366.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block366.covers)
  apply appendFacts (localFacts Profiles.Block367.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty367.covers)
  apply appendFacts (localFacts Profiles.Block368.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block368.covers)
  apply appendFacts (localFacts Profiles.Block369.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block369.covers)
  apply appendFacts (localFacts Profiles.Block370.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block370.covers)
  apply appendFacts (localFacts Profiles.Block371.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block371.covers)
  apply appendFacts (localFacts Profiles.Block372.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block372.covers)
  apply appendFacts (localFacts Profiles.Block373.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block373.covers)
  apply appendFacts (localFacts Profiles.Block374.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty374.covers)
  apply appendFacts (localFacts Profiles.Block375.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty375.covers)
  apply appendFacts (localFacts Profiles.Block376.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block376.covers)
  apply appendFacts (localFacts Profiles.Block377.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block377.covers)
  apply appendFacts (localFacts Profiles.Block378.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty378.covers)
  apply appendFacts (localFacts Profiles.Block379.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block379.covers)
  apply appendFacts (localFacts Profiles.Block380.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block380.covers)
  apply appendFacts (localFacts Profiles.Block381.accepted DiskCovering.N24.Lower.B16.FanRoutes.Block381.covers)
  apply appendFacts (localFacts Profiles.Block382.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty382.covers)
  apply appendFacts (localFacts Profiles.Block383.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty383.covers)
  apply appendFacts (localFacts Profiles.Block384.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty384.covers)
  apply appendFacts (localFacts Profiles.Block385.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty385.covers)
  apply appendFacts (localFacts Profiles.Block386.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty386.covers)
  apply appendFacts (localFacts Profiles.Block387.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty387.covers)
  apply appendFacts (localFacts Profiles.Block388.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty388.covers)
  exact localFacts Profiles.Block389.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty389.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family10.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family10.source.ears = 16) (sy : y.sum = Profiles.Family10.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family10.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory10

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty390
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block390.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block390.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty390

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty391
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block391.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block391.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty391

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty392
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block392.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block392.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty392

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty393
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block393.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block393.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty393

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty394
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block394.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block394.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty394

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty395
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block395.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block395.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty395

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty396
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block396.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block396.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty396

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty397
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block397.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block397.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty397

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty398
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block398.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block398.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty398

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty399
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block399.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block399.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty399

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty400
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block400.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block400.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty400

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty401
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block401.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block401.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty401

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty402
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block402.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block402.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty402

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty403
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block403.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block403.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty403

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty404
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block404.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block404.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty404

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty405
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block405.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block405.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty405

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty406
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block406.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block406.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty406

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty407
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block407.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block407.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty407

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty408
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block408.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block408.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty408

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty409
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block409.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block409.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty409

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty410
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block410.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block410.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty410

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty411
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block411.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block411.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty411

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty412
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block412.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block412.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty412

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty413
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block413.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block413.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty413

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty414
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block414.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block414.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty414

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty415
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block415.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block415.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty415

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty416
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block416.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block416.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty416

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty417
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block417.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block417.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty417

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty418
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block418.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block418.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty418

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty419
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block419.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block419.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty419

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty420
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block420.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block420.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty420

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty421
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block421.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block421.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty421

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty422
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block422.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block422.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty422

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty423
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block423.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block423.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty423

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty424
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block424.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block424.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty424

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty425
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block425.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block425.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty425

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty426
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block426.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block426.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty426

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty427
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block427.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block427.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty427

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty428
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block428.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block428.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty428

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty429
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block429.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block429.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty429

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty430
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block430.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block430.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty430

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty431
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block431.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block431.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty431

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty432
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block432.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block432.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty432

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty433
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block433.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block433.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty433

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty434
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block434.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block434.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty434

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty435
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block435.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block435.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty435

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty436
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block436.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block436.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty436

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty437
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block437.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block437.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty437

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty438
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block438.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block438.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty438

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty439
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block439.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block439.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty439

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty440
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block440.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block440.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty440

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty441
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block441.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block441.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty441

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty442
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block442.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block442.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty442

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty443
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block443.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block443.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty443

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty444
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block444.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block444.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty444

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty445
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block445.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block445.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty445

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty446
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block446.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block446.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty446

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty447
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block447.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block447.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty447

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty448
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block448.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block448.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty448

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty449
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block449.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block449.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty449

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty450
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block450.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block450.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty450

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty451
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block451.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block451.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty451

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty452
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block452.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block452.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty452

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty453
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block453.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block453.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty453

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty454
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block454.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block454.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty454

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty455
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block455.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block455.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty455

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty456
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block456.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block456.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty456

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty457
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block457.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block457.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty457

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty458
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block458.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block458.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty458

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty459
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block459.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block459.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty459

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty460
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block460.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block460.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty460

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty461
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block461.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block461.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty461

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty462
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block462.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block462.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty462

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty463
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block463.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block463.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty463

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty464
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block464.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block464.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty464

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty465
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block465.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block465.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty465

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty466
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block466.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block466.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty466

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty467
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block467.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block467.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty467

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty468
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block468.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block468.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty468

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty469
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block469.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block469.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty469

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty470
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block470.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block470.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty470

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty471
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block471.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block471.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty471

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty472
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block472.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block472.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty472

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty473
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block473.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block473.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty473

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty474
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block474.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block474.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty474

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty475
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block475.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block475.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty475

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty476
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block476.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block476.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty476

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty477
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block477.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block477.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty477

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty478
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block478.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block478.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty478

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty479
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block479.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block479.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty479

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty480
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block480.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block480.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty480

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty481
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block481.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block481.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty481

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty482
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block482.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block482.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty482

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty483
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block483.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block483.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty483

namespace DiskCovering.N24.Lower.B16.FanRoutes.Empty484
open DiskCovering.N24.Lower.B16.RoutedFans
theorem accepted : tableCheck Profiles.Family11.source Profiles.Block484.rows []=true := by native_decide
theorem covers (p : DiskCovering.N24.Lower.B16.Profile.Row) (mem : p ∈ Profiles.Block484.rows) (zero : p.priceID = 0)
    (k : ℕ) (hk : k < width Profiles.Family11.source p) :
    ∃ a t, terminal a.kind a.row = some t ∧ Fits Profiles.Family11.source p k a t :=
  covers_of_table Profiles.Family11.source accepted p mem zero k hk
end DiskCovering.N24.Lower.B16.FanRoutes.Empty484

namespace DiskCovering.N24.Lower.B16.FanRoutes.Directory11
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.ProfileDirectory
def rows := Profiles.Block390.rows ++
  Profiles.Block391.rows ++
  Profiles.Block392.rows ++
  Profiles.Block393.rows ++
  Profiles.Block394.rows ++
  Profiles.Block395.rows ++
  Profiles.Block396.rows ++
  Profiles.Block397.rows ++
  Profiles.Block398.rows ++
  Profiles.Block399.rows ++
  Profiles.Block400.rows ++
  Profiles.Block401.rows ++
  Profiles.Block402.rows ++
  Profiles.Block403.rows ++
  Profiles.Block404.rows ++
  Profiles.Block405.rows ++
  Profiles.Block406.rows ++
  Profiles.Block407.rows ++
  Profiles.Block408.rows ++
  Profiles.Block409.rows ++
  Profiles.Block410.rows ++
  Profiles.Block411.rows ++
  Profiles.Block412.rows ++
  Profiles.Block413.rows ++
  Profiles.Block414.rows ++
  Profiles.Block415.rows ++
  Profiles.Block416.rows ++
  Profiles.Block417.rows ++
  Profiles.Block418.rows ++
  Profiles.Block419.rows ++
  Profiles.Block420.rows ++
  Profiles.Block421.rows ++
  Profiles.Block422.rows ++
  Profiles.Block423.rows ++
  Profiles.Block424.rows ++
  Profiles.Block425.rows ++
  Profiles.Block426.rows ++
  Profiles.Block427.rows ++
  Profiles.Block428.rows ++
  Profiles.Block429.rows ++
  Profiles.Block430.rows ++
  Profiles.Block431.rows ++
  Profiles.Block432.rows ++
  Profiles.Block433.rows ++
  Profiles.Block434.rows ++
  Profiles.Block435.rows ++
  Profiles.Block436.rows ++
  Profiles.Block437.rows ++
  Profiles.Block438.rows ++
  Profiles.Block439.rows ++
  Profiles.Block440.rows ++
  Profiles.Block441.rows ++
  Profiles.Block442.rows ++
  Profiles.Block443.rows ++
  Profiles.Block444.rows ++
  Profiles.Block445.rows ++
  Profiles.Block446.rows ++
  Profiles.Block447.rows ++
  Profiles.Block448.rows ++
  Profiles.Block449.rows ++
  Profiles.Block450.rows ++
  Profiles.Block451.rows ++
  Profiles.Block452.rows ++
  Profiles.Block453.rows ++
  Profiles.Block454.rows ++
  Profiles.Block455.rows ++
  Profiles.Block456.rows ++
  Profiles.Block457.rows ++
  Profiles.Block458.rows ++
  Profiles.Block459.rows ++
  Profiles.Block460.rows ++
  Profiles.Block461.rows ++
  Profiles.Block462.rows ++
  Profiles.Block463.rows ++
  Profiles.Block464.rows ++
  Profiles.Block465.rows ++
  Profiles.Block466.rows ++
  Profiles.Block467.rows ++
  Profiles.Block468.rows ++
  Profiles.Block469.rows ++
  Profiles.Block470.rows ++
  Profiles.Block471.rows ++
  Profiles.Block472.rows ++
  Profiles.Block473.rows ++
  Profiles.Block474.rows ++
  Profiles.Block475.rows ++
  Profiles.Block476.rows ++
  Profiles.Block477.rows ++
  Profiles.Block478.rows ++
  Profiles.Block479.rows ++
  Profiles.Block480.rows ++
  Profiles.Block481.rows ++
  Profiles.Block482.rows ++
  Profiles.Block483.rows ++
  Profiles.Block484.rows
theorem facts : familyFacts Profiles.Family11.source rows := by
  simp only [rows, List.append_assoc]
  apply appendFacts (localFacts Profiles.Block390.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty390.covers)
  apply appendFacts (localFacts Profiles.Block391.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty391.covers)
  apply appendFacts (localFacts Profiles.Block392.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty392.covers)
  apply appendFacts (localFacts Profiles.Block393.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty393.covers)
  apply appendFacts (localFacts Profiles.Block394.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty394.covers)
  apply appendFacts (localFacts Profiles.Block395.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty395.covers)
  apply appendFacts (localFacts Profiles.Block396.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty396.covers)
  apply appendFacts (localFacts Profiles.Block397.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty397.covers)
  apply appendFacts (localFacts Profiles.Block398.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty398.covers)
  apply appendFacts (localFacts Profiles.Block399.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty399.covers)
  apply appendFacts (localFacts Profiles.Block400.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty400.covers)
  apply appendFacts (localFacts Profiles.Block401.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty401.covers)
  apply appendFacts (localFacts Profiles.Block402.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty402.covers)
  apply appendFacts (localFacts Profiles.Block403.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty403.covers)
  apply appendFacts (localFacts Profiles.Block404.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty404.covers)
  apply appendFacts (localFacts Profiles.Block405.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty405.covers)
  apply appendFacts (localFacts Profiles.Block406.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty406.covers)
  apply appendFacts (localFacts Profiles.Block407.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty407.covers)
  apply appendFacts (localFacts Profiles.Block408.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty408.covers)
  apply appendFacts (localFacts Profiles.Block409.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty409.covers)
  apply appendFacts (localFacts Profiles.Block410.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty410.covers)
  apply appendFacts (localFacts Profiles.Block411.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty411.covers)
  apply appendFacts (localFacts Profiles.Block412.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty412.covers)
  apply appendFacts (localFacts Profiles.Block413.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty413.covers)
  apply appendFacts (localFacts Profiles.Block414.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty414.covers)
  apply appendFacts (localFacts Profiles.Block415.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty415.covers)
  apply appendFacts (localFacts Profiles.Block416.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty416.covers)
  apply appendFacts (localFacts Profiles.Block417.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty417.covers)
  apply appendFacts (localFacts Profiles.Block418.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty418.covers)
  apply appendFacts (localFacts Profiles.Block419.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty419.covers)
  apply appendFacts (localFacts Profiles.Block420.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty420.covers)
  apply appendFacts (localFacts Profiles.Block421.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty421.covers)
  apply appendFacts (localFacts Profiles.Block422.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty422.covers)
  apply appendFacts (localFacts Profiles.Block423.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty423.covers)
  apply appendFacts (localFacts Profiles.Block424.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty424.covers)
  apply appendFacts (localFacts Profiles.Block425.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty425.covers)
  apply appendFacts (localFacts Profiles.Block426.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty426.covers)
  apply appendFacts (localFacts Profiles.Block427.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty427.covers)
  apply appendFacts (localFacts Profiles.Block428.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty428.covers)
  apply appendFacts (localFacts Profiles.Block429.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty429.covers)
  apply appendFacts (localFacts Profiles.Block430.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty430.covers)
  apply appendFacts (localFacts Profiles.Block431.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty431.covers)
  apply appendFacts (localFacts Profiles.Block432.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty432.covers)
  apply appendFacts (localFacts Profiles.Block433.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty433.covers)
  apply appendFacts (localFacts Profiles.Block434.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty434.covers)
  apply appendFacts (localFacts Profiles.Block435.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty435.covers)
  apply appendFacts (localFacts Profiles.Block436.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty436.covers)
  apply appendFacts (localFacts Profiles.Block437.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty437.covers)
  apply appendFacts (localFacts Profiles.Block438.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty438.covers)
  apply appendFacts (localFacts Profiles.Block439.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty439.covers)
  apply appendFacts (localFacts Profiles.Block440.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty440.covers)
  apply appendFacts (localFacts Profiles.Block441.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty441.covers)
  apply appendFacts (localFacts Profiles.Block442.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty442.covers)
  apply appendFacts (localFacts Profiles.Block443.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty443.covers)
  apply appendFacts (localFacts Profiles.Block444.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty444.covers)
  apply appendFacts (localFacts Profiles.Block445.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty445.covers)
  apply appendFacts (localFacts Profiles.Block446.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty446.covers)
  apply appendFacts (localFacts Profiles.Block447.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty447.covers)
  apply appendFacts (localFacts Profiles.Block448.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty448.covers)
  apply appendFacts (localFacts Profiles.Block449.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty449.covers)
  apply appendFacts (localFacts Profiles.Block450.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty450.covers)
  apply appendFacts (localFacts Profiles.Block451.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty451.covers)
  apply appendFacts (localFacts Profiles.Block452.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty452.covers)
  apply appendFacts (localFacts Profiles.Block453.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty453.covers)
  apply appendFacts (localFacts Profiles.Block454.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty454.covers)
  apply appendFacts (localFacts Profiles.Block455.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty455.covers)
  apply appendFacts (localFacts Profiles.Block456.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty456.covers)
  apply appendFacts (localFacts Profiles.Block457.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty457.covers)
  apply appendFacts (localFacts Profiles.Block458.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty458.covers)
  apply appendFacts (localFacts Profiles.Block459.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty459.covers)
  apply appendFacts (localFacts Profiles.Block460.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty460.covers)
  apply appendFacts (localFacts Profiles.Block461.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty461.covers)
  apply appendFacts (localFacts Profiles.Block462.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty462.covers)
  apply appendFacts (localFacts Profiles.Block463.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty463.covers)
  apply appendFacts (localFacts Profiles.Block464.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty464.covers)
  apply appendFacts (localFacts Profiles.Block465.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty465.covers)
  apply appendFacts (localFacts Profiles.Block466.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty466.covers)
  apply appendFacts (localFacts Profiles.Block467.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty467.covers)
  apply appendFacts (localFacts Profiles.Block468.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty468.covers)
  apply appendFacts (localFacts Profiles.Block469.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty469.covers)
  apply appendFacts (localFacts Profiles.Block470.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty470.covers)
  apply appendFacts (localFacts Profiles.Block471.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty471.covers)
  apply appendFacts (localFacts Profiles.Block472.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty472.covers)
  apply appendFacts (localFacts Profiles.Block473.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty473.covers)
  apply appendFacts (localFacts Profiles.Block474.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty474.covers)
  apply appendFacts (localFacts Profiles.Block475.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty475.covers)
  apply appendFacts (localFacts Profiles.Block476.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty476.covers)
  apply appendFacts (localFacts Profiles.Block477.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty477.covers)
  apply appendFacts (localFacts Profiles.Block478.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty478.covers)
  apply appendFacts (localFacts Profiles.Block479.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty479.covers)
  apply appendFacts (localFacts Profiles.Block480.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty480.covers)
  apply appendFacts (localFacts Profiles.Block481.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty481.covers)
  apply appendFacts (localFacts Profiles.Block482.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty482.covers)
  apply appendFacts (localFacts Profiles.Block483.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty483.covers)
  exact localFacts Profiles.Block484.accepted DiskCovering.N24.Lower.B16.FanRoutes.Empty484.covers
theorem keyed : rows.map (fun r=>(r.t,r.y))=keys Profiles.Family11.source.ears := by native_decide
theorem dispatch (t y : List ℕ) (lt : t.length = 7) (ly : y.length = 7)
    (st : t.sum + Profiles.Family11.source.ears = 16) (sy : y.sum = Profiles.Family11.source.ears)
    (hp : ∀ v ∈ t, 1 ≤ v) (hy : fits t y = true) :
    ∃ r, r.t = encode t ∧ r.y = encode y ∧ outcome Profiles.Family11.source r :=
  locate facts keyed t y lt ly st sy hp hy
end DiskCovering.N24.Lower.B16.FanRoutes.Directory11
