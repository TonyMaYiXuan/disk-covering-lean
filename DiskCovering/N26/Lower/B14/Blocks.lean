module

public import DiskCovering.N26.Lower.Residual.FanTopology
meta import DiskCovering.N26.Lower.Residual.FanTopology

-- N26 declarations ["DiskCovering.N26.Residual.B14.Block000","import DiskCovering.N26.Residual.FanTopology\n",1716]

@[expose] public section

section

namespace DiskCovering.N26.Lower.B14.Residual.Block000
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [3]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨273, r"00C1&0ssP$1@cBIBtsk+0]_&0y!ZeH:$h%Pf)9T6ETV_djWojx6fZpEsZqGjQl&a]?]Z8=vtq=1yLPQvUAuDS.&rnAjr-I[3HX5p=d8R9-e0;7cflW5,Zo@?Wd9$ab&DQW0oi3F02gNv08Y,fQ8%S*OIe=X7=5Sc9$vPyZ)PcZRuxLU&3j(VP#CRJtuhdMrF+mA(ip8Otu$48/6q5ZR2Z!?tvP]wqI_dCwivBBF6tlyPU?q@ZtlPUj@%L?uJX@T&hp:=;)KmS4)*W:F8c5Ro%IL,uNn]n67R&@D!aks+q^Mj]7ad4F-krn5CgK4euL,E3E#..4cXCv3))eDuK&=1[KHUOPE/,jYycL?/q8Ncz7:ABt?U&@-7ouUnE?DD0!K&4fG;pkTViAc0e1iZ00eG-z5ol_$HD*^Uon^aEVLm+01"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,3,14⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 32 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 32 code = true := by native_decide

theorem sound : ∃ p : FanPacket 32, Exact.Certificate.CompactStream.parse code (readFan 32) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block000
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block001","import DiskCovering.N26.Residual.FanTopology\n",2057]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block001
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨363, r"00C1&0ssQ*76t@bB19Y*0]_),NH@onvdSouIMYlpp+fV]I#j69)u~dQuUg?;n:H+0TeoV_@1m]DU@ZZlBMF4SQJBm^L.cS@g4&SC5Cr=]e.@sW[LhrL3#foMp#V;BC,WJOf4gx2K/OzK=(/^48~@AI4J[u+R1:^Zd(avcHK;Aq#u)dc=kniG)evk&Y763?%^W7(&0qi:)nEW!)qnt.,GBhy,Jk&,.)8swog9CcbZ?Upw+9O+3[7cFh(B)*UK^]&I[5NzZT&(x2-l10s,36(AM^5[jt-A+00&;(0J]N]3D[[aZo+2(b^W^du?K/GjM4xrX0QRBRe%ocFEht[t39JP=tIN%rt9b4qkM$T,fZYm&bx^7?qPJquOV#UX1V%;Lt!5k=^w-WZNMrZ(ch5P-@UiIcpw(.Bq#HB%6mQu/0E=*:OcTKDL;/&sXzid#Xtf3l:iCsm-g7jm-gVzSO7b@Z~-EdZ~.QKZ~-#8FgCw2=O%xleoE$u8%-&Owg3TI9dG~$LXYSGU&VC$=w&yZ+=(e=s@!p?02PefzyTIeX#fXVPpkkb=7St@AYxZM"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,6,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 39 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 39 code = true := by native_decide

theorem sound : ∃ p : FanPacket 39, Exact.Certificate.CompactStream.parse code (readFan 39) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block001
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block002","import DiskCovering.N26.Residual.FanTopology\n",2378]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block002
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 2, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨453, r"00C1&0ssTW7zPCdBUBt40]~P~bnyTM1J9m35+X!@p+aQI%N8nBWWj:vj,47ZI&k5$?XHEp4Gjea9UT/FEiEM@Jv_uwp4ml3H86nX-sh6ERnR~a2mwD-APxT:3Go8zuCDkXP(%Qq2tXU~0)EQMZ?J@nh$B$^XrTa4KneS60lys@J^L+;PWJ/:uWSGT%@mjgYX_A2c)l7/IGwv0s,-hSR]C)~=?=TTvyC.MTk+)S0nRjeaZQ)vzvKh39A=%f1V9I36o3G[(f^bPOaL3OFaVCj00O%e01WI?06VeN0S;Dhc3&k:Rt^2Fi[2RDA1z;w4k3?djgj)#HE[lBBNy/BAOpA#AOKySfC6=V01etK07q!FXm#w+dkpgyG;e8Nxvk#/,k8qZIo:_z*g$W/H^U)9PI60H&Cpw:chWh)bIDYpQ.Ys*bkWZ0GI9TXsQvn9]xhGz&&77Wj_diQ]2;.TYUpRm]5AYSRD]yAi*OLPsITIa.tEmc9BI9_Me3BD7=e/Sf)E40bOGuY0KKka0(J;/4cjLmS8JSroq~b=@8JHQ+bAFfVWfZ^ijn_A%18n^svryYsDLflq5#Kj$OE0SAP-sbfIHah0T*qo1f7n-5%x.6DSK/n/_xm3apV.iuZZ7=*8WqWfSpWn]v=_T00C=B%m53rdq4n2O1(e.:@:RvIcr?AQ@e4O0?AA802guqR5=4B%eB1W09cY"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,7,17⟩,⟨7,18,17⟩,⟨7,8,18⟩,⟨8,9,18⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 46 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 46 code = true := by native_decide

theorem sound : ∃ p : FanPacket 46, Exact.Certificate.CompactStream.parse code (readFan 46) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block002
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block003","import DiskCovering.N26.Residual.FanTopology\n",2389]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block003
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 0, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨453, r"00C1&0ssTW7X_3cBSRb+1?[7ucJ%,T1Ml9w5+X!@p+aQI%N8nBWWj:vuH70kI&k5$?XHEp4Gjea9UT/FEiEM@Jv_uwp4ml3se_g~s-(O-(0~*A!~wtQ6Y&D4U0vWnJ[e(b@.%S60)8NH*-zpd*2Dmx@.%R^1AZWo,CaWnQA7Zr@.%R=0)8N=0Z#4+om(ydpJvkNrV%/eHOoH=ejQ45lsGASMDG1M[h6,YR;R?HLyP$O=c?*gR@=XFcn^Uc.U),POp-OGId~^Aq!__ija&WT$A*w#VPJvT4QJjOc&UYL7BmaE4~?oej,XmoZwdk=Xx/)ZDuuJg$9~p%738cIuv-ZHo3%%lo;78,g^cW@nOS+O/CBsYTP8.kC[X:adm(I@vXOfps(LJiv/+z4@+=eE$L!ErVK^)=j)^T:VFmmNFHBAbGJ=Px:lV+!Ua2yGWSzlW]KdU8e+bEmGs=q9rTVYZuBtLxGcl)pukA~Ht@$&*daTT*l%*n/P(uC?*Ci=Ot]*LPqIXo3eioHIX,W?h*#npHW9yca8lSKldCL@4.H0p3)SlG-,C2)Zd/t[P(~]ZI)~bDzeRI;IQttE[6yjVIkG6@@idJcO%Y@fJFM?tSnsegZ7SR[mzS;OZsgox0/Tg2JzUrxbsZ9%1N(P;V@,mxgr.2o[t0H),;yi!HnARM@27_@V.FcPuoH!WUN,OTNH;_k+)jZSJIh1hs@[lcnf-Ry+9_zlC5x3B5.U:Wd9mBba+PVqFx[~A137S,tnJ5RlJ-l3-YP./Vyos3L37:M]f,:H]X?qJF0E2"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 47 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 47 code = true := by native_decide

theorem sound : ∃ p : FanPacket 47, Exact.Certificate.CompactStream.parse code (readFan 47) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block003
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block004","import DiskCovering.N26.Residual.FanTopology\n",2467]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block004
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨471, r"00C1&0ssTo7X_3cBtsk.1?]D1:+1joAVB-3GDL[xl@*e^xpKvdjF~WC:)EqL9XfF91=q?R6%7pqB?=0VH7zYAMLj(/-Z03Nga.#W-Q&wSKnVKk0B88]JV2_QtiA]W5db6X5C(h]Bg76rwX[sRx*!C7-sDRO26%!-#1lUd?l*S9AOwB&0MC+/c!JmBv)B*:@^yObhgta2y/UovgL,wCeVR_L2*d+/YkYl~AR8fwD*17~&EJp;$cJWIhjbJ#+H4d.6oXUGz1?3r&=42AG]e$~VUs0nQY/)%RRfUTwj[kJ11xm^bwi&wg86&wIP8=_m4hUHNgqpWj]LQQTrn8bRDC^nO3hq8U@Hed/3nZ~ZqHynWIgTD:^B!1cF^,#Xg%xy:)@teiqmL4Y(4DS=):f^#dvHzz:?/bk:;RBBQ)NGC8]L4CSD&Xow5&lXtl^gq]/tPth1n6te2!?=fkb(SAVVzo1=o8,?OKLGcHXFS=Ep=0ZUz(=hr=w(Nb^sxfaPRa#?^[P.O-VBPaN@-FihpvSc*Xqe^N)uuWv_%eT@dm@K2f*)?9RD@.URbA5(-Z1zhzrMmXpP&UczG+9;wkgme4[CF*6(PXfed1~mk.zc4FO@Q1UM~LFZm%5uRs:+Pqv68]!Pk8FG:a3w(jlyB_VC-3,:$6IYU7f&N-P+Q%c3D*[P%t]YnU5uw,(]2gDfbRW=9mP;Ew*bL%&8S;)*kz8KU]z2wDuE+#neN80[hnXnRtn&c=el9k-t2[v.nS+uhn[9vU,WKdkNyVk;j!!pnyet*#UeBP.)A+eF:W&iJDhHftXW$zSx$z078"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 48 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 48 code = true := by native_decide

theorem sound : ∃ p : FanPacket 48, Exact.Certificate.CompactStream.parse code (readFan 48) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block004
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block005","import DiskCovering.N26.Residual.FanTopology\n",2387]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block005
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 1, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨453, r"00C1&0ssTW83qLeBSRb-1?]C,w][#p1NZLT5+X!@p+aQI%N8nBWWj:vw(S_+I&k5$?XHEpm[nx(jKpFvOol=l%w]r~27=[AIsE5kWhRm!eMY0h[g9,!Rrr821OXl(N7idTKj*:#2Oo$71V9nu5%wDl@)H]#rV/0wKnVLy27Sij#1y]_t=wa51OXl(002^BbwOP/7~k2s4ayGvMkCQ*d=qM()3S_5QW+CxuA_Ms[24PFSRDM3&/&kae-@KZ6id[qJTX6!=ED3@Mz)H3JbnWqWGIiQx:TXUn_p0-n6gDxU;7(ft^LKYg4FOf%r=L+IL$=Si-)/LF4uAz.Te)=E-(!:U(w2Jl,yi&xaXU5:*q1JV_Wtb.C[E(W1Qy#&PB&EjzZTt?K/_GIu]*DL,suAKD#t7b^uLmO0So.tX:,Mp,z&P-JSJ(pK9JSUHho6q??;FnjQqZ8)tY.Po(RxI$vcTKo,[cU3zYk#@3?Rl7uvO[Ln3*@)MhMRxQn0lJl&lQB1A%M_B*^JtKTBFU82nxfg5,gCcISSMjn$*+tp$HCgTg9c8k8.f?#d$G_(%,G%a+.fuPV(S+K^ECw/:8D_KytTq,C+hL5b&RH-xY*h7xcG@nsGn1%W3O+*YI:KutHI*NXW!u;q)OMQ6H.Dh:%5EuP9kCnAjpf@Lsd5V2e4Ixz&SZj6zzaFpr:(~@UDKZHmn-CiH~PB0fJJ]ULcm-7h[H4-c7^ppg02f902X56Ed^N$i,3K=3#i[OL7BD_[))24-9M,CxLMwspT5.^lG~whOWxpB8Ilx"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 47 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 47 code = true := by native_decide

theorem sound : ∃ p : FanPacket 47, Exact.Certificate.CompactStream.parse code (readFan 47) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block005
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block006","import DiskCovering.N26.Residual.FanTopology\n",2688]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block006
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cG(sF31?]D1iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)puTOb03+@M27ELz#0tL.?iY5!AOwB&0MCw&c!9?@!jcdK!~l/NKpFDVKN_iY%_o#jL,7D,2m(AoN9AQt[YIv,okSoEhyfp+fHUc,9w5:9eda?~NBRH(?AdbcgSx_N[mj+XQY3_o:(y7Vzp&CH(.KsB-_mGHuCY=kR3*31.^T=-)v;qh)g$HGge3y8WAarbVo42R:DNCcveqOyCHK(TZPK#WvsWc#B_=%,R?GE%?VlWWLc75-]y#mEStJN/*(:@AHMCkL+9r4eDsIoT/(O7.TP3HJi0UKt[&Gg~!gt1YN1Yp8+g-Lj(sq[yt)c5:TV:*Q-&#Z.8Dfj[u[kFMus_P20a&fZ]25l-im*wK(qt9KiOkh4@d9Hu!A3q9hyK=kug$R0z0@lfvj$b(Is!f6imw%zTdcu$vbxpv*lJj$+vKx^vtpfXIN?JwZxpr?mck@pM2ubIM(y(0b69Zzzr4xpyeyMg?H]EwLgsoca@p1Y6WGd%O^WHday^3el8XkNVC-g^Sx)lN*9t5hY;Cp$i0(F8HyUh/Y,Vu^QZg3[mRhVRtQsm2N^Cl^HyW%U::hlM5HmJv7JBS2:;Nn3XO&kPHhV0HEMMFn8h[gI9~&%)ZHT:!Dvi@6gL*Bom9[=AK[PF:cq:KLoz?@tFi[MY*RPe./)TMI*!-%H+;2gH70&x3fe_/3hzM.@,Kv2gfg0qK*!gA7BY2p?=+th@Q(Bz*?CqF=y?@$TZAxMZ#y%l(Ii,u(@Sd-jFM?)*COuxFabv]aOV@=N6MdBS]4uSpQ(5R%p*?^!JA3%1Mm5X@215Y"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, Exact.Certificate.CompactStream.parse code (readFan 52) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block006
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block007","import DiskCovering.N26.Residual.FanTopology\n",2615]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block007
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 1, 2, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0]]d285RZwB10S,1?]D3AUFU8GDL[xl@*e^xpKvdjF~WCaM[m)#15S_L45h)MMFbDNk:OTO,oBjQBO_zRZ~+=yjNFMApy@u+vkfb5CT5h0B6BLJV2_QT^):0q5wzTAPo4ZM~EDL:*(PCBtQuJgaMx/Bk,[Ke6+Cu6h9CK(10Vv1b#L&&&tXmg9qXOKM)3ZfFr~i02eNR&JveUApeL5Krx$IcN(dFQNJP;Q4A8V9PiJt2e48N(hc!F)lbB*0kG2zQw-*!0#R+TVzE:V)C[@tYdiz,KOIoW3/0e%E6K7^vQ[fA4uE@LJovKKveynF4.N!aS5dQ9vse$t4!UY]YKODfv)K+*4zyA&#-vqjv^0~U4:5T).TbR~wA&9U4/aWS=~yR7wOkJ;4/foU0]?w#wcQUZ4.@8u3vhoOP5cvu@)H@mH%RFBAh^7(*Woh;nT4N+w$T:Y7RZ=P8FKb2]6P/#.$?^jMp_fVn9IAii;_9chGuWvW[[I1B0*bb*l1;CXH(S9SrS]QyJ%,ZrgjbB+hYrc].x_Ux~6VGJ^hr?KSsr4$73xjED+3!l:*&k$8$1cD+b#37(U,~,E%U45_T7@^1sl[=..7&1kN9,Jf&OYStNzOg:Ku_3dUR]d*p:*g5YSVL:D_g,dRCXps2/VVpR[:EtXhoSW@kEB^T,Db-4LsU]b~Pb1[;CbK=]Im:s#[ZDlubA;BJCO%8HtnGw+WPJCvD(_UjOigx[xcHVixl-GwDZp2gXMctlwqIgjMIux2W,*e;W,U2l437Zgv&bnc7p6@xAwDSqxpiJ;bY$0,2nO;m@ZtN2%;h[(UBX%FAPEs,Ocejw47oeD$u$zInn@2pIy3lvPOn1.m&()Yt7HGb"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block007
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block008","import DiskCovering.N26.Residual.FanTopology\n",2607]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block008
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 2, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU176t@bBtsh+1?@iuK.fqtWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b2ga-qOZ/NiyKnVM50iOi~=dBsBbqpW~hyfpUfHUHv9w2b^ucL$kkpLs@5C(jdkHW%^?3ucr8dyLX5CT6N0B6lj]H&:/Jv/_NN5lc2APDgW01Jnp*7?@V1pmYX:sNCKW]dIx[4G(CVD)1yqg]fCf].u]ZZtZ5hAoDWhL~=.Y9/SurS*!KilAT-WLj1/0Y8qQZ)ar!AWe:@lBj)2dQX.k1.jJMmauw2d358&4/t9snz(yjaiwToyXBg^p1?LIaH6%]UIm[WqR4Z=c&kcHe;@9urqFjDcF8Jr8MUU?s=QhjcH,kTLmjH%uHbg&cG74)Y)!7]@~:;qIC=6QZf];~ZvP32WKH~B!p%HuA,4QXZIdvAl/B@0JR!D8zsSo)GvI!,2KE*T&utlDS)JnX3Xt-fGI(ssw#=O_Xjr1XohuBM/[7r-!%#jpraiJ*47O=dnDO0=5mUu2w=YRj%0AsuVn1S.$2FOHF,!S/8YQ_G9QIRn$qFU!C^3FG)7ed~dBTsqKG?89QDrLeF;S2HweO.JO@O7EIMEZyR[?qArpagS/M::=(#chnt0_o#[r*_.kA+rIU7i#2x+K%f5ct.,71=DUtPYeeB,w1TS!EWQYVftQ;eVh8ZJKigGKH(nSIXNowpT=E[cdnRUTdtbS/Fs%Mi%V%e6F&YW_X,)dZ)AB/)THAo~Hq^E!*XNUIb^#6EqL(=QBFq?+56yHuDpupqcDn(a-C;VuC$L3q6F%y~x!aCQ%WC8~[QoA[g)/Pogndu]LhcHSWs~lQoaQ=sH6r&i62d8547"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block008
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block009","import DiskCovering.N26.Residual.FanTopology\n",2614]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block009
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU17X_3cBtsh,1?[4tK.x$vWQh;XDo~*?a?-H?88TqO-j;Cq*d01:1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b2ga-qO1O6.m5CnLEkG8gg=X*8n:KH&75CT5x0B6NT[^IeT9UMRiC&U4tAPDgUABBY?=v(:jr1*d]!~vcl2/N7Hm6bFgr,%U[@.%F#0UjX80JwAn$B+jA/kWmO0OClDI:^TrSNRa$5af+86%cO),U:nUgWJ@#lUO[7cxi]E4=d.x7CiA&--0/=ITRLM[$NZ2j-MP-!9qbllBj:Y+ByNp.@]%cTEUmkYBiW1cf7U3tA[_/Hks#n(DPUhup4Eh$t0!ctIuRH$Y[=&LIFRb&^t.wNn![0k4:QQVcpRCKhvI=y-j4%2Yq/L!/[$!@1q5k9t8B9B01~2]B%6rnT2;2$7Yw]E5C%SvL),qTqGfzCUX8Na7vsJOydVN4llbU+!Up7Qf8xz,zKiw*JUYJ)W:*~#l;$)6~k(4wKLj1ziia)r#NKO/[@bEG?^,p5$m:147zQ*)1~~ES1u[Z(&;t$Rv+%&Tezmu&7@&Z-Nx6(!Clj7r@*uP5Hc*diE+/SpG-aHo+IM#mB&VsjVNHsT*Ld4w^yE-bikb&*(h#G,W2In(!N?2Dnz?Ka#g2FO%Gy^R/)A8-Z~NvKE$=of$NgJEqY(i=Etj~V9y%#md!JLO_n#[l!WH9d~DMiOpsfSnc;QQ%H1?z(9$9&0goGWn(aBpO)LL1x)^rXyspzxriCCPg0S/7(SDkLX8Jm@RmYY3rvX.o5m=YBRz2y*1retrn1;b@cR?adl8@f:v./_pdZ9ZC[a6oUJPM.Zip:]:@6OrUU6wr(U@FYHJ@;RMl98cggGmQIvRB6X0Eo"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block009
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block010","import DiskCovering.N26.Residual.FanTopology\n",2540]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block010
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 2, 1, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨489, r"00C1&0ssT)83qLeBUBt40]~.~Jn-YqA^yx.6ediOv0^l4Oc*X)Y^*18kDeShK6vrd(9lp](a_**($Z2.)6,K=)YMc]Zk1J3R^pPUAVGRpz6b(,08i^!8~7+9-sw+^v=n1tKneY^1Ai41,Cacp(Zm3saDX=Q3H^l,e.dV9K^+WFmJkH^0YAdRZ^0@mh%Zq9x[F@ojsO5zldUvLzT#h_KaVFk4%jJj?~Qe;]~#VTJM?q=6;OhZf]1me&XnEf=m:l+X$M;w#ZV3SzYQ;r91N+Q00&~G09_fp0(Lrp4cO]]M[Wr1U6QZ:c3Qvz*/v9XX08Aon!o?udjJAm2YU]F=6Tj8hXR&2j!Swh/(HdAfA(OB03D]#0d^]U3EHiIH)?-5oAlrS4DDP[fBvHVwZDTjxXy^rv_$~/LwDhM@[Kg?YYQ6,0SB&L=@D:6tLEvCusxLX)6STgK!*Qyguk24E#~Km(#aXP3cD=lBqzz$h-]*ZCE.]pLToDr@#79q;ioq3N$tA15w-%LyCo*sCr9omHj/nzxTYtnCsdMXw4b^XxTh!7CvF[,2m#xt1OQIk5COXtKn3h]057*t0ItVL13P?r5be~EOR:~I9;4MvyM06f;3IuOverNt,&p[(ErbEy77zzJ*gzicX#k72qykRMkO/!VKq&4O0IRcH0,n!tw%3Kkzbnc$UMhbp1M$tkV6Gzaau/6(JmZp0fB+SlT7Ur,DQo_,0M)nv?3.-Yfq5sH(7aC77hnJtCB6UwC*BEe5VLI7"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,4,15⟩,⟨4,16,15⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,10,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 49 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 49 code = true := by native_decide

theorem sound : ∃ p : FanPacket 49, Exact.Certificate.CompactStream.parse code (readFan 49) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block010
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block011","import DiskCovering.N26.Residual.FanTopology\n",2684]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block011
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cG(sF31?]D1iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM-,ZKF?iY5?AOwB&0MCw&@*hZGN/SeaUx))fKoQ~yKN_iY%_o#jsi6R8KnVP,0iQiQ=ddBMokSoAhyfp+fHUc,9w5:9eda?~015yB?Ac/JW~g*4N&5v71tMTsW-M[j%c~6]4KjMxc)Bnv#A@8Y6+(LG0b=.S/&]r!)g@w)Aj0yoS+Z3nRwi;$-HLw!Tk@T:azLbWIbgpnvsWa5B%.D4z1@1^v)Cj7B;p_Ma+^Z+v]=z2CO-3pOW;FxwAv+zBnTg!mH=Qd?--yPL=+6.#QRmkUBYxtaeo*~w#!_8WzupNa;.8ogd1hz?Wt=TA*[eOH,s.9iLgLT+X1P,hYi:cmXEMWY%*gin4(4~xTfoDg2P4+QGz7o=xi*cFfFuT4VaLXEG%&Q;XJaU@gRVgEOk/6j;i8y[[-ysq@HrqSMR?uQrM,j.*=+UI$[VB(@7[S/CG-&r&$TudE6$j/CE4/@K^U0N7(1FC$SCgn+BoTE@?4kB?E9N$dK2M=Xh6,;i5(b*%DJ9Wx(vTE-QK9*zWD?F)lt7SC*:_RbiKBJJx:lewP_oYV4i9p4~/vc?4^^8ti2OUu]qKlU8didn[IfS1Ww:U0*9K&uxY4u-_))C&PLzo0Ya1):m/Uhg)k!+nv?7)=yj*qJB=60qDNLH[pzu1xjx];#0ggrhyd?Fr1K-edVfw&Vem*oF/GuLG#ZNwjM.~yv%8Z80AF(?nNgUKic&v!)#ND._r[ee&li.6P3OS]d^.([YDT&Q?NWJ9+!/FCSQgzze-G87]FexfYQ[^[g(l1078"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, Exact.Certificate.CompactStream.parse code (readFan 52) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block011
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block012","import DiskCovering.N26.Residual.FanTopology\n",2527]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block012
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [0, 2, 2, 1, 2, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨489, r"00C1&0ssT)76t@bBtsk-1pq[s]p^n+h:-*bP;.7B#fp@EFkrcIvqp=We^T[&/Z@sb4Fv[B9TgP~EhQx#JvB8gO+[gL/~Y!tSy?.p6Z%(I5C,?x6XFEVZEf&CpojrKcz[$H0G^*v@g7HDDky*xMF.0a08igv4fyEd#1kGM6p(,;AO!vv0N/*Od@i&I1@y[(s2~aP+yDiWr7^jlBb9!i]C./VRQiZjK129[[2etTT!$eCZm-qo6hfbt;#b!g4!jhD(h52rYsL2Po5M?pFu@X3=U[z1yj23?3tE4wYi]w:$5boZw~snYWKShfm4f@(W09)7AoA7/Tr9A9#EP5CuQhPB0@myb%GNyA?VkcOE/b?9t@#m(MUc5K.j!rc:?&BO+6$9/NH%u#o6~GAu(,c_)$i^By-lP03]lUHQ@a4d0B.Li@QQ5W&s.B*QiB+S&cYYbMfg.1l^Fw/7$9uy1yk[UkL09nQjutM8x&mj*8eptwJp0v+4&9a[Pph&#L[MJBh_O&sFQ+CcFClEOVOyoetzJW!!Df!H?A8)EEl$2GigncdE),u0ehy;Hk8:IWU=Ki2]:oc6#7sIN%JSCJ?AjR6&g;g/6[MX$FBM[)M:)4E1HkpUpT4K9Xfx!hzRM^bFTVyb!lUbTGs-HSh*@G)uv6:gH[2sF66IFUX;yo^H]STYrefKnq&W7*G6^G;-A9-X-Zy=G:/]uxh:M:r3e[;YAtfx=wZDGmCK;k?!:^rn(Z*2S)i,ig13#=f2xcc3dJ]ocgid]Ge@J,vg9g4GE*aWiLR&j9fCRv(j7%vZp5.,6%^YBjn&;Fk9^A_pq=osPeQGcu~?g.lSBo#W~=FE@tm]X0B4f"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 50 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 50 code = true := by native_decide

theorem sound : ∃ p : FanPacket 50, Exact.Certificate.CompactStream.parse code (readFan 50) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block012
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block013","import DiskCovering.N26.Residual.FanTopology\n",2690]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block013
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cG(sF21pq[siR_OdnVFH1si~o%xw)~i$-rXN+1b(2:FMF&;TPX6hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeRE!UK/af&Vtv2m*XSPu*QZ@?6=)eH0)Khyg!+fH&i#]uUH)l9C@.3E_^X2m*XTPvc[t[Kh7+6doWA=PH=81pZc3,/d,*+0-S+n1B/chy#9@3GoJp3+FN*Svhb3]$fUr7[W20M(2Ww3PfN@mzO%-G.azdrbnht5qA-c2a1?.gn%^79pc@9c.K?7L~@xei6,N!.f:1-6u_,bF!z$NTEt$yYD1IWqj@tQu0,jG2(X#vXPUtf1WFxZ:v!IJdF+xnNEZ7v-yviHqR^;7V.C_87#?EMZIMk[xYH;mP3pEq-U2u*o,DVjp1Xu]k-Hpb;BaUv;7Bx39E7*/!soK@/frh$l-kxp(BHq10?osEwg+N97^upZxoY5*xMfP?QYqm8V+t.WyM~llr3@rPQgbHm1G]NO8&UC&m6fP&s=sax;zJIWL(,Kt63XI_;~@95LNXNwDq[,F-+IF1M8=5/6#C.r=0Uj$O3kUFKStx5=S94=MD@wUhAr/#j(rmpBR7hBnx~R^3G@ush#J1nBWcM,IcU);8Xah30^pO-JhbSfqeg5+]yzBA-ZBS[(gZMRmY+Fl/QUb2t48Qd3jW&hQs%EmuS=&?]Pk^.Vezj=%=YlvD5EQ$XUfelG)&$((Cm*J5zlUpEz&jWMe6K2H@w&27ifaW$!o#gP2P8DS807RXe$U@j$Ie%H^RwVQ8r].ZeDljGzkT:,[yr%LtRt_bP1G.WpchA(]nhL@HruK/4CqLQkb~%ty/Defa+Bs*s7)bRt;bsnuasEh@[~Tc[_)rRe:59c_yJih578O!]L/^(yBwSP&yf:i=OiTRqNiM05iu"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,11,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 52 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 52 code = true := by native_decide

theorem sound : ∃ p : FanPacket 52, Exact.Certificate.CompactStream.parse code (readFan 52) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block013
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block014","import DiskCovering.N26.Residual.FanTopology\n",2529]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block014
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 2, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨489, r"00C1&0ssT)76t@bBUBt40]~P~Jn-YpA^yx.6ediOv0^l4Oc*X)Y^*18kDeShK6vrd(9lp](a_**($Z2.)6,K=)YMc]Zk1J3R^pPUAVGRpUjzX=fD[ss1AYn!+gm]hXkq^QiXaX6APMmUKXr8!.D,ZH5vYJSkboz^1pW2&,.FmjSW;0OXn+&/hy#9V0(;Pw0;q0Oa;17qFQ/2UCr1LzYFporzYq?e9]QwT0h#^G[4HgVD56e_l(-B^q#RhA1]adxTZWKtVa-n.Av10o*r^taVyFNCj,UV+I,mfZDu4ratN-.&umD$N,~pYMfCqM303q3]0GDR4H!q&R;1ut+d:;1IlIXG=(0z[xkzG5YcAG)/+HHUUYPJ9cs?9/8(^[cogV#m3L5/h;ehks(Hq50Ly0LoWui,hdCpmXj.n(;15xV5&Bb-iKQ&?3E4cSLF9N(KX&b@Z)MgC@oEaorAjkphZu.pw@Bqu?^LFr;,4(*VgLTprSa=&it;g:e/CU&]V5$U*P;Ub7GCMomX3VnEH,YJQUVq%qlhlM+~E,A?_C)NhJ2m#xt1OQIk5COXtKn3h]04ujp0M5rr0]bN,5$)8FL$XvrF5giAyLChX;3IuOverNt,&p[(ErbEy77zzJ*gzicX#k72qykRMkO/!VKq&4O0IRcH0,n!teD]UK]HG26-Q$%@Tl;GuYl$3f6Nr8,y$tH^00m^zpa4anTL1ypHEsY3LN~wwFOoh8LVD]mU4Q?rHTVDotIh(i5V$v!"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,7,17⟩,⟨7,18,17⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,10,19⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 49 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 49 code = true := by native_decide

theorem sound : ∃ p : FanPacket 49, Exact.Certificate.CompactStream.parse code (readFan 49) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block014
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block015","import DiskCovering.N26.Residual.FanTopology\n",2611]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block015
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU176t@bBtsh+2LLouK.ftvWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b22o68O5BynKfFt4r]k60Zb#y/oABY1#0B6Ju@.?JGeH0)F5CT7a0MExq=dPL03P;Z?AOwF40iTwZ=v)@ZsiFW!Xh0eH1b,@kpPrr^43ESCfPf;7pa3pD4uXfEBxzp^Z?#D?L$FF$5DEX_LkQ~.A+xL$tQ3QDgDfuF0;8~i:=:q=!-R/YCxEO_Y*hn)16_Rs0w1h(:~%v4Ln?a+AQSwR1&J0Ig^%5L*/q-nhqJqiB1c(kS*wT02NDm5@i.UQS;mVjhZgcLp%~fhS_cc12Y)l:&S_~$+HD7Fhh]]/XoT8rTCIm;2WNzj&7az;TJ8sChiQRvV1U~0;~aFc5[&HFXnv]umDl)AJ&[(enSk_-H&o~N./~S$B+g*bDG3x;B)k,5Z5ghNcdjo@O_?PiV6!Zal+4c2dBpcwZMJ7Evi8ZO8A?C0SY)&FWzWqG^NZw#d=^X9wq$%s6V/_oe%&pXYcexX%[V,FYkbyftkEwtJB&W*kBWOSp37rH)79hSeOu;U(Pbglv3_XH8Dyf&MVM;u$e2dor-;i_n/r%;Ifj+OuYERAR&rgUYd^^C7Fw*PSxJ=&:W4lRytUa!*(qZ46wp33E*04^va40jNJZIfvsq-t%73n%clGhI/C-g/%t%oAm7Vgoakk2PmUY&*5A)4+&vl,YDxWsuc,PA7p8GR?P^y9vIgds5mG*YD$~au@*gQN0eeoke=)K^*6ZYj.fw.7~B,@wTZ&5Sdh^.2Y=IS^WspP%Lo%j.d[4jVHBNT6yQH)jkHIe%hx%;AP]Sy-;a^JH@xT#nn04"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block015
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block016","import DiskCovering.N26.Residual.FanTopology\n",2607]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block016
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 1, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU17zPCdBtsk.1?]D1K.fYnWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b2ga.#u2mUOq5CnLEkG8gg=X*8n:KH&75CT5x0B6NT[^IeT9UMRiql5vU03,0Q27Hu_#:SEm(!:Cd]6HD.0FMw:[B@s!dU$]lpNIoKKoQ~$01J-mRtsgIA:R,V$OiOJdo=+B?7rIJ3L(kw=4-;1a#jjK8bRp+:1.0D&h]E%Dq,gC/Zt^;4%RAxI)Umb==ABlm3_&*su(+uZcT4w;@]hRtQktZz[LnsJ7umKt]e)HO@,BrS7xvrup1.SPSR-,:u0hVvKox08rX-Ec8fuPLF6~d]j~O*@M2hfVc]ZKQLR;1wyS~Rf#BLVj?dWP*1MtNq3e6:Zbm!fn@mR1]3OuVDEowd9]@EU+wn4GOsO*oTRX*qe%U5aqbI9&RuDa4h@/y?D9Pad0*^~~!z:nM8#0=GLvATH4X.sPhD$tjnDBQ8GlShFZIaEsl(61Wa4y3wid!jrP*zVRjxTh!ifc1Xmd$tPFO%OjZko$xl(4y#TH;h$j(aIWP#$yr2YY.:IxLZqdY5nB9_k5VzKb*MQ5ytp[imVlN?F;!Jsn-aC2kbiDzde@aS2=6wYb$~s:ytlcsk:79;4yoyC:;1zP:e.Z-f@Z%Qm&03-IWv:&.1JvdyEYm1?U0YRzq!+cW-HieWv.PmQ)]:pLM8FPCSU)6aFAy3LN:zwkM7,p@rM[!r2bqJI6NPnGs%0%x.j(D%FEA!Iy69eELu?Aij&CKaUy!%q$9Iiu8#hp;L2aWc=@V;4hPa6q2^.Gw[DeG#;J6BFEzAMBF*wdwdK8_y898.-iHCB#DJ"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block016
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block017","import DiskCovering.N26.Residual.FanTopology\n",2759]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block017
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [0, 2, 2, 1, 2, 1, 2, 1]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨543, r"00C1&0]]e]85RZwB10S,1?]D3Bsc&CQiTbVmn:MR$&&?P4VyG*c.IxJ#E+jmDjFIIN-*0!YFb)Kih6o#s+yXL%DTF$3fkJr[uYoM]tD]q0M8I2c!4+K!io;C!~l/NKpFATj_SEc*wR7(Sb!1u2m;M?N9AQp[Kh7+CVn6c-Q&X72:k5npG8DKw5WsuF#sd.5C(lUBg7d$wzW[zt];.]0szmhKmcO78I:*5xl:=IVWb#48id(N&zoVUVx_Au8+xm&p=(9qW2hPJ7zo@wAys3l.f.7-kv^+)(tb+8tQdCq;-lfT[(:?ht]TYct_F3on[W:Yup7%LgD.D&etRK:7%!Xu!j)*UXtW&88@/EyyV+?9X^=[_8]z9giKptetAT(!=3~QSRu-Q~yP=vf;klFYgEq?d%faow;1bue1lHTZ+u[xu/K#[vU0_W#]Fc:r@r4$l(K_6k4L.&=]Ol1kF*1W$@3u@Jq__l]!y@sPGPS(j-u+jh:fa+MGc@a;f$9duO5rm*GdZfcFpr(z-oMX+$3rjAGXJ:+feAhoHaeNynOy~4DBzY#mkOCw8J~gF]OWc~@Zt~x8KiXvmn82C,sHKJTbW_#mMLE=ZAWprWsn&Z7@zrtY:9G?=sJi;4PjB[6o&H2d8CEELlf~ZGiN;h,f2O3pxtezXp&Dnjml7ESYla,RmM%8P0m.YSYjj?*s6/l(YfXZqF[;)2GW%qGHhJtS^)_Sh5;TPZO+]$eCCCQg5;ce-6A+*UYWs5-H(5(T&;e.?[:_icv6Ex--#3qV(C0RKrB3_v_AkL-dP)NpcXD7GAl]+wDnO9/!ZAta9MbIm@D:a.P$W$6Q[XX2@X?Y#t%T5dW6r(M)F72E&//4i/N:#@z9Y,jQ%S!wY-auJwAeE@7gLABgGP[j$iut+J?cQA?a1$=ft!;m=ewqa6Qmf0("⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, Exact.Certificate.CompactStream.parse code (readFan 54) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block017
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block018","import DiskCovering.N26.Residual.FanTopology\n",2524]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block018
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [0, 2, 2, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨489, r"00C1&0ssT)7X_3cBtsk.1?]D1[^AJ&h:-*bP;.7B#fp@EFkrcIvqp=W][hd&/Z@sa4Fv[B9TgP~EhQx#JvB8gO+[gL/~Y!tSy?.pFZx$kAPn&WM~D,CwYR^lf*/Ha-sDQr1bBg[y1IrCQA7ZbC@owU0zUfsXU9hnEGXdsBtQuKgaMx/Bk]4Me6+Cu7(WmOpnxO9pa2$L%:?PrQ-oeozCO%C4Lg0yWp,Z:ugC[ULw;!DW^TMNHVPrCL4pr^FhaHpei_iO7;UK/qkmzhVx_Kk9,^cZ](EAmW2hdU9&7,Q:+=r(WU3zK9CG)YQypZiWvm-o95Q5A!DD5vX09Cj9yuF7/CNk5XRsaA9lu&*UkhilXtEu^9mVE=;,?*cX^x?29l,tdI_d5LYPKDz9slm:/eO#((_99oxmX^DkpLg$fy9yR)1KE7y%R1:$=do]54.mgp2-%RBQ1p^fH)HVCa3us+bGLhW@KUUeX%#=[)!%F%,!Lu,3O.#jQ.kK5;M;bQUX_Kfg5a/32dX?mW,$t]A=DWWwQ_xGwfB]m$1!cn#m%p%?6W]vfDM3dnN-q/D%fz:lF4.;4xv9wQ8Q_CyI+YqRTL^VeUQe*xRVHQ)N5FaxB[h2V.tnO@YXl!yAL&a[Dw/6.JqkP$~:Q4(okZI@#=NMf/#6yzG@PE3%uTs74[NhO$];vdKkTcD*BUYT-#(+bhq/Zbo&I8!fg;Y?H])Avl*CY[0k^vXPXZ]K46,@_ygd)2j94-Z@~~*/gV/(c&h#WGCntF&TUj:P!zZP:(;]&r&kyVLAG.I6@,b:upbQ8V[an&yh0$p)$S/GrVliK:Vw*ynYdg+PQ)w0$en:"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 50 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 50 code = true := by native_decide

theorem sound : ∃ p : FanPacket 50, Exact.Certificate.CompactStream.parse code (readFan 50) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block018
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block019","import DiskCovering.N26.Residual.FanTopology\n",2839]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block019
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 1, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD7X_3cG*TNG1?@ftnd1fpsi~o%xw)~i$-rXN+1b(2:FMF&[T6nj.C%hjj*5zgmXeZ/o^:ALrlO*ruBxi0wz9IWhPt_8ga-qy2jQ/-APDgSABBY+.fMoJG;0KZAOwCk0MC^^[B@rJYG]BFPly9PKoQ~yKRY?j(NPcrDj=)8KnVRU0iR7w?^h&lRZ##V9_ot8fFr~ie%94+va%oqli~o+5CnLG01UT=JOrdrqF8B=sgnoa?!H[h3s^ZW:Jujj$jq@WhS/(pDwDWJs[aMXJXtFfYZJ0IIrX^(YgucPtCI$.3Ih*Wg4wJS:/Qf]v*?BAMA@@.ER(Iz/n_+Q6Z$O?z9r,!by]r=ZIXF9F.H0T0=^&Tt[fZ;4bXkseA=04;vogX&]#&/YTGW7FA@HTh#]U?6Z:xx#W+^X-ahKzuak_rfoX$VxLc;rXd^Q+Le[R4+HT:2&cy_pd.Yu]HQ+dxtNO(!W0Q+O#C~~U8H0Dp+-nq89C~T%4RE)Gs?3R4vxtON6o!Fgak5#(EaFH;*-&%Oh1[,D84OK^Ci)jIeH(-?B&I3_BMIfp):^y5jHV;VGWy(C49k]d.uRDc$E%vnL~U[H.($OcWze(U0f_/;yr(n28EIH++HvgET/W/~4CQYTj@=xkcReO*lOV-g;FJjpX5~qlQHW.4:i^~IdeKpdQHZ?&?yZ!CD(I_qR%6A3m&i+c++6E1EHMeOeMUFBZ(TMSOAPj2R,g@yDfXL8TTE7xSz+g^*2^=)O~yk9BJBfv#*0.Pt-RexmATLF.LlLV@1.Q&nN&;4B0a9REp!Pg300-$iqWprzO)Hh5?~6^yY(+!OW8!1Q6/C%fyN,askTxg(j[^j@;ZB.7W+~pnNIYzc-a&xUM]=~ed/SeV-ut$?SSpgxD$Jn:)=xJCOPqRq)IyPo1OGyZ;d0F6zgFGI!f1mr-GHb,?D!7G5LUyE$N:B/vRV]/I(HC0EZ60"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, Exact.Certificate.CompactStream.parse code (readFan 55) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block019
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block020","import DiskCovering.N26.Residual.FanTopology\n",2847]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block020
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 2, 1, 2, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0]]fE85afxB10S,1?]D3CO7~EVx:wH7%p6~(W53zP8:FDeDUL@6Cj^z/%_b;X(/e?:8Yt]YAPw^:Z+/0Ybz=1YpbhkKy&@R]u/uD0FMwL@*hZGN/SeaNeBZz07v6v4Ebqdh#Y.(si6QzKnVP,0iQiQ?RuUf6%ha.KM)3efFr~dewLLm*47]d2jT$F5C(XIBg7d$*41!-vLFP0-sDRG1bBm&11,c5-(oLMwi-o*VXdTvo)#7/wkm.ffz&/XhO0I=Ryv]mq5q6@p![,!wo1Xt!MT2?x/_V,c3R/D-lOHcuj77dX0R9sABH:a)-VXeXR-mP9RR)YFkNV_/(HW;iE0AZF-.&Fn@.4$o(3-AZT72StAV&(%a2udIkvljyP;P9xL-8AOIFLF%fXNNqh[5Q;ta@Bz8FF#i_vkp18%+?K?^@E?ZJ@Iy=rB5VqG*10aUkG)=6z%d*WD)GR.I9?_oDPUO1VXOuZz1Ju=qOdmN0pjH)Me9RkaQk9:=?W;5;.Sd[a_qscQYnU*$QObyL&S!AJ;p@cxZMfS6CvGAdlRL$J9/5$8#VtHz1H8UqfwKwlRy^!B!YZ*#u@+5=3l,rGrHO#OGe)2%i:z&Hx#?zUMG%Z:8L]rTm/a3tl4RXmDTim%w?T[TEhtljChMIijzEVTaLFIgjxH2Aj&qSctP,=nP-fR-cQ@(ChmK[!E&OSNm?tsCo%nBr-o2(x6F;_Wma^5RP$FQBQfvqz@vqGKt#+eJgf%i$FnZbAo[1#i!MXOZctl+lP8ZTA1)r#t#,E+fvcw.Jl8W$DT;XG_hfN7sF%F#]Qi[IZ/(GES$o^-:AYwpS+;L-$%DcU*;p$6GV+ekG@GjhTbj*aa^tC&uLK%1G4Je%Ja3$gB?5Z![wyM*mX5!bO-l[HjlCvx%/.:*JI*i8HHn~0AaelWMd,0z@?UxIaNi1wZ,tI]67lb+y@Hzj5b1)6W"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, Exact.Certificate.CompactStream.parse code (readFan 55) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block020
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block021","import DiskCovering.N26.Residual.FanTopology\n",2614]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block021
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 2, 1, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU183qLeBtsk.1?]D1K.fYnWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b2ga.#u2mUOq5CnLEkG8gg=X*8n:KH&75CT5x0B6NTJV4]^Uq/W6A?/C.APo5@ABBY?=v(:jrTBm^!~vcl2/N7Pm6bFgr,%U[@.%F#0UjX90J!u7aVqoxd*T7Y0NKO/1yPOp@WX!&L?-9KHzuyZ:cL1pNImhGw&n[MTEk2?OgHD[Tf3UYM#WGzP&enhlwohj]B/VJG7MWd32w.$$yhf^G#Lgusrt)U%Um]eIK~(b[Krxa&0si8Hg,FL:K4yn&tx+mHGDQ/?Y77Q7J~w5&]0(@qpdcBHp9qp%5~4_DXmt+R^Cqg$$qmfy)AbGcSFuL/=MJ5Ik(3]]t0bUC(DxNWY:cHS,p[f@;e*ZJ^O@Nu#Mo8TO[fmWpr&lFn6pJR=yR/8CtxREdp.4:%nGk*@*PJ%c0QlC2h85WU]oNW_PM2*0)JzlFC6nt#=(l8R3=BmdtIs;FGf+:F$/yn$EUT+7ZWM#:X^4Ybh-jz-dU$7mj-Bdoa2#g39N.7rJ]ri#FD!f+r[AN0N&:i#n7(siT*?2a/mMn/ml6jLz4:HNKlIR#&//5L&w:UmC2VtlJd8oBsC,yp[E:+2]/@ff]VJd~34Jvax;o4PJR]d91S2vX~)lB!/8.vs,25%(Kbj$+:d2.87G*m%-,_Hhax/&vlkBmLK5z629eip8F](XM)a!gqub7E9_S#ko:@PZQytbE#f9Nkr?dQWPb1m*pMD#rg]mO:PE?6nA-q6xJyT]1)kz#d.l!wCPjB]gW?f=!WYpQpJHK!359zZDx#[:j&1rz=jI9s42dO"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block021
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block022","import DiskCovering.N26.Residual.FanTopology\n",2682]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block022
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 1, 0, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7zPCdG(sC11pq[siR_OdnVFH1si~o%xw)~i$-rXN+1b(2:FMF&;TPX6hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeRE!UK/aP+vCIfD[vu1AZD9=dBraeH0)Ghyg!+fH&i#]uUH)l9C@.(n0]/fD[!G1Ai+h=dW3H6rLar(10hz1pan(,/3ZzT2sORh/3FNhy#9#3GoJ_3+FN*]9NDw]$fqLoVnz6KpVkCf][.xUHk=jqfZSY8f2#1Zuw%K2E0@ssuQgm@sG6=eDTyKs!p@Im6h=1:&aA~u[*iIu#MM_;/50j.h:XJfPJ1;Jk[mY6TUX!^IvA=?Vlb(Os$RN]9Wg/(PWosDN3dT(ifu9O[/.^-#aV5pkA9~R:[PgMJwRFq.XFs+$NBwB=9OOVe7h0bec:edJe1EH;r^G-%E?gRovI_58uc(a6rYB17XA6,%5;!hj2/p(x!mGIMNW??A~KX!Ad1WrUsaSF,jaX#obDK+Kus($Z:UW7~EE+b*VUaLs3yzySEgYe3~ieLSM0$p^?CJ6uLg!P?9nIzgHZ(e7Z^am;TW+5Xr^jcuk~5X+OXCFv]KYTyyCH//]Y~Ml]=$o)hT]8g~cQJf24,q2orGQKYB-D:9vU*K$*)Q/_w]&L=9)Z+O$ARitsHsqMXTm2%ahRim~MZ6MNl-oP.9)#!w_XRxyzZ[YN2HJWYgQIU,o$9J8Ym6~D5o&/DGq#=02bK9q9:G%xb8#,Qg,1lkYX^E.@UYA~%,gjwD/%_]sDOsHN@eJ@][Xh_IApsYqmqh^U0&L$sqek~lXQcvPOr-Ybn~[H2/#FwK3CyaxLn&GFs?1L9d=7wxEOsiO+?VNAD%&@giPh(W]2ofCdMcyh%4nT_bL*k(K*z$UpGu)RDv6o21QN[CTQno-0wZ"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block022
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block023","import DiskCovering.N26.Residual.FanTopology\n",2844]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block023
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD7X_3cG*TQI1pq=*nd1Njsi~o%xw)~i$-rXN+1b(2:FMF&[T6nj.C%hjj*5zgmXeZ/o^:ALrlO*ruBxi0wz9IWhPt_8!UK/yf$,PY2m*XSPvK!l]A?+X3;3j2cz[#/0G^*v[B@rJYG]BHCx[/nAPMmVKb=UC/%^PRl=Ne8AO!xF0N.vjd@igAYgGsW-s8(UAPxHJKee=7;5v0Za(I9=A?=Kd00EZq*F^/A4O_$HQzJ2M9]&AteZ?3YLPYd2Hx)M:+-vF3B6Zjymicm3$ykeRGm5W0iFYkxwaB[9mJu[DV]/y[V2Lqz)p5.uS3QC$Nfd;V,=M%RbXg/Fj53US43*JnO[.HHue9NprCm12TO$HNDzKk*;bUFQ!ap-six#(CU3W-,BOcUXNCkFX*;5aWFtp,rinndzx5)qa!nVWRX;I?EK=RhUON/Gmdkq9V7$![,H@T-rm[*HE!CT-PDL9A+I4a:5qt%X1Z.CA(.Q[rf,Q3vdHwrkSjx;e^JpCoUCu6gjY~;qGz[.BtI/2fr9EN/jA2GT6qE(VZ-~^[NX0LQB@geBwyt0^xrdek#$[V(M+@M-vV(9Rpx7~S6.1vbi!*X^;r441Avrb[JFt)=(i;ZCO;9:;646@3Zd&m_gx0MD=n2Z2a&G:BeZ#qoBF(O8y5K!EyEcF-ij3%wY.aoA.Yn;@CvpsjHB!z]dKIvJWtjpW1ooGvQrnFdNY%woLwfF~G!fuurn=m*7LkrH96Khqb($gBko5$y?m?#&Qb,2nsXA;N=nZ:$X+OIJ5n1M$s]E-npms[v[0%i#bYQj5R,P(aMK$I?Y35de$;[xt)Q6dJMB7)Yoq+O@yl!*Kc:TT&Q&KBB4wIX0]?mxVZKVf-4+tA13r8)a:(2EJ)Ps-Wwm$?:;3VW%4F&n4uY+K~V,$gwPDe4FDs^kktc/zFtze-y(Q@fbpSe:Q(q3[n=cqHJd/L%&5KJ%N:04"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, Exact.Certificate.CompactStream.parse code (readFan 55) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block023
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block024","import DiskCovering.N26.Residual.FanTopology\n",2840]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block024
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 2, 1, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD7X_3cG*TNG1?@iend1fpsi~o%xw)~i$-rXN+1b(2:FMF&[T6nj.C%hjj*5zgmXeZ/o^:ALrlO*ruBxi0wz9IWhPt_8ga-qyqM=&?03,0Q27GjJ#0sAfG;0KJAOwCk0MC^^[B@rJYG]BFPly9PKoQ~yKRY?j(NPcrDj=)8KnVRU0iR7w?^h&lRZ##V9_ot8fFr~ie%94+va%oqli~o+5CnLG00vu$&qj&pj@fqaRLSy-arfnH2W(XdbqPyJX.sF5x,4_[l_U/+]$%1TGpv.~wTbd/tvtu.W9+rb)ya~qJ*5b24(!$m@6b[m]pT/jC2aOd7D;yn]1D%*3H/s]W@?;p@ANGuHpv@L]8_C=7cExER^!)[ch%GFU+s4ZcS(PKUIkXI+AWt!mx%!ACi%&23H[T-;5LO!bnUmu*U89Dy?7v#fbG,~G!eg:mF9%J5W;[m%f$sTd:7^GH7%8k7qyB[-U?joh?!u#*.)]$=lnKP.#AOS:K%CKz7%t)IG?C_.QCpLFD0CJ&M*U.YHkg_Es]ebLl_OAgvB++3&KMnN=E$jW^FOP,7Z-7.0*[ikc,FOl,^oR.uQ*cj6t0eRAu8axo0u9.^J$@9ac9q[Es1apu]H:o1s%;]b!)ZpvF0,]so2drRSu_q]g6K%d)leE%KzxsLl~coOFL=;[WvRsKhzY$UOb;P3Ww~ti.3[7e)2,dvmPBu*40*OJzOih3T,$u+K)i&I#XiooTehw8Y7T[UL&-xpcJ1xXGdfbxq_I$7-C5xX7R_Cfp+Ri(OZkuJZ,?V2^kQZ=s$Swa@HOCBwcYi&nc(de9_!Bp6Elg?4b=CD_xRsE^w^Lz%c-INK/?X%gm!u=S4/485rm/3~2@Pm86x!w?fM:n?1^yBPI:Q@T$O@YF4gXbZtlUnV;W$4$oClrC%Nk,e1Y@*20-PQDtRhZq~@Y%j$/znK4?lc](A0!ohHOC_x80o*"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, Exact.Certificate.CompactStream.parse code (readFan 55) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block024
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block025","import DiskCovering.N26.Residual.FanTopology\n",2684]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block025
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 1, 0, 2, 2, 1, 2, 1]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC02LLo-iR%XinVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeRE2o68aL44a/07u.j4EShbeSHidu!sR4@.%F-13W.4#15Z[G-n^-AOwCk0MC+/=dStBl[J3#hyfp!fHUT%es*,wo_M5C2jT$FAPDgWAEl*4:8XeT]K$YahJXOR#G2:^WsQ#f/D^dpNS~7[0s%k4ks*UTH$b(9O=?5*nI@gxMBnv@]feP1p)u)N*+k[z#g3?hsVLJvP&oaP??&nAu@^vcgaUt,at6nva]+5DOEq$Sf;/v+U@NU#TRnnVl2^-nE)J@bOGT1lqIe6-L57P([%R*8vU2XWYxwI-[&F[X!g5lARr5.#J6*zZ(sEuHcOpAon[P2+-&Jr/nN/HQPxIn$.Smb*Ls)y))/zjKxc0$@2]N[)G&((/UBlfbdt_LO8KNWPBs#AJap9vm)Mn==qYvo4D7S]p@t_qPF;,Z5GZ^LvmKiK#EJ[v6a&-dG:wK18wmi/BA.2&neTrK/TN?D^!&[?KGsQKDn#Gvc6eyYF[;yVF&txr7R&MLD*SODRPh]OjIk:9$(s.~ylvv-.cpNZ1abFrNB]pjkEWu-j*6S=cjW#GcL0AN.U%M;.l~yc:Ldid;R8Ngomb)C5kEMMVnuE..a.0d*#[lTQQPXC!bF#*-#ck?sJ.am6?IK/XvXo7jzL$CJzING(thS@(xihwVUW/;q)?/]]k/]F.:qYi2@99/QZtxqWubuWVfi_dgD0/szyVF3QpiUVDwAXj?IJb#U]ETWHDfUuSL~2X(7f-Zq;?2)K6v]YevDHa;p=ZDUp9L~QDUo*jdr9m0HBacrzp^O:3ThjTrK5)b-LH6fPxz,(E124RCBYkV"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,17,16⟩,⟨2,3,17⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block025
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block026","import DiskCovering.N26.Residual.FanTopology\n",2680]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block026
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 1, 2, 1, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cG(sC01?@ftiR%CcnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga-qapuTOb08j3&8~A8q5Gs5;qJ#lI08j6)8~Etr3ko.uk]^?CgaN-jPw_y&[DtPROng8agaJPgPx7*+[RU:SI(R=EAO!zA0l(7H=djtaYJ5N&L-*h#00R5w*xqS$l9%Qr3MAk-*R3_8BQ?:^8brnQqP;]iXcih^DrB/K=&@%_1J)]pI)v&P-vZgikTyD[N~GfX#)m1??0rFETEw[fx(gDv=%CEeYUIV-;y%Pudv.FCdj$To*01](pcZ:1izK~lyxil~RMv^[n;%f4(YZ,hN*0=Bt7OjX&NHJnLzb(AyM)eW&VJUG-_*N5%cRbw&H~!=wD!xy/fumTY#xiBd%C~K(s&=tw!yY;V~C&pG,NCiJ9L/NCMXLOwSME.#P_%1hK%kviBjy:0I0W7Y&K#ZnCP.BW~1vBgWYB?lFO9PRjuvfiucK5q@VQT9udjg:R6;*.*]cgWGWrl%6sLpb6AKHUO*yz*I$Iz,!+%di@cAtrOL,W$vuf&i#pE&qch.:.f6-dWu=q-BD(m^Tqv/yu^2Cx=GyBPY@!:E*n#5iK!,jwc3P~dtVjx%:#kmEPmNY]yElf7b.-PRGv!?7uFSIq[BGW&*Rxq:*.u#A9_S1IZ24JY;Xt5]0~(Hb^2_rvD]N#SS8uy@#$J1=rPgcdHkSMER4vZyp8FB(m2U+n7Sqvv?uEu4B=[#AgL3pxdT0~l37i3.Y@)!rUGXuV$fl_fo*7%$04[rLvwaM9?)aZir$_zuucGJJEMIb+ehhtvDVKz[5eHHE7gy+~pR*W%3Sqz8g&+TaJGK2O2l%E%%a][PCC#O9"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block026
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block027","import DiskCovering.N26.Residual.FanTopology\n",2678]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block027
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 0, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)puTOb03+@M27ELz#0tL.?iY5!AOwB&0MCw&@*hZG8yJ8QpNIoLKpEl)KPxIo%S#XfOYs0@2m(AoN9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.ayQlyK%t?86#Q8n1;d%ju6p4:*Y&$qC8tgQQG^5/ybUR@JrL0uRRSDz).3tN/JM47]bxGn?-y?2GV/R;Pm5Ft~T9.sRp)9qDwaIE@ir6cxiR](M)(PA#,+hQItSt5k@DPPwa79h5tSuHv7KvN?e2A(oYpphkHp$7&v3_ic[E6FoR^%_Jt;p*+SnYQScS)]Bt~L!VKkb)Emx,.)t)]x^6~E7ke~^b?LC#8_yBR;60l961*d)d4F:@p%75292XSPg9QJkD=S&&fh;H(F3,9_t2%.]WS4X4-@Rx2=A%tnA3Z$-I*SBgs!C6#tJscAOf1KlNvmdrqZc]PFJ?zqAQ.+ELUm.m&S-5:6#39Od_J?a7l,^u^Zj(al/kAs(^5A)+a=Se$XXM&^ER2uQoc@@0JS+CJJEOo9l;3CDx*ouS*-:EsH@Zn/gtW%[Sr^TX]do5OERw5_jfcVdq@m-aRU7d~u%ed3ck8,Zdvc;DkguY*9vvab.vc.8@%SdJNTJu^F;XvH2elzEJL=svO@gKUTwWH?3NN$%]cUX_Y]!3QAUEX[@MfOx7G+64d1ZUFw(LkM:jND?Nj2hEG/^GDOG.6D(*Ajjv!_2M*nNHx[b81E(qt?WlSL$PxVx7v.-qkG*.$;Q=FW^;EB]pTNyuDg~cN6+4pV?IK3S)1T6sDg4P?bD+zv7s=+[~86E/Pk/01"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block027
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block028","import DiskCovering.N26.Residual.FanTopology\n",2764]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block028
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 1, 1, 2, 1, 2, 2, 1]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨543, r"00C1&0ssV[7X_3cG(sF21pq[sk;jBlp[n;Xv9YPC!NIw;(b37t-o-fY=$u:D;UDKUiiU/Ql8%mwnwFN5qMn^bs,~u*vaYVGg0]A=LIaQ5(9l-[fD[xE1AZzf-bBDx/-8oR93Tz&0Y8n6H]@&.5I%T,Qo-bAfD[#y1Ab~~/Vwg@:EZxSo*)hRfG5Ni]+5*xrlueSk:UW~2m*XTPwQ(][s(5UM.O5%6L0@wq(.69LZjv2w_z1%WOa8pH(j0=c&U,sN1tSjf%W33j,emLT4OL5%bq%.Dv;UzQ/P+k4dkpwu?S44%phl$9$Mspl0Xtk;%#Q./CDMMPrE%Tj(O*:p2,u&T+q$8L0*d@EfIat8MsJ#y6Ln.womwgnw:4@x2o9?gpBea08E~%dhQYBM,plXY8C6cvgsURajLer-oi%]ZxP2K5zSb8]q4R,[5T*R*/-+5jjjk2xL_JjfwdUQy1;=8@qb(4[A~x5IAW~snoGJ/-iV/PO8NqpTCljOPWn/BT9v.5f@4gVmBYf+UG_4TX,nB3Hzr(C+-V97X)f;w6vN&U+-Zr=/)2Uj!(m/B,V*3$Y1d)DRPbDLT$5/3X=P-9Gd,R&qmq3l&!,!^sGAmYSzj6SXweI!BX]n(HN2;PXw#(1E(N1J:ZdI@/BGr*/(W*UJ[X,r?HrjDiSDcxobBgU.yM%;n6M)SrPa+^&t8t#meyQ@0ukq4IqcB!nj:]Y.:)6xDf6:K,4:QEu:Loq,%E69(Y3qOTbMlU2SwT%yF%omS~;8r+TNFFH^YXv(:_4;9$i/Im+7%z7x$t*pLI^o&;L#4Uj.nD;dd::M2H=R]GXlGE!RYgM2nJbk,L%W&(o1r/QAilhFHPcyoX258kL.&;Yk9Zxs/Y&ub/Ys-lIa%laD1-o]Fe~m3Lnlq8xg;qm$v3r@!nP#ZxbYt,1xzvGX6wgaf=m0B4o"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, Exact.Certificate.CompactStream.parse code (readFan 54) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block028
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block029","import DiskCovering.N26.Residual.FanTopology\n",2761]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block029
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 0, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨543, r"00C1&0ssV[7zPCdG(sC11?[4tk;jTrp[n;Xv9YPC!NIw;(b37t-o-fY=$u:D;UDKUiiU/Ql8%mwnwFN5qMn^bs,~u*vaYVGg0]A=ga-qm2jH%*APDgSAANlk.D,ZH6mWnuAOwCE0MEw8c!AU651$YQuz(_P1b$Xj&zhPb+0#M*cz@Z4hyy,)5#kEZOG/19QxF0@VE^],2:oqppH)-q2Is?9A^MFy,~bFqOy4LXIYr:4!$@D6E7=zy@7]ek6*66H[uNf:1pX;7L4!XCUmiMybxE64&8rZ+LU_5ZRwhB/e.M!vQRS:nT%E9ZNI7fE/bE[bf;R4,?7l@QUV8+kNlTBrq^;0idMuLQC-u-h!JhP5:9kM0nNl^ufuqxGs=X2kQ4VBBWsg.DyM(m7!gUrN;:%/(E^W=ye6n790QO!cyiEctEI$;PGuwQc[88.NL;7FNOl_AuxL[?/fvvJOny]YkKe%N@DN^KJv6hzZ,:bS*-,wUIQqkl5l_B#+ySkJ_wH$=MX9cR@e7NmM[%*9iMw~#devUab!c8?ENT0GJvzqUd.CjVfMU[H.d4lnm=RvqfN]ztY-UeRk.eNqrNa6@!2cYqrIVaJ~?q[q=KElpfE5:~ujW-XeUKwka:&lHPjV=KSO9Au7u-r&ssnY=S*)4lHxvwg8YPA25:_,Cn)h]_.DzvR5YZ5~5XfA5:dh^tWTH[rxbT2yedo)FgYN2s%eeR1iJ2YB53QMYA9$gmcmg#4a+[j(akDhkvMcP1)knp9)oLSR$[dy=rNK5gaC=$&0?_kLbOH*_%NoMrF:7Yb:67u=od)+#yuUZ80B!DRBlnCysuDT=LB*HT5[W25@I5[zf/2cttmRfB.hLq!:5DukNI~7x/Wnr1)V%r4n8:7Khk0n*K8DofwH^+#HwA_VpQ]h!Hrc+0IL~G]HKn6b*!2V;jx6_mWCd!^j"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, Exact.Certificate.CompactStream.parse code (readFan 54) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block029
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block030","import DiskCovering.N26.Residual.FanTopology\n",2762]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block030
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 1, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨543, r"00C1&0ssV[7X_3cG(sC02LLo-k;RKqp[n;Xv9YPC!NIw;(b37t-o-fY=$u:D:yi2SiiU/Ql8%mwnwFN5qMn^bs,~u*vaYVGg0]A=2o68mAHiK+fFr~Ref9KE!onZ~2jT$FAPn&XAB~M1.fMoJ[S?e]2m(AnN9AQp[Kh7+oirc_hyfp+fHUW(JV9CbX-BCQVgN@!APo9yAFZuS:Z*tVx%hxHhypx801QvaK)(M@cGxKsX%h&J[UZYj%UEfWsgqd+pg.=1R3vkm@fD0uf3egj)g?J(][XX^7P3@&RwezAc0jMPpt9B[*C&g&%j1Kx#j]r=SS8WcJF3?SJ+s&)*(Dzqvh#bhfV5d9S^^96(;U74E411t+a?sL)23mxe6;F8TqPk%vR@8E6SdqW,6sk.ngWxx;Y3PeUM7O/hyxF]+P2-%,zJUDod3(VO7LGM-DdM#1dC1~6T2J3J;FX$u*sH#VraIVaX4&J8+4e0MkQN?yaB@,jC.(Ibs1EaDO4-kkNM)Wz7_Gt%y]Q,i@tf_%f%(1lFW][1D%m$]qT~+%VwP~21$@d+I(fR64:Q:-4A2E7(8/WNv!%HU3?J)r+*o&B/&h?7UMkc-+K^t.2]J,k9+=S#eU00.wc8Rjg:vVcPryX.)+0-VuNT/VDj=*+?Ml)vJkK(JzQC-T.Wprv2NiUe.6ITyw%x:;12~:8IhiPkDYc;%O%G3GKCkO%h6;:vdm%a1_Q&tHE6cTw#8@yLjWIi4fD3gU1EFxPdS;OS9)%,msqm&]GnOyKrJ[ex7gUHt/_Q8.UW@!ngpR&H007/axYZ?)[20&pDo~rm!j1~*F/qei@*_ltPkr%enmM*DWhwLHoBPet6!mw]YrgHQ-OR51j2]x0l#w_]1od!r*biUY5)7/G/D_k[zg6!PFviQA[744*8faw]8J;Pm??t[1E=dp5B%K00Aye"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, Exact.Certificate.CompactStream.parse code (readFan 54) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block030
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block031","import DiskCovering.N26.Residual.FanTopology\n",2836]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block031
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD7X_3cBvTt10]_&0OydRx#Y&VYFkHD_qee[aoH%UR[Qyh./0QPxqN1U/q=.&xrlzH(sHmr:s-a4_tgNf6uCA=EAUS!V3k[jIAPDgSABBY+.fMoJG;0KZAOwCk0MC^^[B@rJYG]BF3Wx(f2m(AoN9Six[YIv,1qvVxOdtsH0UxEMGwP~]wzW[zt];.]!T[?%5&K(JKFY]^LCS~&-s?pfSO5lBhb~;7XNkCJaZ;TS8[!%wbvojx$51&fd^(P)eoKz1B~bRn@yTQr1pZ3F3)W_^!tPqZwZlDKGcFR[A,SuDSPfJS;w65s2WPMwU7pAQc8eeY+ARPAX^w.hrq_:St6%^Lt?fvhxBwm6/m3XnpaNa4019=;04:[uN)GM3+k8D?c$O#i03Evc0[1fgI?m#zF)FWEk4/xfoqfd.d*V;g/O_.n,@f^FammV,loZ[vO3m++.D-I9nBA~l$?G!7=1vd:pLrGy;5g9l$!94KKj]wZj]D(fl0!CUVeHtqj4zCa2=JXi[SPCMAiR:9Wix1Rjw+LR:3GU#F@pO;CKlz(uaw4DjNW5FsO^3/xo0x_$[S6.yISU)%5yGdJ@(s$$XA+!JqA)edLRuyTep/4?qG%jv]4M)1G&-:0G,MZ2JH11FKDR1yPZY/+AA-u(?,HSI;MpR*kB0v!vI6H7y=0/z!vUy0LN*x1?ZQ^JKZfX&ed?%cUz1Bx;Erns[CJgcbEj7yuc&vfB]c+00kYc02Oy;0A1Z?0f%d%1?u#!8h2@SZQCgTuWh6NpW2WC#PFz*l!dtbrRV4-FH$-:BccphKm&vJsGqo:t@1932)O@N06ORZ00B#^y#NNUulN8U.Z/O:=IU_poF$GkgKUBq0("⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,8,18⟩,⟨8,19,18⟩,⟨8,9,19⟩,⟨9,20,19⟩,⟨9,10,20⟩,⟨10,21,20⟩,⟨10,11,21⟩,⟨11,12,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 55 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 55 code = true := by native_decide

theorem sound : ∃ p : FanPacket 55, Exact.Certificate.CompactStream.parse code (readFan 55) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block031
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block032","import DiskCovering.N26.Residual.FanTopology\n",2910]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block032
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 1, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bG(sC01?@f,q3Zwzv9YPC!NIw;(b37t-o-fY=$u:Df[a+?:!F5*l8%mwnwFN5qMn^bs,~u*vaYVGy0*5mioU+Oga.$J58^+_APDgSAB~M9?0J5lVfcVE!~vcl2/N0;ot,owr,%U[=PISt1b&v3&!VCr+SEb,n1B)b2m;NvN9_D:[l@M-Fn%Bm-Q&X72:tEqpJik~xU7T$u:d3Z5C(m.Bg7s*(EJF1*&cuZ#ZZ^ims1ep4x,0U$5fabo9AmD!XC*~$ylAjnQnD=6/KU+%UqYinR9SfH~!6B&0w45o1/oByE=Nc&t#l:oPtdv)=IRU(P*4VojDD5@@ot%([/W[mED-7mfqED)o@-3nBV-x:k8L!*L0n3oxg%ouAbR+*;5=3mcNOrSSs6i+kBPLm+qhTz5d-N,9a188fskrPp-oV,$NQj8sv^DL9)d^j_!;SI5KaWc0VXyI%GZ&rH)LwlM.~U3ggXWDqJMQN,.L5Y7a*q&a2_@Tqw?2F)[=UmS)~dQ][rAY^NCL*Xj#/ue@33SuB+bVZ^mMgU?(fmRmE460=RxXUCdb.t;13%uPB/XyN9X[ORb*vfQUmW,r]PS*Ninu~rN#txwtKeCM$;SmHt-9?Jh3UrH/V7AqD^#g/QGyFE50HYU3#lI2T9Z:2UQs~]w2lpxolgX:j]s:JK93kC?vKWMJSuEZN)oyKozy:+g]vcxlE3%ONkS=yET*._o8wW;-iT/d&wt+Pq&A7$!V(S5D4S6M[(?$[TUhF,g=wbo*-F4tKrb1Pl-z4ju_D,1Vlzpu6Su7NYCncJe*77N)xcc4vlMh.n)NX2ZTc%ns!L_X%_J~4Nq;4(3WC9z#esrvTPekl]5$.+A-Z&z)!t./cH$gBgVO_@sWBlIcy)W(3Y8^aQt@-k,:wfmIG=MAeRjS/)Go#EffU*ASN[zey*r]0BYKJiQN-(w+y]_k+cQ@R5a#W9!ubDx5aei_2X+]O/1E?7F-01"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block032
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block033","import DiskCovering.N26.Residual.FanTopology\n",2905]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block033
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 1, 1, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bG(sC11?[21q3Zwzv9YPC!NIw;(b37t-o-fY=$u:Df[a+?:!F5*l8%mwnwFN5qMn^bs,~u*vaYVGy0*5mioU+Oga.$J58^+_APDgSAB~M9.)w%LRIq;EAOwC?0MDA5[PtJ#dU$]lPY44(07vO*4Eib_t*t~LsfYm^Fn__Z1b)[l&#I~*g9qXOt[G!x0FU0=8TM90i-BoVTMz.2=c;Jr0z5(E4G+MGx3o9@c&ZZ.C8^Sic]uUZ.El$%n3AArEX&DMlCe6HahWEkwGS-~TIAjDwuic&KD?b*tP=:/yOL0Oiu2eevQ51a)-baAGtp$5(Kzg$nurIYuT7$LWWTZ(I~g9Ey-jLz64a);2+(=2@1q:ePV(gt4[J)N*:s*2G51dcv6r&(ZQ=)0uVoeQBwpL(*U5m7gz=V//zFLm&@/9BQCTAQ!SA7sLmSIbB4fJ6@Z5l=3mgqp2qn.eGHdu(uI^Ss*(AyonGI_E[f1CAzht8$G,BXciSl1A6BWXYvRRM&GFwM0Ak7wA:f:fclEl&hw:=QLNx4a3WU&2cI4QYYZtSwzX:6I3NLx2HyK9uTnrjVqg;$Ds&Q^9&a+./pWb/z=@b]@hS;98P*&@2[PmHc_R(dQp78T&@2*i7()y^6xO@M07wPv/=KWL[OQ)Gl7K-C[2i&[qNwOE9QI4[R1A2&*=MRrR49^g_V%H?iJ:s?sx$!b/Hl$&X;yIEwDv4C3p48+_R;Kas(Y,6&PR7W.e:$SE+:lB0zqm0$6e%E!6y2e*A3WJ4q6Sd!F=3J@pWwrKQ?KRGKx&&bDF!2tS$-)K^,hmlen3u.e5CYjmc%n,,Bz3:#Mu)r6TPYF_h@6t_BjatfH-P1WGCH(+;V):ZJ,V4OOqHw(gAOn8*uO%a]Yrg7G3Ig(CjJZdX0P0)KZ2VJN;^,h=Jy[!5%jt,,[Pw[g+H^/jfkIDY$N;KkNBr-=_8(&b/D/nI3WBKTkz4q[]poM66Ob9"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block033
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block034","import DiskCovering.N26.Residual.FanTopology\n",2610]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block034
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 0, 2, 1, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU183qLeBtsk.1?]D1K.fYnWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b2ga.#u2mUOq5CnLEkG8gg=X*8n:KH&75CT5x0B7G]JV5L52j7STI6x8N0zV51XURzrY,u3;EI.hS!~vfz2/N7Pm6bFgr,%U[@.%F#0UjX90J!u7]5_)@d*T7j0N^eMGiKfS[uvD+L?)Zu[-*4OZ?1_EgAEmM1qUoNtTe,_!+=:jHU(=]EL8)B1ESN@nSAVZ]B/X*FhB7$:&nSg$yhbkGe;EW-%3WO%Um;YH,PVYQ&P/b&0skBHe/*c,~P]F&tx+)HI8x[OwZ9^7J~/[*hJ*5@$=YrHp9;c(pW]UN9^U@R^C;h(c2QO6RmdxcSF;./C^=~lK00$]s~zgCqMKUt~)-bhCPue@;gV!RLe~bA/^+w@DP;-XRGn#4::#(Pi+~7MtC/e(=mS%Ch%FDHfPFH)%0pSa4&6]43/*6Vj/zytZ#IdY;fP-rWTj0L*5x^[E2WY)T%C;W@IapGg(r&yi@~9M(k5r/CXn+IN?.ZaCoP)/d,W;ChkCZ*jwkb(Pdi@X*8U%FL0vDMU@LVF@9bJE5_WnO@_4HMUU&r3gJzft1l_p:2F1nON~_vtf[byI2^@%JeAp9+1rlcjj?n;d~33%vj(H3p^p8yd91TZvl90[xn10Bvs,2v%/kC7XPa[i.87LHm?_$g;;cUX&vlmSmXn7/vM%Lyp8F^IX+j^tvwKDME9_d,kf5@)LEU%:9pWZYks0DoVxvh%[$ryP.a!B[:PCk9nI58b;3HJ*7~bMyd.lciCO^b@qL[ub,#5[2,(q2P3552?7i!ji;XCJoD^;tC42aA"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block034
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block035","import DiskCovering.N26.Residual.FanTopology\n",2681]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block035
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 1, 0, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM-,ZKF?iY5?AOwB&0MCw&@*hZGN/SeaNeBZz07v6v4E(I3h$ns?OYs0@2m(AoN9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.ah4cUg.^M.nv~W9jd$tNB3PiTM#B@Hy-8q$$8f57(-n,O/LpCa8DumvB*_4BV(v~[eI-7[6[MoK2[@=XNO2o~#x59?ZU3OZ-TI9Iq$nDK[s1^DEYXs(Y:dPN;zqWe:dnCsYw?o3bQ[U.li$t)2z;YadWEPu5n[GoP*vqW-3D&D*tAy5_*E=06;RL9@yQJ4a*1JtMjh4%#%f#52-t*#x/ojb2e~;[qLA@hYa(1Y&*R$IKSR~B3F+T1Ug1J?1WwuN~qY@e=6b8xRHLcWUZ5WPaKTNeRRxx3,*sR2sF$x?yZ%Cf&FBFzmOCG~4]84AV4&5b=Er_ss8%6fTe#b3^Er.*7(xAKF]o^U)O/AP&hR)*n2z%zSbJ?5/;;f~@blyqqg!XPcF1SZeNoSIa.3*D+$1F#iD/BcI.fg;sXO@A@F.kjm+,b8&u[x)tJ:z*QJhfSLto3*c,?HIQuPt?^yFF#/GRLQy2IXCsWr^]UWqCf$%I9T:Wr?CcLve%UN#;fB+h,H+kcgP[Yh3NK;y+vKTEksgbX@j7;y(e:8v$foTY2xX7ukBY:MUZt6dz0MMFMu,GPLRIrJGFxr2-FFdUyaoy:k3YL,Hx_%*SMknt~f^5O;oF&H9+g:]GLxnHIdkbl(qh@52vh=:8(mPd_9xdKsV5Uw:vh]uIarQywXOTQ~:$px?P1H_?6j85oc"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block035
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block036","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block036
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 1, 2, 0, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!7X_3cGea901pqWc#P$FM%*=Eh)YQ.:+_zmM.mBMs;Cj^1?z[uXdqnv7As[;/BO)RpB@t#xCnhE(DJUo:D/I1_K5Q&2pn&7?#0Sl#AO!uz0N-d!d@bw.UPK52!T;X+APxA)KY=W5.Rl0IB!GZ7AO!v.0N.39d@ghdWK0MG!T;X;APxM;H?dhnhJ=gNpdbYP-sD:E0(;QK0]zU0@9:JA=61ZomARIpgW1:!uo5d=Rx:$zcOhXU!c3]/RpL#S=(qZY5kk9Ca,%,$A$Br@WlGseu!o53&Djc,7Ap)@qhx=xv1Ke(T&#Wg.o?oF9hkXWg1tX=kfFOVmU9JoO1dg6l[d=NS[3w2D%p(tmiDw7X*5.Uttey_/AzPUsM%SKvcW:df]RhYvxQ_^%ZwK[x=~7l4waW%EIT]f%(fmYd]#yliGkVvn$Pl.cm%MVC8ayGes.p4xnL7c38tAPdMrk@2D;PkfQ=t0)UY=?FebQ2y^^5EW^3gPta,A+xneU-8KyqX!P,3cG.bx]-$+i7r3T+UzV@iVA#z9:S?2EiF;KO:=p4)ATnRjGyDi2xyavjJ*-0TG/1ePiI~e&e[6oFON8,C64_keDjHVT^mZ(RNd*Vh;BPJzP.mkI@jpQdJla:?z.U3sQfP6]IrDU=vm)h$*lpbQTiCI2NERf]OId3s_$h=~JTtvy&rX%8B._)f@lO^+kkXZSd+:FWe$pd#f&f9s7;B;aN.b*bJ/_^srUURbM*/dpuNAEA8ZOrVV]Fd46-)f=kCeVIbeo3tvlgK0JD$qcxfk[zHi8Cjp:(GH-6B$clHN-f6J%R2-,CW9gx)^u5F@4f?(!ZN?S-p*B&D?G$!H,y.onK*Veu/k^E3ZX2,ppf_6vywWjSjTF]y_]y][?xhvgQHX1k&)!"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block036
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block037","import DiskCovering.N26.Residual.FanTopology\n",2674]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block037
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 1, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!69xqYBvTt00]_%*MB=MjgvpX5EL5pNg9Xc$nlxm^:BEN2IG#LoG!z%kbW~I]w3L)^?wiX_H5C,_byZb0.&~9n!ULB(5MP$oVE^8v3Hz(4zZDcfucCwjaR4Xp5C-5opTfe9=/[.q8c0AJ5CVT20B@4n]H&:AH8em8ri1~%04MXa2K=B#($by~R73!uR6rZ@KojB(02l8t$f.7jj2H4D3L&[zbcCC3@1qMLX$K:~bCa]UmvGY$rXGBFbq4a]]l!o@pmvSZc?LbScO6jYq0a!L004GM00r4A04HUv0Ns^j1a=lR71?u+XJ=bg,JZw*c8eeZ+ARPG:9hbPJPjMRzn#,-s=Qe@:l#=rRQFZDyMflY;tlPxx&Q?*=Bk,lzyRH][9?p1Uw-Wz2$Lwqk~_?xhZWlrf/)~Vr^:50EY_R2**QZ.i[Mn,NZd4XsN_2U6HVc_L3Yu~vy:YU.3q0DWyNPH&QkA3XIAgJkBUP*LpCt2*pDy1E4o8COsq%~vfr*LxaBga%B1XIR!i=c.Cx5@%yV7)xMT2[=0iRuE6Oyo[#X+vNzAQLvUc3/X#6KKC?IhSEL]xw0o,Ua08Zfu19nPG7qZe^ea4dj;6nvHa-U%xjYa=xYcK:mS%4+k%mE(FU.:yu09&(I10Bx89PU-a@hz)fdp)KA,0d(2&vAf9ON-@8++Y%S?8ll]m.3&)z$xt)0e5t~1^6b+7xtO_s]JSc#7/E-bEavh=@oKSg7YJteFWw2Cmj(]umA-W*5Cj^3S0mI05x&^I$00U@[b-GE5Sab0xv)Sz1IE!6WYA!0JDh"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block037
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block038","import DiskCovering.N26.Residual.FanTopology\n",2765]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block038
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 2, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨543, r"00C1&0ssV[76t@bG(sC02LLo-k;RKqp[n;Xv9YPC!NIw;(b37t-o-fY=$u:D:yi2SiiU/Ql8%mwnwFN5qMn^bs,~u*vaYVGg0]A=2o68mAHiK+fFr~Ref9KE!onZ~2jT$FAPn&Xj_SC^*wR7(Sb!1u2m;M?N9AQp[Kh7+Onx8;!T?sD5&7BEKTAk_7axcN@.%FS0z5&1:uXa8s,gf#ejp6[0FMxE0~7Khii]cnO9dimB4QLDv!V+P[wcQ;GIgAnq~L26%N0U)LT24[ejh6x+Z^G4QfkPAy-%z,n.Zj(Vs*x)!+;7&Yb^nXa%66Oypx+X^22YZfG[LIwtED/B*?bfgmSifHj5-uM79.k@CU6aR+~i0WX6[ULQvM5)~jT-gqvqC((~4.HoJtbr2kwOCz+PJ*2^:k#NssK=z^Ej7Td().m6gL3%hpP@6y^dAWb-^pmP]@kQ(s8z3zjxGG%l?jw9.V]qGc*Zj(Bk#LQrS(inKCuYDPOqd0*Yx.D?(9(b(8g@*qkFFcwrw3BbM-*!KNWh0qwKFsmSd;d4G*/~C%:wK(oypq?~Y[(P_CA=bD,bt)O)=NTkK%;)BO~PwGdk[nOgH,L3r.QvVJ)ZU#33,m/OUp%wqRy,~QqBeP+@/$Z(@$lCD.4Yo$a$%/RN0nNl_-);[.[m7Jyv&QGOqqlfj!Erp1Tp?mg$T4p2O!^a.0w0##(A^Xc/d+?s:beW~MU%s+76e?V;%tvzLJ4gQnUoeJ!zsSj]L_mNUH.9,FLq),HJ.VNg4z+fDXA@DV-6YOrgqkEQlUfgqKV:Oq&L6V*VBphlN9r#)qLi)x_oqDi76&MpUQ&Gn*4BAF5CX:BXNmR^hKTJ$lUsZ5G_J3(z.cxoQT2/?(F!HlyVG8d&EG)R9Xz5NvK@EU)NPvRiQE-Kjc0RK#8]wbv9#(aPa+96N-Uo9([1S#"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 54 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 54 code = true := by native_decide

theorem sound : ∃ p : FanPacket 54, Exact.Certificate.CompactStream.parse code (readFan 54) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block038
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block039","import DiskCovering.N26.Residual.FanTopology\n",3135]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block039
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 2, 1, 2, 1, 1, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨633, r"00C1&0ssX07zPCdG(sC11pq[sx$OW2$-rXN+1b(2:FMF&[T6njhK7QIj*g0o;YWYYo^:ALrlO*ruBxi0wz9IWzPh=$#/?qBmdeV-=Bjo-otz*zrKL43r,%VRcz[$O0G^*l[r6b&nwWqSQwRfo08j004f;90#1Nh!?:BbEAO!yQ0N/8*]9IN,+Sq?,TL/Sw08jIC4g0I2)zx$$uZRIZcz[$W0G^+U]oU9;8yJ8SV+aF(08jaO4g9R4EiIHF@e23d8~@2t$;orEAQ,&0d8;D@CHDcv0q*ly/denkm1ULLn3K.BqRB69d_Tq$]0~K.n;&-]n#gV*89g=1t&-Z]8(F_5Z1r3vxJy3tvr4@^3)gg//]T-^st;DqFJ.Cz#Nks,cQ+o_y^:B5leT21D=l8/@fSQkia2dP#xd[p,$NI)GfK:Z75Bo1g%o)4?=Q3@]$Cm:G-xt/.Xn2b9DJzaQbgx=w0./C(&eOzmIW1460h7Fo_KP!BD~-PX-a*p*k$zY!~4/y?OY#)M;S=hOwqZiE@zWalw(MOMPD1zs?@&4Ek/5=T~;L4;k[JGi8T6eu3Z2wwJ%vTNi?XhFh(E[$8(_x:6c7!(=s@Ff@%MYx=ObR(?A4cLW#YmJ!aCl?zNdpS,#GhbE.tOpG)@ue.FVNvg)HpqfHbS5QNt2y7r;:r$+wQ1YxG=miMPbr$)ubcIr0vdh4r5t4kW2hfZef)c31OE75b*I1K7LL(huz,n^mODmVQr=vE_Uw#@OxDNlPl/5ylB;YBkF(JRdK1,(9PZ-Ny^w6UWsZ_RTj;(4LNw5V:X@nohsZtL[K?lW4FLz?$FZ/3W$1koL~)Mf7KuKEOb1hDd$:Nbz6gT9F-qE9723OxMqd%mcXDHFp!uBouR7ryBdsS]5((1*xAfR74f#+fr9P02@TE#CX4=u*M!PD87L:C*hD[:0CTM6wHVuu$/-JgSoWr2U.jCB84puPVfa#OCFNfu1f_&&tHenPvk=NnxHlt0;eQlgU*^MprRJP;4mMj[BT~Z1[1T:6Gj]P+i%B!9^b8&p(+;-FV%SRSJcWbw*Q$WX:v9IOR/Am1JXk2hYgllV5k#1V,"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 61 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 61 code = true := by native_decide

theorem sound : ∃ p : FanPacket 61, Exact.Certificate.CompactStream.parse code (readFan 61) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block039
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block040","import DiskCovering.N26.Residual.FanTopology\n",2616]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block040
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 2, 0, 2, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨507, r"00C1&0ssU176t@bBtsh+2LLo-K.ftuWQh;XDo~*?a?-H?88TqO-j;CqxE(rh1=q?Q6%7pqB?=0VH7zYAMLj(/RZUGr=m*b22o68O5BynKKoQ~uKHAy],CYm=gYf[o5C(XGM~E6f:*%2X96$*B!~vfj5#k6:3kpa-V,NyA=c;Jz26%##h$_x3si6QzKnVP,0iQiQ-tY;(KR[ecb)Wz)5DvRfF)Q2ODR0OJ.U@jHRuBpQ6hc9irEduA4(t;zG/pZVbqD7xP3$zoRKu32n!mWLSnO2-bpv;ib??2P7HoAxl^#[Z$&%=-S*(;VwS#a@cJV(fPi(cr)x(:Sl#x@yh?*EF@5*ejNrKg?xNP/A7DH;?)F2c6Ee5!e*ZmV(JKAjrZHLMT%]HXkblR.lt@RJ$%%9_ipIYt*;uXH0:+wulHt&vy]1T/aPbtpfKsN]Y7QK,?@;e)7P$fPcO,sQhwn;2A$].3BK=fN,9=-ZljO]FB25jB3O2KAWvnl!J9kOZeRoiUNNoAL2R)?B;yRgY-lFG%QNPYS48R3=9md!jZzL!1XRc=BcHI_21Pp87g6~1dQ);pl4qwH?V4-1!l@GF0G7%?[guYC4j7IOj@$;6LoHcBk7SyotQ)K=L?c[35Fvx7y6ecfCsx6==n%JqzC?2cPV.5iU#oGj9,e,[0YlDjNVIutD=G:w+KjdoU3V(~Xm8LustHI[?cU6%*XGJB1dYiziljnmNfJ_y;,ZL.)TL!^@KP.gJi;y~*h?3/@F]#:rI,(;-.-#du]7ihlBeVD2(P1+OX0q+4a]7A[m35@Nq;Cf3nWb?YA@vk0V)Q]r09]t2md23&:QonIL,vV;0iI7,(Tg-byQz!IBuk1~D-F?pZGdPxCo(w.Ie=yOV05Tq"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,10,20⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 51 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 51 code = true := by native_decide

theorem sound : ∃ p : FanPacket 51, Exact.Certificate.CompactStream.parse code (readFan 51) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block040
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block041","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block041
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 0, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM=2[jf6fl4=AO;OG0MCkwc!AgA#*PpKL-#P*KpFB.KPxIo%S#XfOYs0@2m(AoN9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.a+tdIB.^NAOy[=^CTb2qW3Pi=e/.*U)Vs-ut8f4^j!yX-:w6,c@Dulh[%~6upW!5=[I-7/E:t^KgMfOUhO2onlu,r1Xr#4!^TI8?:!ML7Qbrx#mYXt7N;Kdu#Y1VrLdnCv~xl4gox-Bd:i$t:G!XkGz1D2aan[G.+,^_?q$+oLxtAyRu,d/3:NVdC#yQJQ8,YD4ii&o2^%f#O].W0?tM^bDMe~;WZL8uaFrbc=3:AmfPY!YRfn2q5;z1[0Yd2N$9Xv9[KRi3^iz)y7.;V~bmXC7$Hro_uqcfQP.S(Ar5IU0Po2Jp#ZB(p*%SY3jAX6?D:GT4yVvh]#G&E6;&gtm1+E_zm5F$aok$2Fgy%U.4#H[8#MW1hs/#58EtWBqZS=Sen^XN$4D!9elRc@@1(S-Kg3.I,+4ER=)^*twRwf7WhP;ljnrSeDnpH3httURtciR(d[~x#rK6wU)avyAtV5p#-~OHsxKOWsAH=0m4Sj2IpmoWs9NEwuAfSHRiU:+h+x3UrY+~6kP4I;y+cNTj[ov+FdTO;y(#%ATVCs+IjD:7uks,/0%3R2@H,BMFM%lG^sQP.@k:%r2-IF$iSMfx~ce,XXImtnT:!%WJDp;vVFY=H^k;1u_[HxKF[.R:(_1p%lI*w.fm_up0*m#*9X6%KK]&h]3(^JrcXPQ0klu@lt1GdBCce!0GAuW"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,17,16⟩,⟨2,3,17⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block041
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block042","import DiskCovering.N26.Residual.FanTopology\n",2679]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block042
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 0, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM-,ZKF?iY5?AOwB&0MCw&@*hZG8yJ8QpNIoLKpEl)j_S/wSyI9PXn+y.2m;N9N9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.azLWq3.^M,pvzX=:WVQ+.3PiNy!e@O1HP#wL8f4~J,Az(98[dghDun90@s@p_7j[-;I-7DeyVamp$rehaO2oN~$C1Gn26kG+TIAu.-#$&n:$Ym,YXs.G;6uAISyp/ldnCg%wQiX9dsd4ii$t]U#3ymqdKQ~Rn[GX[)-xW,pf--ytAx~o)c[1#[F6X6yQI^p)Of8n81~Dg%f!_C,*S]TOIPQ@e~;=JLAa,PZoZkYrW4x&*d)yDF+_XMJNK3u4Yo[_qY/-u*AV?TEp60gZ5WI7AQ*OQL=vW,u~~@GVjOxJi?=ILUMVb^mNk:1M+FajSGr3eEuK*+PjBnRiQ^?f%V#o+/sY0zu6X9M6In2DY+_K@R95+]IqXk,ZeSQ5uTPBj!h17k5mL/fFei;S$wif&&4ibOzS-4jvQuT2Vjxn_5Mc7td_*?ZS=l4LuL8Wa,zu!GR(V0UEzEn3%Pn:xb^$C7]x3?4&y]u_%QGFtmZF!M?XFxfvdLB&jRY5R-pVo)+h?Tg9UzUfj/9=n,C]gY9VK;N2KrrM;y_H/Oi)GKIC.__7ull:i7!K~*FKlniUio0Sxe^PUDlceN(4&S?Owzk,Ff(whvZZ5nT@$QWOr=n0;z#me)TEdu_r0TIFSw;-ME=HyZAAX.fq*!o]u2UL:9lIX#UJ[]3(pSrZib&s(;=QA-04sc.y8T0GBT/"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block042
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block043","import DiskCovering.N26.Residual.FanTopology\n",2678]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block043
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 0, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM-,ZKF?iY5?AOwB&0MCw&@*hZG8yJ8QpNIoLKpEl)KPxIo%S#XfOYs0@2m(AoN9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.aAhZAl.^M+.vzuWTz19jO3PiVg#TQmq[xY8R8f4^]+,/4dy:/:ODum/h:CX[MuogOmI-7_K:sRu&P&P[WO2oYkuLBF#7S:wCTI8~+!&F,KUDj&kYXt2e;WGEqNOpS!dnCs=xAKb;#&(M&i$t)bz,~pB(zcsKn[GwZ+Y/r(XqKyFtAyCs*:VXM$+o+MyQJB6*yu;X:sHI8%f#C9.zIo-7FXxQe~=6+LB*z/jG?+dFeBRnSR~9,F).0WOF~]5[r9Ua(TQBpOxzssDmLmfwv0,^pKkFN3t6z)Y*u1Hn1FEFwvz94/ZZ=zC6Hl3iox?W:F$!rOJ[CPsdyCe@ITy9?4XfXt)~$?i/H]Ggw]%@8-,Eg9~ZuB$32?-$(6?[J^Xd*@)leHv*~=53n+N#yp&m_EZY*?n00p/7D]YNY)rEX-P--=Ta7klRwxGV-eyX4eU@?+s_M,TMh@:,I;G*@U5JMnxNlR.D][*Qvc/CJY+L(g[*X6yvc-VziBJ]tO7mN0;Xy%4sFLt[axQk+@gJ^PuDQIdK5my,cUX,Viy4t@p*-84i^o2uah0N-fUl+YqJcYl8Ma$xk!7ZV(t#E7J/ud@;G1h.Y55fS/3]5:jVT-AEVEysh90Iq@9:J@r_yF-C*X73GJgg$]FLvfQ]AF.&PnI/cAwdfe_yv9l*-nKoU?6/kO%x=N8QYa21V5"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,19,18⟩,⟨5,6,19⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block043
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block044","import DiskCovering.N26.Residual.FanTopology\n",2676]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block044
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 0, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!69xqYG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM=2[jfVfcVE!~vcl2/N0;g=qg,v4]a5@.%F.0iGa.=dS?/l[J3#hyfp!fHUT%es*,wo_M5CQ?EkxfD!sy13rp~-tgMjeq/xqGpGPx%t=0Ob$a5jFzggb6p4PFwRY=mG3+#nG^A]qqo9av@iR+jRSBOV+b?T6CG2$xbxFeLjG7f_:FkwBm5F+8mR^2H(k!)!waLX[#r+LzH0-&M)(O!1+SWGg4J[Hv@DO]wX&xjju&owJ7Kv@#jTYCfq%AgyHp#Z;s1M_rFl^/JR^%x~rP#A/-H[HFcS)u1rBw87kgb.Vmx,rWuzk=jcJI%L]~(gAgC3VQX-WR[^MS_iSR~8XF)~R,X8v]/4Yo[]qZO4V#bA,)GriPiwv6x35Y4kCVCmtrz4m2]%)PN56ouEiTf,%slF7R6ni^F8?7qMQrLvU5)IB^T.UDfO[E0j(Ly~0]g[PRAgw^k~EG#%rQ+2*-j(Ze9n_a.UWsBoI=Se;7XWeZT!YuL8c@?_ZS(Ny=Czif6@DXEUY)PtMcvD@luZ/cvt2MGu!R6PMgXL9[s;2v#gvHTuS!J%ouEi_:$(x?MCGxJsS!FAM+wrFJSbXfUR#=ekoE:Pc0&LdU@Sl3=lEEPCvMzSm@gI93@w)d~j$ccxoz@o+EJ4JZQZGIBqWd.*5[y8KQ&,aa(LkB9ii8#_1%lH+/^G6uG2!?zPj,GKKhGl:[Iy5l3~=~jJ@zRhvTUBEjP=y$xr^2sWMAyJ/x-s=QSwtAqL]+w#17MsZpHnW(*Fu.AEh*rF=*k4?W5Y9ZA1s$03l"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block044
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block045","import DiskCovering.N26.Residual.FanTopology\n",2673]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block045
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bG(sC01?@f,iR%CbnVFH1si~o%xw)~i$-rXN+1b(2:FMF&:xuF4hJu3mj*5zgmXeZ/o^:ALrlO*ruBxi0[LeREga.#)5B@bfAPDgSA9ZyM=2[jfVfcVE!~vcl2/N0;g=qg,q/*3=kbpDf1b#L&&z6/TSyI9PXn+y.2m;N9N9Siv[RU:Sr92/Ehyfp?fHUZ*9w62D@vS.a]B!?X.^N8&yT567Q;;2u3Pi&,-?VB/B6b/;8f5J%$@O@0F7@&9Dulk8%)S*i4c0n=I-7vO,BTl$xfV*KO2pq*+]BTV71mnBTIAh3,;B3]9d:HuYXst+:QEc=Hg.aidnCjQwa4f7(bkJ3i$t^t#UdHjf0mm:n[GTb)Ym7raaOBjtAx[Q)0LDK#df/dyQI?l(?!X/$u[TR%f!=H*vQTn:?JAce~;K?L6::[xH&BF/1J];ED~j]n3IAz8VNfLPTM9R(TbuNPq$R;@a5pq+eUd[iQjn/B@#0K,up9qW=ZYja.0;et:Kc,No37!J@@LRD0_3yQrU~7jzB)FbG&lc[E1(^a20bNDK8w:!fPjvnr-zi[EuVi$32M:ickrL7[n+l-XR3i$a3tHl^^&D@^anmvABN]Iu6@=*(tF&u]t9##Gct]d_*-HSj[Cs4EwybpDL@QRwqv,]A@!Tdo6Y*b^&wKP_%!6&y]v0%Opkx(b7kn8^P(;vc=pT+aa5ByJoh-w!]:@f=o/HKXbOky2NviLX]b3ee_A,,DR8JmN0F(jPu[OFS9vh75EQYo@#N^6bY%[u,gl5KW#J!ln9oI[AMe!vfJ;~Psql-GaK;1$%:V4NJaV,x9Vd^u_mF0Fm]9A,^l^pY5W,T=:AqfPZs,!QnBCBM1N*E]uIL%QwOYpI=x#n/il*,Uso_i85)D"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block045
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block046","import DiskCovering.N26.Residual.FanTopology\n",2680]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block046
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 1, 2, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨525, r"00C1&0ssV!76t@bBvTt10]_%*MB=MjgvpX5EL5pNg9Xc$nlxm^:BEN2IG#LoG!z%kbW~I]w3L)^?wiX_H5C,_byZb0.&~9n!ULB(5MP$oVE^8v3Hz(4zkPf@AYnuSX+#0OgaJMvC,AVN]FIRZ#*z:Q!~mbhKpXPXe/90j%_o#jD?UP%-Q&vF3H.Eozon!/Ak9Pp)kFcl1OYxE00DmU.qdmliOcyA1rXh[!IMSzm=W!IG/smW!9fw+nz(6)Qx0qS@u*,Aj?d~rP&ukW%%6;NJC3M$Q1REWfB,us00Qil028v,0B*_%0y]Nu3hdSZGqczL;$2ZZJ4KKH;G_IpblLzC9gCr#ivH/g)oeP3bj+V?Ih(5BUBKzScR&C-T:t]=cmNZ&,~evf(ESVf[2U2Yf+sBvd#^JKL$v#1xFqK6%3LYWephhG;UR%fDy[r$qKCsr,A6jSK0yViz[ff;hR#zPbs+vP/nuZmy3TTedaPY9-$IAgDGbVN!L.[U8h!E?r8A/fV06m3d*hVKDV~Qj+Wj_*kB(zF#$fOdr28L)uKA4GGL,%4s?z%n.ebW(DaogfVDG^nB;e;fvvne00CyS-028/E0Ns+41;-q#UvZ;syDdfl+?R4F.57SaTFe0sR$vKsvj9i47y]kOz!:b,0KaFj2YZ!.Ioa(n;&oQM@bW?Rv)o[2(&GS&cNhenyuc]#.?fk]FbaD[0A1ZL0f%Uy1?uRg3SUY9yhQ!Q5zxP7#N7]hf6;.JFF[poq.G6kTL1u79c_-w0HweH00UPbsW@*7xVHNv1$ZX~07d8kPlaE/2!g!h0JD]"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 53 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 53 code = true := by native_decide

theorem sound : ∃ p : FanPacket 53, Exact.Certificate.CompactStream.parse code (readFan 53) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block046
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block047","import DiskCovering.N26.Residual.FanTopology\n",2829]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block047
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 1, 1, 1, 2, 1, 2, 0, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD76t@bG(sC01?@f,nd.,rsi~o%xw)~i$-rXN+1b(2:FMF&[T6nj:zRUrj*5zgmXeZ/o^:ALrlO*ruBxi0wz9IWhPt_8ga.$7qM=&?03,0Q27GjJ#:S2iQbYicNI)6#0zWG%XUj@v;CD@uG(ZUa!~vf*2/N4urKLO^sE7d]5P&o21b())&!(mzg9qXOst?Qt0FT.*8T-GB5ODlJr]Vz55CnLG02yD2GGutrC0J:bsgqAvbiGR0(?#q#:Jw/]c-&p.DA;+gDwBKJge[:G&)F*zYZIXP^0e%gY_sp)tCGHG.ajLEIN7Wc:/P#Ir#u!_*IDe7ER&k[N-j$60NO1RZ4(HT9iyAtYFcfRt&@5~m0mkqq*^?M;h@30?7ftD.y!8NE^V;cPU%J4d0Q@NZxccRKW;]MC0lQkuaiObJ00BHnOmqMXd=toboI%2f/-l(d&L4cz7GFCnV,Q27F6*[UkNe~CSP:qruKT=ov~4gbYjCZr8.f11uumd.FgffVdV]BWZ%9vwZhCrOBCMk^Fw0F,I7ZbOB7?T08]tI[?hbhmc:IFC_Sn?hPcaOO/6]pBhDqV-IhqPO/5op3Ul@k#[4c%/d.W~J?M3!U=lYHv].Va&hf=P]Pt/rIxI(VN)xx//.hW)o^[$JmzCR:-x6Y+&sB;T&*IXH2q^/[?Qy%;X53(flDzZRdMmT3+1oA:&=gV5;G]*?ScV26O0vGT,%Bj-wsE2OhYYVp@omw?ZI)sU2;CSr-c2;cy2KM88hnZBSi0S3Ut)fmAyE$X.9)BQx7oBss5NTtOFdKwdIaZYXD36SL(8/SRT3n_ETtNcGu5t%,iZ)lm(e(fkA~Ms*+@@JP0cE!q!-(3pP5Z=hBJMn%Cw+.R*m^Y.;Lh8a+xu7ekv2ccRIcb=$zFNqL~7ZaB2QO-q3m*L-Nwk?r!V^8KD!eJ@kSJuK&tl=JYa_.]P^QbEmG709"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,22,21⟩,⟨9,10,22⟩,⟨10,11,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 56 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 56 code = true := by native_decide

theorem sound : ∃ p : FanPacket 56, Exact.Certificate.CompactStream.parse code (readFan 56) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block047
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block048","import DiskCovering.N26.Residual.FanTopology\n",2826]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block048
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [1, 1, 1, 2, 1, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨561, r"00C1&0ssWD7zPCdG(sC11pq[sne6_tsi~o%xw)~i$-rXN+1b(2:FMF&[T6nj;U]mtj*5zgmXeZ/o^:ALrlO*ruBxi0wz9IWhPt_8!UK/yQBc:]fD[yw1AaO..6_n%DIx$*Bp;m:0Y8.MH^3::5I%T,(;S5BfD[%I1AcmV:1j@0Dk1.+L;8^N0Y9y+H^eQ_*3~e8svrdZLIB?Y6Z@lMe!94T2S.nl5+Dij,~bG#OyW9V6Mf-P#Y~#SIUbIqX,A5o9YS&_.*y#kfnGYKl_Xas3p8fD7.nrb)+L:[o:1QMDdnz9T$vqIaTBA:SDL]%f?OS%JB@bBUV9^kNv^Q:Bn!P3dMy)RCeZTkgGlt+:9$TAois9i,ILX9s?Ku[T4?!^bkAMFyQH*Qi5^pWR/t,/FB51ejtF9VDE8hazD)tOBjb(j)7?ZUf,_npy)QSq*9[.;Fe+IU8KjO_B*$;.J:LVXN]pS+*6?HhV7G*+,zqKplI,G*yNPj9+-pX9DN9(FAX;]zZgJY3jj2^8li]?zS2K88aml4$q+0vuhTU:Wc*&(6qrUc-A;tEWc_t?.qBbD[Vqtj8a!sW?qa8!zG3^2Ac_/8KqJ=,S%nNeQb5Eofqf]@gpGkR7b5W#fqTfJ-$ZdJic~PW8q(d7$OmTBlbJL^Nq~I@Ut4w**9QA4VT3hbzC7%bSwdYowUX/+?Op/w)t.heUUX+;,mMKB$rgT_PwrKDgJlWeG%a?5?MY:dERC1oTk(W)nt,4Xgo.,w@Xc?OXdtIh#X.Jx?:,OHa,8bn!/;DgvBD!5y,q,0e2@KFy$Q9jG,t,9(2(vM53GH6gT~tX%NXK7n48q,XUi3*8h^S7y(z])B,IR%0i7GOa.s_~U]BtUd(8?8wDbzVxpKAwGZXJrLcPgSq%1Acy8t*CK+]coro]FHXGMqV_bFlV%uBq?.2hypSjHG)^fQYT1yU:3s3Bf8#Z:Sn%O[S4]"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,22,21⟩,⟨9,10,22⟩,⟨10,11,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 56 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 56 code = true := by native_decide

theorem sound : ∃ p : FanPacket 56, Exact.Certificate.CompactStream.parse code (readFan 56) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block048
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block049","import DiskCovering.N26.Residual.FanTopology\n",2916]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block049
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 2, 0, 2, 0, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bGgBKG0]_!)(DncX*x1z6-NaZc/-,9+=bK*H[1thnKtO!@J5a(xBqJjtCM6]#C;@W,Dk&)@EGsK2E,fuAA_/p4fFL/10t*p/kPrlM07t~c26-(B$jFosiGlz_#SjL02m&~PBj#pKK8Aq+K@Z9)nM47cf&h*n2:P0o&#^yT5L_[FFi[+!V1Oft0zT&DGuT)V2L*tDS[Y$1D1bBCKoP@q05pCC8jPJ@jl=u@LabIj2=?LNTxCkQD.1TaymfLF$XKq:x(?4PqW39crOM79[1z?ai*pw$V5^CW)NcLE@c;-LO7n=i0zcg5v:7W*pwR#WCWruCHb4aJvH&+_5CS@.fEC(~0M6EM2X;chL$)0tU9j-0;Wc$WZ9YI0aq.AS-p=aVl3m0CkPBMBga8A#AOKywkzCwFvxrHEVqF#7QHlcGE7QP9#xGYzk*o=hP]WX3-4fW#mbOB*&_)#Mi9H~zRC+cyr@Ta.A,!,5xxm?,FGG~x-%]8!lnewFqf3,bkeMV&zP!gLQ)9$T$_V0ADxTnZNzCRKc;*=d%E^ZW4f(l,bB&Tk%f8aM9xuFxbB~gt%TVa7XY=SBUPI-8$pyYY??7?lo[hvuGP&KC?A;XXXE[_:oTv8CWa*Qj9@UV1[$1R$;ImCUx)p!^(p~=~sdxZ:h2R2vnSc)NW&k&^m-nCl,~][rfEDc~08@Oa0iNt[2K!Oi8trFbgS#Do];:i~d%5=l;#JK/Yal/+VFCd?$Pfv-M1Wb]Bm%zJAQtz60LQzL27R!RGVP:=zj!1,ducKO+li14=JxVlzeT%[aqGWAsvS!E*v~1+=)w]PsxSS=U,&D[.j+Tr7eoLG4!a,$0HxsoKnAZ!=&G_6[XkuC00686GR2qSXKD,H0w9"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,5,16⟩,⟨5,17,16⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block049
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block050","import DiskCovering.N26.Residual.FanTopology\n",2910]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block050
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 1, 2, 0, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bG(sC01?@f,q3Zwzv9YPC!NIw;(b37t-o-fY=$u:Df[a+?:!F5*l8%mwnwFN5qMn^bs,~u*vaYVGy0*5mioU+Oga.$J58^+_APDgSAB~M9.)w%LRIq;EAOwC?0MDA5[PtJ#dU$]lPY44(07vO*4Eib_h$em=YGD9JKnVS90iU(B=deMsFn%Bm-Q&X72:tEqpJik~xU7T$u:d3Z5C(m.Bg7s*(EJF1HBNv4#ZZ]Mmd](,-jYI_$5fVnm?/V:NJhz2$yl8/oI;w$qYleh%UqmhoM:6]iFVCg&0w3Go8$Jv&&tnW&t#ckm#EYF:dMh%(P)[Eon;ydO19Hz([/j=m=69suJ+Yz)o@/hnWu1u1D4lt*L0lhosKZh[@kET*;5;?mbbDBBeL6g+kBP.m:OLMMe5yr,9a0m8d2TC^LWgC,$NQg8$gp9BYMR]4,?W0I5ST_M+Emaxx]/RiyWD.CM)IxIpfmFcDPB2lwt?#oB)8lvlqsUxKW.uVi-#~JR@[=i!GR-W+fYN)^9K[mF1GhNn&s:g-SjQLR=6AWwAGQHp+=wFWIHBrLiTh/E.*oqrB5tIjmTbC0C?%ubY(CH1-aJB?DdY)$2U/oc1Q_GM&$FJm-Q?/^z]E$ZyW0-P,Q)/cdH0W=z+.o+9*9eJQh.SuaF?$=aY!,kPlMR%1Bb5@ub;k4.(byEB1dS#gKfBI#Y5Wr_PezXAKxx%RTo*/DFTDz=#q81&m:t+KM~)0@r+4L-V]tE]o&e0tE]N:5$Z+Uqb-6T0,B=kg%v;^q(ch@wpZ2!ri;:!41^Cmeo,I#Bjd,RKj+k!wnr$B)_6ekhSmN&i7E1%s~iJ(P%%M7[A$$1tAS&&48onK=5f,+P@54Z4]ZnH049B+*~ud47dF[jq?YW5unJ]]%.uTA#U$p9VArDU,6J#)c#L%FpP/53;Bs6v!vJSf5XR:96$0zv7*w%6Rp4(Zm=4@&e_X&%-LM%b3BrCC%RQ"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block050
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block051","import DiskCovering.N26.Residual.FanTopology\n",2912]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block051
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 2, 1, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bG(sC01?@f,q3Zwzv9YPC!NIw;(b37t-o-fY=$u:Df[a+?:!F5*l8%mwnwFN5qMn^bs,~u*vaYVGy0*5mioU+Oga.$J58^+_APDgSAB~M9?0J5lVfcVE!~vcl2/N0;ot,owr,%U[=PISt1b&v3&!VCrf=k6YrVs:p0FTzz8TC~_Yig)KR_ca_-Q(jX2:tEqpJik~xU7T$u:d3Z5C(m.Bg7s*(EJF1$:x9n#ZZ^bmr(IaB_&Io$5fa-oMvJ?W1h)W$yl8Nn2f1%n:x!@%UqYpnbD0l8#:Kg&0w5=oYX$v/MK+c&t#bNmgHidXIjx=(P)+qm,dKioHo-F([/mxoF-.GGA7k*)o[47oN+m:Swh!v*L0jcoiKc?l9JhU*;5:RmUi3b:cZQ2+kBSKn75.8E]5HF,9Z~Z8ccZ@q!!-n,$NQW8p$)Z[%c9_ZxjguI5NyUbmf=dSK7W1t&U8$lM-P+3XT@K(p)6ON,.9!Xrsa2g&X5WTqw=mF+vtch2^bhJLP6?Y^PRM4=_%#$$2EPvRP7*/f+RGUf(G!EVf#]J_/fUV-7oR.t:-WiIw!0w1dqxbDGZ)#5*d=JjL:w?G^2Mv$5-~62y7uZgbi1SgkU3fmQ7EK9pFYEc~I?hBse2k3BYjn.:lBx[c.K[]@,Ys;7[%SCE_(rD:^gs:Enr6[G=T(dn+l*JSK*:x.(0HC,#SY@SVxMtxvfQQEArY@Tea[Gs43)jd^&Yivv+Fr.aw412A%Rn]h^Cc;+t65CzYwbmqY9(@EIvRAJA;^qBJ#H=jvzngZxYoJ99L?3~Br)zAWcc4V0L-*aveI=Lo]81-Gl3~/c,w=sCdnplMiL/M@4hAi:zZ8g+WXu4%Xz@O1HtJ+kWJYbr^FwUL1?N]I:SJ~IjniQV+)5v=f!?gm@%V?gr@_$eQwF/@Lw[jw]h01JV;YJj02H@Qkl*Q#f5ks?l._NTbrFI8qPO6qABK$L@c4V~OPdw@"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block051
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block052","import DiskCovering.N26.Residual.FanTopology\n",2912]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block052
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 1, 1, 2, 0, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bGgBKG0]_!)(DncX*x1z6-NaZc/-,9+=bK*H[1thnKtO!@J5a(xBqJjtCM6]#C;@W,Dk&)@EGsK2E,fuAA_/p4fFL/10t*p/kPrlM07t~c26-(B$jFosiGlz_m/Fee07uNs26=TCID!/rXix^Op#UT3hyy-R0h~cfjv%c:8x-ZoSU;E,f&kB12:Y9r&tYId92NoqXg~/3q5#in07npb0MYmnQP/f/mk~m,3bo5ZY8PB(ag]2]tPHk0GnL3xA!54b/55-d5ZtATmn($f57#AfWz1Zzg0gz?:2y~y+~x^qD-(rAiCc4,&_6P%gG2xhnjiso*#Hx;$N/4:KnU$d09R=@13Ov59oo*24%l:ncEiL0ww=pfwD^y2$H)TRUGsZgr*]wwKrI145C9I^fB^-$3Q/(ojv*x]iDi^FUh^Q0b58*z7[.)#SlTL/l5RnI0[!&?2-R0]usI3oB/tM0@J_&3if-mXhV+D0INlOm[MFK$o6/DLi#7guP&q[(LS)_Jbj%qZNN*7[qU5EXBR@xK=wtV[3zBQ2LvDb1xH*Q)V[Y9*iCiuoQ7.8~!]n8]%M^yVmJV@9nE7+Jrhec=B-%Zn&@,TLENv@4I9~H3&[wG2Ei60.@#pHr3$vEr9;([0[:9v_;uB3gv/=K_(p~?3sdxa6CSU[58GsM%W&k@2xB*V-,~]@ofEDh:0B5;J0lw6B2D=3.AnwOtf3/?09[1esd$ITe+Q.+I*g$^!as&cy5g,.Ki2$#*NCmy%Kr!y*0iSFn47+I_Z]7(Ip4v/+cH(3M]1YG;ufNy@!8O0o6,QFP@A^)1&x_A*bUVS?%l,/TxiiZ0MbQ8P1Fpyb04aDt5CN-w]D2T&J.4vsKmaQNj37byxzbYi0Ej"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,3,15⟩,⟨3,16,15⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,6,17⟩,⟨6,18,17⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block052
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block053","import DiskCovering.N26.Residual.FanTopology\n",2917]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block053
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [2, 0, 2, 1, 2, 0, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨579, r"00C1&0ssWV76t@bG(sC01?@f,q3Zwzv9YPC!NIw;(b37t-o-fY=$u:Df[a+?:!F5*l8%mwnwFN5qMn^bs,~u*vaYVGy0*5mioU+Oga.$J58^+_APDgSAB~M9?0J5lVfcVE!~vcl2/N0;ot,owr,%U[=PISt1b&v3&!VCrf=k6YrVs:p0FTzz8T(sA5M2B~2jT$F5CnLGkKW#]@EtmyipW425CT7o0B74.JVE2_55R~5&FBCPRSB6Td(kHBN?ErrbxDRF#g/,ky)2bUm5Ji#n%_:yz3jD#waJBPrMk.kgzVMH)(OT1#$?fYODy&Y@DQ5/gZ+SPYV8(D7KxWW+dMoiAT2hDHp$C;iTBAZ!^hhdR^$h4qgLzfdF?)zcS+QS,^=k%Uu~C3mx+&HZ)pc=fo,:mx5-6egJs68hi%u%)DgTlr*sr-yzTT6?f9FGtx^sNG%Qpx=j![vg8hpw02uY,@q*W,SmeupF)ag(.0*DYEy7GeqZHt^bZ9Z-$G$XX!i;rP6JW(v],xxzzE).O%*G6+3;Qe*8@6Y_lF42oX_ZDXjQL4sWwQLN3$-X9/6R*DQrV(u[dcKv#olSGoYq^yHy?og]%y)=ntKu*5(U?z-5D9m&U+GQpUB8_O4H9p?rFreW!(4-!aTXr?V4D$vh)2/n]Rq4K9t#@te9YFDfHfok4-v3t25Lf#qf2~cc!_&U71JglMvhMk#w%jvc($(35Z$g.oj7;Y@m864&6iD*LrQSR=qI+/2G~*5Fcx7Rn_7MIt@a,B1f+4;RA!$iRUH[CL[B.cfQX3#7DpP(be^8@0T6H6J)G5VI+Gf;(@,LNV!79pyzFrKNLu)B:fCJ[Or6dUdlv8B3dNfTl9_=m*SB,Oq?!0.%0IxcHK-iOo~yrn[IC2T^Yvf]Y+^GG02:LfS73Zo!@_kp9VZ)DUcvr(Djq~e?2PfPqP@*6v#WUSwDz/V/wf?KjNL!%6b~v)okwnpJVV*ufs,S[.QZGCC$M;"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,2,14⟩,⟨2,15,14⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,12,22⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 57 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 57 code = true := by native_decide

theorem sound : ∃ p : FanPacket 57, Exact.Certificate.CompactStream.parse code (readFan 57) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block053
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block054","import DiskCovering.N26.Residual.FanTopology\n",3213]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block054
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [4, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨651, r"00C1&0ssYz2L/TMG,MkX1OP:0!R,J9(b37t-o-fY=$u:Dpg]Tg8YD.iQlv.Ybk5uvsZgOhTD3_)maSN?!Fu(_Oqj7;Kbf00&:%T,ty89GC/dcZpdbwNfD!g/0B5C0M,VizyLCYTYQzAKD+mKUAOwCKKpE?.Bl6]7&uY-CAgy8mOM(E7hyfp[5C(hK2:rWWGvL5Lh&Nb(-_C!&LI6kc1OcBW0za//4EeJV/1j~WAsj#vG(Zu//(+U&GX-C^/a3Bt7aZ&rvR8ip[SCn+DbUGXMRIDVn4%][,7OWo:1//jQ)B/xoFD:s-Q$,DNC6$zKnm[+QDSyF*zsEZXTJjpm;vw+ua&@WLPBR9M0Y+]KwlQ)Q0+YKS:AxZ32n9uurQ-&cY+ep,UxsIc%lFW-*0.%k_v;:NdN;QqyQD(lmKUWPyyZMS*a&7Y0Onel~(W2t?]6l+kS-r.=IegN4wj6FMg%.h4oEwf%JWz+-gYZpH%onJ;[PqN2+~S?(N)nC[KI([#02)*1;nc0nU22&[nhNOLdXiv*$=Q#MMBqE[S5xbO1i,paFML03*GN0R7Z$3GZ[gZ+ja+[:6T/,Dl7P@db9fS~LMp5uge8jR04?/mS0OKpXC~0M~XWsdM2v#cG$SScTxuO8!,.6^1KLqgAv%fb3qYdZ.WP$a%B1Kb7jSYPV*b?E5uzKIUrDYQn4=[vXswJDaNks?AFg9K[x/.+[ntwH1-tMsK-/z1p+Iwu//nnPchN@v*ut=:;&Cf.E7:eyZRnvh/X_.Gli/3X!s~zidwgzR)UM-E4bS6i5JlqCf)gA?/By5CQwefD@+^0N(pZ2lt9(JG@%1o%opm;.EKVeyBhb=j;KvN]^M7RDd@$qyet-AP=KI0EfKR1Rcz/ChygVFLN$H[@Xa%f2)uQpI7%yS[UxGW%)DYMSV01@CNryuY:;1[_#lwiu)$9JM?l5UQhX7@!IA?zN!;)KmaR*-]XI)mmmN,lKDUa$G!qyO[WqB"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 62 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 62 code = true := by native_decide

theorem sound : ∃ p : FanPacket 62, Exact.Certificate.CompactStream.parse code (readFan 62) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block054
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block055","import DiskCovering.N26.Residual.FanTopology\n",3191]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block055
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [4, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨651, r"00C1&0ssYz2L/TMG*lZH0]~WG!Rr78(b37t-o-fY=$u:Dpg]Tg8YD.iQlv.Ybk4jPsZgOhTD3_)maSN?!Fu(_Oqj7;ADNprXb:E,R-kl8C/dcaKtLJv07vZE13r_?JV4Tj+o_ixtUw6-VE^]/0UyJK4Eq)c=dU~sa.m[@-Q%A~1OcCN1b.GKGw)s;;b[5w3.Lm/br1%A5CnLG5&k=4&&iO0*Q^m7vk(G5m@Ql%07uN39w7+vNAko0Wl:na#pYn21o/YokN[V7KmzRSi=NkOp[vy1pIukiH=z(rY=Q5ZL$T%QFH:anC(C;R)*u7CTciLkj*tO6JU^BR=c.*X.N&VPkOMnw008aJ00rBS028-M05=+!0FK~.0bRim13QW!2mtJ0NB^4DkN@ugC-)EePyrpy@oMGJ@n2mrGhRQ5&kH,w=AMh2CpAp7b%THB2X!Yi0G,ev0lPXl0[[P(m%garGnqjNrtp&VKkUwA&UP14fNIO;UV:S:%;_/odhYa+*p@U*,!G8Ac7I81qS=a1nsFHZdA[N7HJg^gK=v6UFS)GLX2^a)WBYxL)O#]VuUJ41W/,GdfD7Hv04Hlj0Nvph1$T5.8QRleUu-c)9pN;rcEwl%+f[r*cvXNSwRQl%mDmE?7hnu[Wq:)_mH@u]SOdMeU/jD0fJNJzAP0JFSOA?mU-_pNfD7B*0AG4@0bRZJ26wmEA:N-0mv2CTJ-4G1ceDrs+z_uPaYTSI;GgaL6o:/85+DwDNPs/xG65HRAb/gk6Ce=yP/E]HLI5Xn2msynAO&~DfEnDC0AF)d0v+]I33oM!BiWW9zkOJM,I-O#cSXno^5qRk9Y%hOkN@)#kRr4E+5e)Q@EVdVbREcVKml(I-s6(VUyuPC5nuoT0Cj[@zyg*aWB:x#f0O@h[M?kJbR#ah09"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,4,16⟩,⟨4,17,16⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,7,18⟩,⟨7,19,18⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 62 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 62 code = true := by native_decide

theorem sound : ∃ p : FanPacket 62, Exact.Certificate.CompactStream.parse code (readFan 62) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block055
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block056","import DiskCovering.N26.Residual.FanTopology\n",3273]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block056
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [4, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨669, r"00C1&0ssY@76t@bG*lZJ1OQ_V$;X6H+1b(2:FMF&[T6njNKl^aNR1jKWXV#bp*y!GN^dQkSg~5Q?~-v6v0%Y?n:I^Cx94cl2P?-tgzZ]]07u!f0iKm2KJC.m?(qhoaHt:*Sb!1uVE^]X0FTR+13ilbID$opoh/9gTp$E~a6lRE03,J80MB~yAIFQrd:9A-2CEPTVh]vzKnVW5fHUOCNBQ$0pEhCu=7aU@G!Ozm&:#%=KoRFo5yT:#cYgFhP0zppc1rB0rIQr;Z^G#MitI&ke.uEh:1eL7OJo2Jn-,#q-Q$l52msyGp=sgp:vXN:*7~o%kN(F:c&%.gei%RO]=04$uHGdXk1y;f/gREs%^~1QZ_%WB0e0b,y!yYr]pd=2TH[~901og%0K35u1n(3-8=y3~j[BtTyU8E[;/*k]ywZRS?hy9b(J%oHbif3/j5L$Z]He_WItsJxRzhCRliDY#r$KtMdZH8TcUY&fr:T0Vddh9aDuU,ir%HOudc$ivv+,xLhf8]=dY-,[f&h2BO#l.UXaL:PKn3oi0AG8P0/uZX8Q%ra4),pAcTuzfy3L:o=NED[vRhSA6a%dK$=OEfvd99*Tu+1QXw]%;*IPUt#XAwIqgD*:W0k~wOzcjpomwT@r3GQyQ]@6awPhwkB3uV*52b3e)sA,P/%k,2J6Ed~R&%?xY8H1d[d+M!SAICOl#$%c;V76[RzSKVN(a+5/IYL+i~!:fLLKeZ+p8nsPc$./Mt8ebcC2lSUtY_o5%%p;[m]BS52j.ihlBN7:cSaUKmqT?03UcD0K3Hk5#NXqe(?+r@v$17zY!n/-*kJ1B!~h1q(BbuG61K3kOce5fGgk00iOL#4fm3SYrNDT9sHpH;/;sSf2u$q[BDK7YY+*0Sb$I7!~$-gAQkue0Jpst1)a]hGVk=sk8[j.[@+O0^LhP9XTTSJJMuU309T@t01.m2zdb*~RsNO!@?.Lieso)JuY,T),S[vo-V.$j7Z3mn4!FPp0Hw$P00yp5Ko!gLBh?3N05gd"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,18,17⟩,⟨4,5,18⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,23,22⟩,⟨11,12,23⟩,⟨12,24,23⟩,⟨12,13,24⟩,⟨13,0,24⟩,⟨0,14,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, Exact.Certificate.CompactStream.parse code (readFan 64) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block056
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block057","import DiskCovering.N26.Residual.FanTopology\n",3273]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block057
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- window, original cyclic data [4, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 2]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨669, r"00C1&0ssY@76t@bL]u9Z0]~/UlkETmJ)Vz8:G1e@pO44W6bK(bqeO[cDpZLP;a9oUDpV*/R-?N].*QaKFkZcKlO[,!+B9a(00Axet5AU9[!,OW(xgBLx]!b~LI6kI1Oc9.0zVEF4E3uJaRcHYxmXYcv@J?@(10[A07vQ40iNZ-KW?6q@pcBFc)TDCfPfMF5ddewfFp/CNA:FvpC&:8&zS=Pvk(G5%peT-fD!+G0B6ylk2,dNAr#?O@o4uf]s05J*JluJyFce,44UfBsyg%izoDaDYqdc3^Bv*vmd$l&&I8!~f7IEoHN3^2b5r[9TZXm3,7o+%:3]]Ai~vm7U-_2y03$ZM0a:-449(A&9h-B.5BHz^32!qY6F&dF]s:E4TH(Mirl0UciXz?ZZVGAttNc,yjJr0MAOH-HKmb^EpaC.QKm%tq00@:B02Q4R5,W42u5zqxRiVIoNw=]jP[ygB3)Pc]4aMoY4!w)jOVvCKU9CC2oVpX%Q[TLgE~96.8oiU&Th)[SJTm3FIKA7^o7D_[hL5zpD^C_qCai1ABbGwyMea:my0RgWK0Di_@rY~z:amXw^E@Ox,A2[,s=echXWzQbJR4RN)@nj6Ve^kz2haesBR~kxjQ_4uGyt6P&-xVAKo8A]06R9P0Zj6p1oLXN70*i0XFRJwyxP40vvTwS&r8q,H#0yW@RRo)(/,Ac&Cm&Rw;HS&,2j@6ASJ!@d%fDSwPQY!i[19nFSly3)uSTaSmxdDydSFCRur1f&vAY~-DM[Xv^$S!QP+wFh#JC_C?6dKIe4OLiK]W]%TUewSK/nI8peI_?zhy(c@eE*te4?8CuRDPl4h:.tZ$AN0ME&q024lh0NKey1.q.1UVc!(vzn#/pVcq^]HcH$HH,laEMN&^V*p1wm-%_Tz!/Vp0KR8j2Xp%7Ihoin;CQaQfA$OkbKz~[Q,P/Q(0=lg@H*H9zu)b5U-syk#sCm]eqaH^pMU=-690e/]925DQEB*#1Y/Li06~xdfC0u(ARhtw)hK[O2#y"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,1,14⟩,⟨1,15,14⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,20,19⟩,⟨7,8,20⟩,⟨8,21,20⟩,⟨8,9,21⟩,⟨9,10,21⟩,⟨10,22,21⟩,⟨10,11,22⟩,⟨11,23,22⟩,⟨11,12,23⟩,⟨12,24,23⟩,⟨12,13,24⟩,⟨13,0,24⟩,⟨0,14,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, Exact.Certificate.CompactStream.parse code (readFan 64) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block057
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block058","import DiskCovering.N26.Residual.FanTopology\n",1788]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block058
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- attachment, original cyclic data [0, 2, 0]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨291, r"00C1&0RRG]1@cBIGgBKB0]_Kc(]TU:@uFlCGGxJn!)DDI9y)a4K!NAaBaG1?lqgJ=xnjjiOqeiSY_unm$4-C$WPJJKh2eP?oQNI/0B?(ypNJDNJNg0uJP$yC#nR,wNvw&MGG%dZGT-C/Lf[.mcI@04rxMWFwKiL$me3APp~US?8)N0Q1#N=lzO3D[g4_^(Nn2j@uZHJtLAWHX6js-8YvOp?MQ%zfC6%=D+W4b)05@t@0dGbS1m4Ub4ZWH[BYZS~R[@uM&Gg~[+v(&0H],^wZ?Qru,?c(7zmWhGvLXO2lSTzR0oV.Y%VBhb9VRy(RPM0YC,z0;nR*Z/f[w*10Cx,C0QWIq0JlM45x8Ao54sNkoxtw?))#mHuLwjQw*Ub,utE:hh#=cRN)!KIdH6TK]F~sfjqp$!@$WGl5CA7-dO!jmQSkr]0jJ~u00.laK,P/#h(Ug=03r"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,14,15⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 34 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 34 code = true := by native_decide

theorem sound : ∃ p : FanPacket 34, Exact.Certificate.CompactStream.parse code (readFan 34) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block058
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block059","import DiskCovering.N26.Residual.FanTopology\n",1844]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block059
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- attachment, original cyclic data [0, 3, 0]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨309, r"00C1&0RRHE1@cBIGgBNG0]_!q*Kq&?7(acs(W53zP8:FDeDUL@5+n#7&NoPrRH-IQ1.RH!G,Szx!,mb8o-,BvKyV+/-yIpX$W9Z8H?d06#0jW;3aEf5z.;*jED#EQrR(-8%(*AdAv*&=#k.hC9oZuN0d_DP0(Pgs5T3[th$[i&KNeHHXM2!UB&uy]=tY^35%5V/qN(KC3M,=FC&=)r%BU9X:t(N!,$j*BDxuyVM_^I(eVA26s*0J5-6Mj,!,xP~rw]/.Pap$#9zY21AOIELKmaqohyZtf5CIPS021s60Zzbjm]*w~?AcjpMBKIZW-XE_=R~=nM[e:figxoa?e-mXMvsc77bl4Cpt2AP;x27jtf[nS,~l=k,~qc),~oGK02kPe02SL40M5d5jcy~D;(5nUYv^:p,=pL3D@E;hBMqatnVWKN,ss*w*_QhYc-#P_#YaoS09&T.KmzX&zyJ_x+YkU/JY0YQknaj71jC$2"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,3,15⟩,⟨3,14,15⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 35 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 35 code = true := by native_decide

theorem sound : ∃ p : FanPacket 35, Exact.Certificate.CompactStream.parse code (readFan 35) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block059
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block060","import DiskCovering.N26.Residual.FanTopology\n",1917]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block060
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- attachment, original cyclic data [0, 1, 1, 0]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨327, r"00C1&0RRHW1@cBIG*cWG0]_!a=%8[(Iy7#4*Q,]Y,Mcnx58u0XNQn]zwmFj^EL5pOg9Xc$nlxm^:BEN2&z;MVVK5jEni42Nh]R(td@aoO$Z7_!1OT6q5C-8/KM]!7fY,zU@z(p60+d(y;;W1DG[]N[U-uWezyj;~pqP6c@9H0$Q5yRAT)pl@+;/8LL.ZOsD3[%Gg0hGg5G$uoFdrplOUfWuK(AfC?L,bTGbn*!0:!5K8TMvT+=b_N3ns(t9pSk^yTh-mcc)+g;=z!2,yeVmz90Y*en0:#]D/T&0_uf282^[&$N):QU-:;l02b?fC3bofcR;eMWiJS.$VO8.l,;qdh3IpFZ(7mbK(3^e#&2DbYv^CGA6]KVJ0V886S0v1H)/BgUf5--@Cm_6;TBCnVlco8A%*~FuiL-?fStr;v6?e5Hz5!Mj[)GN,!K3x$l[R+iLUs#l~TFaTDsSVyVr,L*N385hoOVK00CXs[~VSqmH+?C4OoBz06_B[ztWqSIu@lS09i+"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,16,15⟩,⟨1,2,16⟩,⟨2,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 37 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 37 code = true := by native_decide

theorem sound : ∃ p : FanPacket 37, Exact.Certificate.CompactStream.parse code (readFan 37) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block060
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block061","import DiskCovering.N26.Residual.FanTopology\n",1994]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block061
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- attachment, original cyclic data [0, 1, 2, 0]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨345, r"00C1&0ssQp6$S+aB10S*2LLow2RHzBqKPDeG]XxlFFfOoN]t#6l@_Gut5vviV#Rv(cCA?nyK;2b[_eP1!*E-^(Og#zT$UI5tsTd5&xjE_.,0,vhyfp#KpFejJ^JNHj[0Wr5CncZN5lvpL4RQYVw^7/+RhdA3Yy:T*t6_Ymed6&0*.l+c369Q,Mt_8kgc;f$dbn5mvK-Ps55._tq6U&r(D(.s^;vMY[BFkCD&F4y8^^-n?kwal11I2?3ct:X59/=hfR5Ky^?/Q8MsN!ClcP;FRu*TMs5,t)B*3P=90Kt#%.5!TGub/V7SI=Gis@&kE-dBZc&:r***%[V#9NcoMyD(-qW#qv0WoK8mjGY!tu4K;?u:_vR5[wkxF_Hp7Gf%vS)48,8:pzX4~3K$!V6jn9&1km^1&Kd2TZ@GQk$%5v+MGZ),FDW@2ymV^&5xt:wJT.PA0:;f^bngong^me4aGw+H6Egp%S/9jIAlY69sm+fOa19k5o6S=Wr]2#+POEwEW]#[Gl*ee~VLzdQ,2c=rZkMwiWM.SK#m9p,(B?[C,vSLmH,]3lf~iPY2ibx]j](ha?6VP6;KZ.L*e&QBdxG+4#!,fmw;6Gv-D0mt"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,16,15⟩,⟨1,2,16⟩,⟨2,3,16⟩,⟨3,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 38 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 38 code = true := by native_decide

theorem sound : ∃ p : FanPacket 38, Exact.Certificate.CompactStream.parse code (readFan 38) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block061
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block062","import DiskCovering.N26.Residual.FanTopology\n",1994]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block062
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- attachment, original cyclic data [0, 2, 1, 0]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨345, r"00C1&0ssQp6$S+aB10S*2LLow2RHzBqKPDeG]XxlFFfOoN]t#6l@_Gut5vviV#Rv(cCA?nyK;2b[_eP1!*E-^(Og#zT$UI5tsTd5&xjE_0%zg;ct8:HBl6t0KZ@9nj[0Ws5CncZN5lvpL4RQYk$a#3+RhcW3R^+nWCty$@S6L(0+Z_nTm8Fw.,H+Okguy0tF?x3194Dls55:atvDFD3f$His^;vbY[#9Or1w;?y8^^/n?v]U]GHvQ?3ct:X5By=klA=~y^?/Q8Msa*B.9_UudfW-Ms5)4(8VvPFX%:X#%-[!Ro;IDV7SI=GirieAxj0yZc&:q*)OM9@QP^GoMyBk+DUdRv0WoK8nPs=]MWUqFIbk~vT6e9vcgGZyz$vAvS+vg(@%W@LPOe2$!VF8olA6E5v+Sr4^+5H#$y_aL/CSch3]r#yvqbz(qU!grR2QK.PFoo+jVEX&9_sXme4J5v!)k~l/k9K9jI9%S2j/Y+fOa19k5o6S#JoBsjnrlEwEYh$jWceee~VLlspNic=rDZMvEA^.EpLn8HIg[2H%2qx9FW^]3lfqiPY2ibyEd=)9XGGd7l^N50ssU&QBp!G[;$7,fmw;6Gv-D0mt"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,14,16⟩,⟨14,15,16⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 38 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 38 code = true := by native_decide

theorem sound : ∃ p : FanPacket 38, Exact.Certificate.CompactStream.parse code (readFan 38) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block062
end
-- N26 declarations ["DiskCovering.N26.Residual.B14.Block063","import DiskCovering.N26.Residual.FanTopology\n",3291]
section

namespace DiskCovering.N26.Lower.B14.Residual.Block063
open DiskCovering.N26.Lower.Residual (FanPacket checkFan fan_sound readFan)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

/-- inward, original cyclic data [0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 6]. -/
def code : Exact.Certificate.CompactStream.Payload := ⟨669, r"00C1&0ssY@7zPCdG*TQI1pq[s$:jh9+1b(2:FMF&[T6njhK7QIj*g0omX;x^.-j^wrlO*ruBxi0wz9IWzPh=$#/?qB&dSQhp3:6J,~a==ZEdZoAVvA=o8kb=gaI5t5%-&Lo~o#TxT/H!xPTG(!~veV0yu&9?K)4UwXpyrTL/R?03,Ev13lHzaRqOP;!FKNA?/D35C(iKNAmK*d~9L:4c[z3lpqM/0FUkM4Efo@@4S+_T0]Vkq#z9X0FOOAjv)x*AY^eIYu)^)U-qyLj$/4YRVB_4MUpUY$hST:VqF%9+9P1lH0ED);bB;JvOn&Ts$w=),B$:(B6r:tw)u73*K~=^FX9I+j~8Xqmx%yl3VqpKGj[r2e2a*eSzztkw][L.5S,.roY:vechEw*5PwwV)TQ4-g$zNj$P6D:7+w=m(L&7A]?Z^y72[(.94xa@3S0M-,c*qML&gcB#qW92/SvNOGA5Rlt]0?&l+eRjpm_y)PIJ:k&ji[14L:gNC^C!yrk/1bd3hKHR0f+49%n;n+Fm@~%!.]$*)nuf+G*k-Jk=51yx,=wqo&;vZzcqBKs*[mJ9f8_WK*mM%y.0S6ZWYT,bFk6J9)oTCu6Er-#D=@Cfb=qd*j^!s%0Zn7It6*%OkF3-$.EgO0+C_Ixy:.Y=I]]Q(7sziCexW;4d,xO&D;]P_cdO-)M]qLGFirHa~2o+i6gFR3V!Hf_k&&yJ_G~L]7h~+o._f[Ke6_MBntJ$m4CTJF8PQQ3uLgrF1?4JFHPNQP+#WSk*i1zN_G;L^Pq4Q1I[y[;X80PseVY[Ez/-+wM;ilo~2Z5:j?yTkhot)Kawa]MPRaKQB/!Q:%K#5]BOIcM1f)fglPm%?*F,$o!y5qD80%y(v[jaPp!?qDN3Z]99/J6!N4?q)Aku/Bix%AAF/tsgtiw3*S?cNj&M1X?]~C47,-.YCP%@suFVuM)u4.)jw(y:X9Qx)#h~E;DtBf[l&e(6pD.4&(qSep0Oe*9tqQ.aD)1:p1CHX7ld6y+C$d4[neij7p++]0DtbmMCN[%zt^(6o)2!5z$6]X[tFMKc4xTwy[6+lnD]%wXWo@S@^Kn(dgAo.d$jlERj?CjhM!s&?sZWsHEHZp/VO.)B^V-O:1)IrR500P9;ee+;^1~:6(r[d01"⟩

def physicalFaces : DiskCovering.N26.Lower.Residual.FanTopology.Faces := [⟨0,15,14⟩,⟨0,1,15⟩,⟨1,2,15⟩,⟨2,16,15⟩,⟨2,3,16⟩,⟨3,17,16⟩,⟨3,4,17⟩,⟨4,5,17⟩,⟨5,18,17⟩,⟨5,6,18⟩,⟨6,19,18⟩,⟨6,7,19⟩,⟨7,8,19⟩,⟨8,20,19⟩,⟨8,9,20⟩,⟨9,21,20⟩,⟨9,10,21⟩,⟨10,11,21⟩,⟨11,22,21⟩,⟨11,12,22⟩,⟨12,23,22⟩,⟨12,13,23⟩,⟨13,0,23⟩,⟨0,14,23⟩,⟨20,21,24⟩]

set_option maxRecDepth 100000 in
theorem matches_faces : DiskCovering.N26.Lower.Residual.FanTopology.boundTo 64 physicalFaces code=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : checkFan 64 code = true := by native_decide

theorem sound : ∃ p : FanPacket 64, Exact.Certificate.CompactStream.parse code (readFan 64) = some p ∧
    DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true :=
  fan_sound checked

theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (T : DiskCovering.N26.Lower.Residual.FanTopology.Realization D physicalFaces) (hm : D.m=26) (hb : D.B=14) (cap : R≤DiskCovering.N26.Lower.Exact.workingUpper) : False :=
  T.excludes checked matches_faces hm hb cap

attribute [irreducible] code physicalFaces

end DiskCovering.N26.Lower.B14.Residual.Block063
end
