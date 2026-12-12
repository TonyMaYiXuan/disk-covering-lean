module

public import DiskCovering.N30.Lower.B15.HighDeep.Rows
meta import DiskCovering.N30.Lower.B15.HighDeep.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.Block002
open Geometry.Basic (length)

def ids : List Nat := [96, 97, 98]
def payload : Exact.Certificate.CompactStream.Payload := ⟨478, r"0RdA(3.(3;9UBl1Lp2~D1pqQLz^Q~xJS@GDBfw7q9,syA-M$3S@I4r)K?+D_cHIkKbJ7/vycR6_7ZLJ_?_.$aai3Qe(Dw4L/P.8AIss+HPmuQY;Zg2=/.-]7dFz**.LIm=u7@FhhPJ]g:&?$B7fU_saTrGAN=L*8Zyjg^TrH@N!Se%QPFuzc6$@4-]V/!yh_3h4-LI5jjhjM(gM^NvOB5g?Z60xoTOf@-+*S:^5*iCdT_5X(?-KRJBjjIF%%2QBtnl09RFhqarscg)usRBpY+:jj#7L0OS=DfCMQ-.?#wfdu$m,9,)L5-AMj6~#f)y5:lvzi!r?#G3haPy;SD%bVuIItigLX7@l&jCArZ1v3#lXd7)1r%ekfP735c.UQRJww$!6ggy&MEJR.R-;-VU?,+:egJYF~g,:XA%,CV.fXlVK5V*sl^!Gs(:RQVhS]s5b;D^1/v,&Q;L;=QBYxhk/#e!)T#_8Cb&(8nfQ^mZyq$QFCJe5Pp/iG5f5^DDybT4Zja/8SYWGpu.1JL&I!j^J7N-VCXG!Yqk:aD8(?o4ln_]&RCdYC6%E!nmw7,SMN!Yc2@R(uduDT9yjjT;Hyer(n+F3~M)7oH;2u25Bi9:HZUr]X,cuGo9zA6wQ?U[YPkn?)79Ek$q9IOI08Dd_h0_nmaKtVH4U2?,9u![3$^$@#aoi(b&KD98a3kAZovD?mS]vQ,z,p(2Db)~-Mxy5#[UrYF&cm@(ygttHbX-/v2qTsV7/*/okUf,3NK(.Mc)Zai!INu[Lz-E#hx6?%jP?_86zJ5rE[aVsZe#!uu7(^9wKOwhV0f9lEAa$:6v^WIUUJ@hN,UH)7Wym7K(Jyc0:*=.Gx7)kF.TPRITTqYY~_])7WWh[A;[25R~buRHOO3%EiFk#R,)n9.(td(Ccr(g.ml^r%RG#nA9=T=ZsFr[KG^8qLm-!2Uqh5!uLvdX];2vm%l.4F#X;L_x=%a.7M0D3q0dw1hCpjC4f8*9?y[1_j!ed2CK)asfKhnZ5TiC0.dvMq*//H^kw[VS=yIQd4hsBe5HvGcnSVe^oQ~T:URybREo~1LT1q$qf%a_iDGE*o3j2n&nnPN*4&~&r0j?fph[YNnQ8rspqD#N)lH5SnrPj+QmGB@e$SHuZ5Z?(WulK8Evx2Sj?s@E2dljy#JR~oGOFJ$2HJgsG4ik&ud--p^R?%$/F,l5@(PYAg#kz*Z0ACQ&/FN.;:5P1-7PEvZ4prW5+lg[v$&ZC%A(,swExx9siw^M$GiXt(5Yvll+BH.yG/0BI:@;xTh^Yq0:~p%6?PMw;9II@6HXYf4?B%!Q5aAAi;+tOHB/Ru?Fg-fb1V!Q(RXHFnb;8iF]akSUh)DsY:s8L?GeH;@Yvlb*;[L3J+Bx;y5zQou0[-Wuhvzb+KXT%QLb4Qv/XFVR?!q1pfLDwMnpM9D3F*XpR7)eHXIq8ho4o#*YiTlzsyr3$Hu,jAP4*o~-A^p]-2/W3UV!jWlgV5bn/-2GBX(N]!Qd1%LPtF~hvJL=6(Csfr?JMB[haW=SO%A(kjj=Wv*C3gSF0_3xit5v/r!L=N]9hvFRB1mxxpIVqs123Q@)g_O~@Pw34^kV-z.Ix$f.A.R^;A=lqOj[bLs^rAVoSAD.Vr1OU#vd6,Ovss~A;9biWm(NP$%v=PZ,P(m=7r(]~Mxk+9Hx5m;0FVTnQvtNyL*%ngE^eCvG.Tp3T/lHMkq]7Oxi?p@CpqLACURfPZ=9T7O.EL:4[O%i#[)$S(XQ)T1uSd]UC=N7QB4oH7y7AOX7fC&1?V;uY@rdgdxEMf/9U@:Mv2@6PRE.^6I:k$g^]I!LMVzLt:Sq!t*Nd*?]8rj.hTc=67dJ-Kdmua$[7208WH725YMr!/$-l3g)9a76jGFF1YJP@.Nn+FTE#1FnR07m"⟩
set_option maxRecDepth 100000 in
theorem accepted : accepts payload ids = true := by native_decide
attribute [irreducible] payload
def block : Checked := checked payload ids accepted
theorem id_map : block.val.map DiskCovering.N30.Lower.B15.HighDeep.Row.id = ids := checked_ids payload ids accepted
theorem size_eq : block.val.length = 3 := by
  have size := congrArg List.length id_map
  simp only [List.length_map] at size
  rw [show ids.length = 3 from rfl] at size
  exact size

end DiskCovering.N30.Lower.B15.HighDeep.Block002
