module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block015

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3099, r"2mw./lMfi1mIagrm.5alk@C^ki3OJhj^GkehXsWNkOhhb0s#O81@cBILq$ajWHK-iUML:[6Z8GlfE4vpRoZ%,6rg43XMvaowIC8E,d;p;hy:i,J&fm_d!8o),J4(Sd3sfTsh+yGJd8kCe&=ORTW.I6p[V3V16!]n2p$(Py,q,YL8;)kVg$hez3M:E24/,wH!cAp3L!_IiVtHDQ2^:J?DzT4c3@f9m@,5tKi-su]]rDe.^~~LC.q7vAte#16);XbyJnyowJ43/iJX8$n@U1%0mwj.2m&F5k+~QNZ30Y*AUF?W!2/@5c?el2I1vjYCS]C(g(aS(A#Cz6DKijpr(,yX[f;C*,Sj~48_Sj4Lj1uvN*TMAcd6(m9z.@9]Rj;(.Wz(nQM_wiImi-pq#,v0ewBXK;hhi1$N^D3&~ah^w^mrqI7B?)E_(e-xiAurAP1m@Ko3C/A[Czt7zqLd9@_N[Jb)nLVL(B^#0WtF0bzhb=bL7e:mleS5.9UYBhY^Y;(p~1tUyldAQuQ3+cZE_jeLMueu3s5b[U?-p+:$Tb&2=[jenB:K!m%Bf)2v]VJMx5rYS/JCvvaZL+bX=uXGDRQ[#p/7wiF,2w4D,enGSdBpF44SccFbfrW;(2;hybH50CgfWH!WfG?B$=?+#FmLN/0LRV,FJGg@05DYVUA&ZFvT*~4HFCc~lrI_LRqy*srVDboJQf6Qz2n2x@D=qY[RzL[0tbh:0G!?=3=L(h%1B1ANy2uj25(50es6dn-J2NCJLa$RD5MV&ON^4Q4sFjH2YAYZduI6YOAUF?W6:&RSG_LxL$gHf!qAO5OBA7F=Xn?JsJ9nspWHL8]*J^JukO3S-KocbkgyR=[fHUGQ0SO:nQK8%xSyqL]2=njo=F2Vp2pnIDL^wvsV7UNsnQMrmL.FE-T$$qN13k:b*I9%iSc].uu==i=f-LDV1Z-p62,yHD5wZYQBV+)q90&u_SpYqVKwp;Qh!TVXA%~9UglvKV2dqZW4@J+m4_lvXKf*RZnY;U(EU_1%LKzT*6@x_!9I*pJIbsGt=n]Ty2pX3g5HbLdKx6;Pn5$iSh6_)7fv$,!10W5+[6.~GfS7=aG$H~_WC6GksgT;NiM9sdK,:s_bXxE,o(84B8WaSJNRE&,&RaYU6z&8Z5HSG=E-I-28&HCX0/4*f2nE3lcy^yzktdiSn^XK_Di#nN1)#b(-oxpg@CWAj2-zhXga_^P6IC~PLbC)Lseuq609FJY0IUc(0ay=n0.a+D2_D823s]4YCP4/v@^y(SD8vlNZE6;fiG#UT#]6J72tdMGkuY]5z/5d;Ap%gu%cr1qBp3*Y0Rbprav*322!X?PK:R!%Q9H5(9o;ABIY3o_a)7G]Ax3WSP(Zx&L/b_n]?SD1)FjGPSb=My4J!E+D*6P21O$qm1q/_GW*_=G7c:w-yHl8gBb=*ih#CegE+qx7DnoEH09ZsV0H+992fq,q4@F~&0+:R[3UGyxWX_sAAh%^T4k8d:!Ni?95)/dM;+aZZF9.jU5Q-?p5,)gLunThFV1,PNG7&F;5RsrJ.uiC%huLEgdgfrjN~nu)KowCRfVV.E0Hs8H0ZNGZ1q~7Mun-)3Lj~bQ2#.&[:K[B/dmsxoEEDpIOnvl$&-jlg1AxIQx)Jx%dLm:6Ohm]5/!uXG(GwsA0wzEUXiR[-z![P5kO/]P1;Y*s3(*rGm4YTfp=5Kp2~-]445UQJB9MucSko[41Bd"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block015
