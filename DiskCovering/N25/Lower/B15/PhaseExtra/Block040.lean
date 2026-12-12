module

public import DiskCovering.N25.Lower.B15.PhaseExtra.Model
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Model

@[expose] public section

namespace DiskCovering.N25.Lower.B15.PhaseExtra.Block040

abbrev Row := DiskCovering.N25.Lower.B15.PhaseExtra.Priced
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.PhaseExtra.ok
abbrev blockSize : Nat := 2

private def shapesPayload : Exact.Certificate.CompactStream.Payload := ⟨227, r"00C1&0RREx1q1?EBSZxSQ~&=Y$8i7!&QgFAZ^UdmHenoLKcsEOWnzK;&JY0pX+=owHLB8tn%8R5jjOe:M)uoSEPkEtx/M[,#VQtK(x&HhQW:QwGfY&aVy#MTs;%]wo6J)c00F_D((!-qfu,UgYy/pb3Ra~$8eVoO5H!356hWo$gM-3!0%ZG"⟩

private def pricesPayload : Exact.Certificate.CompactStream.Payload := ⟨398, r"0RdA(8~@83A^M@eLpCHM1?[ns5mf*K=o[/88V45-gM1aG/~2/vk,$LFEk++crOVnd/-xiBUbtl%4OuF*Y#6CV]Q?hhcBPN@Y,zzQE~yqkK_QyY6:pEDCJSTty;D;m;pzwk1^?T#[T~W/QWQ~gtV?mor(egisA~1F&=!Plmm9$TqETCQ%YJ(mnsGFE]xmMAXhS2ZVRsQ2$f)Fz[ob(ot;+#5!VWZmPLucHu)fK33C@nRXyraf,f4)^AUh$a+zNPyvvzoXB0[R?VHe[mggt%Qp#X1(wx?CPw[QAgmbD@D%dgU2Wn~eEVp#BF/&/yW?!v#kr($9Rautd8F;cUtYn7Au]wwpcb(*t.YA))H9=0/b$~dSSI@ko*/^(17H@)Py9ENDF@?iG!8oeTdCUT%Zv^Fb??_M;Te/7PO-APUl[$Dxy?nEg.7@w+0xIEOtqrt==4B,G_]==JJU==5*.Te,.!F),skL%nOCyTv+i3LAa-4FS&sYf[gt%R(mA8]0%2MtId/z9hsK6F0.&lzh.(eNgGp-a0N3X2C^5JwpDapt:5KTDD;@:9x^fAevKm6K@d3y1aWmwvZRIKK=oUHH%gy3kozK+-;)7ec.A/?Ihdp+-o7ts7gSo*e_xpr,lDT[GFk?1d+0%*HLaFs(F@R/~;N8N+xZZ,m)KnJq~A4)+xITQJ=FD#RJaeG&rJ0bXuODk]ee0/,e%aVd/a$Q09L4@oo]b=+ClXJVC~vM82ecBR7@RA8Dzj6jt&rvb8@$3Wj.A.2MGMRMa8tqw%^QA?S^F8?R0&Qy!@^Jv;vdOej%1~dNNV*ar)[H%yAUr,#OG&Z@F(xdeob$.9HV79EYe9uiLt0K+ipM[?FZ1rGPzFKx(!wlqj9IHCsG3*aiV._HjH;c!ER3e.Tha/rL;J#B+7:XT:[3d*sfdoXytEGLOL.rt#&ZU(p76^n]=GB10dj-m&2=uj7ziM$ZxhCoI&o:99[KyXhFmc6VqMO2+JP(81m)Fl.ihY,,?//Dv3_;lrf[RDH+37)IsGBU)qtlkjnqo[Q8,i[8,Ok0mEMB(sDX7PWSRI~~)6]zE@#L4xK)^(?V=Tg;B[Dci[4Ik0l;z2l@G;a0]S)rn#qAg3$G@Jppi)d0imnAyhl/lrEJ(_=fpYr78_JNQU:K^e1WOQz0=f.Ps_PiOvqK03g#&C1Q~)SgYolv)0bTe7TrdjO,~#1]K9;k30~Ls3(EJOaMTlrQQ_tj2fNr:u,C!HvScgLZRrCNlhogZ0?Z,3rPns)=dh;L1:[Xu(NcTq61O/zwt2kfaAAnQ20H.ITY4[/3Fbg&T0~Ls3sdxJT,+*Gj0L5S!H&_+@=$^;5@y+4+4b_m=abR4qcJjY!F$@mR0^mHW1e"⟩

@[no_expose] def shapes : List DiskCovering.N25.Lower.B15.PhaseExtra.Signature :=
  (DiskCovering.N25.Lower.B15.PhaseExtra.decodeSignatures shapesPayload).getD []

private theorem checked :
    DiskCovering.N25.Lower.B15.PhaseExtra.checkBlock blockSize shapesPayload pricesPayload = true := by
  native_decide

opaque publication : {b : DiskCovering.N25.Lower.B15.PhaseExtra.Book // b.shapes = shapes} :=
  DiskCovering.N25.Lower.B15.PhaseExtra.publishBlock blockSize shapesPayload pricesPayload checked

def signatures : {ls : List DiskCovering.N25.Lower.B15.PhaseExtra.Signature // DiskCovering.N25.Lower.B15.PhaseExtra.Certified ls} :=
  DiskCovering.N25.Lower.B15.PhaseExtra.bucket shapes publication.val publication.property

attribute [irreducible] shapesPayload pricesPayload

end DiskCovering.N25.Lower.B15.PhaseExtra.Block040
