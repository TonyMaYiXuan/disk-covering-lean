module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block011

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5518, r"2;0^:h65](oCl=]1OfmE2;z!SMMG5!Wl:-Nrsx^0QIF,lk#Q[3Qs[XE1:CzAM+F^27A#Q7MhumV-iDykJaEZqFkUiTEa0+UOU8:7X_&I&=zHI!14IiO(9=zaBnBolKNg)B89Qu](6GNSj?)?~2M#n)7mXHT@@^vxPyytD8BDrxW(-o,02f!m*8+r.:IbiMqXfX21rQ/(ZWaL=2b9pc83l99!60[*a9lKS3x*38yj(37ARlRP!DtyT43+4kn!r^2B3(2*Ff0fq1kxHK2t*D8J7)3RMVK;b5zvLo-];@bjTkN!rr3mo5(-^Tg+%e:8AQbKDG8B*Hu$((phmRa62uXnj7yM5?!C?fVw&?-y+uHLYk:Ge%Mc%W3sIhZg?C;6MaUtZfMQG(evRq2?r9Oo-#q~8fI;A%FBvL.bbc*4:EVjj6Y&OcZvre&l89D@UMy*^h,fIV42H9#0pN]G2ZkbO-ZQ-3[qI:~h^q:3NBM?Z1St%Z@ymb6fgnNgE(C_w4kQ(hEYY+DVMzQ!XwwjEaQa$!.fuUI.HRl$+[lN2.hU,ynG~9s@[;i@qQ-ty1[a=Y-)-ilB8GVZ0hAz887u)Qwo)8cLtw%5h&rCdz^fH.A_:P~g*tFv[g~9UM1&)#7f?t:VCVw]gT%N.0Is@NVEkHW0^tw52M_g~Oc;ddf($[ayedBwLkt9v(2^Hmh_xl1%(MqLMQFxF0%HxB0O1WW0tJl,fH)e0r%izb8BLRi5y1u1KLi2B35lSIB_yRW4nkDo1.#u&9LR6P(X^1kn7IJDSPT$:]VSHiydHpzYzYqxq9$lSC0dg4iYLAbbp,HV6@*YP1h$5#-D[?S)_RoyARtL?oQ9yBK7iZ?6j6dEz~8MTgLJ;~0rCPEAUgKj1BrN+ZJ,z/P#c2rVOua@3mnDcff!Of1VKtLTP&3VJZvj[VbVo32S^ym&e#F+:y_[CggDX%ARj1TARZ=ME(.jkB8XASL%.cViFDYcfh.6pULd$E-tPkM1d=gY.D!5N1Ypgz8:RvQ*+d8ohs$+s3LnHM5Czb]Oi-5,-?].bD3(BCDKM=Ehz0B51/iO#Zwv7jh~CN:5FaS^*EUM.MgjFE=)#tMas%WLO:7?V/b(p%Opu~MkQAsI(9O[p8&!l6G36jBfSp~:i#];[9F8T08ZfqvB:.m=0SChrL.a@DkHx~l2M_9ESehx64h*8u22m_ztOn)89,bg*l8@mV#55qF7l;-/B=#iDG,;w!B0mryFB)V75$Jt5#Y:+hLjeJk6fy:4iK?3#h!7e!VFD3fV%lT^Mgh$22]Mq8WpOc6MUwF]v2Pbk?8xe5uz)=b0DZ(lh1c;Lya9=U3(?EGueG~SH%(FpPQoBo6v7liZqY#$:c(e]g($*@P*DU:m/BaG9RxJyF#-+IyOq2I66,AlTi@)~q%]![w]fNg0HWgk1I:IFu#gmyjnav^[PXvW*;];Q[PbVBtC&0x7D^wrUJ.=71Lnjl!3]a00yPL5)(=4mN!W3=g51LT4_O7(M4)03c7a($W(A[Ted?vr3N~K:#CA^u!uY&~rUi%7s29S*QEw1@v:KpR8VGQ#pzxzKPKyzLEdm2ezG8^$VFs~;3.!b-zFS_r5$BVEI4pz^t?93[C*/KR]q^ax]x;j,q5#uoBB5gE6run;Rk!%vVYVO/g,AlE6(tRn)I]b&(&0p@8ix.XNaErA5(41I8bXGggn)oy4jj%Im1+$Y@hF6kF$7P7Lx.9cWDv:;XdvjBngF1H1lbuLHo7uDXvpXRasef;rJe$9M,ZD4kUlL.5!ww#S[jf(ff5R$0u&br3Xg))5_qgGaGG.B4unxy0oE3.bZQ3m(Tf-:NN&~vD*2XU1VVH[5$V&T0dn(Ih:s4r4xB?[dsPv~a*Q[B*#;?f0cMl],au&bYHUPN]90xdFR[kK20^cC0HXo1AV(*mCm5a]hfsD2W(rMMkVQVu2wEXM55*BE2iID$!3ZGO=CU:e5:;u.F$XbJNmpvex[63W1Ly)u*gKP2Dv1%J46%r+fd3YnfR;;+mBb84updwmcz~NFA[(DCce7gx!qaFFJO]).1Sg3*!DtTw02i,CT5;z@iWCd]X_dvxBH~#96evVVMG&fasTknDED6Od7FO~R1icnq!G16!r6E2s@FG[T#c5#!1Cz^GRwM?u=lXm:d/^RHVLuRF2(V=g1Hv=2VZ@qJfb$Do1H(b04+KI)$SZcpOOav&y72,-l!Bx&Qfux$3C~lWDG29/kQuPR1/haf1QW&rFe(rTgGVqRI1e.Nn,]TUVS:c~(4Q1~a1.B31pt8gIqeDYhY*7h5&/vxg#9]b0_Zyu.UWEI94GX&u@vh[lzs#PdUWI,ERA;fvIskvjv($Og@17[ow))6xV$*W6E%V^LqZ0[I4nBG4,hH]R0=I#moSl8LLCqZAV&Re9Z*5cD1bz^M8o:7.:VpApfpIykOoxRA*i5jKv3BTTOp3XMna4)0tn0@0P~20-z~&;$I,GF1?Flw=xd=Zz.3_yKsKpvg%C)14VTinWU.f-[2m6x-Bb!xRkXt(fR81P=Ip3%Scu;yCmLaJ!90MX]MrF;fDn-~P*Rsrczpud%AmFoSh)h)$w2IY8%u-mF/[N~i%,G[J6/y8!pJ3o.nhEhJXjO8-DHXH7fXylH2^:q77#(-h!!b[z(kdS7*#/UfQ)7^@X0PRgz!(a0&)RK[J2era:Ol?F;Smmf.t+7kV@B^G$c&dP%2^[7BfGAG30RT=PRl[N~G8Ucz_HL-V_W5eRZ$]3BEmmA?K1szHR@~L,fGDc)M6wq$Eg$-quU07r_jJ!o^)j(t*;noM-kN7/!dJf/amoq0^Y=g$jdI]4=fAL,fQ$25~r$$kixu0e&Df2.(hEK=LFMxRJnoJ^P//@^ULmI[lh$=jwCyLojDf.N&8!L.qttV0=MH]DA~8Y5:]6t[HkV2Eu+K9XPFoQdtdPNDhetz&bIRfn1G@d/N~$tmEYoD#au*4IPSsx@PTH:W&LRjERW/IxLrn-i86]%0=zh2+&,%8gMVj06=wa@Pi9#$7~:/lW_aNE=s#z0.$V6Jt4,[ynvJ;v4UtwR=Au!3,JNQOiBpvks2L]qC=%+7YZRR07"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block011
