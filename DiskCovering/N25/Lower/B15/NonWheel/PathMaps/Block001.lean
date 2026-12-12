module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block001

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2965, r"00C1&0RR[31q1?EMMeh(LI5R10DlHl(%Qo)Mtk.yVju=Y!!*atfK]Gb[_NuAk?w6E!z0H[2k6I(U#]Ckci)!J*O/#yVj7^XFdAHG0puVDPaHx;,thzgfNyX49z+LLpNe9z(9a,dM~mbPfKA7W5E6uXT/7XU&oC9cO(X&k0@a&WC1OL/8x_joL=HqdKp%R[R-YsHAV5$8HZUM1tEde%I~ZVT%mJ:~Bn37zc4=JR8e:2!AOgVSJU_9la,b2#RpRH6.Os8XXjt+Hv=??RY54(ytpxN10xn3Pf*d2zI1uR~Nx+9m(=q3B,kNZmCiK&UfMlke-uOF@Od:R@BgG(ZArUHYJQK(RBmz+bX[l&dXk9TN0S3;s1fv33Am.W9gPb4[c5r^^v.W,RfqF1,UAO=#q/7ClBCA$$KDLDMQUi$r3N&+wDACRkeeXC:VZsqM&R]PHwVXkU9$%^~q._3D!VOS:-4LT;0;[3n2*~GzBO](5d5(C1.~ia3nCFNA1D+rU,gtl.&kz#QQG#4VFbP5t0F*(-kfIzBC:kK/bgvhlA;aib9&muHBIp:d).isj:I8V0M?HG3B07P=1SE7$5RuUkILAalI2^DX-B.rlfzl8FM=&Ei9Wek2Q*/NjhkPI%he80bpkg=)f&e&.2mqEkAOcwGfCmGr02~ge0B^~=4[_O%J43D=wRX6Gh?9gXe85VkW:v]Cd4PSP.7P_k#f9sU8W*XHsE7+f617BjD1(krL?xsrz:[/t03;pV0FpZblPC#DRNl!z+O~*rlL08g*Rn~EWE/La0mPtb(gIc~Kye5Z2rAKv0tj_FN^xOa&-u-M;,Ak;asY)ThzP.Zf]0g[PY=8WSeUR[a(P%z6O+oqaGVO(Tp@Pt.N_d?HHf8)RET*1D#eIUI2mk58Nkb8c=73!We=[Jn.:CYkJ/6hf+n7*ro3)_WB_@XJLn7^0,^hMe2:b+JczeZQNXQfkP*?fNQOSP3.%)=KnT(5hXJ*$T$Bjy@&[1&qy(ZYml7a090u0VAOW!V0kt3]QsI5WfOH=wNDk/emZB-2AQ7c?sJZA*DI-+(e%E/*M~EU(t5yxzLluYwB*;%=hNJ^cl@oJDSJtS2#DGU/0#:O39!d]t5]$2*Bm,+-;/;sc=(QYZGplU%M.9fZ0yUT3K$Z#Q1gq@^[*)H^2~mvIN^+Nw@N*7-MhW5o=eW8p7vgfot)~mNL25HD=+D*B$UqJ8DF8Rev?U_b!+wAg0N)/W,-=NT[G88Gt,Og13p)=Jh**U7!=[:U.QsJ~Ajl:O4^(UmNdT1~0J^ST0tkHszEBd74fjHUL14NZ6PmkC0z/i51AR66B@IgeFVK/eDR2#]1*,e:AW72H*RVmmLm#821enFjB+^WtOduf[+.yatNN1tN-Exdj0nmj@K!yqKJqGT4VxR~;fFXJCao=qqgj7NYMh!Qp?g=Yglz/xQ8aFWjAPE=#4K$!7IFoNhKn2151-~I(0dRj!a!;YG07k"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block001
