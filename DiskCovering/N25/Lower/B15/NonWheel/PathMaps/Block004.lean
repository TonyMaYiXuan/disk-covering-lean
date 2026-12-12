module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block004

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2917, r"00C1&0RR=^1@cBIG([yrLI5*VwFUrH/bI(:*v~TyQ/SHM]Pw;V4*jw]0b(W~hyj%[p8oq&1OWyq0(XcB,[1*f=&UwGaBfu#7zC1~1IZcvp-hU~Ux69H=Z.n#4nPBC9QvNu(*Tfwa3q]MB&92p1Y_IWN~@hV0z;m!ru1uEub:E-#nHJ[E94Gup-SOr7+QtVrBS_X0Rrzv5&Cv41cU&h9Xst%GpBGWhIH,(J-;9iJ&PI8-Dh@bSn9$aD-,-b3HPgT9a:faFRO4XI[RN3$6nx8SnJ#h&AoepP$LjcWOi#+O,]^g2Z[CZ-F:!(+z]t(yMa*c,G19$P/GvPJ9Qx*r+(l;6z^*!W_W+i4AZ_GP/WgH0p$&WVy)Gr==&uBZkIC*FYT@W9$^v~fSbq&/^luzAQ~S0qyk_IQ[Y;J5Cr-yH^KpI3weXlerZ)-kIlejk=:g[R/-,v@;Tf?ePO[@ff/j!3+6gO,6()ageCYt76S?ft)/~t0LB96T@7U@03=&be3HMi7yYSlf7t*R]g4EG0Y/#[P]eKGLR(Q33~nI2SJ2d6gb70kC0hU7gFH_i5G6j-1A^xo4g$t.KS%@GAb_^Xpz]b9ASUg0aRXEGS+%L2J*WwVBp?wZ$O*K,5:(I./:foqLK:ha5EOx$j,molKn3N%0C2bw$nOFu5Z;%Q0fkW$ftx_aGJppQPy$@W=hU.FfRLdg?5ABYTnwNBf)oIkLVyd)Pyu-x052]G1;9mCQ8*z$,hdAMASDb9SR=$Y6Nd&o2onP/9Lg_@2s]D/%*F_t55R~6We9.W2?ZcFt[co.!b$,dNkAe6WEw+wKa()N!w)K$yu)nayfnZx2pA7?g3#dlW8ub,2nJ$,ggA&A2=gC5B_5Ma(KA422cl]NkpqYk-wP5;M4$mG6aXb$pkoJ#QwC5khS,s%gd6S]0SWX#G9qUd42YTF10p7PMi+[6HjhR=l=P,P5-Y2HfRO[G=W4o@Ac~(x7/*k*nb3!%YT~A7R8*iE7W5M%iHfj-FbfvNqzQo?k.?PB.aHv)v?_V~65]8Lyj,9b17blk0zm:Xmy8)gEMy5JR@G$rN74.=2q%mJhUh:fh2sb4!uWuRSRuYhZoR06DG14_3PLh;f]/[!p&jEV&[BDnND(#/gfij)E-K^0#).,a(Lhc$5Yrhr3:bj6-?RhX03-v+M$3ZXhy=pALk,X[8#7E2WdIx3pc#@m0D=d:XseBsO:we,E-vvX#^i,Xge4MtP#4Hk0V2=@kReX:0u=1k7H5bFkU(nkBuBx34h!!bC.z+4=zo%3C.!XK0Ed;zB&y=ZF.f^]OOF%+fRKO]9yAp~#Q,XoAO%w61yG.Q2t~)uLwNZ:=V-OcfG8l87aujK.K+MsfS=np6ae&GfU!%E0ljhpdM,dvYsd,!rgR4qZPN!5E.k420IDK"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block004
