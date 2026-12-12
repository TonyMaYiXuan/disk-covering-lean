module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block014

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3113, r"2mw./gb*01fdu~r[vmg?[2@w1f(3vC=&$zj?aS@:[ULd?00n~t1OoyAMG6K5FjPZD4**m[TBgU8FQGnsiO2y,kJTRMJ.]?cqyixT$],Ui#P+7w2,$%J79d6,1Pvkr5mVhvFsqOWBb#4ln@hqk*np8[L=%%**mHB;b92xDbI.@TM)(?OK9&H1gJ,2U05Zy-c*64$(W,EN1&b+y[5+Py02b#LhzkULUU7eT0l,MLaetBlKrDqOttupaz$B9:gTOtMcaM^A5BC),kYFQfX.Nwv:OpgI)aR.6nIZy2W1.A6o=!!f#KB~OjSx#D%0g?Mxivjj028/]LIo$0HEpGBJ?BzR2n?W)5=H_ImAMED1go:oK^~%y0I)z:kQjSXnnC0M3+5,p6hMO9RiO8h[v7IfN+1#fK+H,HQj$/.:F*Pe5K#6ghq,VG9zYGjd@]27Kw:VTJ!pX_2uX/FLnJVQ=*@q:pU(OoZCVDs#KE[@KsN:+Td=IQg#jxdjM$h38y6c?6Nq?TW)OWNl*UBVBp;V~3TBi*z.?O_h+GI8qtiEdc7O;Z5Jv@?DL$LE1d1yXn=!e~:Odq)MOcEKjFAM8qMbKFB?FT)A^Ol][fegN]agnH0$d#IxUB5,SYI#&KqMF)AWrYn3qn4CJHNa]rwMTHiEy3Y0m~VCB[Zbbun7tvCBc[ph8kW#W=~Co2[&_lpi6=.05J;~0K@q_A2x/@0]I7VN;9/BM;923K)+&q2z=_l$xsj@0#q2/2~cBXBoU2_i,tBp;HSoX@J;Ev@eDE!pooSOowUR+CO]wIL.UQgAQA*a7;@02LSz8rF*99zgJ;h[(oma7iiPq9vt0,HBBE+h1dBk:+/vpyAO$eQ0l=@m80ec9-EI;WAsSIYD6RrWBw0WbP,c1]%n8p%%],pD2HGYe5&eV/kCj3?z91,1]E$9?h2MGc1prT~9(-dtK)!,F@4,f.7u*NQzqt[ue,yDk?DhE=gg@t@W0!a;d8Q,;j4?PRFvZ9OR2Lu-0tmtkh1x@8vY8@q2_A,rc*W3&gBKtcv^ON9BFuITU40x*S;)kAShOIfEH9iuU/^nz;^m0)fKtRZ1%m[o1&uO94AFy#Ge!.T%=]cVz+mJ6L4%M8v.?Tq9SfE4asi4A$Ob4dAPHc:fF*+m0i6sSI3:@:aEq)Ul.sp0fu=W/0)8,Z$:%_JCt(CNEC[]38V.zZ!U&RA5tj&6eTjtp=&KQV$OdjPAO:j1NR.?I1jH2pp%4--tPysPh/yHa#*e8H6o7cOwgLhqxQh*lkc&ws0pl3?0x)4?KB0w:ZblYBvKUzaFkxf:H3g6d*nlynVj:_Y[Y?X4Si-B$6$:B,LivWlz+tdK&]~jz1VljtVlWa62#6p[A?Fg?rR!u)0:cf+lLm,lKo8,O06NA,0G_Bd9!sQT2$Cv5iVO^[R~kknbh0lKNrm81ff.aA#K*((2/M]V$4TOGg.2o95Ckr&KSCf9pn#E8pizPm8h,B+-^S=dFd!Zf7#mQ7Kx6.(Dh#-?qXSBjj0_J_Kr#SyAQ&9lg.THuKpY[~qnqFcU~WtVfshAO20#qq831sGnjI5pnbHTMfr$/;*+yA*ASM@r8xaQ:WQEfhln1C@P+p-d3a0u7ID[FSXc[oZ$WKdL0bx#pM0A9as%V7hz/4FSGIw(e$-blECm-(roPa8WasZ%/2m*pK"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block014
