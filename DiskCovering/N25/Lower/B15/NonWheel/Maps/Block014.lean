module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block014

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5499, r"2;0^:ngS~O00oW&1@cBHRSOCTaCAjO0]~=FZrPyJ9c#BG(6Ny7U5B]#UNBgp8*bpRY@wP^fHvacKpRoQZNYfkA]]hvhy*@iJckMOdXGWoV6l;m8Zcz6M,3S)=#BU^C6e)iIAGg%:1;!K80zEVfZ@zm@+&gs:?(/Ic3cl_43?p(pj1M^qy,Pc)];.wlJSBd9~TQnEUFt.5H1ibR/SS[K^~5r@_d?*F?Jos0_l]]fy609=L/M=i33;cg,T1t0RMCtNP=5uAhCiVC4!I.z+ok~NCp)i6@8vwcR^TS4!A6YgcTH89%G15WH#WqP&0%R4qRlkJU%$YY3sL!kX?ih0tFWXFA?8U%pc55S_Hy[w5wTx3x^*u.g?7M,x&C^f*ECiRfse?xGT8+L.tK*5ENJ_rNYrrt;[eG=d5%C[z/QiW42*f0BO5;j_Z]=fOvq5Bcj@8FNqlcyhJQUf/N-2d5Q]%]1)7b3$$:F1Fy;&F:,&Fwz)0[7ee5xME-Gt)[i$OXvYNs-RJAkkZ_SYPwmJf59,aAyO-;;-Sm=JL;fJN7%uq1-udKxa8b*rL/dbkR$LB%F$NG%Kv,Z&D_iInK[!FG0zerqW~254@/ECmun,G[K#4[,K&FQbfKguydh7+pAS?_&g]Id]0(;RB9)pPwMWID;2q6*ZLKkvTq+B5~k3UA~4!_eajAGPWQ8;HsZ/fs*5DNr5pe!KV;%N.#g1iAzw~C,t1tIfYNL+@no,slpF90;W0usPrQ)Q#~Re6B_$%eE-[4q5(f#I?=2On%eOadj%(0(TN5F$iu0Euv)L?K:$5h%3@gUof9A&C^G!5lz=gd)NaZ_E?0/z+yuTOqCmC(QKE)EE~$Ybdc0-UPZ^8bW=O[,-[FaR%]#ge$@,x;5xe5hO.-j)E8.5eBh)fI$dX0f~7nAP_6CvRlO.kIM@uK0q3IM1XW4hX6j~*dQDvltV~hC.HRT3[!&]D#Ht0LU#x(8FrK$YNRlhoYlBmamIX6-I$tMw_?l]/eTsRq5/T[Ob,im8D2mdIuJYwz#+bZ1jQ8riKZNb@U*U@-z@)Sz?o_Q0.)RAiJ_u:mL0*@B*-V?#NIZ=8&cCF;5qtTNPvF2kT#T5h~5q26XK(97llaPv4-bQLIFU)f_o/Uw_V8I@@Jf?atSAh0z(zZ5I:MnU@Yo2LKW,;iHO)7ylt2udB9/Kbuc)KG!bSI6#(o&;9l@XT0G]ah#%7&SYVji![x7Hnm4mZF%O8L(YCPy;AkW)1Odkl(&0/N3I%_6&duV8L$I.9B=k]PeVb*sX903,5SYRuP;2c(A-uuuRYxX)e0]Mb!AHsw*nwdH0+NThLS_ujtPUdp9FbTA/y8_8QN#,:M&jM6*m]m2fT6^G#^Va)3xvS^18yxAW5^a]w#5myR-7o9pEiqoXIId03j@i^#lp!=D=LV.6XpX676b*_*dv0NzTO!KHwhU%y&j:ch6s/d$RKzy!5.Xc%oULu3ZexoaHa%rMXaImr#%7f7ARPt1Hlh,/^oUQXxT&JA#Sy^h@FQ6K?z%Dgm_ixeD(ow&qf8rXaeQQ3KiNT=!BJZ7[Q,=[l1CPC6IAM0S;EY#4,d0EC/;82^qo7U@:G?YYa-0j2tLU30(+HNAeIopQ!@sJ@gnq1CJmeF$mg5h!)GRYmC6S(O;u-wpuC+0yen#kCCP79-485JR[8Uqg23De++/U4,@a]%uU2qus]N_41l!*1Vl=e)$O1?,vvNxR[^pk$xtYiP$LZ^5PTLQ2?516G!T-z[j&ttW-4P9$j.=]#!5FBJLs2ni3HBNptwv5Zb6As0_Ipigs-L95F~m09~R3cBn/wmml!9^.Qx],l[,xb#R.:6*#1ipYzOxs3W9t;p@BO@Vwi40.Yqwukv1R74~u0m4W]jQ$wbIR03h0e0D]Gil^XDqMgwXsq2Wj(uuMwwuvXfFSCtH-fr;?RPm&nDd4Svt50)Lx10r/0N=x(~B]lT4LRE1=O:KZ/!UBPi3ziWlNPSi4dWGgAihycZ:KB,gy8!uN3sC@ENVq=Tgb2+KfPb04ARqkn4F~=]kmY=62wo,7+!i*,OVS5!(#DYNNWow$YMI2sz;Y;r8,aR4Q9-L6R3Y3DK(xnp87qNU&jAA0Y9&_;NdyK4xTq]2a7@wc5/0hnNXZq)h-=.i1p-9,UkP49L@nMqn1t-BF$VyQe3Fj32ozpyfsPOrfT*BkT?Nj68UxlZgA,e1=[y9cLktrV6cX@R$T9]M4Karf4uD1?C:K~.FfVa=$bl@[-Rgz1%pk_ike84o0RgwM5bZsJVE7@!p5VZMm=xtXczC+-OuUCsTnh?bqPp:[Azu*(g4,Z?x0A199YajVpm3n2z3@N#@,O!MB5T%dDni2G&]5xpl~$,kWD!-1M;_D4c)Edz%nMA2RIJ=VpoIiu1j7i04G]wo4$z7Up7RS4K_V./z(?BYBcdQK4)J*d3&.BAZpM&?w[1e21t0O&1;ux#nff5MLx%+))R&-W[~iV+Xp,@@8ZP*x!_87+kkJ+79a[XAiJ62F,4qz7A@/q:U.d:_hlIOu9iWk+=wfy55J5SII2J?xj(F,2B2so?7;g5KM;nVV)+M$#8)P]lVQrv+Y6xNkpD[-tatFw87lHzUun,=F(=-Yr6mtOClu3*d05_2iLVG.r0u9#=NdhH:5a4+M._DzfOazHqaABY+P8=@qw%E03LDWfF5FUI,Xrch[fXLynGmwL=xJLxChP#RbIBXp#0.R(g*g,Yq0OH#K96Vhq-G/H614#juNlgU~UkHOp%rlX-q#GqQ1^.o]ER-FO!xIe%9On;+5zx+r++C6dum$7+%oQH@(byO#0ksk*8(q#f@@kHRHm27&T::nC1S9~772ZZdfKp%/p(?lN]2JLHJpgEbgo_@8D*oC!5K%B:l9edIp0ennaWEq/YmFcyoTcoSOK_m1v8)5,C@RA.iZW3V4gh:cOhFD]lJ*=App@-frUpP@=)I^PL@~TpWB^EbyA)(x2+SBP%*xC_*VNaD9R-um01i"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block014
