module

public import DiskCovering.N24.Lower.B14.AnnularPacket
meta import DiskCovering.N24.Lower.B14.AnnularPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Annular.Block000
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0RRDk1@T2FGgA,]0ssV31RnqZaXnOz06U,nu:d,-Iza$C06M@]fdD%_,BLUUbN~*#2UZ]lAP06JSRe-T2VfuvJQwgF2UOQm5CggZyAT7b1EdfG5Cf.Xcn^_yHFS:!;tlT?0P4g51OV:D:I4Aj0PF++0G@v"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block000

namespace DiskCovering.N24.Lower.B14.Annular.Block001
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5C#MTB18_n0ssI+iU$AyusW@!0lk0$1OVCyY(fBT0Bu45LI7;-s;*^!U-u3nHUa/^fE$4TP/Ff]8.2n,@?Hr.8,wbYfE!o.=IVcq2FxG?AO@qZbRY)o;xsF0)&K@Z185)y2m!nhw+I2V0l5eP0W%_"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block001

namespace DiskCovering.N24.Lower.B14.Annular.Block002
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5C#MTBUKO(0RRA13/aSR3G1dm4O]:XAO=?Jr4R#l0Mv*9A?:bexsSsS00T-Ts_KWM0NscIA?:Pa8xa6C=XN=6)Sjzj0M).%VgPEy8W8^CKn+NM=*oDp:S+8lZ~!%=8ZiJhKn:V]S^A3L0kseV0q2/"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block002

namespace DiskCovering.N24.Lower.B14.Annular.Block003
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5C#MTBUKO(0RRA13/aSRiSC*^4O]:XAO;&-r4R#l0M:]BA?:be/8waV00U_zqYwjE0NscIA?:Sb8xa6C=axEc+=7tY0M).%VgP8w8W8^DKn+NM=*oDp:8SiXZ~!,@8ZiJhKn.9HS^A3L0kseV0+E;"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block003

namespace DiskCovering.N24.Lower.B14.Annular.Block004
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl1@cBIBSa7o0ssU.f(HNqg*%#$4y*tUKn]dJkU$Q?4zNHDKn_n@qu@.$1EWs15Cf^Ku=D2H1EdfG5Cf.Xcn^_y/BW51zyRq_/tKbO0PI8n1OVs+;F0bp30;#MbnU7:I.Npb06Gx:0RTG=I:7)s06PHy0MV["⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block004

namespace DiskCovering.N24.Lower.B14.Annular.Block005
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl1@cBIBSa7h0suu*1P/fJN@$lg9asPzfE=?c0Dv8c9YBB[fE_QKL%~bH(Qlnq0o8y3hyl/u=CX6e004Afb?,u(7ykkPpHkz&RsaW92X,I@AO~@FSRe-T2WTJ%=K*33)~C_r0o8y3hymS*(g*;A0oDis2m#s%0)e"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block005

namespace DiskCovering.N24.Lower.B14.Annular.Block006
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "0^8S*00IGl1OoyAWDy4i05(E3KOh7Enekz8zGzMJS.MQtbb-6h4&EI/j5x!g,jM7/Y86,ly]J9&S+xkTbb-6h4&EI/TsXs@rBQ4EzLhQWS..Gkbb-6hhf*Ct=af?$n$Q8g$~)&WnMq,M1F#OWq&k4.IK#0H4M,l"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block006

namespace DiskCovering.N24.Lower.B14.Annular.Block007
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5C#PVGBgkn0ssIsf)4,yZogEk2T_kBAO~@FSRe-T2WTJ%aBlD*;pL~%0O~*h1OV.t:jVJl0PF++t[1%V9oqHMfE[ExAb/gn9YBB[fE^E.mBHJ.1HE6V5CfqAq!0tS1FR4O5CgOjGPpf:0C(%%A?:zC;1BJy07"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block007

namespace DiskCovering.N24.Lower.B14.Annular.Block008
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5C#PVLNpK%0ssIr!36*S^FY;o9e=BGga5#Qg1vJq4uk*:Kn~.Upg.0g4!_ST!3E$zLtd;w2SNY[AO~@FP#@0D2Vfuv-D+!ZqOa3R1EBx^5CgFgtPlgF1GEqWa7B0!(bu[90nmT_2m#oL)(8R80oVuuxFfs:2[kpp"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block008

namespace DiskCovering.N24.Lower.B14.Annular.Block009
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5D5kZGBgkn0ssIs!36*SC5E.=9f$xOfE?%!fPfu9OTd5~zcnj=ga8hf4#YqXKn]RF&@E8bE#N:7UfPwxLI4L%2Vx)xAO_DoU;2xrn(!b8ueD0xp#TG;1F-YT5CfnPv/9TRPk0am-i]!=AOLh=01k_)0nxvJIyv+JM_GhS"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block009

namespace DiskCovering.N24.Lower.B14.Annular.Block010
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBt#Gp0ssRvf)4,yqs3J%[etkqzyRtz*~9;u0n!Ko2m#gz]0ITsxtXw000XJ:XAlFs2S?^XAO~0/=E[^Znr6XI06IKRaR588%mM&*SO5n]2WTJ%1bpxy0Xu1%;!W,)0olX/9U(9XfE]1_z.;cqrfd/u4v[+_(leX=B[?R101"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block010

namespace DiskCovering.N24.Lower.B14.Annular.Block011
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBt]Yt0sv(sf(HNq)fH1OumA&OzyKR3G[.NX4U_2c*,dN!%IE+9Sx?85+W,JITmS*GO,taF0NHh&4VTuy*?TS~%&GtYXJ7yZ3xEJNRe_7I0Bw%]VgPJl+hPE20lvfl2m!JPx(ETbSo]b9]ZxnYfC09.ZHNK62Kx]LAO?=F/pY8zYw#cj01"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block011

namespace DiskCovering.N24.Lower.B14.Annular.Block012
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5(WeVBSaDs0ssIr$pruab$hBo9ryqpfE[GHAb/gn9bkYRfE^E.gOcmOI]Nk006XvikpMc8Iza$C06KvHfdD%J/;5kE0CpAXA?:-bcOn3F0CWNX0swUaF9HB^)p8C=zyR!P:O/tV0PI8n1OVs+:-wSn7~TW["⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block012

namespace DiskCovering.N24.Lower.B14.Annular.Block013
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5(WeVBSaDs0ssIr$pruam3pf^9ryqpfE=?c0Dv8c9YBB[fE^E.1CuMjJ39SS06OphkpMc8Iza$C06M@]fdD%_rUxc:0Ctt[A?:&ZcOn3F0Ca);0swV@F9HB^*GvvgzyR%Q:O/tR0PaKp1OVv,:-wSn8r_o^"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block013

namespace DiskCovering.N24.Lower.B14.Annular.Block014
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5(WeVBSaDs0ssIr$pruawR*XM9e4m8fE[GH0Dv9H9YBB[fE^E.1CwjOJ9@n706Oph5db/oIspJX06KvHfdD%Jng/HL0CyGoA?:&ZcOn3E0Ca);f&g[bF9HB^,82qPzyR)R/tKbP0PaKp1OVv,:-wSo9Nq)~"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block014

namespace DiskCovering.N24.Lower.B14.Annular.Block015
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl5(WeVBSaDs0ssIr$prua)q3WE9e4m8fE=?cAb/gn9YBB[fE^E.1Cy)3JG%9406OphkpMaoIspJX06KvHfdD%JY6mBG0C$!8A?:&Zb^L@D0Ca);f&g[bF9HB^+^&+FzyR,S/tKbP0PI8n1OVv,:-wSo9?M21"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block015

namespace DiskCovering.N24.Lower.B14.Annular.Block016
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBSaDs0ssU.$prua:UFgTI.Npc06Gx:K:#_uI)MN:06PHyA1Bv/=9FbY0P4U1L-&bS/mY=l0P6$*1OV*:P.)=:4uI!vKn^.[#6S*&4uC)oKn_1#-6M(*R39V.1E9I:5Cf^Ku=D2H1E3HC5Cf.X@z(lM036"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block016

namespace DiskCovering.N24.Lower.B14.Annular.Block017
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBSaDs0ssUwk@P^)RO+e?:c9Z#0O&*j1OV(r:I4Aj0PF++[5^5ehfg_74y*tUKn]dJfItq!4xm5^Kn_1#-6M)0:JO3~0O*wLL-&i*:@h.Q0O$k&1OVv,:-wSoB3/XlPP3r,tN-#+4un7sKn_z_kU$RP06l"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block017

namespace DiskCovering.N24.Lower.B14.Annular.Block018
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBsCHe0ssRwBp(0(+ABH,umA(1i+B(Ne?g,P5CA$g4#.EVfE[:wK:$0rI:7)s06Red4oKI5qu2E/0nq:h!~pDw(g*;F0oDis2m#s%aB=ey9U]M[Kn]oi&L9V54v-@&Kn_1#-6M)0(_R*l0O:XSA?:ziZgBuR0I"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block018

namespace DiskCovering.N24.Lower.B14.Annular.Block019
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBsCHe0ssRwBp(0(*g2-MtN-U~1GEqW.db+1Resdq9S]IIKn_/&0Dv8w9YBB[fE_QK2PCV&((C$*0O)[L-sAC-,NXRu0n!Ko2m#gzya)l:rLb~K039-FWIzsx4z3?vKn]:V&@E8bW#B*#]LO/sKmh5rw-_*?09"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block019

namespace DiskCovering.N24.Lower.B14.Annular.Block020
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBSjJt0ssRwBp(0(+IgD;pa27/1FR4O5CgOjVC0*4I(2@V06K60kpMe!JCOi706IYcK:#^z*MR?#?,zvU00XDjsSpFV1Gx^b5CfzTv/9TVpLh=hebor$Z~![mI*^Z706UQY!2mizI]?SXN*93u*Vj-vcK[#Z1?"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block020

namespace DiskCovering.N24.Lower.B14.Annular.Block021
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5(fqZQZ*710ssI)Bp(0()z;sudjJDy17r]b5CdosxDW$yRH*V%02=kw*nk?Y8z6uifE!;dz.;W^rALyL0NQiz!~ojB*#rRI0NVrr1OVIwDm-^#2GpNjAO@X^$RGyx2GAe^AO@$dQRJy[Hmv%&05,4y0RT6#T7dvI05"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block021

namespace DiskCovering.N24.Lower.B14.Annular.Block022
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5(fqZQZ*710ssI)Bp(0(*j37pxBvrcR-cn,02?9-n1CBt8vuYCfEz%7z.;WonMabf0NV5V!~od9*#rRI0NVrr1OVLx$~/^s2H2l-AO?+&$RGyx2G_45AO@$dQRK03Hq83w05&iHK:#.gHh_-(05.?uk0qOdwx[vyEm430"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block022

namespace DiskCovering.N24.Lower.B14.Annular.Block023
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5(fqZQZ*710ssI)Bp(0(UDdLWU-qPc185Kf5Cd/!DDqmk8*YD1fEyS9Ab/Z~8(=GNfE%EIN0QyZ+mr5T0NB6)1OVK[+XMjF0NexsJeMv6,Je=Z2F3seAO@^j&:#lL2H+qD.hyVn?!]p5HZTA,05:rJ!2mV?:p/iE05"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block023

namespace DiskCovering.N24.Lower.B14.Annular.Block024
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm2;quQVl)yF0suBsNFM+IymL~H+LUr$01m%i#6S*&4uC)oKn_1#-6M(*RHKsp0Co!dA?:zCbOHc&0CfTY0swY[r5u.qI%xN*06Gu/0RTG=01leIz(5Y5ui!uqs#EzU03C+Eh/3gk9RPqGfE@=9pnx5KsYfOo0PI!sL-&bO1#u"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block024

namespace DiskCovering.N24.Lower.B14.Annular.Block025
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5eEhYQZy100ssS3Bo6/pSTm@dr~m[81FR4O5CgOjDCEU:9ge*9fE=;[0Dv8c9YBB[fE]3fKPEfC*(:g)0nmT_2m#oL)Cd940oDisa%8#)%U-fu4uk*:Kn_z_kU$QA4zNHDKn_n@qmwP*c53wW0CXS#0swX*tbzb?0P"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block025

namespace DiskCovering.N24.Lower.B14.Annular.Block026
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5eEhYQZy100ssS3Bo6/pTq)?CcmM-l,6,VE03DvZh/3gk9RPqGfE?%!z.;cKr9UQn0op6-hyl/m&.Fw80n!Ko2m#gzlyYdg4%1$.Kn]ce.UkI=4v-@&Kn^cl-6M(*Jfo9M0CuYNA?:zCcOn3G0CfTY0swXb.s6!;5#X9"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block026

namespace DiskCovering.N24.Lower.B14.Annular.Block027
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5eEhYVkHt10ssVKXdeIoaHi!RZ~zAD0lW^c2m!MQeFy/$*C@LA05=ZNz.;V72Jk/)AO@4J?dJV=a,Yqy0lQoE1OV6oH,Z3e05)L&VE]JaH6CrR2JUaG5CdQU,UtD,0N8]8gaF!vK7-@/snmJ502]r&&@E4.y~H2_01"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block027

namespace DiskCovering.N24.Lower.B14.Annular.Block028
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5eEhYQZy100ssS3Bo6/p+A5t#umA(M,*?xMy,ld(2ml;z9Y_y3fE~zyfPfu93&4OK:8(d6KmhJF:O/tO0PaKp1OVv,,UI-bHEKCH00(lfQXmIH2XY@:AO_bw=E[^Rtxw6y0Czh2A?:zCcOn3F0Ca);f&g[bi5#5n6JId"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block028

namespace DiskCovering.N24.Lower.B14.Annular.Block029
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBSjJt0ssRwBp(0(UHYO&sQ;4I1Gx^b5CfzTv/9TV:39$Webh+gZ~!~4I*^Z706UQY!2mizI]?SXPPc&oSJy.2w*UjX1E~,L5Cgdos1O6B1F#SS.n4G6y;tCrJ8%Fy06LKX0RTIZI)MN:06PHyj!yT1JXh6Z"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block029

namespace DiskCovering.N24.Lower.B14.Annular.Block030
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBSjJt0ssRwBp(0(UFxz&sQ;4K1F-YT5CfnPun+?N=pupee?SWgZ~!~aJCOi806IYcK:#^zH,P].,7Jnz00X?Oxex/l1EdfG5Cg0bcn^_ya:(TM06X1%kpMezIza$C06KvHfdD%Jtd3821HM.)5CgXWU/Rbj2@"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block030

namespace DiskCovering.N24.Lower.B14.Annular.Block031
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2L/QKBvcX!0su5MBp(0(8Y.RHumA(T@-;TlpG;VQcmN&rcCi3E0Ca);f&g[bPXYjTxtT1V00X_h)*uIO4v-@&Kn_1#-6M(*vn7,90C)0r!~pH!(g*;C0n[Wq2m#m#WU@xeblK0E0PWxa2m#u_06K2)K:#^y,+/%,+GMg#0IHd"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block031

namespace DiskCovering.N24.Lower.B14.Annular.Block032
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Sl0suobBp(0(IonK+tN-#x9RPqGfE]3fz.;cqnI1;39XPMrfE_0s0RTH#00XBsv/9TRb9fK~:ZV7M01lm80n=vz9X+rB)9XM0Kezw?%fJ8~?)ft=038BeSb!avIspJX06KvHK:#_eGCYtc9Ry#UfE_0s0RTH#I)MN:5JtfO"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block032

namespace DiskCovering.N24.Lower.B14.Annular.Block033
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt#Ms0su8NBo6/p9W$m&=Bjxv(.PD!0O&Gv!~pKV&.Fw90n[Wq2m#gzC**=XbRj*]0C!*j1OV*f:I4Aj0P6$*vO*mM3Qo:s9oPUJ06RE.K:#[dI:7)s06PHyERd&xLldW&2X+7lKn~6zkU$QA4!_STBr)JX.mTo_0G"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block033

namespace DiskCovering.N24.Lower.B14.Annular.Block034
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDj0suudBo6/pz0J&z!~hP54uC)oKn]:V-6M(r%#S2J1EMLl5Cgjapb!JG1EdfG5Cg0bBgqkT/$dt#0Pes5L-&nW/:!1o0O^w)1OV&/$nr$q)DN9b0o]NBhymD$0Cfla0swUY]]jGZ+at+A0O+c8L-&u.UPJ)w0*"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block034

namespace DiskCovering.N24.Lower.B14.Annular.Block035
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDr0suudBo6/pvQuo2zyJ/4Rp3Al&1]b(00W_wu=D2h1Gx^b5CfzTcn^_uwol0y0O,nkL-&u.;nD6W0O.q(1OV#.Nb*KqIyRqC06VY%kpMc8Iza$C06M@]fdD%_Qaq8j4vwdEKo0Bx.UkIj4v-@&Kn_1#0ecw"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block035

namespace DiskCovering.N24.Lower.B14.Annular.Block036
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBUBO+0ssRwBp(0(UM[A9xTJDN039D*kpMe*JCOi706IYc0RTFI@kjRAt0?3j00&4]q(Bbd4&*/%Kn]RFz(5Y5h2TIA[dUXMfC17qsSpFV1EdfG5Cg0bcn^_$mXXOL0CbgmL-&sJ/:!1k0P6$*1OV&/q-g4K0ViIy"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block036

namespace DiskCovering.N24.Lower.B14.Annular.Block037
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Sl0su2bBp(0(eCt^EYyb^E9Uy/mfE@=9z.;cqX)Ka&9YQbWfE_0s0RTGK00XFIv/9TVhIkMI@RS=d00XFnTMz=Y6u/+]b$^eM0CoZZvQbY0G0v%?HoySt0013F00GpK03Av+0o1dA$w)i?uJ=*r*;.Ak1FeVw5CfnP=DKy2072"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block037

namespace DiskCovering.N24.Lower.B14.Annular.Block038
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBtsGr0suudBo6/px@W6p/8=!-06JQnu:d.TbOHc%0CfTYf&g[buL1yed8BzI01lU;Y(Ngo9RPqGfE@=9z.;cK(tb&M1Ewk55CgLSKp+QO2T&jfAO~0/N0MUb:6&cX0PMg32m#i@(g*;20oDis2m#m#k:r[Y0&bbM"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block038

namespace DiskCovering.N24.Lower.B14.Annular.Block039
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDr0suudBo6/pz0I@bqyP;?4uC)oKn]:V-6M(rX+I;01E(qL5Cgjapb!J81EdfG5Cg0bBgr]*:Dql20Pes5L-&hU/:!1o0P6$*1OV*:Nb*kJI(nVO06VY%kpMc8Iza$C06M@]fdD%JQaqE@4xgu4Ko0Bx0jM]"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block039

namespace DiskCovering.N24.Lower.B14.Annular.Block040
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0suorBp(0(eAZNtAOIad9YBB[fE^E.Jd?jpg5S$hJ1@t[06LKX!2mmvJ3#.CC=+BkzSg99U-uRubs@+E0Cyq)0swV@,vR)3%_DZ40P1CaL-&o,,b4WEpa2f0b.jW#UH^~.nvvwE1F82qI,zL*s#lNzr)U5JmjD1dcmM-c07["⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block040

namespace DiskCovering.N24.Lower.B14.Annular.Block041
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDr0suudBo6/psrjity8r]I1E~,L5Cgdoun+?NMRX7Yd9=;SzyRtx:O/tU0PaKp1OVy-;F0bpQQiaqob5:RumC!eI*^Z706UQY!2mjemw?B_wxs,&01l.6q(Bbr4&*/%Kn^cl&@E8bRF5Ss1F5O-5Cgja0B*D"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block041

namespace DiskCovering.N24.Lower.B14.Annular.Block042
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0surcBp(0(yzx^zkN?&*4zNHDKn~DAk0mwWQ[gy42W9]VAO_()NFWDt2Us8nAO~O^N0OfKsw;%X1G4_F5Cf;Yq!0tS1GEqW$x(O?,gMO;qyP=8fC1HO06MXJ2Uc!C:eb);SH1uM;$sm7fC1Gt)QADu0o-fI2m#Uv61D"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block042

namespace DiskCovering.N24.Lower.B14.Annular.Block043
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0surcBp(0(x-s:ls*&WW0P3pzL-&o,;nD6U0O.q(1OV#.UIYN[)kyMH1FLtOb#mzduU]Yl[-Y(*b?rm=fB,tdNb*-2bzOT?0Cr#iA?:$Fbb.hP0Cj/=c[ELLvc5W[J1@t[06LKXK:$0EI:7)s06PHyJe8M$TVF:~+n4^y0A"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block043

namespace DiskCovering.N24.Lower.B14.Annular.Block044
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDr0suudBo6/pw9(X$.Nyw:4v-@&Kn^cl-6M(*sXrxc1FNa;5Cgjaxex/X1EdfG5Cf.XbPxlu?&[n$0P6a3L-&u.;nD6U0O.q(1OVy-Nb*.SI:MY;06VY%kpMc8Iza$C06KvHfdD%J(ma+I4zZ@EKo0Bx0oVt"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block044

namespace DiskCovering.N24.Lower.B14.Annular.Block045
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDr0suudBo6/pywr4$fB+7$4xm5^Kn_n@k0p)Ztf^g)1G=kN5Cf;Ypb!JO1E:%K5Cg0bPswF;:pFWn0Pes5L-&hU/mY=n0O^w)1OV#.Nb*@TI;^ml06VY%kpMc8IspJX06PHyJeHS%wWl,E4(tF9Kn^op0ph&"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block045

namespace DiskCovering.N24.Lower.B14.Annular.Block046
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(*d_?MSO5oF*6.()?j#y8fC1Lk)QADw0o-fI2m#Ot*a!jCw!8/de78vC,~e?Kbs@+E0Cyq)0swRZ;*agI71B8?03C5(NPr!.9ms$kfE=sUfPfu9i=.-#)f^pX00&&xQXmIz2Vx)xAO_Do0QRF"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block046

namespace DiskCovering.N24.Lower.B14.Annular.Block047
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(+$xSo=Bjx~/OdEl0oPUZhymMx*oXnt0ni8m2m#Uvya)l.*~sL&0CnAbA?:*ab^L@E0CWNXf&g=a;*agIQt~,203CT:NPr!.9f*J(fE@=9z.;cqJdR7t2VU3HAO~&$Vju=n2S?^XAO~O^0Q:#"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block047

namespace DiskCovering.N24.Lower.B14.Annular.Block048
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDs0ssUwk@P^))aIT~,GBkt0n~?A2m#oL)(8R8zPtzlI*XI!U-uUfbs@+F0Cpk(0swRZb?,u(FYf]XPL^~P*Z:[Y9Y_y3fE^c]fPftU3&4OKnYlhp00&?xQXmI*2Vx)xAO_Do=E[^Ru1_K&0oYXNhymSz6;Y"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block048

namespace DiskCovering.N24.Lower.B14.Annular.Block049
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(TxhOGKmZ3_2T&jfAO~O^Ba-g7*md&P0o#B9hym1y&.Fw80n[Wq.iorOC45!LcHjVZ0Cge&0swX*bpil%0CoZZIWaE+i(ge59k:7-fE=?c0Dv8c9YBB[fE^E.j!av;V?[GX2W^idAO_Jq0SE0"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block049

namespace DiskCovering.N24.Lower.B14.Annular.Block050
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDj0suudBo6/pywv88pa2fW4!_STCN.zd:C.M9y8r]R1ECND5CgFgq!0tS1F#SS$&YvtigQ@[;!W,,0O&*jL-&nW/:!1o0P6$*=;:5FCY=5~JFoyd06Gx:fdD!II]?SXnKyv^/Tka7U-uT8bRqzEV*erlzd!&T13"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block050

namespace DiskCovering.N24.Lower.B14.Annular.Block051
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBUBOz0suorBp(0(xKz%MzyKX$Iy]yu9b:0806Ta9kpMao00XR,tPlgF$#=V0:WfE[00Xk=LLdik2Vx)xAO_DoU;2xjUGN^W)V7Z%00(ASgg@474#YqXKn^cl-6M(*Z5~X?4zkmxfE~O5h/3gk00Gu(*a!jAX1oXib4]bk0=b"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block051

namespace DiskCovering.N24.Lower.B14.Annular.Block052
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(,R7G^LI4M52Vx)xAO_bw=E[^R6]C^j0om2]hymMx*oXnp0ni8m2m#axya)l.EokJ.0Cs(SA?:*ab^L@D0CWNX0swXbS~)ZC9id+]fE~C1h/3gk9RPqGfE]3fj!g=^XxGtJ2W^idAO_Jq0Tzi"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block052

namespace DiskCovering.N24.Lower.B14.Annular.Block053
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(*eI(.Pyh#L2VfuvlSc3$Rr1xN+kgSu0nms62m#oL)Cd94(!2,(d]t/V,~e[/bRqzD0Cpk(0swRZb?,u(H17fcU)01oH~._~9SDFOfE~zyV1OMU9iV@6O,sOl*WED/P5/jL2SOkRAO~@F0UOY"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block053

namespace DiskCovering.N24.Lower.B14.Annular.Block054
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(+b)/gU-qbdR[4JP?~?()fC1Xo(1,!k0o-fI2m#Uv*a!jC*1QM,eOnOZ,~e]LbRqzB0Cyq)0swRZb?,u(HSYodU(,Z6H~.~79SDFOfE^c]V1OMU9iV@6O?d*Q*WA$#P5/jN2SOkRAO~U~0U-o"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block054

namespace DiskCovering.N24.Lower.B14.Annular.Block055
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJt0ssRwBp(0(+b(E@U-qbfX7C?f?^V8ifC1Z8(1,!k0oaHE2m#Uv*a!jC+Pnw:e:D)~,~e]rbRqzB0Cpk(f&g:?c7gzPHtzxeUu]G/H~.~F9SDFOfE^c]V1OL_9e]uxP0PT5*X:abP5/jP2SOkRAO~U~0VZw"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block055

namespace DiskCovering.N24.Lower.B14.Annular.Block056
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0surcBp(0(v~5uj&-SnI;chKT)lm-703B(!1FZKLb)w+@0d?n&4z/6=Kn^b)-6M(*L@C(O9lc+jfE?eBh/3gk9RPqGfE@=9pnx4.:%f2/v!WhN01n=-gg@3A4#YqXKn]RFus]xw4!_STCjH.*SM=6oMgRwJg7P2,03"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block056

namespace DiskCovering.N24.Lower.B14.Annular.Block057
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Su0ssUhBp(0(Qgtg2*Z:Cb2IwFL$,!@S8TU%V*uVhZ0lvfl2m!JPxCjBZaNGz1eR8n!FaS4,Z;OP20BnK)0sw6SR]]WTR-)an01e_x:@82S8vuYCfEz%7z.;Wo%MT^V19:O(5CdZX$RGym2G_45AO[3l0GHx"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block057

namespace DiskCovering.N24.Lower.B14.Annular.Block058
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt#Mk0su2rBo6/p]O)CoRsaWb4$dG4Kn]:Vz(5YLzu,U)t(GjD03FTqIDj2kIza$C06KvHfdD%JSh90_I=nK^06MS$0swY#00&!4XdnkzwD2GY;WKz)00XVWXAlFcyucs@b$^eM0CoZZvRlsr-7=8-I.Npb0CsTz9-H0"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block058

namespace DiskCovering.N24.Lower.B14.Annular.Block059
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Sl0suobBp(0(v~5cdpa30l00Gx4!?v]IT.mpHrPcrkSO5U)pa2fL008T~01mud9!ss=/P%Bd4vYW_fE_zrK!6.p9bkYRfE_QK9!@(:/r5j=4vYW_fE_zrK!6.p9bkYRPJ@UJFSC]&i~tVl9jrhOfE=sUV1OMU9e]ux4wJxu"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block059

namespace DiskCovering.N24.Lower.B14.Annular.Block060
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDj0suo*Bo6/pY17LORsaWH2Vx)xb;U$%0Ca!/0swXbu.~B7;ysEO0P4U11OV(r/:!1i0P6$*$.@V=]&kwes]jMK1F-YT5Cgdos1O6B1F#SSCtvsw:D22FRsaWH2Vx)xb=K8c0CfNW0swXbu.~Cob=rV$0CivhAFq*"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block060

namespace DiskCovering.N24.Lower.B14.Annular.Block061
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0surcBp(0(eA8.WKma/ZI]?SXU$21xeAck;U-uYzb^L@D0Cyq)f&g=aF9HB]sF,-:06Vt7kpMa]JCOi706IYcK:#^zw_AjVbWA**03F;5NPry_9ms$kfE?%!fPfuf:%f2/:1G~I06PC~kpMa]E.pe~*Z:D$0aH"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block061

namespace DiskCovering.N24.Lower.B14.Annular.Block062
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBt-Su0ssUhBp(0(T6D7y,~bK4vkxW$2H.DhAO?+&kU$N#fB.d?ZUO*pFjoQqKDC&6FaS3PZLt70aFl[o184vP5Cd/!!?woWxOx1]!qI:MHEaM4C-$N5SO5m%Kma!r00FqWVdTYJ+,&/1.0!xY9ku[lZa#oOaut98k+1**b,(_]+GZY102[8]2w-i"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block062

namespace DiskCovering.N24.Lower.B14.Annular.Block063
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLB~/m$0sulqBp(0(P-E08pa2cZfB.e*00VON#mSbq.^@3_&0YWo/l_rRPyhzz001]R00Ft%V&u(Sz2.!818aZ*Kn.=Dpg-^P4X]8BKn:79E:82]&qtnS8(aVl0Bv_H19S8O8/$BF,3;#:XYK$1J)1FdzyRL?*N6eN2EZT&AO?=F-2-Lr0Mp"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block063

namespace DiskCovering.N24.Lower.B14.Annular.Block064
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBvcX!0su2bBp(0(ek^FGJ27PN0Ctd@4$&Fl+B0kbr!W8kgCGDMH~.0KzyKYlW,OXh4%CyIfE@#l0RTGK00XsV06SP=1GPrLlT:&BE[1cmr+=+82U[#WKo0gGus]xw4$wdjPZ![oIowkgo&X1V9c(_j06W,#!2mizI]?SXJfDF8Cs^Bc054"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block064

namespace DiskCovering.N24.Lower.B14.Annular.Block065
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBUTa-0ssUiNIw7oPpqaMumCq(H;aUVy6Qmy0ki,C2m!bVVdU3by7~TE180B%5Cdxv02]Eopnw_,007-MF!F3_,IV:U0kgmWhyk?T01esQ0B+K,0sw9Rn0YpL,K]=n;W(]4Z*~9%ihuw&S?xpN,~bKX(+;)*8=s2_,Q[#S=2.cAe?3Ah3jhE&0S"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block065

namespace DiskCovering.N24.Lower.B14.Annular.Block066
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDj0suo*Bo6/pyj0T.w8P201HAru5Cf^Kxex/X1E:%K5Cg0b@z(lM(+;+~2XN[mcLvq~aIGK!7V,cGtpEUb*Z:D]004I$F!FIPcOst?0CivhA?:$FY/QuHSO5od2WTJ%CnoS9so7HxRsaWb2T~vhAO~@F0Cz6P0swV=;*agJ1T"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block066

namespace DiskCovering.N24.Lower.B14.Annular.Block067
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBUKU!0svBGNFM+IkF88TxBwf=fC0S901f8V0B/6*19_vI8[87=PL03,uT4xoU-uAU00VlJ02^i30N%YI2KFofldEt5W93s1t?fx14Xi*7Kn;6b0B:rLf&guR00Vn/hsoQx;p5ZgcB_vm@h0~TqyPhZU-rE7007;&Ve)sb[hI#k4XywNKn.)wkU$OW2Ed"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block067

namespace DiskCovering.N24.Lower.B14.Annular.Block068
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0suorBp(0(bWzg_fB+rom%xA:QOrD?06WEBkpMa]JCOi7ymkQq1E:H45CgCfhm*&6dfVqY2Sxw~AO_()Kp+Ql2T&jfAO~0/4/1hg=:kOH4vYW_Kn^op0Pi*A1OVs&01oop9#1Xc;Qf#y9T)%^fE[GH0Dv9H*Fb.B0U"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block068

namespace DiskCovering.N24.Lower.B14.Annular.Block069
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSjJk0suorBp(0(cu]i;zyKZXY&=RVJL2C;06H)L5db/oIspJX06IYcfdD%J*m*uLcb:kb0CZpgA?:$F00(+*0C%d-0swXZu/08=,n$($;6iOZ:xcjyvH$@zfB+ru00G^%!?!QuzBTn01ET,~5Cf;YU/RbbfB,w;I]?SXK39PNzLwZ^0Nh"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block069

namespace DiskCovering.N24.Lower.B14.Annular.Block070
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBSaDj0suo*Bo6/pwbI)UNB^x4ONf9S&-SA70oVuu$=IJkesosDs]jMO1E~,L5CgFgs1O671F#SSC(rm0Y4b%7RsaWm2SOkRAO~U~0C(EJf&g[ZuL1yev]3SW0C(P.A?:$=b^L@Dek/k22Uq^HAO~O^4/3XAerfGR/GFiQ07"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block070

namespace DiskCovering.N24.Lower.B14.Annular.Block071
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;zuOBUKU#0surbLIVH*VcLow5CA*#RsjGzr~m[M@jC]gcYpvpswjCs0pH7h9sRI;,^L6~0dN2T,2eb^fB+o-00%%.4/4Wc[ZwoA9ee,^fE=?c0Dv8c9YBB[fE]3fz.;c~6g-0tJM7.Q0Cn&HA?:zEbOHc&0Ca);0swV@p8?1OO3;Cs1v_^"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block071

namespace DiskCovering.N24.Lower.B14.Annular.Block072
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Sm0suobBp(0(G4!nuEC3Gt9Uy/mfE]3fz.;c~S]@fs4*f5/Kn]!mAb/e#9bkYRfE^E.9#7N2]x7Xs4vYW_fE@GAK!6._9e]uxPvgLVujX1FFaSCObg/+Bfh+.54zK@Y&?6FN1,t+O;Usj.01kocEI.y7ivWNfYybnG0CN"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block072

namespace DiskCovering.N24.Lower.B14.Annular.Block073
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2nGZLBt-Sm0sum0NFM+Iu(nzrfB,fLXn7!uY!?Ri!Bk)X9hLwF*fM_XgK7W(KF^OSt?feorJ:_517Qj_Y$Hnm!gK%tDNq0gwg3QZZ~z9vEe^9mH~-tN05&iH0sw5WZ2^yn0BwQ*0swA-L&?XDPzm-H17iRKAO@12$RGy52G_45AO@$d4.Z3=h3C@)"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block073

namespace DiskCovering.N24.Lower.B14.Annular.Block074
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl3I+rNBUTa-0ssUiNIw7oPp4WQU-u0@00zSJ0Bkit2E%lKY%?d0Ll*!5^18k*fB~=NV,N#p9lH.%:c9Xtv-YHPfB,fiXn7&~*oJ/A0kgmWhyk&P02:iq0kIum8xmLmkrluIpR+VPzyR2m01b(#0N9=F4T:rN*s9O~if#Y?[kA5R00zZ$0Bl)C2F2H4Y+q0S#ufkoTW^md04"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block074

namespace DiskCovering.N24.Lower.B14.Annular.Block075
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl3I+rNBUTa-0ssUiNIw7opUs*c=BlV3Y+;Xx0B:Rd2F6taAO@d~a3BWgO%Ehx8yU~:05*64u:dwPN.jcOYybmeHM9=^TYvyIT4-GA0kO3^8ynGpvBlT[9MS**,Jk#)TmS*F(;iJ_4UZ_G*!GM7kM6(#0+0X/Yybe+,~bJfnjT2]HbkGw$W,tEheiMfmtX*F0-"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block075

namespace DiskCovering.N24.Lower.B14.Annular.Block076
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBt-Sm0sum0NFM+Iq]?BezyLNy00U%d05(Xpc@e#)lRl$pY+wLv0NG*y2m!vt02;LH0kUO42m!bNL&+sv$+UGvI+g$i+Q0zW000]&00FX%02;V(0kWNd$tYX?]rSa17yugqHdufg0B*4W0sw3RZGr%80B(W+k?_z&llfYQ#sCJ&4VEAV60NL2"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block076

namespace DiskCovering.N24.Lower.B14.Annular.Block077
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBSjJl0suorBp(0(wsN%(Kma-bw_AjVt5EVv0njUbhyl=n*oXnp0oDis2m#m#hmr++mFxCewTu7[(0~EbSh$D,Hh/&+/l_-x008N3L&+?(mn;NH;SudhxPSrDfB,sQ00&GK0O?L]$uC^2;fI/kMgRvu2SOkRAO~U~SRe-b2WTJ%NFDGXW7cXO0EV"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block077

namespace DiskCovering.N24.Lower.B14.Annular.Block078
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBt-Sm0suobBp(0(W$QH$U-uQ,039,21EyObbkB4EnXdo.]K_!?fC11#rHBF12Wt/mAO_DoSRe-b2WTJ%BoOc*SL)Rd7yunKI#@=mnr?WG4uAj,(?b$wYP.je[c/o000%)!W*[Sf2S?^XAO~0/=E[^hD~_[-4uco,Kn]!mfItq+0Ov"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block078

namespace DiskCovering.N24.Lower.B14.Annular.Block079
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMB]UKW0surcBp(0(wsR^wpa2~PYrudVw5~jm038RXWIzsx2S6YPAO_z&=E[^h%a0=-2SO;G5CftBcZdPm2Us8nAO~n5k0c[SHQDUT4u_99AO~bX2ThmWAO_zY=E[^hE.BTE9SNtcKn]oi,XI5L9Uy/mfE_QKJdm5f3a84:01"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block079

namespace DiskCovering.N24.Lower.B14.Annular.Block080
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0ssMl2;hiMBs3BV0suudBo6/pSn])vWB;9=4%Q$CKn_1#-6M)0XC6pZbldaU06HK5Sb!ao03A1fpnx4fzrcVURk7ro0O(ylA?:zib+G@D0Cj/=0swY[s[5hbbTXe(0PkP[1OVv,;F0bphF$~!JEc^RzyRoN(g*;G0oDis2m#m#09lW"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block080

namespace DiskCovering.N24.Lower.B14.Annular.Block081
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm3JC=TQZy100ssS3Bo6/p)%s-uu:b;11EdfG5Cg0bcn^_$GOLmu0nqyQ2m#oD)(8R80oVuu$q&2-g;ial:@7nM0O.q(1OVy-UIYN@G?*r;0CYyb0swX(b%FqN0Cs[?azt+eC0?Q9I_iXm06GBx0RTF^SAhUKwJNzH0O[N)1mFBX"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block081

namespace DiskCovering.N24.Lower.B14.Annular.Block082
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm3JC=TQbiIH0ssRuBp(0(*fynCKmZ*#00XBBcn^_$rB=]3I&rz[PF4T@($D_0+yDUSzyKXO%DE:yIwoJz0CjKxf&g=ac7gzPM9%?MzU7s2,~e.[/:!1k0P6$*1OV&/D&&eD/&5~c0oA^&2m#Uv*a!jC6+8$5]$?Fl00XCLKp+QK-=BVuT:t:,03z"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block082

namespace DiskCovering.N24.Lower.B14.Annular.Block083
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5()+cQbiIH0ssIqBp(0(;m3xPvnu4B0NLh!2m!Ug)(8QxfB+jk)xdxo+GSjm02=C~182&(HhrJ~XbOM-fwTYv[+xv8RLZ$00NM(#4WQ=%+7@Syp]xJ?65s$0&oZt[01ct%0Dv1=O+bJfwg3UNL^g~~[gT:xfC02z05*!NK:&6D00U?+xDW$yw5yVg18C]^1szua"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block083

namespace DiskCovering.N24.Lower.B14.Annular.Block084
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5()+cQZ*710ssI)Bp(0(UGmbeU-rCO00Fdp+z0[:w5!QS18E8N5CdxftPlfx001@T8,V~fW^es.0BtEh2GUhvZ6^gB($xR_FK7S-w*UZbO)BzI0kp+k8%*7RwB0_ePFMf^)xZE7txCL.05+YUu:dx([au9UbN~Zsp12SL[Ic9b00z@(z#s.3MOYvPR)7F)0~"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block084

namespace DiskCovering.N24.Lower.B14.Annular.Block085
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5()+cQZ*710ssI)Bp(0(+-c3i%PYxH18O.-5CdZXtPlfW001@nOMw74X/QmT0Bun_2GrDGZBIY^)l~ohS7,nRHvj,@Qp)mG0kvfv8&/Q&wS7PUSXcl7b,(_]%QC![05,Cp18W*E5C;kz05,I&fdDr?WqB(*+SZR^t**cT-,CNxZ2$n-,~bJ,nO-iXHoBv!YrC)jy]G?K02"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block085

namespace DiskCovering.N24.Lower.B14.Annular.Block086
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨129, "00C1&0]]Vm5()+cQZ*710ssI)Bp(0(SX9ifzyKRxGQ5=LZGT5Q*cV?[g,[$nb$^eEZ~z9@Os?$@8)8xGwk@BIW6_TtMW6s1TmS*K(.]ki2H7,pZIyNa*@40)n@vJ2cK[rw)XMT%0k(A.8)w~swv8YFX-uIMg_;wCOR~I]05-X118q7mHq?TSZF&Fz*suTtYk&YYrKNc,0NZAc4YsVn+j5[)w[:3a"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=32 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block086

namespace DiskCovering.N24.Lower.B14.Annular.Block087
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket
def data : Exact.Certificate.CompactStream.Payload := ⟨45, "00C1&0^Edo5)ujoG9*9_00IC2(zz=ECAV/:Q^X#lcmNx300V9N05-*I18yq,lHj,icJ$24,T(&N007&P01dgR0Nb9xJ&_e"⟩
def rows : List Ticket := (decode data).getD []
theorem count : rows.length=11 := by native_decide
theorem ok : rows.all AnnularPacket.Ticket.check=true := by native_decide
def bundle : {xs : List Ticket // xs.all AnnularPacket.Ticket.check=true} := ⟨rows,ok⟩
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B14.Annular.Block087

namespace DiskCovering.N24.Lower.B14.Annular
open DiskCovering.N24.Lower.B14.AnnularPacket
def bundles : List {rs : List Ticket // rs.all AnnularPacket.Ticket.check=true} := [
  Block000.bundle,
  Block001.bundle,
  Block002.bundle,
  Block003.bundle,
  Block004.bundle,
  Block005.bundle,
  Block006.bundle,
  Block007.bundle,
  Block008.bundle,
  Block009.bundle,
  Block010.bundle,
  Block011.bundle,
  Block012.bundle,
  Block013.bundle,
  Block014.bundle,
  Block015.bundle,
  Block016.bundle,
  Block017.bundle,
  Block018.bundle,
  Block019.bundle,
  Block020.bundle,
  Block021.bundle,
  Block022.bundle,
  Block023.bundle,
  Block024.bundle,
  Block025.bundle,
  Block026.bundle,
  Block027.bundle,
  Block028.bundle,
  Block029.bundle,
  Block030.bundle,
  Block031.bundle,
  Block032.bundle,
  Block033.bundle,
  Block034.bundle,
  Block035.bundle,
  Block036.bundle,
  Block037.bundle,
  Block038.bundle,
  Block039.bundle,
  Block040.bundle,
  Block041.bundle,
  Block042.bundle,
  Block043.bundle,
  Block044.bundle,
  Block045.bundle,
  Block046.bundle,
  Block047.bundle,
  Block048.bundle,
  Block049.bundle,
  Block050.bundle,
  Block051.bundle,
  Block052.bundle,
  Block053.bundle,
  Block054.bundle,
  Block055.bundle,
  Block056.bundle,
  Block057.bundle,
  Block058.bundle,
  Block059.bundle,
  Block060.bundle,
  Block061.bundle,
  Block062.bundle,
  Block063.bundle,
  Block064.bundle,
  Block065.bundle,
  Block066.bundle,
  Block067.bundle,
  Block068.bundle,
  Block069.bundle,
  Block070.bundle,
  Block071.bundle,
  Block072.bundle,
  Block073.bundle,
  Block074.bundle,
  Block075.bundle,
  Block076.bundle,
  Block077.bundle,
  Block078.bundle,
  Block079.bundle,
  Block080.bundle,
  Block081.bundle,
  Block082.bundle,
  Block083.bundle,
  Block084.bundle,
  Block085.bundle,
  Block086.bundle,
  Block087.bundle]
def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists AnnularPacket.Ticket.check bundles
theorem count : table.val.size=2795 := by native_decide
def ticket (i : Fin 2795) := table.val.get (i.cast count.symm)
theorem ok (i : Fin 2795) : (ticket i).check=true := table.property _
end DiskCovering.N24.Lower.B14.Annular
