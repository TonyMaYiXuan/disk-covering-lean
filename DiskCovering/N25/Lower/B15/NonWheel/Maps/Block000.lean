module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block000

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5473, r"2;0^:s0/FMj0%DZ@6ooT:IUWqk@x-A%m-)900!6z1@cBHMGFcDKx9NS4FF@9Ze0shX;x+8D59ArC)qblLS)Gk6k(ycwx,0&AfM*Og#GP]Q$)S&C*3wpa:a@1l02cgt&L5_E*C$^2SPv&Ob0^lbZ%WsgcY2C2nSAFV3t5w0pb]en,x?j1PD8jA@q.&N)so^jIjan$UzuH&CQK1i9i.D==fOf2P7;uhz?:.3t.B51EnZNTNEZjS(lpH1H&1y0k-eC17qru3q~qNG[A:1Z#K2H?397:OWr?=WI?We5FZGkVuT;ut*N28s.*p&pgf9!F*YxfKy(m!9SjDXNP%onHL!p&OxV0n699qXz+o!lf&-:Y?J5qeCGDtBrU;)omk]oFWw4PJMJ)-@(5XU_RC#JrmWGxQwF&fLMg&DAOaMf.]QwArYbNOsOE5%w5zLqb%07;*h6yYnCB,mEL~/^5xQ0joB8nId2[~tj8K40X(tteT0Eu)/03tDy5I,TdmSB)lwplO-d*Y4D0EMjfIk1uy4~7x*Opyo@$[dJMD8d0;1Ply92y!AG+s&*aAj3lC1]g/-p=!uNXk5Et]6*,NND#9K!Dxhl7K::nq8aRjgcbq;43vmiq-0TN#BE4r3c!ce3=Zy?LHr.v1P[xBe9)L#IE0dlg1]H#AWTwu1452KlF;kE6vhJ~VAK!^*g$BciW.:Qr8xl5foX)G!35$EML0x10s(S;5*ZAAKu8fH7bD]hC/l_s1X$!kMg.8W%uz!OK[_7QgsN-9hQ)_1(M*IG0R!;N5da*72qK0Mvqd]$v-+-vm@f8aDM$uVpFyV(09/.2iC@UC!:9OM3xV.[Tm%FG!HTIOLq8CMQ$m8!0W1JGzy.jW0O9OH*mVCkvH?jt)C[6A)EtorEV^a13OJhy9V5]yFpwgK6$[Cwo8zc~K=uX7F$4&X63a/ShiD0TkqPjg2Xl~)oS:T]K)PS7A@U-h5W*h?fh,Vw6payt3eXf2e9*E1EE1,I-9+nG7_!XHBy31rCWwj&3KubGXeP/)KnfQ!GiWD=8bAscE=-qBoiu.HC^uQ[K^E-y08qKJVsre[-K]DJj*7TyVzwcqF@sXX7Kkb!-i94ec?:d-q)K2:fDv@ih.cnrf(Rj)K[xLW5EF)9EZ^Oi1z]4gCeRd/Y&bWHT#rm4z($nh3Kl@yGKR/M8RBOIs!SCh2jEBGTsGPopmiP1i,FXp4&adK/8z/@Bf.F3v/mu!$~GWC6Nelg!O;RqtP_DH2^).NZbW.^%S64%fP8jbjY2*l&7d0vMyTkY1@wma7[2En+].A^aWjHYfcPZesBz2K!bO7+ei%;H5lbxy2bUAis0@%&p%1cAK9H1aOhUGVLk$2x(mjZP%E9dL/7Rns0ii8u8wL.!P(WxYXy%UvKnfQ=Z~_rF7R(fPLg.:MIrB0B3iZ$$7YL!G;0~KShp~dWQosV0bEUvs3#*^t0dY,GYJgo:92HF59~Tmd4-T1zB(xkSrfL,?siKVvh)M,VnXH6nUri!vTuHd9Vv.Y:Qc]%:X+k5Q$]N)(34nrFX,h.kz5vxT5-+!YLhn;g2o4a$av(J?q(&,3(2UC]fdj$%HR22jB9VZI2no[]j7m5eXbf7gKw]N^aR*/]Ktw:X$[lP;5WxcY3/l7fYl8]lDdB^xNEX~nDyC@oL/YS&Mn*0[gNXoO)*~(m(2fECa^$vVL~ubECeV+XcfkQ,m;St1Qe@GWAf!XW*$070fvgfN5T6XCOo-BQBU0hpI49%]f+69^?J6e//+L,!dJ*[L8VTqiQpoV61^y02H-]8,LGxoURIcv^kaU86ARWaA0^AGS5C-%KvW0[_ZDi6xz.;y:X$K7ex#7hkk?!K/U;GJt$h=3N3;PH0fCL30fS-3$Fc1U?38/+#ftRXj%hfdiDJFnG-6ZdtRFHWJkcm+UE[k~H/n%jNs8UQqCb/r:fWaAQ+5$4-NT%*Y1e1~l/mZhNfUt&WEDYM*g=B+yhcuIx5Yi#mP@zWskZTDG7swhRwnICTP?OYfD.vXHWEX=q%#uckdVw:FK(L1P!VxVH*ja%tu^rD[bszx1qy[F5wpb^--sS7l6a*;R2q+Ft0)P=ih9w75O&1mm9I%cdj.F7=W]7VT:L;Hq1C^m%7])]b1=sVcUqK6DfRH~3(GFQaU/S[m?3Dh%LV-t[FtKx,LXH43#:c1O%a^IC2#H!1NQKHq0LbPD1PjE)!EaTlMF7($EPz6?N:B_y%+LeN=i_M*-sfA,!w@dkG&&JteBGcN0zlyG75jW,0)Yvb:7W_fX#gl(3EMzALj8ma0pmacAv]kS1pt?Jg@xI$1LjBqK_40bMz-chpc*d;)CI)hnE.JJMk17S5EtSQ6VnokJeha[j1h@w00c)cfeWcmB8CJ(up&7KG!aO_K=/nr0xIJd3;ULCC=g?y1O~[;hL1BXXeLk$j7Jm:Co.VUsU#6]H30%LAh06=UQ&#~2C%?#J+:0@6cdsc!-pMA0uBKOCLs[gP]Akw08FzBmXv(V1c+M@2peP*0V9ag6o4pM%SKX,gK);f3zefNG(nhT(1Dnk#2JGDLp(*Qif]m2%@$aOTabw)[elGFS[oAPh)O@RGZiilfY70^FhLRUR*bqv6~qGIMuuppfhLjkhB253N[RoS0Z3;P2n7O!V%%6ji7seo3.UuKz+7:4(OMa!=~8sk..XiMGp48l1.RwfS!az.3pNd4UP6?Gw6kQY96:~vl)/aZifGBK5lLxgl)t%w):Hx^3LF545LzLQi6JftumU3z4_hkUmLO0VBH1tqf*N1~8J%$m5iCKt1Vl1m1R;yum]z+XAxr[#=X[PxT=s+g8zmB_),!2idby.,MT~2LEMvtOV-cz$1[D3"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block000
