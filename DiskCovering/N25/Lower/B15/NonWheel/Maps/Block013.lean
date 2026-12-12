module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block013

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5534, r"2;0^:!~rXw1OfmA2;z!SRYO$?Wl:-MAoL9Y?r&#^EMvKJT#K1:g2w]l(;d:+s92$rD-O+fO9qS;EEY:fG/42PPsZK1-gNAH%dvcTEKs2xn;5jJE*6T$7AgZxjWhwIk4Bsq$y:JP1#cMX;p,t=mO!-)2Ao@i14b_Z0n7@V7_3Gq%pRZR+[AW2(-t=wK^F9#-jn_V5MN1X3nk+PmWYBnKye3T;n2eK4FP?Y9U&ORLFv-VlZ,~+vH/kQI4(uR$:s/5fQA=/TP@m/,$D4gun~~a-IRqUArKLuVd:K#0cLYwIARdtAq**m7*rol($Q/Zj]6VAU^d3wxGcg1n4lM+5Ku5vNJoIj7^1pQlz~A735N_Y5J*K1-4#ESgVKyfKrsYxEI2GdkO:9_Nnn?ZfkzM]!gRox7zD):vxM6X3eZvl:1=kHL.AsKEGi0!geF7.pvxGgSfOVnMABX~.lM@dFUBD9(HVh&2nrl&kRlLdT];eF3INmKWx-VS49J3w(ijo6-xHuw)CwLKn*wqOn[auv20/6*31??VqT(GwMS[FNoNpHkkx:i@hG0H-@_n)=4F)BN5sVDM&7xo^y,nMBLd5()I)r4OBh*,tl86EX/QoRG.HDc/h;s;WVQ;?6L2=8[I&DCt1utMlFi3_l2f[0#rq+SnW&@MCHW:m)XyJlj5(Hk=AU:jqFb^!!4FeFKW5?AJF[$FX1C/^LEJ?q/Mi4AG7JO7r6NMKHk,4OCQ!N1T5HAdsKs+$rcq6jnf?=@He0Z7AqG0+U)-AzLBZqvZlt!ZJ5Fd~xxWN#.)s2uZ$qfg=LyjZj8MJeh5@09x%79wD!]+1*ZyWIkgoH*EcoxV%[jiCuKrtc+rhpD0-~H1f4NBxM3y:,#KurEEf_nvUA-B7-,7P#O1Kqa*wGH?ALPQcEwm]VdJhbWd#zmnkWL!,kAq@M]g)Y$nk$PkVY,:]hUO[ms%YxKI0%wI%K86nicHC/B-eKOwu!P5D!UwQIc2u+h%oxui,5X:wAT:eILC^~)P]YSGmgw3:3,K_a4#*I%=E_1%h!+yAE+wEK-?/6&kSrn%hh-=aBfT1+1xPLnG_H.Xqqm6GN~e$_Sppuz0vIHfNocVmer*zn@.-$@K[=jJl5r3~G+5I:&7@15LIKv7)f8$.0!eZXqqr6jJ=oLRSq2cyEFiKlHy~87a-d:ogE6_Z7=~wrS:Yghn=9)=c(JjM5Wi8a1LPJ_?KCk08XiC*SilS&*GAu)qfJm0/[((9MIwNVG5ELx1mvdDqQ!*r%d]d)#LziJKNLzStbE!/xnq7IOq;a!CQieIMqR*c.?yEJ5./?ck[QU60oNhW1lRFU!DeEk5X7woQ5)lqc?KGwZ,Zj4k3fNhAtWId-eIG8AuItBM#sf4D#bb~7PVZo(WhWUg(bXp!GQrtNRdSWlTnO@je)#&0Fo(y#s^YM@qN~%/iIRY(%[iR*8(SxkueiA+F)W31ms(BWTiy039t+o+QK:m7?-=M-SAu##4N)L))CCG=d4EKrW3CVH3](awe)?1Jj&?X5EdX9z^df998C3u9YJk.1]$wWunwFxO~W588t59La4^FmMta,_n1rOn#590@1iQi]ZUu~k2KOQKb=bHQZUFc^F6Z:90~3Iw#;8#P#gW7bc3PK04H]#)vo4EIp#YLKKU_md[M[)2-Gy@H57bcugxWU50nBM&Ku~CnVL(_gjvzu5Gz,RnSXCO42]p,_4&Yu)7(qCc.O1,K@zFV:ww1axMH!blVkZttE:e&oh(QoRjY[-+mH@a,cZ38(IM@U.P%s!^p#vdBY6BT8#bcC3gC4rpW+$jC4FVl&Mv]/*698@mLTso5tJzcxK(x3s.,zY/U4v);!L$LrkO;E2[0zKY*$wDG3k@Rpv=B1?p9n9cieR!EYS==?Kr!tbfV-?2EiwU+t2YU@C5M-;NW&TBFu-ficukN.h%Ph~cLNmw7NZ0~kI1c.jLVT_#Dl=dTcXo~0FptmFM-5:V[d%.J$dAUJgXrP7+s*TZG^EM7hi/y-I:u-wwm5n0C@Gz*p+*W.3oqaFG;2r1NqxPsys;$ydW@UalovtqYBXnH-ZPwv/An9R6OD#0U]mjd]a0h!BB6Do+5,73lRlXfH-W$axE.Iu?D8b$PY^VKL*_3l4mHO!V@R$h%8+$E[pdKHR2jdat(+GvsFSP8C?jYh$NH/okh6=0E9s%A[xK-6-3czGzbTbAkd.;gFu_GEiwc!hL0fGTor+M8kZvGei0aCVFef91]g0uf[_N1./P,(?Jeo@PJIgtf-sOXTr=~)cJXYo!b-J(Y6ba#rXVsPTV~q=1vW^@Q9y*p91#e3#v&C-Hf?XKPL8SaCl5bFK(u:/-~*-xwyI]jo)m.6-~0VRI4qg9X&2HSKH4H4eK-ULKyomkgn)*KCKL$fw=T6mi.(@I7Rtd!6,A^QLW2B)(GdzDV%9Y9[[jkC5DwH:Fk28[h-a5TC/rM]ffQv&hjK%_7N,L7Rn!Z=U^K_7geL9VNH1etFhGh-L2xi3&/Kw0UZ4l]fIqIlpmPG$xndwB1(3H8E7E~l#M:.~fk1:00wS4GSqKS)4dUTgf=%YO5Gn/uIRsm-AdnCqEXJS?LmlJ)5RK6,q17.?o3=_:5*!dFmqrUE@~E8F+tA!J.[4,a::z$Y?BZ$ON_-v[-8[CUe9NN_Y*7-grlc+qX;~W$Z%a=CP!?YvG(l-[2j.Q74FOT+aMKvO*N$&fES6voU#+_c*3.w$1NGxuw~J+*1&Yn~h16ukErLKR;Qa(f3)4YIz@lPjjVu!_p:[rAm:8G^iuJzc3HXE(W7s0Q0QkZT+^dp)m;*k86ACb21Lle_[sfhwP)$w*L4GXA5_uF~]q3+#vbF;j)%)AUfIe&p?8hcdaZu3#yD1QW3]DiVa?Is+3%r&z[w1C^n:i?AH5a@bY%k7whY7CE6M+K5wd4y1AXq:LP@cLy2N)HC-2?FLP7B0/v3[xG#jZ*UtAP3.K~S,[C]p7Dfd3atOF:4BmY~TC:1g?/iw:lsoiM)[on0*+)U.R6$bd.7Ypz,X%HcQ(4Pk.T1B-~."⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block013
