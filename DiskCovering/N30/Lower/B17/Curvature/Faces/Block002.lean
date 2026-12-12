module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank2
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(4gdtfARitQRa7D&0sv%15DPL?;iFI#sMc95TGhn3&#L$46X+mB7B90kOgbJ$03gpAghVeb!a?Q[iER,%8nr9^cvoZ_n!o_96/atZu:u4]:;G_,Lvg4M0t_+6A?-i-M4iA8(v:S;R$v]C5[Yk9LoiT=,xK9ev/BN/072j6M2Tprl!;e7CRczC*H17RB:*78,#~#9h?GnPgGhW-0E3pj2!IH~rDO]Q@yo4h6nKo^M4$v67Z4O8/0]V.#d:?+$p#b/AfimM5I@%q+AInY57cmYB$S7AFbF!R0)$N!VNP)banb_e4ub&O5h73meG[HT6:~~~bE2m][2ax)i4p*fSCU]*PJl!=355@jN&rFII6*/r+:1b/a).Dd2qEUqgh,VzoNMWVn-BlPFY(vU5[Yjx*g#-3ly_Dy,5LC7Ww~TE$DiC/vPvL5pz%Zpkj%cA,t#;sK?-MI9?9#b8JE)(+~=mtBdAJkJc&REDAu~*It)SnA#q=.ggXETK)?IM2m;TX9z:7;I6/hpo_XZ;3lOg$0eS!g-P8OZhN+C2vgu3IK]jxD9%!k6FIZl99:Hj39D9T7B1E7BpHeggU_HEA)xp2FWB::wApxKQ,W,5J1o4P(;%Nw,QviY$PzXfP2@9R=/Dnan5O)%VAc+!y0J5[S+zSKG%l&Ik2T%YYi9k9)z0/Sj$?d,Y!%afi0Kg#5fPx;iKmH)oQ([cWgHsH(3;ftjZG1e84zcj6NL97WkRAXK2b(IShGq1]w~2;^2.jFc4.t^m9Wlm64k4tX13T.(0BZmObN~xQfC&XaY0?Olr]1Tc@N)#k5~cwH$O^BOx1u!uol75iB:*6RqX.Cq3vKetM&JPN:-NEN)PmCQc!Lt6(Bw_*a7]tEum)Hq2hac=2ZRd%CyS3:M+^FR1VUzU2$3iOf2mFZ.lEmk5^^_dB_=Vj0w5t0;V-5aUvlrn06~ge074]6xFdqUt6,cWg4]4M03m.;+#V1k:(3-?DP93!2rP(c2t.iMUkh&,Xy/GwR~HPskt$#i/C/U^aU7lu;nZ5ZPyz^(Is@3SYP=&x,y4jO1RgAD]sA5U0ucyLy^@i78=LK26z5Q;K=y+=Zw7Qgw$DqH..j&q6+wVO+W[bX0XifX.hH~t0SD0L2pB_DMR6=O.QahLL7_yR4]Zo[gTx#F&JeZM?XkK~gXfgPf[n55$ddqo*2.9stFpg?$3yzFK:z=Nc!C4OgRzege.)s(t,X_dG*rMK%71PTbyELVfzzU]M4$u?9+(6oIAq&(iC8qi00.=tAUs46ivb9TdhJC:do6Gf0tn]8ArnPR(0GhM@^n;-^4cTrBuW55ZBsykEuM)x.5OE,004tg5_,suTZ([^hH@6;7[SnwVSqudfdoJeh0_kshOB,,2I.J-7(_Q6M,myx7yukkl&f/kfII*oCJzu$Df=r95:7is0u50gzz,x)wi5V2?bgG*0?k*"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank2
