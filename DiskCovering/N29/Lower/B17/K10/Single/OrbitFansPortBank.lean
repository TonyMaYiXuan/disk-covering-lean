module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger
public import DiskCovering.N29.Lower.B17.Fan.SharpProbe
meta import DiskCovering.N29.Lower.B17.Fan.SharpProbe
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
open Exact.Interval DiskCovering.N29.Lower.B17.B17Unit22 DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanPort Fan.B17Unit22.FanLedger
open Fan.B17Unit22.FanProduct Fan.B17Unit22.FanSample Fan.B17Unit22.FanCoarse
abbrev Bin:=Fin 64
def owner (a:Bin):Bounds:=⟨ownerGrid 64 a.val,ownerGrid 64 (a.val+1)⟩
def row (start k:Nat):Fin 256:=⟨(start+k)%256,Nat.mod_lt _ (by decide)⟩
def code (data:Array ℤ) (k:Nat) (a:Bin):Nat:=(data.getD (64*k+a.val) 0).toNat
def checkAt (e:ℚ) (i:Fin 256) (a:Bin) (w:Nat):Bool:=
  let S:=fullShell i;let U:=owner a
  if blank S U then true else if w%2=1 then guardAt e S U (phaseA w) (phaseB w) ((w >>> 35:Nat)/ (unit:ℚ))
  else (List.finRange 25).all (fun k=>decide (ticketAt e S U (phases k)*(unit:ℚ)≤(w >>> 35:Nat)))
abbrev check:=checkAt eta

def verified (start width:Nat) (data:Array ℤ):Bool:=decide
  (data.size=64*width ∧ ∀ k:Fin width,∀ a:Bin,check (row start k.val) a (code data k.val a)=true)

theorem soundAt (e:ℚ) (ne:0≤e) (i:Fin 256) (a:Bin) (w:Nat) (ok:checkAt e i a w=true) {s u g:ℝ}
    (sc:s≤441631/100000) (sp:0≤s) (up:0≤u) (hs:Contains (fullShell i) s)
    (hu:Contains (owner a) u) (phys:DomainFor (e:ℝ) s u g):(unit:ℝ)*|g|≤((w >>> 35:Nat):ℝ):=by
  by_cases no : blank (fullShell i) (owner a)=true
  · exact (blank_impossible no sc sp up hs hu phys).elim
  by_cases sharp : w%2=1
  · have paid := sharp_guard_for e ne (by simpa [checkAt,no,sharp] using ok) hs hu phys
    have h : |g|≤((w >>> 35:Nat):ℝ)/(unit:ℝ) := by simpa using paid
    simpa [mul_comm] using (le_div_iff₀ (by norm_num [unit] : (0:ℝ)<unit)).mp h
  have all : (List.finRange 25).all (fun k => decide (ticketAt e (fullShell i) (owner a) (phases k)*(unit:ℚ)≤((w >>> 35:Nat):ℚ)))=true := by
    simpa [checkAt,no,sharp] using ok
  obtain ⟨x,b,v,span,br,vr,xx,yy,_,eq⟩ := phys.values
  let grid (m : Nat) := (m:ℝ)/128*Real.pi
  obtain ⟨k,L,R⟩ := Fan.B17Unit22.FanProduct.bin grid x (n:=24) (by simpa [grid] using span.1)
    (by dsimp [grid];linarith only [span.2,Real.pi_gt_d4])
  have valid : ∀ j : Fin 25,0≤(phases j).lo ∧ (phases j).lo≤(phases j).hi ∧ (phases j).hi≤1/2 := by native_decide
  have hit : ((phases k).lo:ℝ)*Real.pi≤x ∧ x≤((phases k).hi:ℝ)*Real.pi :=
    ⟨by simpa [phases,grid] using L,by simpa [phases,grid,Nat.cast_add] using R⟩
  have charge  := ticket_at_sound e hs hu (valid k) hit br vr xx yy
  have fence : (ticketAt e (fullShell i) (owner a) (phases k):ℝ)*(unit:ℝ)≤((w >>> 35:Nat):ℝ) := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp all k (List.mem_finRange k))
  rw [eq]
  exact (mul_le_mul_of_nonneg_left charge (by norm_num [unit])).trans (by simpa only [mul_comm] using fence)

theorem sound (i:Fin 256) (a:Bin) (w:Nat) (ok:check i a w=true) {s u g:ℝ}
    (sc:s≤441631/100000) (sp:0≤s) (up:0≤u) (hs:Contains (fullShell i) s)
    (hu:Contains (owner a) u) (phys:EndpointDomain s u g):(unit:ℝ)*|g|≤((w >>> 35:Nat):ℝ):=
  soundAt eta (by norm_num [eta]) i a w ok sc sp up hs hu phys

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block000
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "00C1&000Dl0000000aO4FaQ7m1[q)xa]xyKu4W)0AV2?-g26vvhB&kWgw:!h(EmedoPaerpJ1T[Y:Y^=K:[._6QU!sgb&5M3^$xj;uTL-3h#g)v.wgcz~Yd@",
    "6d^%cgaDgpK;H0efdx1qxT:OQ5O6Ss/mRYV03^ZeK-aCS57rnnf(:MF5+iOw7]^#R6WoG;jZ[nNgaim-xJ!ud1Q0J3U~rkd,ufC;04cr!Iv@wmGGtSLkZ?:l",
    "huVU7!4Fa-,4K%i9b;=M8Kwb3Mw1t[u:u4V3;*oM0ti!zE#MlnQ?5;p5XpD~P.glz/29suXow&nn8GKZz&JpJW9EbUV1yYF(FX?B2XX3#2G0PY.2]R+&-bG&",
    "91-:VfdmId6?I7IhyR6~015Aae##OMSRp;#.RBm(0#U&hKtuGPLPiJxg;T8X1XFNu(jZ5-%K*Uu%;*.T0YU&H7TyjP1QkYN2w4w-ONrzo^5*YE3y3KAZ~]]^",
    "2V"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 0 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block000
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block001
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "00C1&000Dl0000000aO4FaQ7m5)c6,P!Vm&Ao?UvW8DZObgUA4WVk:/M_&^;=Nk4@h-M=_-RCW;Ck$fX6QnzjH%.Y9$4eT,oC1U+5,lh.0^-%5MZlo@5DOC+",
    "-0#y.(iLb+Kmawa$I8G?*;_dCoB)u8.-s7F-UNHWlb#//0tF;1R305d21+.2PG19rl5j$V@XY=Mw0I~;3/k@J(joLPATm4H1B74]gku3.7T@2[lHwl(un:e8",
    "!YhM6H8[,EK;ItBFacPh8m3McE]y@$%n2+E&V+-!tW!)l2nb4+o4D/$5V.PwK[y8eR!?ZIPIw$4lOhv:xG+I.W4lH?P/(n9gNHw$3X#hO5Fa3c-@C^gE[Y)u",
    "XAocrfP@5657,f7U(JLv00]4ZmQofFXrY3kfG8oJ(&NE4P(g&rdqpUKhM9RK2M3?#GSx~[yMX_$U6We?!U72-BmN)EgbvB=lqf#~c9GUWakvHuAY?vvwh9nS",
    "-Lo715FlzeR)9_zLBwCN0KCW-NRFZUc-FC&d%;6103^t40bvZ5nH&Uh!WE^4EDeDI7EKl~Ts;&Zn7mu);Fk5WD6aS.5)ff8NDv6HA!b-qp?E4rWT%p4-E+H/",
    "HKcV1=NkA]h#[Qr!3YvLqZLyi8:8or3vWR_M$8$mU4jHLLMk^80^.JHKKLki5ZMp_adMyn,VGowA,)3M09Zf(Mu35ju!DKPa^@lG15.7c1$*H?rfe7BRl.TC",
    "U=f99goGZ.R;KE(2zQqj(7[ncLo8IIMKTZ&Q?7GY%p4%vqBH-,I6-J(3&c72fSDWw2RE/@5%EVu)8L?8ehileK:[Y+6w)y#gdfF)OlqouC5RRte+2-u1&k8#",
    "SOQZ8W*893-jG^9EFd-=K7nTBL)@d[hY]FV[LAX,+n_I=HjCkeVL/BI7Pk,PLICD5A]eQ]AWMuZ2nqy*m8;,bcnAn-+;VL84iNt+7(v6NA;8a#B2.7JoQa^V",
    "dgw4h^AUpl5Kw:?#xeldfetaMF9vVm0HV^iKTN:FL(&d]S5Sklfyf2$&w$5^m/M5+xsBEVVSx)18pR!9!W3s9t]h~,AkD_#Necypn*3tyl;n(YbiGjf6cGP1",
    "Xt5;BAu;ehqY=A#M7ZLuACN#mTE!1XfPjNZ$!UsZ-R#ZWWB;X[5oEHF41j?cNR/PZAA.xBWH?i*1qe%zVi;t95Oo=8kvPH#9x7O%@(TjLJz(O)KnV.#09-"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 8 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block001
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block002
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "00C1&000Dl0000000jU5MF0Q*7!Uy;$x*YEAZmI6q3vWa.nE(!,ym2($cCzh(6E774A/!mK:*Wpy&66t8zzAm51fL6%%Lv-c7%i=PFc[82;!LJs!$SR5Tz^Z",
    "0m,5e[c%0/kl,L8qheM-pg2IJL])=TV1W57/8tYL4KfqQ5o932W7G~G5rIMliWqbqf&:9ZCu9$y2nmYX&=1o)kq%roKmabU!2p10De.RKIv~J:!A:y.L4gai",
    "8+[!g!Wbu4FfFfwEzSrvW+R1!n.8dF%;b!i7]s8P6cA_NcX2$NAU.UwV_mFp;7pJQatKI5YGp[75P*TnN%-qh0SPjum//Qp7v%dA0bPN=$si(l-]yaOls:#B",
    "1@(8fZ,8zD5WyXIA;]KNGBd!xyp#^jP~kOWXb;hlfuX.#H9x3op#+$~3IYm20O$su8#%)Q&yqTRy#=pd6meWy3.x2f+K;m*5KB7DVS@LhhHz/72#72o*-6hf",
    "NKinWMjOFppoh7cp?1X93lkbk8&v=z.=Xjjhyp;h6)Fk~gak87Pe2vO2o#kxn2h,cS0~t$SgsBbNbwL6pco*YQS*VuC@n?+afatOg2;KF51@zMk(tHdApn5@",
    "mkD;WfPw?K46qxjB,X/CG$F&@*.pr2L1hFZKzT=LY5He+OYp#i)y^6qVSx)XoFW2B!Wn00Y8*KNHBNapdN~Dzo1^%U]t5@ZXv!c,6cD#HgrQvuArfYJ0:~gJ",
    "493#u.S.A.c14GW=PLOIN@mVA0R~dWxdKih7v(M!B]qS/$+skcoP&frxI/@K1@*PJd#Hbl5St(Xz(tk],Z)s:Bft.LVNrB~SQtX/qE~:wAca@&4S*.cd$7Pm",
    "87P2C8;wVfP?&(^GX]hw4tm?C3.z$Z;l8?&5D[CMaF-F?c6#Z~bg(cW;NflE=K[_y/D.ZQu!9,T6=g?n1=m;dAKM]8/CBzr*n)xx)G%rk1cV06TtqE%2y2*R",
    "7?!6mc[n$mE4~mAR?d(HL;9vd=?Zt8I6,8kjKKZigh=8!1F?txGB(I&ZNR^=9gjT/fkFmk8vr]i1R/)&AWrH6CyWFxcFh9@6Rb$s!~@s8fLfu70oE!RVZjX@",
    "fF:!xLK.jgv-k-C2hg!TJ06CFpc-BG*9,@Tc.spC7!aF2%#pO,A&Pk!fy5Lrgz2+.48T_Jz?21Rkg$h&jRk,LK=QVr4+l2E8zz$(B2U7C%$hJ1Vg!UMZd-5+",
    "2;#cru6Tb$5DzZwu&-g)DpvtY-K(2$q7rQZ/r_]f1ce5)V1XGoU5n4)0n#/^18P9Q.NFU9.bgsNHyX4$0t5%gEoezx2ylzwz[C#lw,Ovjf@wxJ7RXo8d.lNu",
    "90vq4LIW@d4G4as0O9)B5LZJ)(Gcz$N[txc+)y+j]X=-6cwj=Mr(i^Zz/0X[SPyi71ry4S4twEY/TRHpoWjBl3pLas1%w~YXY@0W2tS)j=Sl.jYc#OO%s3Pf",
    "WdVK:h$J9_(%OTPNI(q3Yr&Zyg,LJa1,bBm(zwb/0$~9H5))J(0m2cbBhUq)1TV:XSY&X6T#+t93N]7?AH-W.;g^iVVA8,Q5Fu@iW.j!aLEK%=gd~@4*pxym",
    "VSpfkuEKzb@z%0VY7PisxC;o,91t5u3qy./Ap(gwBR-q?Z3%Py%5Z2y568rTz[%i8k0b=Yfd=18dJoY773a1c4+w(,PVqScT!n,-(r)lg3kZIk)@9ao5Dz#/",
    "=u$EPB5h%uHM_Sw&odhW&[3l4#qowekcP:OZ-S]K39^5u7yw_*C8Cw8AHo6%s3?icgM/~4Oo$/+2osb_n1EsjTP5g=4T/m9M6m~8WEdc,!P!G3C@of[Mg~gQ",
    "f]5HhhFB0ladJh8F2G:[J&0r*KtdQI39/bHKEOhf0DF0"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 16 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block002
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block003
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000001ONa4000005CJ1VWVmWNy&W(=g1Xckd/J1Z1@j7CxEa7;2wSjmFgO6k7_vn$-CTUpFmQp&z]UeaV[BrGfxHIL2+9XT1K15vg[5tX27nwv",
    "t56+o4!_9XzQ]Xl8Nhx8ZUA;.On~zWyx[&RjRF!A[~k;^2n0wn]R5uCd.c*Q0SH%u67YWo5bp%/AaW)Gb@yUU(2xWm72sFG$OuAgfV~1i5P(/Ql:lWx39x4Y",
    "5bt0i-P3-2EdW9d1PDk2fdnSP6qpMP2v:y!Q2!wV3lOM1T@gq&CGd/(041*alz[^!gh5/Dn-:(PJAk;c)@~yfegSeCZGpq!&I1=IT;2~1yar%Qy$2zI$PA#:",
    "fDTs!KpWt@6dcY5z%+m(NIDD+z,xd-z-xIi0P7FjVCyh60nP-4!P;+/1MD.)1H8b=2l#032MvN~5TIk[4o3uNBH%&X9Oej6Mnm7+LaY.ufj_S#cqhP+K=bp!",
    "QUOT-Kp@Kg0/f,ELK5Jx/qgRX0:P36SE+!6gGdaBc:xGfupD5S0uXNpL*U@RAzl![fqZZXJSxDX0oWKrg2D%f-4p.agaijuYW[6VLJ2JZOsV-Yo1~5nkR4Y8",
    "eStg$5DTye2LreZ-B]sWHV5Dq0@M~ltPH;20hPcw*c,rP0~?3[Fg$;H4fo*X-A8/&67a#yz_y3TNMi$?f$Rq0?UDWG13(V2v!V]O2XGyrCs,Y(4B$M#2H,oq",
    "CP06O;m%$3M*#-1,GJmUg#suV]ejM40tBotfP?Z+30Ne62y/pb5K^BVI^V2dct8RW3ot9d)C3@WU^)mm2tX@u$p/D+g%~w_3m1;Ouzi8awtyiA7z7]#0D/_@",
    "3ak(aggnBQ=JB9zH-Bj~732a44[=2j&w$$]bCKYLO9SO7?+4t6NC9vhYXRM0o&wk@*Mq&l*ag=Uu;GWz=C&e^Xbu+xU:JZe+#F5=-4*.q$T-i[Kw.[6&~jKF",
    "fY%EvAm%VJ0k]*GLC-[r17sty1Ej$A2T&Dd2Umfh4$#!j4$A^$AHmD09o[0TK7coDI7^~jgan=uarh&E7Y:e~/I_!SRuw*g)Zl:v$UeWpIl%%176$,;f_9Ev",
    "9svj&pcMeA0uYl0FJP[]AQlYZz-QqXj2l2;BftnkIDqH[P!NOof+Pg]K=4z!cpYSb17TzZ3*o=R#G(.zKmi08fEl/Dz.rp8IPgM8f-kZkU~#m!fVT~bAnkA.",
    "0elKI!Q9^S0;,HQgS?0/1)xe+2LXZD3jhGH4if^D8Q_qB97YCUF$2cXILr--X9V5Ia(Es.(**ml.*+e-xEwd&&fsnVd?NDaqrmn9P&MQORe@)f=V;Cl%LBL$",
    "z&oZ6)&@td!*gUEOcOvqg;^7z*dxG#4sL*PutNb572ZJRV1fcjA?(BY!2$%#h5&:)pbB6B0SFm@6%cbA5RV18Aiib,9t]vK,8/*!8?C1(un0n^0PX_s5QF$S",
    "Di3Q/4RD5n4kaK#VSNR5F95-@-u9zq0R$z)6*x2reg1@&=IoiRj232ya1@8opb1(q:~JlBXabbL+TcL_&=t)3xWJAAz(Ul6cY!zsFa)dz]]pZJ-PG4z9tYqS",
    "175%!d.:v50EM79m:a,k150pma6Ev^3Ku_+U_6Ed5U+vDz_?F33_FMDf$RpDq]atD13(Ty.CYGm2XGxhCqx~N4FEpD,ncuQCV+ScJ:YP7M_Ytg+~DJIhXN[U",
    "JVDK11@X:3]e!5%3.:CD0SIq[6o5nv5H^%,p$-^zCJTTnB*X+E8h~9uXb3.ofY*V#5QR7_*97Nq2/I4,1(u*8-TZ&6OTdB~=CyJx0t6kxDflXf2sMh@kVJ+7",
    "Aqco1gb#rGEKz~*:7NCY0n]MtU]wK7HYkDDz@tRAVbO!JfdB:YK&A(00yqo6gHR6N1n;IDlBgZt3ZO56y.j[+A3$6N%J6VlGXTT]wm]*qZvlu6twF[$=B/g/",
    "+yjunj0V6~yay^Ra1CI9f(~y3up8hl5FHi/069aOP&$kaz-?*Q=OBs,0QCnv!0s;K0r~^RLBU]~1T,YKgN;x-2.Tk$2Qz]o5.r?n4x0oRC%[%OA-t(mfpj1Q",
    "ycJ+jK+p(4F2Jh*=DPNUfqw.!Apo#zP#39y72w7L8eKp@!R[lS+kk]45D_nP0tkJCEr1;15TgsIAdyT6b_[Vv!jjM(BoBZ&4;Y9$l~%]Xrs?1k3(kX;fjk9h",
    "nx6+#0-mcwhe8gw1)vmQ[iLEd2mmcZ%?*8G5x[#s[e1h0CjhYq6(H@#RRM4kYQf)N[U1/lR)c_Sm.AAAu;Gu*cnkoBW)3d]fEhqn+#GfXU?N2z&?cTTfNutU",
    "-B#0TfYJ(EVCXPC0p1$e0n_h.1F#qJ1FyjD2Z%1[2XTR.5Aa9S4hIC,Az;+f9A*gsML-[=IeZZSkN^IRboe1aHvkWi4e&yN9w5LW-H;6lh5$kZdIfMAfP?H$",
    "3y4]k2nB-?aHLBCvj$iirs=I?55PKL+yo&uK#qb+5I[IzafG4RhPYh-05T9zk+6o!Jopc]"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 24 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block003
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block004
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000001ONa4000005CJ1VMQb)b4LV=f!B%V:d.h?bg5/-jI1^8C0GZ%*Fe(6~8I$1a-93Dp9%w./z.:hG8PS8XfgA-_lBEZ00%!^Rr%n#%1z-E8",
    "o_;Y,4_dNLePB2Y8GvDiituo@Hvq]3mO$cgcmaSOEkVcN#sfqa+/G+AxCWpSy$3Ua*bTs/gbsrPkQ@im7#%(a-5b4]SUT(uK!1kDFm~7)fcpV$AmDIK0uC7a",
    "fyLmF1aKd;gP6e*2~Z^/2TOt!6TqSO5Z;qiAlwQ9UJBqT@*euW6aZU5U.g7yK)i)f5P*0$r3?%n3ovJa818=_VC4hKZU90QehBC,fdmG?7w^!$2nmK%kn!aN",
    "Wf~_G.KYh%4r*Ci0n$?[0+0zNgQLKR1ppAt2TOq=3ZR]v4yOWm6af[D9bN=6DZw6iI@wKTS@jnlb~q3Kx(gZ*;Jy&NWB[.a++a,s?c[t^yuhjgzzx&[e_Qxb",
    "-4!NQ69Xs/VG&vmMh4&+L3+d,:./I@g597vco/^b2J3KgFgF0u9XDX+-ClhS8E?s5z^sS:ZDIqaf#3%;w8]rt14s^hiJ_hM3BVqJXIvZx5+FeX@W(GoB0!4+",
    "E_(MwLxCXx,k^AlhyrX9z(N~f1uPLjgbKl6cpwUZNrHq6Q7Qol1??h4k?&G5P&9zF1R,@_dVnp?LaZHtgWb:wm[gz..e(sd%:x1sV1Wd%41xyr)#=W91QJsK",
    "!D5Jz3s7u5u&$K]g97*oAzv&G76d:Pfx2KFTnQj40Nl@z7!!a~0eP=:uqpth7;XhN-8@7i9-boUz.:heXwU.&ffxnAk)j7@0&oj(JxC7U1wa/dCY&AC3!pDS",
    "jYvEE89,+QdcbgaHvqs2mB8XKcmbLptbxX0#sgR]TLY57xCWRzx(6^V*bQ(qd/7g9kQ]+Q3:@]806PFjNIJ^9Kz]?&=OIc50QUx5pzrWL0v-ba!NlN@1Y]ET",
    "1DC,T2^!Zx2TOt+6Hs?a5Z44q0jvT7Rtq30BuoS#6o6ZRNC,kaz]dwc5P+C4tp_8F3$Sc~0Iq,[-PeB+E[UN7b@oa$0R#[i8BiN52u+3za9(Z%Ef=%3gAaid",
    "BV:XAsvihD2U1^=-93DN5v2jnz[g/#e#(QNfe,~~F@s5K0ze9oM/%bL1mF~bqGTOD3V.m:%,A_d7C/!4*_!$UFMy*Cli/&]MgevTXhGTFoC44QQG:R;PzCTQ",
    "r3ZC?/nD^8P!9V7P#J&?s2mmsz%ao?a5!uY0A&Up5OKI30Mh[QfaGv70lEYhLCauo13(OJ1D;S42M__K2T6gX4&e2]4zmNm9v~r(9i^45KS299JNyrzfCb*5",
    "aX2J?6bntj.#0v-RulZd(qM/J[~!S_HNg_FD_Vrmg3t-m5&-MmFcyFq0uYl0F.~%HARY]G!2K8m]2Rb(i.k&PKLGZE&/7@Af:Hz.K;U%Yd-*KW8sUuw6HLJZ",
    "Me,KNv*1R/sqBCti/r$G?ng3c6=W]IX%KT*EdZJgQb6Z0UI8Q,.iXEihys]2O9P.5AO$EImj@9Ka0,AjFb.mnFce=rXdOlcAS(g_*gDJ$z*mEm&~;_s0I&;H",
    "0PL@M0b&J^LEB(W0]k-51G&Je1?5io2YZ2V4Df5F4hI7$7~tbl95x2vFoCA9IJ?%4ZG%-Kau?tZ(G4pw.;uIvsu.S5&R_~1kP7a:qrlPwSZ,hgS%KgOz)r-n",
    "&jU~oz[:Xf@6N[(19M0nj1pi&g6[NjxFZ0G1zu2cFhv0?6n+5d-EMue3@pR^!E6OQhk%3$pbJQ70SHHe7@g2e5EBMip:~P@jtnq1F~^fV9DsiU/m.j[0V-)6",
    "AcJ?MP5?e$1MuF15ME$mqN)n)QSc-svsge7Nr5IM.~SUk3P2]oJa]:L6+lUYsQ[00EdZ1Tk^5?rUI8Wyq[_VMh60cUN&_$4Bn1d&lm^zFXbK;tE)J6dFchH4",
    "WF1BYAS!;w&?o*ez*7Yrz-)Oc0Ja55pzLrX0d?bn0oq@p0=yyN1G&Je1?7eJ2YG:T41kQK4hI7$8KI;494,dnGJ@hZIIIrfYKBc]arhX(,vWyu.*+w?xEOYz",
    "&R_~1j2kXNqQKGvXgXg5Re^IOFeStX&jU~o0SS~2;g!8xf_cbkj1quCfbP&ZxFbM]1imnG=I;VD5.S4?V2uKJ6u&]*!EOaS2LOZ$tP5x#0SHHe7/Y6x5EBM)",
    "0Sbr$mJE.L4afu[9l(5o00/[&0X764AcS~JXbR@m2]71$92S6KqLvC!N$=3e54J!MO5rv]CNLd637]naL_)oo6hKOVc-Ir@Du9*%=!-k#S?+i_Bf,t!yaG%.",
    "NQ0cf3.Y3PlLtS6I0^4zC/QDP-1yt:R2;P+Kq.p&xH?0aKvINkkabuVfT05UK.jWX0cshOLD*nM0;Y)bgS5by1:i7G2XTQ/3vm3P4(^fs8G,Xg90mqZFaY^P",
    "I7^(^VF8s$aX20T*bSP%.M1(nx(xOJ%HVDROatu!o51!1U=u$)MS,LTfM~r3s]@yufUATKmIk070=ENJ%n!glh3.Ge@$2?@0/.B6Fh:C&3Y-M2V2lDvGP?.1",
    "!5jq0Lwy6ag5(NN4FL!da2AkJ0uYl0FyVkkATA9cLVXAXEE&LTgNO)2J%Ij&Fc5~/0%[?fK;;An9ug4XA7QKqFC75FMD!C#gWycoC:(;!m;DfxG*CO55.p9X",
    "/%8]~CV,m;QDEfoQ2]CyV;oN[r~*t9MuV8ZXatB*j^Ve:=CoooAP#c?AQYj?L:&GE04l(~kU9(rKv4!]P-@@[fU5$z!0GTQ0Y(9G!PMYb0-nq[gRH:51.,rU",
    "2VsE_3*ecX4$lH-7ob%,9kvBPFTjR;JG/]kXM(j5clZ$i%:[-u-V;G.iU.@^#Nc/VL:]VvjljeMuxVEVDS?BOAX~BrYXjH~!BcDw4hEncK;3j]tPdbNguVbe",
    "I2yos2)uB1Fh79&92ubRV3h(G3$/m6!5jp1P-dj2f-0(e!s[b^1b[DT2l5Wn3$Q8RECe7%09ybQ2tqs,#Dv)pfY:!a3p5_QaB2a$&Ojjz,~.!_074yL3Fs6t",
    "1Tey4I3!I0J%:ace/q^G5s*mW&w)Gn01"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 32 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block004
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block005
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000000]]R3000005CJ0qWvF06MNt7&02&_1]0N]WfILVzI1)fl1Q;KVuqFVMAF)8:-86iOJ^e,&z?VdlY]mnZfnWsC,-D.^0[Lh;i5w1Z1RxY)",
    "+CUuc2::a.tdKek6F?Y@X&[iXDFCJqvViGuSph~9.$/?,yaI;fOarXI6a_C.ng;HjU./R*I1bAKKo(%HcpbI]fGz;y06VM-Kx2mWFn8Dy0K*H4z~JyV0gMy0",
    "LBwEp19T&*gN;w(2DlMc2Pc8N4M1114r:G09HHrG9R:!VIs.m(I*boMdxK5*b~qZq]^f9,;(jc/78O~5!(f&IOgl9JlffPYAW&_uMS;g9u%hV)&jg4Q09Wu1",
    "P7BZ_xFiH17GPSz2na$vfWriN5P.kLz6.044RCCM0B%4b-OYbxF~C9^N(vY)0R%b19!M3_2my!m5aj9tjSvV!au9[!ixexBpyeu?0X!7&fyQ7#0#GZVgO0$8",
    "1h7%V2O)tV2=sx$4od/H6Tw3g9Hs:jC4w3#Icy4mPXqi^a~KvtmIlbc/CCe+R0J[/&fr4.yg#FXpTLd+5J^[bMS(B]KsAyFmjaLqA)@V?Mg=Qrg8EP$tP9]M",
    "hs3Zt*bzWo1DTL=uqFV%852P4-8X!.1Sdh,z@.e78@$Eefe-1^*P-h^18=vb2TBeP2Y;yi)^;zZ3_81yrC:PB8,Qv6O7L/cJ?.7J);nr?Y5~d^t?v;s?aG;Y",
    ",h,&Xum@M-#0O!4@z%!@ln(C$U;9PPOdKu/AV&Zv-5jT3fRqGofOI$[0XYR8!0hl!0+12jLImKxpdEq$B*AP26OVv^gLDi~KmiC102__$0ubK=KmnTKAO-aY",
    "LGvgC94la.1_G3feZl-LARvVJ1K1C$7x57AAqW)sx$;Dq4tlB:5P&BL999M3B*7vOIJ?h^On@uCao7.+k@32Q.M1Q?I0x^H$ly!;U.~2[lfa+;xD[Z$D_hi1",
    "Fx83&V*.ztVRIG?)&.ZL1Kungya+%kf&6ee@z_QY0=(0#a3%n!7@tE9U]V2A6/Z;Zz@0;abxDJ#fp[UIf0YMS0w=c:eJ&2S1ke?iwqzZS3Scio;ASY87XVy;",
    "nc#OAA??./Q~:XAZUK%GD8azs=B/s.Qv,&-j0V7Wss^Z;cnz;CS[JGCup7bS$Q-H8U?&3TusQq.fO7)fz-xIi0QLwwK.qF!0uB]eLET@r1PCE/gN4B?2$%.G",
    "2P1++5[aV74u/GQCjqm_9i9nLRYBj,K#UY11[sd?m=WXeG2jq]VF8)_03iYJ1B;TRLLFen3.(?71j0NBVP/4Yg+vsv-]pg35JT]R1Q2HsY~hZiuDTk~Ap#!)",
    "4q8*:(?Y5~5F4O=h[@W0IA6g76M/XHpr;ZeF9HAwpaTdFW&_@Zf^;W=]0RUg1avSsI1.204Y*)(uqXhT4:17b-8X!LEMfu5z@0:DDMbU8fpi3zM~eqD0uTyN",
    "w,?p=1aK80;lc@s34kktjCeW:6o60yi4b&nEC8tqQb6hOUI9Q3q[_nSiUQC,O9QOHECt^gmj[2kpbLP-G!D,Kz!m]Va2:[4fH1/.@&dx9fMx^m5O6pf0Ll%D",
    "py6-l0j3KS0ma~B19&g0gOR_82G9dm2Qh*44nT3R4toPo9AJ=Z9X1EBJ%YmMI]XcQfd/LPcQ@b80SWwY-V;?qFb.jk$zYQLoDjA@pur*pz+CbJWrA1.AeHk6",
    "Cj_T4WC]Wh3&1U)a0DSHpk],72tbS&.AEvghgdTJ4-K&+=Pz?ungAgINCj9Qz[@aP5&RZ]gc[(B01o^tyoK,/Kxe;O5@SOybz(+80!RRLa4Ud:0#G2~-8@70",
    "1:k^hz[6n)F~I^gfdmBLQ,cQ-0w4*HeFzRS1aK07HV@.k34kVobTByl6aY:E@-7MqDS(myu:j:TSOGi$A@2/@x&mZ9#Dkc;2nA;viw8A.Fbcq68V+];z!iW2",
    "I2]HAKq,P&cse[?08oRZ0Ccz(0ILs~VCpb00d5770oGtd0[M*+gRj7t1=KEt2Wf#&3os9v4&MUU86b_~9o@?[G5^JsI1CM,Vuu^7aJU[,)(eU,--/D*yam+Y",
    "$Y5?)Ob@b8m%#V~C?c7uJ%OwTAdIsImjl/ip(k..eg=DVKoa~Nj0@+?gMKhOm;l7j2Yldga7lp=2ioA^-F1DLJh-Kn!7v2GGWdhDf^Lq~1OW&U@!a-!0uYx4",
    "G5_0AAVv(Jf!y:2%o.:GQ-,NlMF9-4P!NHb0/EY_VF$3Go*#![6k/Ej0j2-#LO/.OBj8!nvv[CcwBtKV3,CJX6u;3R/kRcND*%TF=8IEZS?*vzU-)Emx&ja_",
    "z/Mdu00fW$fd:.TAPKPk1P(6(a1x/]3:.C*U;#(MAUOO908a+IU~)JVfSd*xz~wM00X!5;!OGxR0#GC2gO^X%1pp1i2Q[5N3SbV34s!xH6+sUc9R38bDu9MG",
    "IxGr6P/yq5bhs73paWR^:M$./WCAiE)nG*d*fwOrufUc9-5bTyWr0uyAcB@%+XC1N0NFGS,ULt;fyQth]0X2jht&8xxE/st0a@q%a4~;=2Q.LqU~mDnCMrS5",
    "!1x1jS5^^Tfvg7r#.2%G1K195;Qjm02H+k5;([jg3@w7=9w.9_CP0M&;67c]N&yfKy1;V[lmbQ(IDyb$G6d)y@k**+oC:IG0SFO,7f^T^5R(NEp&T:.Rt(=X",
    "g!BX-8$fY?kO)KkK==~b5P^qWzX^.,3Gl9h7m/W0-,3nhg=8g7k@MOp-9J-1;1Uf@V?oV5-5z!aKt~7L&~P]ufQJKzz~Hbc0T2dn!NOox0uTzHgNDGe1YkSA",
    "2M:XC34msR4krQt5_[o/999G]B:=r$INS)_O=tf_ao7?Tmj:uC.S,^IBn(i1$zW6gU?.~emB6k7h-YLLFM)IfaJPpCX95TcAuSLN,UMJ30HP/y:.NG/g3Mq!",
    "SQJ2311QjRFe[wg7g50J-9dbx5##~Wz/]IsFG&Ncfh+~!/#vLs0,y?pUn~yC1+W&OCSV/52!JpH;ASZ36M$y~NzixrJOIQClpx?nV*#!NX#vFG,~&)2Q,hDd",
    "=CMj+tOqNBU/HxAU/DW!upQw~*c~PZz&;N)-5yt5z.@]VFn0JDfeHiMVBqjf0y+t~0mxvM1ehPS1E0Yt3AiwD2W5h66~G4X5GMs#AZ[ExCJI0/oMZ$c8en8W",
    "*a$$pK..M.5Qq3MA[FKh1n[D_AN$_T-adfW+yMd[sv7(~-9J8+Sco7KV]8i8*gERJKt%%Euy?.i0F4S~fZ#AF0R$9p0l]EX0t[AIgM+_V1aNLX2Md8=2*4YD",
    "4jTgC6CsNJ98LrPCc!oQIGhMzN]5U9ahMUnm.]+4.FF,wIs-HZ$KX!?SSsMblE9@]z(m3WDS/!BpnZi0TLS0@-D,zj#smNrgT5Rbya;bcgA7PH*b/~21NfkG",
    "Ferek8F66f-8+1bI?#jnz[6pUGslCcfe-1AM34tn0$:Y(V.rx:1uz$(E:Ino3xF-HJh(ed5ddNbnUHr@Cjh^)(_3=AcmakOC&9ts#sgR&(SwM.zy]bzrUxH?",
    "-0*vfR1Q,Ez#L)ayd35RfH]I.pgK$sfO:_Apmn$#fe!-qK.%(G0u%vQLBZgg1XvWZ1CPNh2=p!=2R(vZ6EOGQ4$B1SDxrDU97YPTUc+nrLTnWvfk;mzm?Hx2",
    "v#/0:bOF%/U;Bjo1X:afLJVOUObfWc0K)bQGoS(ljDR#K55T*Q"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 40 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block005
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block006
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000000]]R3000005CJj(CCpw#U11T$LnY)L+yy[)fV0p$*b6]K0Y^WRFem@o39n$@-8Fn;6kh;rz?nosNj;LEfn):@fPDuE0?kU6cKQw*1=I7I",
    "=%S7*2!JI*gZMa]5r9twhyZbTC4iL(&:,V*PXQtgpn/EWrUGCS!Gn:&Tm,Ndga-:q-0bUS3JzBS5EY;87#zj~z$roMI615cz*GmUkaM?afT#!9K.F;i0a73F",
    "!O[GX0)#f/gQdW]1=Lx82UCF%3xE/k4z~hW79kHJ9fk!kErPa8J4@3JV*:oJcQ@FM!3T+e;]Fsong)^#!C,g+a6IQhhrq_K$ZgPr9f7.C5JRO0Qv:J;Aa@y=",
    ",Uh%O19r3/JP)8dfTfr?m:Yn90DF*iurdJ-1]eVCV4MOPKe55V!7c.)Uuc7mf;Nq[;%W4I1o#ucfz_Sk3h*mnYxo:S6._Pzun0nI0M3IL5P@IC,2juY0dRML",
    "8m;d/VF(0jI:15:@zSEN0t6AlGGKm&,HePJL~.a55)PLnF97MQCjkZr9s%9pR004Zyo0:Jv-/rUc;W%fcnA/^?bY;4Fc1JL/o^(GpdbV7*f/Z,Ktu.,z-Kur",
    "0FMJVpy6-X0UQHQLBrr*0#Fy91Bk$e1n3?W2Ni)B32=;n4mSc/5[Y~59CifYC&TIhISdM5OM~.fa(ETMlnZzu.uEP)R0oiN%iuu)tSjL[n!t(zP*Ot!Ie].*",
    "a0rM8e*%CCp&1em76ot:z&b1)TnoS^1QcL87!d$o2?ipYFeQMx6@Nn!U]e8h3;zZrz@.d)X37Jzfe-3Gm6r![0&ooQD:4rE2Y;v;26P+@41hL3wE#GL8?CRW",
    "Dll/lKLFYaH2~!BYysE:D*;?m[UAKLSc9U#ya([gw+C5)AP_%Ed/A$G&:+CG7#t1:07pW]fH;dUK$im+pmX:pflLj(K.qF-0/5Z#0mR@31:73HgeJjUP+.yy",
    "9fJf7syP7&2f!VW:H,iOP)A=u1R)j;!T;9aLF@C*0Y2Cm/(.A&f*b_2*tORPpRA_mAXGa8bAXTpkoa~7:j5^jA=J=F.?rG*0M+0f+y#IkgX@RM*bBfw2nUdN",
    "Fe!k77LOp]-8g(#D4v19z@0/YOg)2xfp7#U(0d090]93ZeE1F.1TYhUz3;1H2*4,93,CCc5[akrci;fDCjguaPypj@Qvo&!U-)Trt?!-hK;9M%a0KuIg9j-r",
    "019w=2o7HYU/?Uf6dcY3U=HSkFgeT#091t3fOFUsfUW])An0%@0a@H1!O~z_0]kZ-gQ&oU1=II[2UmeG3!pWR4!-7J7JzXg9i9cSFu]sUJA4SBVTbgncbF4?",
    "#0trP-BY(uxC:KY!(e0qY%3:$jKJUnz(LUiCxP;?V1A^tYXfKwU/3Cd76-HB0Ls7_ybb@A2lc2rxEVl(0GrTua87]/7;?.IV3[6c8nc1N!8Qc6d2EB8f(Qx@",
    "uILA21(+4Um,G%N3m[6GPy[[1-Ap_;2tfQ8/z^%?fjB;F4VO;5=PYzH,#]S/Y6dg~fWjEz7YG;;F+xR.-6xD6A;yWS)Eu:DKqG*iuseJN073xsP.J:9fQ_2N",
    "!0vDp0Rk0nf!*LK0vJ6VgS?041W0u^2YrCN2mmg44*vm/5I]Kc91aCgA?~OOI4lbQMS?S4aF[bWg9t~U-czd2Fbr:C!]9-zToRuFiNK5k$QHhX7l9_Qa1VY5",
    "Hv([8Vb/T(egz-B12y~]917qj0)z,Tm/?#~2Urkta3BDuA5cK$U[7E=8]q,Wz;K4@a6*Hdfj^W)T!#le0/NpWMGy]$1.)1X=+ci12!JjCL^]6662M&o7^;Zi",
    "DS*5S=!-#QTmgC+q/DIBhyySg$?*B+I0i5_mj[!&zzkp*G!6p-KpUXNbR0GY05;Dm2speBfNF$IKyr8/faeUlAm(s30mKQlfzaT71Hc:W1FFE@2xw.o2Wx;t",
    "5YREZ4g&/6A?[P.9Cit;NrTrgIqVZ)rvz=mb~qtGS@qzC-xJnQ=)X_76X3N15Cp(N!IlPu9Dsxnpbt.N0SFm[B#[,a5U&WJ-7SAp78zh/Ezk=gR3T!)3.D$,",
    "SujLF)]Y-TDO^zDz(4]pZ#jdtfP=4v-B*IV0U!uqTIvqt0&o!?t.)XP1t2296R.n13jjs~w@tae7XW^:PQdSQG65VN9l@sVssaEuJOhBhU.43gcn1Z6*a+bG",
    "=(vFI=DKsc/o~HuKqkWp&?UYufJle;uyGg:0Fe#]fa0(v0XP;rfyQ7;0#FX01CPL=1dua72O)u22@W,,4o;E$6(N5B9IgZaDuCVyIgALPQ~,1sb666.s^XlC",
    "/Wr-1N(b.u&)[,8fB.3vq[.lY@+:,[O=R-v0LzL8s]&XHfP)wgZUrzF1Fkq7EDL_vhU^bl*bx9]4/EsauqOb+1rosSV0i(WFy-Zkz]Uem1.nJ7fy4&*LZ1g0",
    "1Mm&tb4CtF2GAX0wxAr&55PEp6/*sf96)-l8!&ZPGl32OcOdOBe*zK.FoECTHUvxu.%5pFcnL?T)(1U-FcffW%nri=fGeOi+#FU5AYB9F2ts=p(*)3vf:.-@",
    "0n:00Fn9sxuK*zf1q7_h0D:A_4IDHBgc!pN@)eaI;upbXh#@ER2oGvZJNnY#J%H1Yc6bj!b?$jq;QkD_2nz0C+h8F93=Mz!x4/jO2ueBwbAXrxz%FzL/K)9v",
    "U[Xl;,U7f7Kpof_+y%fQ1xu(qxD0;s0~c@2Fe(6#4/&)~-8+0^EM39Cz@tPuNIV0Afp[QMgLwxD0vHL.mh/uA1W*%zLFgPt2^y&md*C:n6M#+tXTWioDFBoX",
    "ub^@wRsl2upTWoAwgNy6zk[#&00kH@fCnjoFbYuO0uEmSpcSDv3:;k[ASr@aAUWI$fKvnvU~~8tfUXGG-OOu!0dxwGLDJwv0=N5]gQ:ul1?6*V2U~$m3vgwP",
    "4#xuE7$5?69kv8OGJ$$TJDdr;X9XmnclZ[S,2&Ng-V;1)umCe)#o%xOXb,1:k,+[~PytZ[F=dxPz!^3phXeQyfd5twP6rSkLqfzIObq_)0KLFF@!t0-0]j4X",
    "a83ag6j:nS-GY6QAay~[!4L%i1o8v1g76B6Z1)Ef1;U%[AOaAlP&J[k1R$0TcmufHK?z^,hx=.;7)609=o*rA&VyJ80AUNT3E&N(8aJXrqap_U=Cc(T-ts~O",
    "unu6D#2uCcfF42@h&wz7fIo&;Aa.A!0DuCgK.#i50TK(Y!P]UX0t?,0gSfy.1V~T02Xla/2w:QA4(kC_5uvE)9p(b;B0wF~JKP2!K;i%NclZqeg9B$?-4mxz",
    "5CYEN!C+ef7(89UguuK4@!m3@3xNm(=Bw)T9^9,^LDupPP6VJ6Le/OTya_Ks1gqFMxD.d$0VmLLFe[wY1y7*l-93DD1z&-4z/8s:20#Oofe,_]=qh-_0$2)w",
    "p9BtP1ppL)iVPg)3g9V#:;k;x7eH5l@+WHcA??Myu:k3CO95sO-z88lrUKv*MgyzBYz3G;jt66bAPlf[AP(08=EJh~OdZYy05d/eusiGvKy88~kZ@n80MG=A",
    "fa0(;0j;A;0mxu~1E=Uc1DL;v2LNGG2S0)Q4/[S-4yOZ.AweHt9i^3/Mng*2JNyhFih@-sahNB7KLgx//WsxQf&v.V*x,r+coTSmiNSgWNML$]Q,XvHbq=gu",
    "2H+ZiZ~@odAV1(r1R$-sm-#CDL-N7%hv6U)IBr3=;EoNw6NIY.Bn;.m-n)!bTL/f)ux^%L0k]XC5a15O1E3B,Nx&VB2Y;;zqlh~!55PKtcK~*n5P*mdjv(zY",
    "BLM~)oPpb5Oad4OIfJ*rpacK]a^d&PU.goE.@@xt-1S?v%pKkWAR+=HpgYV407QjrP.Pl3fP=I/px[ho0RS2.fxzHf0z4]RgM+_l1jt3Z2Md7+31GH&4jTd_",
    "6X0g=98Ls~C&9(!IIIc4OM(l~ahMc.oB+qL.FG3LA[vfu$lzN6U?,txl)%0Ma9+OyErApT(2aiwV**$T0nY#q,UR:?K^Tl?:.Yjuh2$7HI2S,w0k_^fFd@iA",
    "0g&M7U[qjP1tLMzz=[G^e#HZ.fouiXXp9G80w=fy6&;/H1mG9_Qb,,n3m[IpG=v[^831Ypsc:+3IDpX%GhpIye*wM[XTiu^,UFx:QG/Jj]0DGPs0TlRm/6$~",
    "Tn;iHkRic[&:fxzKt%)g/sWBTfQp0#U~#x7fiMnSK.98l0*DaWLD/Ao1&9~-gNngI3@yDM2vdTP06q=?TLuUlGHe164!_M=?aLQTV46Yc5I~G4&4C%9g!pg4",
    "2bo^X(EtQd3Z#M"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 48 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block006
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block007
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000001ONa4000005CJp,hS@:Vg:FzPffcwM:-_Lb0h4$,7!ANV2xjnha2)[80uA8o-5z]32OI&^z.vSXC%6N%fPe%bn]Wqd0T:7X9?wwy0$:o~",
    "al];I1pp(!(~vuS3jjiZmmqgI7J!Kkj$rQaF#!e!oWb5-XaXD;x&ytyTm%StbO!,_*a!fQ:J9;_-1Hn5*c/uGASHm/xHwD*fKCAeaB$cWfSnGf0OBwt0V)=d",
    "LB(KA0(:G~1B_3-1gI~)2OWV_2=o)Q4nqRi6+!m)9F@zCDZzd8Ia~-!SB3lVa~KkUs]*(H/I^&0Tpe%#&fr!7q!XZlpuoBU-3Gl.Nr4arut0@fqXJk9VJi*_",
    "UIj20gQ6fE:.eHn0Q@J&m/Qo?4~WoqFed/S5?=0U-8@8j1mwZqz]&$[FUy01fy4&TPnic51NaT@aXbz;2Jjq!Du?7u3--fY#W*;q9RPm/8o+fJG/UEf);n.g",
    "V*)A[Zo%JR00f*UVuOsq5DBn0&.8t$a1[)yzz)L%FfCx4$Q)h=AYub?2tuqC*oUxag7[831G8WdaC(9EkDwt2F9h,)K!OJ04;H801PQ~QfM:0N@J/qh1VICv",
    "18!/$LEhHo0puE6gRQ[31Hf7~2VH:F2k/g94!Z%k4q&9*9fkv,9Kt!cI~)gKJcLVlc6bkfjslkO;C/nP5&^v&+TbGr2ol==w!lgP2uL?sZ,Af#AkuIL-]jL*",
    "fpp:y)&k%V!ac^x%mx4:hO3Y_xD5b90LL(Qup5Ab9ByFmU^InlF.k+[z[Oz^c)A0EfdmAo*L4R60x$]ifbI;#1dtN^wcH#/37]qc!=xM46hKUYw~%poD*&DV",
    "k09f4S?+Q@UctxUfC8Kmz5^lL6a]EheFrOnPzoSs]0;6N02Bd;]2bN/z$;NH2sz9OKvsk#FmxCf0K5mdfax$I0d58mfzx110?_+o1FOKK1?5oc2VH=13?0^7",
    "4$lH88Q:!t9mWLUF+/[1JIo6pXn?dHa99~Y)&f~j-xIUX$]h0m$KYTAh#]u^mcZTvh,?:-J%NM/5V=rXp97!^VSQE(mIk08!MeyD:.oZJ0)5asm:@@a27EAa",
    "FhYSb5n15p-E)283HO26!A/F3QTT(3g0Ku/3-@sNa2t=D0uW-cK:?,uAodObz=7vId;bLP%Fqx&b3yz9upovw1D*##IQJ0Nq(l&4KthJEtQ_2oARGg+U?/[8",
    "z&M9%z-(C[fPV-vfa[D;0N=%eLDyh60q8K:gRsDI1NbvG2VsEl2Ovgn4$A=P5FzN/9hL$RBZD!xJ4?&XM+QrHcGwAkhXls(;XVMo00;dX++ZsK6balxy1,ll",
    "U].&Tb%4MG5I%AT@W@?;VC3Wu@5*Mb0*%NW]0BfF1EZKbI2S,i1m]3,=F0Mk5N;3rU@_8eJzYV.z:)%75jz8ifiwh^j&_zU0*DD.yzmY$1z,_OapW9s3qU5o",
    "d&oHa5CB$(@pov_A?=NR&w%AHN&#E^UqQ/Yq5[lSzk[]-SOs7%fCoE)-0h2D1P*=!Ko:w03:@W:U=rk)C?~Ejz*~Y[V0Bm&0I~@#AnR~00frPY!P($M0_Ljj",
    "gSWt*1~53r2X_#F4G.xb4hsV)8o=Ir96kpiIspD$IP44ncY_o3a=ZTd[U:gr/ddt./pPhd(@nQ0C@ZXIvB1?=m/f57eSwq+P,eIXF9aA8K]135;g(%vKm#_&",
    "91/iL0LJJ$cq)Li4c@o?=K?zaVSphD)B^n]Ktc[R2rwB9gdf4y0B1pfL4=oSWp)Ax5BNgBssa$3KxJXWf%_:l9ikwDkOFu*tzhKqF97lcnt^0^U-*qcwS%g@",
    "%mb)iYzJ9=s0Z)[)(*D-U/HCVupMp#ARod,U?=H.067OM&~@LPfOi3ApzLrS0UQhsf!San0ss@S1GK.K1aL#Q2Wx.o2mrip4%,1Z5Wo[N9lipvA%l6mJDdfe",
    "KmjX&cUTNSfCTpd;(i9a8XC;Z,(WWZ2tHgvzrb./03f*o0fBe~Fbs1C3jzoUfxzYtCInCtLWR&AYzY7,1Iws57!yEG1NUHYuqc3&0gm9_U](P:86E+~z@bEX",
    "MZ5!#fqVqG=@7d#0w=Z/n)VJ)1fUhbneZI83IHiWtLQnL6=XO,N8odqE[Y8JumI..Ljh@M-DOO#mIA~fL4&5iOa.s=g$GlC-0u7e5DvEjKpCJ.C:=pr-4-86",
    "Xgh2PfMWqH-CGl7fZq/oK-SSk0k9Ktfy3Z(1GouggO0$!2Owxn2P/WV4[2(P4tE0(AE2d19X.z8LjcC0I_8ngkAii0ceojVD+z0G.1j)2W)t[T&R~fG7#_kM",
    "vB4;=a69dT7lN/0usrVvw*]ye]uBZb4X[&M)C3?rpn(It2trIANd_ZCg&0i14q1R8u;K]G=gN_yJOxw+ARoS/P~jp7x!5ezQqm6Y0;,cusiYl71-8Bxvq(Ce",
    "3@v-rHn4R#832C+jX:)#H2~_z8o_0JYysp2HG]3d.OAq3YX=C[*atwR*bct^-0]4FupN#A-2l7HXgeGSz(xSu&~^tTfQkiH!0j*+0Rjc:f!kmw0vH.[1Gm6b",
    "1Rztl2XTP32yl:Z4(kDk5y5WW9o@:lBZH-9JIn?aLW4@)clZu~fC)zs-4m(LHW=A-z~DgvXbxP#gusdd&=8!w3xOa6FfVim9^C9z-pFHJP6ZGW0WH[Z%nG0-",
    "0K2$2*cO0E4rg$2FdzV@1+O6F-6wpNJRU*Gz;1=jA,#i=fj^Xtk9,F)0.a3u#[+F#1-7-]Mf=E02!Jlb?Z+@662MynI3RSGDS)&O(17Z2Tmg6+A%WK5hyxr1",
    "M1!!vJO*$RiwA9i&.uc+91iaSP#XaeL:vwVU?Rdmpg3#_0CogyfN]7Ofae0KfaNea0rVU5LC)Y_1NbOtgQmdj2tY#92V-S:5l]oJ4)+5%B@UO699]=eO=eCp",
    "IlK[,rvx5Yc336AV,3BK-@z4j763iK7ht&q2LeDs!Gs40n*f9ygb.KH0SHrrDsXIx5YGu]K#PzB.^81RB)kM69l(Xc0^WO2c0A,k*HZ:sGui:sz*GU;LNo)X",
    "fV2bHb7//p0dNN_BGL_00]]+S6]sCf20$Oc14uf&4FEoc#,Me08,RNWZ9waAH~]Dc+QHV~b?*u-wS%v~?aIE*YX=O~00@]g*bc[5AQ0gQupOQPpd&zmU?@en",
    "z(EJY&~~?90FMJk!0oUV0RRF[f!ts%0t6CU1G&Ip1b99,2X%nV2!LI04)X!H5g.C;9rgo^ApupuJNyTrO#wrQa5xY?oDP/^-P4?.E*LIA!r(~(bRHbRhrpNu",
    "$Rj!f6M-ko5CU_vF9N6uA*AXKZUwLt!P(dx]0qP)2NSqBSP;)^0/JNIa3uhv9giU8-7^cpG#.grz?np*K0X7Rfp7%~V_1ua0w4:3QvMEy1h5w&ZU[MF3ScgP",
    "lo&dk7QkBqm]4@;B7nmKkl?evPXUe-Vu9M/v-#N+MuWP*m.GrOj^TyPkPV:hCJq^^5FCLETpVr&AUgm~*f~rNz.mLH=N.^Lfcy;/py@Zs0vHzb0oY(^1XL~S",
    "1HHh^31BK(2N!_I6L7k]4s!%xDFF+T9gYd0S,@iMIJ@1:zygP0h1f5?41kajaAX0*2B0Ab;F1;g074bu3eX,SggwGi=O+Db5sFYNpmnwfxdiYN5I_(a#GC(N",
    "aW&e3a0TXY:2MSP=(m3D)8H!r#1q,UrodPM$Ro4?QGmDuppj;;rvZQm-l9ugRs$dpfRUsfyas;D13O4Mm.=nB3U,ina2x/39&I4&U?=WdH5!4_z.L4bIyD2Z",
    "fPe&OM]5UR0SE_tEY/Ro0#Fd)9jqOm1mGcqD@_cJ3V/cd*1&ey7J!KjZJ@P&FaZz(n;c,QW&$WVw*$Js*aSdYZU/dQ$Or)8,VXNx&/G,ZydC_nASJ[0h&T)g",
    "08WAv5O8/A0G0-lK-bYX0XhZ@fx_/,0zf^-gNVSQ1ejX62Ni),39t/y4mSeO65)]Q9DW7xD#97qIUERpPy:s/a.~$JpaOT0.;tu~S]m-l%,~i5oGKo]oxr#P",
    "m-ye7L4gnjfYp8nlLA,?K_P=%Mg/ey!;pw+ybFLXf_9]a7!g2a0jOYhFeiY/6wx5.-93EgIU.4Gz:EV:eMbYnfy=T5+K~qh0^*X),6];.2M[?AVrU$m41hks",
    "Z16eE9l(4AT0nHTHvt3(?+4._Y62h~EP:u&5Cn)mUIUB4I0/X,#^Jrr-1s~@t[5fpU=QPVtQ/+wKx9Gt2ty1M-]wP)gjh4c5A#qEFnxj=G5]eAMg=/#z[@LK",
    "8UP%qKYc~S,b4=_=Owv5lpSq%z#apUFgiR0067O6V05;&fO[oh-OTG[0O_B^!PDR=0mKFw1E-[R1K.m?2UCE+2Vk?k4yOT,4gv7a9aaNC97BnqI;M*ZIRpbh",
    "b(jtSdj^%P:#!Yw=Dq(7*Wf$/EIXP(u)sh95DPT_V_OJNz+,9$%K.0^Kx).wrUGyg!HKLLTm:K;g*#X~*b6]K2j-+bFc.)X2rZ!QU=[#+9~(j4z,$5(S~i2b",
    "fanBJYi.X50pJMWjNT6W1P~J71-88z2!JI(D_XpG5&%htw*YXMCIFNU;m*#iQ2]auoWaCkssc~_xr2(pXas-@bO#xM@z3[h:JB:sKoud5+#HSsKqvrNxH(J,",
    "z*dFZkaE_)0Hy%fK.02O0ahL@0nXrE0=Mg!1E9c$1(.3+2StG@3t%:X4xa*-7U4Yt9cBf.F=r(~I]XNrW&!*tc9-^Z!U)K4;r.#ts19*J,]3^8STy4Sguvzl",
    "5N?l/8G(ogV8oLLO9PM&LCG)..@0hy0#0,sTn[]Ufz/o~7#qNc2[Z3wFf]/m16CmKV2T1zHm,ri!5];OFJl9of@Mse[PBzw1-[cvozf0B3V.?~7z81Pz-nZl",
    "2tqs:7K0J6hPXMw3AsQJaHE3OuOMLs;hKR]2p?)N"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 56 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block007
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block008
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000000RR91000005di/Ir$gjKjd;JKgHe.oJOrQ_gL5c8cnN;z3[S6VFcbiN0xZD!-3=$87g:Swz*qsuQ!=kRfVcyYIc5jX0eA-cbj_Z,10W9^",
    "xtt$P24Eh6+c,X~4S+rcmT,M^8~_9:Edcv4I]?F$S?=UpcmdoSGz0Fy[~%2aX$Rkc5C~A4(htW0KoB9As2[RB-30q/P(M5bKtqO-uzt7,fQtcEVEwQb0U8HQ",
    "0sG)D0ssZu1Np#a1Slc42las12+#:@5Ay,Y5W$w(ANB*lCqN-%Kl_tBNCM+]cvuktk@bld=bDx6G6*gJ-?0gHTt1uu$H1ThfL*wQlYvwOU.[8yGXl?Fz*?/H",
    "ZUyiXKpE5;90,6Y0PCndSQ0/_0LO58uqXho2[:Qk-8p/vA6[N1z@.dmVm$,gfe-0@0DK3(0$2-cy8I7^1uzz1Rs0[53xF*[Ob9,#5kO-y*g$:wC-,m](4hS/",
    "S?.n7-z9gijssjF#e=IA%m%0%j^Yc/5DrkwBo8wKFdQLwTppGOfIPsq*gd/qKzIhM5PX-(0SgcM-QTN+0yG#D!TsQC1hg.~gUZ1e39vET2f2bs6[)^n56c7q",
    "E#Z_:9%c*BWB:!CM/TY9gcvXg*f)UTqhJt:dV(bcKp[G*1/Jg_!ZP7W05KCl2t_;K2k1l*cu.n&iI5+i1YjNk!yrB!2^zxDwm?JX699J)%z*gtC-.2qnE~.O",
    "QUTaEGK1v6umhNMWe3fGXa^sa%nzFZ01klYm:)(1ARWL7Fg_b106PMUV0_0ZfO,ga-QFu]0O_7c!S,M]0njX&gYCd]1L!HU2it)32Y=SR55EEU5dgZ,ABF,D",
    "BEo5)KO6*rM_wnCes~GMjtUl#]V)[O3:ys~[rs=9AT1h!@rPERKsdF7?MJ;%Kn[mM/K,(;AlTRs.?zxsf.dq!+y]Un0:fxO@y@.=2u9F.Fd@hz8*RYw-79/?",
    "KbwK!z;cF^B]&1bfj^V1a&QNa0-maKe&P/!1)vk5EzBNX3*aX_)0jN$5dc*MCqQ_@B!H*_4xsd~Pyt:RU4iQ0tOB;;JOkLka0LJjc;Y+FAPYeH@78souoeJR",
    "=E-ZgU=k+U=IGt[09pl$0DV]&fX=ebK:M&F0iGDJLHXcN11tyOgZRL.27qwG2mOH.4e,p04,*5R9HB[X9##f0IYL%MJuD7DeE?)Wdw3Z=?#O?X[0zad90t;;",
    "@uz2;Kp*LW[=q=+5H8mPm4Y,0uyVKucLbOd0KtY2jtD;1Kx0fF:/)o#0rxmOSS*0f5MU6FV*%Fzz#$rN1Z)(hLO):R]2,?ma:ASoA[yXvitsKl/0p)1P=D&o",
    "h#sALARL3i7(M(1z&HncFnl,&0Cfm.VEAwn0Q;(F0r6la0pJT+1LMF=1MoF62g!h:2f)B&50;R84[8IoA1(sWAAt:&K70k:JcL6ieHaWtb[4fg[fwTm[T&f-",
    "?.Xss@$paJ:cDUTs6#UY*;]N+u)t-qw*lY:fk=5^egp6i0M(oy[~)B(fP+9jI0*nl1Ga#EuoD1.0qr3CU;~9,6PiK#z*+)4IW&XyfV:14I%)?)0gwpr.kS!2",
    "17HxKm8:7m2LK~LBUnGY4;sl&*1&(55CEM4O=RNfLjf!r8$sY-kOFuow*$h!Fa(GyZwHBifC*5X,VYxFP!j/$z#c]gKqNuwh&,$dfKP:cAbGeK0H+3rVDs/I",
    "0ZJ8a0qI~$0*Dfw1JuBt1yB$:2eE,z3J@Iy4]rkC7Qra+9[*!4EkgC/J]$:PSOjC(e7F;/unkAh[minlh!9WU@h3Z.6civq?1z=2KoG(M=qugx5LJc-@X02t",
    "K#vj+9tThw0#+~]tPEf_2Yh%uI2?!r4~al_=G_7a98&/H-Ccb:J^_@kz~lrN71D$6fw%~W1g![61b7mV;Q9P#2~a112LvAG5WrW1;ub7eD8Rml4q$osTY,/V",
    "fFT@)1F#YRLN#E]z&lNVL&72m8B:6Sh2R)4@5uit-8;)5L/iO.sYbizADwzY96,?CJ;sPkI)iHvd,w.dbqzKk@%IQG:-o)d=Zcl:+!:g[-/oJ+@.gYh#ekdx",
    "U]+%Xj]#5zAbiLVE&]L)19glaTm@&Ufde2u*bBfo1@nTU=ECx66byj*U?4*xA/yFnz,j=&6^#fsfZzkT17,)+0ni8FF3JzH1HcbKrI-UP2f!bJGcZ2v2tY)I",
    "CSZN^5&(z_%-5YmCIJo/8NvBrR00=0Gz0U%ummUyXb0(lcnDzL(hu7KAQ3.kq#wQmpdte-NI#qgKtu/gpnq5n0DudIVE,?40Voe[0smki0%![[1HizB1h@7;",
    "2ZMni3Gfqb4,W!h6Tqz89ySF4Cc(Y9JbVg(ONJA8c~_-JkOnsZ?Dr*_P!@Hr/io&Fm/m0V(ZG=dPz?c*tARWPAj)(HUjncSfB=@d)&.ZMfPvf^+z4PUheN.U",
    "I1.2F3n!p@a4G/33vYn/-9LP=2H%17z:EVBF+c.Dfj^Zbg=Om/0;,W5?9m2&1b[Y~Y8)T#4uCcStXMoO831.#*x,3sIe@L25.v8DX94CJW&!Nr@5.(?PJ[sY",
    "%m=G,qX*rAcoE:(RuAt3043ou&:mI?08c@H2tB+L0H?@u=P2qAfqxAAp!2X(12hBNLOS5QR09D3ZNaPuAshgNga]G]tN]p:C?CT1KoL@538%739uZft89_Lp",
    "J/@PtGk^jld$.q4Z~!JC@wWz?/oZW%=8BZ.%sQAs-J[)!*m$u6#ekRtaF_8Tivd6f-iSY59s,aLfz5~;JOyAL0?/AyxC/l(38pZ7uonPx2y9?aU=,vv2,yMi",
    "z,9s9HL;TffY.^&?.xLq0k]W%p2!cU1CS3P&6FQr2Y;+ylPEsi55PQv/3sre5P*OIjG+7QBLM~#*=5=qOad;-vxD)#qy!))W(VhhU.k0^&JWK4=DTx4pdYRR",
    "Kq7&~KtFs2Kt__2kbf8rfPw_lK:n~C0SE&Pf&O4T0z3?G1O32$1gL*C2mgSO2:@:S4+jD[6Tr-a9v%e1B!UUBJWL7zP6kV8c/#1So&W~$=~^v[E*DMU/3rj^",
    "m/v4/&cKEOI8C?Nqk$*^AT=FaPXc%ff%N7Nz6D;vf[QN-oC_~S0.*9?xDdcu0SAD4a3z4f2rnS[U]nEiI,Y?=z@.eV96p2Sffxor,hKz$0)PwvMFJ1U1+W,@",
    "nhYPl2::@4BrreB9YAb@/#Y3/G63ohF[)8rbOFQ^q(SK5&I9lzO9R/!=CVpFn+L~%pb#MZL/U;I03#p^s2^n[Kudt-m?[c!K%WFP=OzjhfmjNw!2Iw.0]#/(",
    "!RO$s29Pi~gm%F~I8cFr-e!AVd?iCJ2#@T3G&~VM!L:!td:@F.fE&Z]2tB+9fHD9R0DHI(0BH#Z0QYbo0PY:?LGNH80l*GegWteJ1DHgx2f/[l2hbm34_$;H",
    "4*/4@9_WU/906?JK0E~/I]*U?e0U1LdITmQ[7joM-t*?/?58E3/q%WQ/D/V9$Wk$b(SXbYa6e,QqXDP~pzOvEP6Kcc!CjCayazxWhf?3ncn.(S3wA(#a327A",
    "9PEJmU;2e/3:iW9z(=iZc[_3VfS3emBW4HV0Z0fyip&qo0.aLkU7R1D1:hh6[#3*b41h*~#&CYv8i0on%:e!^H~^-~S?=mvcmfbOG/uxVfCTUbY6tm%7zyA;",
    ")DQmwfD!/otR4mgU;)PgSUfxl089p_(0G?:fRX]0pz,i30WJkif#hIW0(3jugUrCZ1po-*2b+Nq3V/y)4;@Y@6+qVF9,aj7D1x2HJ!_fVR)%w!dpH*Wxd?9F",
    "@i!Qra1@qK=L):-)HYqg.G[o@m.T,s(SdLUaJ+j5vjQ*,!PNQ:js*Z20LlO#Yzu%ghFlOom/VBj3fNG8usZ.L3NZliU_OQ=DdPd-!0H2tJxBx5fuINI&XfnU",
    "1LzN6XEYCs2T&lO!hj!c4j=HBr9eNdB*2gcyC8X3P60CsH/y=$jRLL@b3yrFUIpYl=dMGpoDEnw0SNDc9w2_M5z7WZ1,_G3X*1D#!.Bp/yazxU1cLZIcn.(K",
    "4Q23qFdl$z1_p&g-6DJ+GuOfHz(4[$VXy.-fQSR^XkZ7w0U!s?Uce830#FWN-ea0o1mGS6:j*v?3P3%91?^3m6##k,%pmx%EdcTu*n#q3UID_cu:.A6zyqKh",
    "VF%5Cm.JHy#1ESRP!Az+h#y7+z#IV-7(R:!fI9_GFnxFqfN_+.VEXVK0PGU1!S,N20wgn,1MR:.1OQ1g2j75.2%yAd55oa45CQDSAC3Z$AcE19KRg9sMh9Cc",
    "ewYiufeMyj]jeDT02mCw[[^PI6eJnJ[M[1l5LYvU?;:jMAns=f@W_3@z#[HQ@5v?x0Li2u[~/[81M5&fSQ7wD0#:kiFem@,84Y0ZU]nDnAR7VWz@bEnQnrK0",
    "fp[SCQEms90w4-o.lGN81dtWs:A)U,3IHfVdx$+e6+l-p/OB96E[Xs2E[athLjiOH9YOA3m-%5RyMy1rPzC5jcn8UW-0y4Y?bel[U:Tr@?dDXX05O0C=IM;1",
    "0Aqzi5PrB90N4%)fd4Qg0j2?F!QkL@1C%sj1IfV32Ut7B2cLn^570_G4[%~F9w9^09~KATLW9m/KHLt#i~~gYe?;yAB;k&]=~_#Qd/eG@;qHn)KmjiS?1&hn",
    "&^c-PrGm?0poZZG/LKLI$38d@C,F?00eBzL2Ot^lO7K0L4uCTT@27G09e[y9%i#8~JpkSf7s2jeegTLEFN55[fCJbpUkAH=5C;Fuz7Kl/Fb]#+d:-M+pd5lp",
    "@&xjtz&,_T0DKq-fPV~=0Qj&J0Okv.0r6le0n93x1LMG21ITSK2g!iA2XGl,50;Re4gd.oA3g&xAA)g&K70nCKL#5JeHaaZd.w/O[mh_U;gmUi?.X-y%mY_#",
    ";7(~hARMuS+kk)sz-0s)y8##oz-4J7h5_#@0hy2/90edF1S/pvSPH-H3id#L=D~7r0j$9MU=[#-CfPyzz,j?.C$j@gfZzmJ4rd4P0pJLba;TIy1Mm.5ZJZzG",
    "1Yjlu%Sb/m5x[FX7La%tCIFTMEg.l4PXRI-8o_Y.sseBcwS&gMWCZYEYzL8n=Cm;T+7BxNKor0nxE?K%ASlA/cs&dW09OMe0D4#y0HFv+AoXx70Yn0:!Rz2$",
    "0=M~.1Khxf1?75R2fu+V3xFGT503(%7Qj-OA2tQRGlSveKFkQ.W]2a=efSgrzzfIF]ctXTv.ol*]oqIeSO6fw!NBYTXd6QVk%5#4=M;(%KLfB1K]px;#s,ic",
    "!Ny1)EDzv5g[BuPxE-WQ0U6+ZusQ)9AJm_!V3q.*DC:dc!2ks$IbDO:f/~*$bjk.m1+W+J0,"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 64 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block008
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block009
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%Hhoitm]eN)Xg5[7@j0WHtg7WA&7!Ck521Vd/upIzt087B-U?=WB6xV?xz.L3IRxbmafcyh?NnQsz0RRVJRK5-#0uT:;",
    "MR*+c1YjHk8u&Tv2^zl5h46Fu6M%9Ci]R)mC-.2qm%,5BRsqx!Fax2$umiXgU.XHla0ifLz7CTC01jdNfE?^SU:?g42s&&A06Ks_5OnwrfPV!RAnGt10Qe9r",
    "LDb+m0n]tlgQ~!G1K=M82Umdj2rv.14zmFO5y7??9d,gRBS1xrI]XB]MS,Ijb]Gl(gbzkA;64Jp3I!~H+2Ah$2sIf2wZLKmNC7f~ZGhASFtcR[-]m[3ft..;",
    "&I7Ozf.:4eyaWIxfvY$:xCp:X4i.2C=DqTO5e)$E-7b8I4jMtgz=P$bYP5rcflvhKduj&=0:_x@Ox6w[1:h24HLx632!JVp6JR*Z5.pW2HsEpCC-+7at:ENv",
    "RRK-FoB@(.x&pX3xPzF$5CzD6a^btpSPS3?/ni[VKo/ok*c_!Hpe]j$z&dOTfMbJ-pmlf/fW,j!fa~xm0hAd_f!g3*17tDZ1G:PF2EYYD2LplJ4ls~_4j%(3",
    "9e_wI9DWCIKY]WvIgAZJc;Cp(bT_Wt2=e=i:o7b4I2iMQ,C%YClnAK,iNP/gXb]%_JAw!bV9U7&(*&:-dSW&Z6~P51$#5Mx2A~-(df+*H4Zt*o..N5Y8~^tu",
    "Yk/l(Isn/f7eUNmb?(wku7jGu?aBueT;aRS=CGo3x(-sv01u(2cpT-eARmBf=HyNBz&isH-B(jrfO7z4z~[@M0OSY=!O!3(0rU-m1EIiD1K;z=2Sb3U2k,[8",
    "4vPU[4&Z]m9UcPUAAo?;I$Q.,JcZi$bhr$Fcn[(!:987r=B^D1)8IA$/slPLslajps7NpaQ,JIP=M2*HuL1A_K=!3aW&!]ag6)JI+yr1D1CtOs@z6Hn3FaVm",
    "FcbiR80.jo-41+XKUjg,z+M6zRk4GzfW!n4TVw_m0iX!*49E[K1Aq]L=su6D2Y=5M3n)9B55Po+/3sYt5rCWsEWqz=CjmAU*_:mnmI7!KGlPJ=Km@1?X$J*;",
    "pb4NM(he5@kP[uhq#Qm4z$SxTSU8Le08#]Nz-T!nfUN:XpyRM40aOZYfym%c0-Ct4gOtFk1u#T62QPti3osyY4sQY/7C~0x9PR^LEyH/tIxGr+TLY7*bl4X@",
    "&H!g]:aZh#lm#y!*WghB7!6**w7^Fn=M/DTb%7)XAa]TV0^U4XK?q1RJ@cYNLb4bf:.,]M0[yoo7#hHM2bl14a4,Q31QMX/-CTWTKjwkf!0,fg714vaf=BF[",
    "Caeb)1RxaPE-JBx=aJXGa2-t4fEfV?*g0$lKrx3:z-f6PfNcZyfaUNT0LBrE0nA[H0faUe1DU]b19(9$2Qz=^24F5+4rc,A4d6Pu9Nq)q9YLLRIm[qAIe,G@",
    "bC;J~dj!SM/Wr2#;gdN0&)@5g/r&hDpTJH5s5Y*HKY*YE=J;O@hXGIrp(4Bv76QNy0[YhqJO!W~gDUVkcnknI16A-Ja2Wt@53AtmU?M]tC^AMLz,$57ZLfo-",
    "faC+.24DwK0oVs]Uce5g1JDlOk$=dm1OOm[iwHWr2*5)D77%r~5[csSj3Dc.C-.Ww*n!vJRsskOu:,NdxCBrwV+Un[hzJl4#tzc~P!QmBj2*5603rjG7(09i",
    "z(.GcKzA4pfQAa=pzg3A0X@:Xf!.&v0!RQ?1HQmc1dvg)2LXXB32;S%4hI5w62SV.94,Y/C4w2CIBW^bPJs(ZaTphXr3@Y_.1itBLLCi2#?6c-xE[AUk,(k-",
    "C/0fOCxKW6&=XNWTLS0[fqLE!)&wvX!KK6-:.NG@gQJi+I28a^04G3na4vwo1dhPzU[GL#3tj/$z=h?nU%Z2@fpi7]*n9@P0!R(8*8C3Z1%Mi%@6QyR48S-n",
    "lqfiS9sqI#h:&sEHGuUBF~H?UVFCmR.iXJ3@5:IlO#[gJ-0Uk:p$Bz/-1W..G!Q2Q%-Xvt96.*l7(/0GIZOs%Fo7!Aa.~k=ZwQsJ.**w7#u?J;%iuNufFD,D",
    "m%wlVC_1svF=WR)fE!!~X93s,0gko~&I8a4gV_5xtOuYQ0-1qKcnAPG2_QtjFc5%z8!Le4-3EL;8[lBOz(=h$EG~ncfS3b@nOz4z0YC:JaJmkI0,z57$#fkC",
    "1%MralIS[d3xGI.#n5zE7yy0@YryF6F#z_#7lG2;XaV:XF9W5(+ym%FUk6Qqzz6V2ybhxQun(cyd:uvupdA9K@&Tfy07C_a0Cji:fR6yC0P8Rj0SFh20oPz9",
    "0u&XPgRa0(1ZYw)2V-P&2yn+;4$A::5P]CZ9i9UaAi@.EJ6r~UM+MUmcGwO8gazg:;l2vI91rYZ+~7X_R4my6yud~R@+~N#dw[q,AYWw%]]c[5K^0J176kwj",
    "!ljrTJPLp%26H$#*cL!b23CM=FfRa@5ltZC-6wpP1zLf]z:)%(95sWDfj^Xtx=!j?0-mcQ*4hqB1.([$)wmqK2!JesGk[gq698R+*AR2KDgd$ou3+deT:)SO",
    ",9ggejsrXly927gNCrS4c;Vm8/nU]n@72kmkQzXe?c~Iw05;OK06Y8(z-uT?KycU=fZzxy-N!470p/diLCauk1Ske$1EIji2v[uw2U&sa5s.%@5bFcbg_)Lq",
    "u:O#/11V=7Oa:qrhBC,Gcnp9x4CSD5a2fz:4y!/r-57iuE^!7Hz,$4m3N3;]fZzjYTU!S&0mufR47Ltq1F#IBA#5DR2Y;%a+Soaq4_dp:Ww3KtAAn#3OMvFE",
    "AprgZmch.oMgizDt?/IFkOPPSTn9UVFb5z&xDI-(fDVBAa2)-uARR*8-5rNi067Qhz-rkZ0CNeYpy+TH0Qw6nLDAqZ0pKVXgQUP=1Bhxa2TOp?2QUC$4x0h6",
    "4_es:9X.nqAA:D)I(!FUJb;1_byyETiVOwd:aY+17!GUT);gw51Sgllt,wkG7%MOXUx1(laO+.OzX4bX!8*VWjsoBi!6_3tJO&?mgIfqYm..3x0Tv*3up5Af",
    "8H@-fU@1c~H&_t(z.vTWI.bSffQST$BV,460XPZZZpaSz0.aT6S(F^23E(EdvnV(m6#z*G@F!-$EP$K]Ea2gAUI8K%8Ue&$hyuJ3G/qx3Bn5aXX$KpDfC[_Y",
    ")($=cP!%BRupFKRpele#XgOR909XXm-Bz.-0JI8b0Ov3!0eTjWLD1k,0:m:MgQUQ[1_I,S2UCF=44_;+4!Z)77(l4*9hL:qHp4mOJB$fHZi1[ma2Or]-swX:",
    "-czqnzzZ-7$6$E=:=_f*mcZBpU=XOhL4k_25ND7FuLI~1(jYPr[S6[Yd1M[c1:hI~qR2Tc3@vn~?[LTC831em:mcPYGyvEaR)NZ3Y5^,AEd!On*aKKBSqCkE",
    "xCS8jv.@PVpbg,tXdJ!+KpKKg&?e3-05*Z*pmP[x0A&bOVCHZi0NM/e!Oh=50q@JC1Dn7;1K3lo2RDF,2k;el4tD@]4*]OG9QFcW9YMitIqU=hJA~rcbNC8C",
    "d.VtA/x[PQ=B+(#(BLfq$Q73XqQGDQfCw&wNr1!yaI].plL4Ry0noS(E(2f:f~9mFd.Os;hU(_#7!JTZ2G!7YFdl$=1WUl[U@Sux7Z,umz(xWX2(N:yfRqF]",
    "Dqja%0XPU;w!RL#0.aLEC4e1%1-8MH%K$qZ3--v[)&O/[8UTb0ECB5/H~_0U7(v;Lb?.gcu:,fj[~*lFVh3_85DCyk#t!QNa1+4rj2,R*U;f5.AUo?=z)gVz",
    "P-eL%0FneYpy2Q,0U]f0fx@Tf0(2W0gNMMp1waF]2NQu13Sg0F4mScw6hJ)E9DW4wD8R+2IV/jmSApYLa.~?jvIHi-._e_vcpA-1&R^Rd/oDMQpungC$Zfa,",
    "Nr89-=KtgLqXIY#fW+tyZUrD10b$r3EDOLh0;WudI1.2b1Xr+kuq*)F32(sf-AjEVE#N[I!1M#0TEc?kfwTwcCyECx10WFKKrj%40EuN^U:(r&z#0Obz&RWR",
    "z%YmMfO1$1fNu*$0OYV30LmY$LCN4U0gM,x1C+pM0^.Jo2PuHi24F:54p#xN4FN#19JT^18bgI,IeZ5oFoW]Qa[+B@U/0.J._e,r&H;K]%,_r$ge_%VnZSMl",
    "uuQE3H,Ll#-5%9eZvhYoU=Eo@;gBs#z-S3C%mlz32U?fM*a?Tp4E3-cFckoC7^THD-41+3C)UBwz+3?;WG#cCfV/~s]#yq]0f+~]aJUYS13(TSg:W4v2EZM[",
    "y4X5g4gfd=b.lLU9RPX+OMvPyJpkq%7eUluKmrUZE[zGThy*xdT;bcyAPB(TybiMgfDzy#cpYv6U;4*c=H+ejKtKlC=OBsrfP=JJ-Owv%0RR-%0omX*0vHk)",
    "1GT@z1W.S^2XBDv2-d804&wp%6Jc1w9o7OcB^zzjJIn-YN&;Feceo0[m.I+h-4mkEJOM0#!C+JYYzSFFg_^_[xEC?m4S]$B&@,qlCjuY_K$6Z5W(1HGgHfCu",
    ":.Qo~g9Au7SQUU*2PU9$a4vwR4vk:tU@/3K9oqrSz;cI3eKv!efm8+X.ZlN*0@Y3C@~H(e1b[X9p~xLZ3P3YM:!:/+7l390cW[!CC4k,yuR!iFSpl]OUqRns",
    "(gUCmzypQA/m&60ga-dea1W3NFc4P*bfm6s9B_V^83WB+ISd7$FamPGayScsYY!!G.Zu?&(h17^$zU,6kUv$ylE7pENFgi(CxFZYV47G5Qvs+3fvm6&t?,gF",
    "LP200Tn7LfhC0AG*bV;P3]]YFFdcwo7OMc_-5z[w0+vC[z.dF$ZY+bCfcOJ2j#&pa0SE@:ezFd00w53JwPYOL1b[kv!q7Rq2^z!A.)Cx86aaV!:p.tQDFE-R",
    "R)No8RsqNqErXxHv-(LOS@eabfCpg0v.[-:5DuZlY#kN=U:$-;*g8xGfIb3(z-u[m0B[[6fa$Ot0PY2A!PDS60o*c]1E-[x1Nc6!2UCFj2+%rR4zB;a5a7VN",
    "9cBVhB0:#xI=^:SLxi&Eb/V4kfdtjy:=XJq1[A8T*x)b$JOUTNv%qKqa1gJ9X=J_WkjY-M+X2[Jz^z1D#slyX!OegjoCH88g!2eHm.hm33f2&Ja20=-7wkaq",
    "U]3)iG_wW@z?DRDb1]Q~fn)=rWMl?k0@X^A3d#,_1V9ua6@?_O2@Px_[#3nf6aZF$/74e7D*&qjjUeQ3Tmeu5T7k,7iUQ-*wS$.zFa?j-YzH=is0*-5,VS:L",
    "-1_Q[yd5S5-4y:wh&p=,z+]KZKy]cD0L2D_!0fOu0ip=6LEGR.16UCrgTBDD2N+Jh2MK^s4#0wc5/2J"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 72 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block009
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block010
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%H$5SjsO=v[D!4X?;[~[p+gj%:b7z+S01LbgXFc$!46iVRa-4lE%4-8[4z+eHaN2[O8fXD+,.W~nJ0hk6b3a$/M13(PH",
    "O.WwF2EZGG[oK9%4Zt*o#c*/i9Dra9:j33&Isn7~)&a^4b?(^/tOJ.9?aB7%SO+nH@y&+UvJPVb5D(xyWE^E4ARR#!z&X4G06Yh(kaKtm0DA)kAm/a:0R9Z;",
    "LC)YO0njH@gPy/r1E6QD2S0$U2fzYa4ub([4uE*H9S#EU9zmUGIxGetI)w7jba)K@a^;x@/[b3A-vQ:2(%;7%zy;-qroeOo*lI0.QGoOVKx116qXGB@Krpxt",
    "RstXqK:2VTyab:khdSUoxCy]S09DX+uoVD@1;!-e-4T3aFxNrXz+eJAbFPE2fY1aGfnEn;0k]azM!pWy1F#X[y;h.E2f!o1!uUIU2*68*1?].B69AhA:-UfY",
    "D*,ScSV7+4UIKgqu:,!qPz2ymVh06*$O!.j#tshx-1a/dkQ@DzU=AcIC?(D/fL8*WU~za7fTILvz~itd0azL/0mxuh0.-pE1C+qJ1-Asp2Q7gR3sApm4sQZr",
    "765wK9R3AREr7waIxGvoVSt,:bodeg!2u=@:o6&Rh90g!*x+9QbQIk^x4=VK=K(Endx2yIu#b8N69Z5VqUtUX.PcLuSy&v11z-G0vamSp3cxjn.zR967Jz98",
    "YQW;0E&##?6~V]gUICm7D+7@hzyn_xRtF/1kOp9qt[0]5Fbv=6TpXSQfEa**xH&uqKsEy!aB[RpfNucx-N:tI0MHDI!OGw]0h_n6gO.Q@15j)$2QPr?27rlI",
    "4qpN24S:^J9L=vq9zX;PIh+IlJ?_*3b65y~a^fk:/I]_K.QMAz&R[_0+!R&-oWM:2&/D+yJ%FSGV8&PndjVJnVGyzo1@ICz099li3.ba(0-0$^I1E5P0u[Wi",
    "=EQPp2P-76U?M]rHkLusz-FTJMJ)rQfan9Tv04XB0pJHf)U*zt0ss).1#BHg1Rx-7ir6_/2^z)GMX+?v6M%pWD[4v^DghcCR]@=GS?@L0t?/:Y!~^GbT;b)+",
    "pa=[2x(:;$a1jB:bRDJxKq14$=H./wz(a)E-CA:A0GA3C-O-OH0Xi6q!QJ2^0#Gp51H8ag1h]Q52Y,OP3E/Bs4g&(96M?o+93BObCc*WHI9v.BQiIzVaTpN5",
    "ssRQ,--.zETp#R!#?6r=v-bLwkie[05PvfRCxLVY=PTLtUjir#LBi4w,UPrG0g.R2+zOyB0s~+.SQmg-1Loj#=FalD6RqIs-8OvN9o#^Hz[g;zUOEG;fh,1;",
    "Hg*Sb0=w]8I4%(L&@TqOR2_f&AQ-10s5smOfH8ymU~#w#fM5rOpyTir0N4=/LC0V%0h~4!1CPL513(xn2O)sG22gZX4o3li3--H)9F7AJ8?PIFIV/WXHUPS;",
    "a##%jXb*K=.uDq6)D@CW%3wDDggsS(mB4ZVNJOgxD_dw!aDP@?Ujg6,pfIiuz5~z.!qHe9d.Vc8gu1vnI0yha4Ha-6un@/q465MfU;TwfDiy)az)At&I--bm",
    "fSd!65;BX20Z0eXgs/]G0.aGt]a@sS1)v.k-/nol3xGd@HGp&&7/UvPD*)(lGXVG:RzcBVYytcYtb;P#+ylraS@esh&.EfKvJRU8&.:$UXdN~K-2Z%d&?n9.",
    "Kt@W;pmjJ1fQ.:YVCt^E0Tu;U!Pa0W0yq:@gRQ@+1aLJi2VH/)2%raC4#NR_5TH/F9gYJ)BZB#GJ3I#9L4yM5cDN3_j_E2K;eHG_FdvJc++ZRBU;x^Ay1,5X",
    "hzqZSd4Q+]z?Pvc[vG@fpl,kp1@eM9!v%mGEDIneh64yVxEFv/1J)pL=F9Sx2drS:U[YW-5m?Dnz=P$]9kPRsfmj6qF/huL0@Y0hSk4Yl1W*.LL7*JA34kv?",
    "OGr7K6=Xj:Hn4NJF95IxZJ@9^NCAikn_O5dr~;oUxC5%dd.IZ=atC99U/1M9ED+lQGNfmY9gx~?7]G~CILrkAHwIduahM7~Yyy/~.8T!Kzz%Al$6zY_oC_pf",
    "j/)+05IHJ;AAqz2kR(+HKLL0K!04(Dh64Z%0@jv790nj8gG#75I1Iou1w~+T=EQPX9%[WE-57i&C]-npz,^G6L8_9kfZzjgEmj9B0ni38kg5(:1F#ICjaVG6",
    "2Y;%bYOpzc55O~rMPPFn5CD7#s/($jApq.b6=kp)MgibHD_$QAm-/xqR^hwMI0rCet[2hnfDR!fTpaEKU:*SRxH-Sf06zy:aC7(zfPV:v0O#,*0P+h90np$v",
    "0mL6x1ERoY1BeMM2StF;2XMbw4wC[64*~A59WDc)AAo&iI&24?Jb_W.bodXzg$-F(:TnQ%3JvQZ)Ziom6ew1KtiVnJFdZ!eS%9bnFxXlLy8&nj-QF/:h64~0",
    "!Ub#]90p(@1mf5[SPj5O1BJkLFdcx27%PD7U@Jp16xTu9z(fK@FfN0*fS3fRbzTQ?0ayue@Ph=B0[L,m5qur)3V.g9Qvf&&7C/t[mH/:AE[XH_%pl/#L-+3@",
    "*nz]~k?+bTF=uS~Km[B-WCt06unJIV$PPmS&/dj4lpK_;pe#daI5_Jh0AB%fkaIW@0J]Q)K.BV40b~Fz!O,Ad0]_MKgQmce25/!Z2UUSk46uW55W=oa.pAm^",
    "Sl8eqfw=o_yaeDH0P:(XcnSbF2Zca!Fcg4c1PXxTU=8E]1/T?uz*YgM5h;;YfUpBtYg7jt0cZv/(5enQ0[LuhxlkO21??quny5JZ3@vvk#ZYoM8GvK_%7El:",
    "GXUBX)j[PMYyp=is)Lij*aKh~RR.=4zy.(yst!]DpbcS$R2-4YU:X69s5x8*05k,eP-%H00AdZbz~%5C0QLh)fy[ha0rV7AgPFiY1E6*)2Qz;,2Y^g+4sQV]",
    "4j[Va9Nq$89zrcxIm[thK7yjSbJz-NbPiQu/dcz4.?yWr&)@cr$PE;2puk[O&?RlDLx9W!Kp.ELj]&F$A!x1+9s@U/Lv:soOb0+61QNhH*be^Z3l)HL=E;GE",
    "7?;v3U;Bk.9u[5/z)AuL04#&5fSd$yl352-0Z0g7bhHk$0;,iPjc6Tq1^T89GSE8w48THzC9rlF8,R%jYhdi~Ispg)*8$n!egZrSt?:Bfhy.V(TnBG_FbR-i",
    "x(;;7pb[LjcpcsX-3k0;=H?_U07!zG-CJ]9fSV0v-NWm90W/xQ0m5Kj0/O=jgNML^1$ZQ^2NQuP3edG,4le;D6hK@Y9DW6GC-&B(IV/mHT!1Sma.~ydv.22+",
    "/5QteY8fox&fr!7z$)4SpuoNYcssQNOMxT;K*DSXuL7V91Wqgv(f_6aF,#p$1fUoIqM$gO3BWRdWiWAg6aZxmieTdKC-,X~)WOBzQ~]@mDg%tbtOEcEQwJM:",
    "U.Lrhs17#)&.sExOdNIs-2A:&pg8OW05/7CKynxifNlj9VB^0u0L~u=0mxu70f0Ic1CqdK1874k2PJ?i1[sV&4od-B4d5cG9Hs++83MIXIZOv2Hiw#?a.~q@",
    "Z3C51.**)r*bJ(m%iul$kN_lIm%x4j/yEE9Gk_N#(0Ek[X8],oU:K;n&H@LVLFrf/%mm-bgW]+-cnSbG1T^oDa20=k3~IpVU=QROD3yWFz+M5/7OMlFfWQOz",
    "/vD@m0hk9s60Q!115giO&0HN82H+k*+PFGA4uCoWHE;v89sqU+D&XmGJ?.tq)&bLCL-=5KtOKaPkOUAcSO,&pI0%6Eunw-QkP!g,WF1_tpdf&a$U58w07C@[",
    "kahSB0Ei70AnY(20SX(,f!N;T0z5j@1GK.&1Q:oT2Wx/%31Ej;4&MO~6Tu;39mWD+Bm#ACJG/#8PJqhjceo3]o(Toe=9,IbDg(:Fz~ET]OePnBgTTB32uUx4",
    "4S?5?AOK(oBLYYYVA]eCW(5EhLw$rC:.Yjs0uvZGSQkK60[=;1a3X,X0*s*LU[+vJ8ySJjz?nrFU$cXpfqVs?l4%D)0!R!1xGE5rzzGG*OdW8_pc+6WkT]$K",
    "Krw~NFmX5u0AT/yK-p0y0LU2%!Np)G0lWj0gNwjW0^+sx2N]5.27nz;4l=B*48X#s9Bu,=8v;0JIP3+WG/kEYao7uhZ3.N^.M0:&(hBNe$KWvlpbOOjk,%gD",
    "U;M4lA%M?W&;Zy^O97^[A&909mIGi7fFV#EJO/.80!pAcm.~WP2vtCGa2.eS1S)]#-5,1zKNSJWz.dFaNh$,EfcyhcHB.*L0SE[s7OD.k0x%9B;Nl7j1fU#1",
    "VxT#!34lI?#ZYrt6o7vTilFB(DgfjL)j[f+SOMe~DubQCyaV7zRtG(RfCrE^st$tzFb-vlSRDoffFD8ausSRT06Kw6V02gxfPD,l!09j;0QMcq!P4M70n[K4",
    "gQmcK1V^7o2Ty:62+%xN4x.4e5aF7x9aaKhA%pE)I/lryLWFw2b+[*afeH11:#!IA00nCx*kCgO6cCm]vA_KuIAbh:XMpGgU]hKL*8%VdpuV&YwgMm%1CeMQ",
    "j0C@Y1De/7SPH-N4)w5iFc*N79V:wE-4_d?I9CDRz@0:9ZZ3m:fp[Sq)LsV%0w4,,fW8hJ1dtS.(SRIA3IHkqqX--:6=XEIRv:ZMF94@jEMVktMFDgQ7]SWm",
    "ngZM~GJ_[ESOw=rW(PTe@zPg*DiDJL]o]Qo9k9v~8N#VVID7.PF=.7~aX1M8X$y4@-xH0[*cJ*v#b71;fE!eSioj3,Xa?^+6=Z[va1B!jGXYQrAQYqyUIL&D",
    "02xdi+y#Icg:sNMxC/lv5A[5%uor,36pBFOU=ri^I~0M(z+wT67?#DgfXD+,Z&L:$0hk8xHl@^o15gd%eM_sV2EZD=3Ya,84gfU-#V~Ss9Dr#9N;@#hI];lR",
    ")WOPNcmbF#DT9?3?aDt6R0l1900%HLrVd]L5Do#BOdP%fU;0QnpgD]L06GCmKyx;/0C*0SfadTM0OkPd0nK130rV?t1DwEA1K4t?2RneU2S5o[4toJ[51:,2",
    "9R33U9RX!jIt&J2K7.mebT^z@cL~K%/&&1r-1,IY(cn1%/rxr/q[,Iq@&X~DO=R0Vke5~mp8*I6fn/,:Mgl+(K[C4vtOVd9hU&07SPFnf1~qVXFctua0P6tj",
    "U=!p$Bo+bJz,9s=6s!ZVfZPNaCRqnz0niA*XtEB?1K.%r:0_+I1VAQ2LeM*G3BXH&b)a@[6#$eAi$LzMF99qV7Qx,%XaY.xE(5-6U.B^@Tn7Vz=Ch)hx(*8h",
    "KotQvcpNSSASeOl@&AIS08#=w=Nsw)0H@T00ON2g0bUo3fyiK90@*@TgOtFE1+Xiz2Qh&(3ot!oB,[Y"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 80 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block010
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block011
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%HhITqcy=:I81NlH4Yy;0V2jYl07zn?J0EG~7=Dc!E0O~-D-3WXYEL1@nz)S&zG$=0KfSdyeU]VJY0Z0Y@!lDi=0+0/0",
    "bx0gm1z-Nis)#tu3cxo9?&oMW7JzC5N+9EKE&#+I6oJOzU-(%hDFcqczyo+eQU=P?kOlxTqz*p-Kny@oNF0U(fEWV3kU1O%fHa3]AaYm=0A~s]K-*C,0LmLG",
    "!O7q[0f+%q1C+pY12^l%2PuH;1?^Uq4qE~64d67U9JT_SAHiKrIeY]lJ@K==a~KG~ath=z/5P[K.@bz+%,^*f,~[nHo4[-3s8?^jH,M,EaBEZtcL8VzpaiH6",
    ";gHQr0/,Zi]00CX0xF.6@zZwO4=E$8a2kMf5,Nb[-5Pv343$C9z-Xe/DJp_bfbavLVpRu80q@UV0IUv^0uT]EjZ@?z1b[p]YOp$d34lk1.zRJK6##(*:cHx,",
    "ECCc5Re]!EU-+;2D_$_T%mipSR^j8!xCoGiunxlkpb.b8U:%kNz##%j$U962fJ%U(kapMz0Ga[XAnouI0Xh-(f!yFK0%Rr=1H8as1h7G?2YZ0b3GjSd4g&(n",
    "69L;^92N!OC.AG5I9v#TRsr(paQG5HrvjDW--.+HOdrd=#?6/~oI01mkifhGpc*iPDS-FPa2R3,UjlFoVjL.E#9[%P%^INe1Rxp1Vu(0w2!JsH.p6N@5rAa]",
    "3LxRIBmme8)Ir2xN&%Pvr~[./m-)eSQ3nx#I0jIqpbjemfDB/JL:x]6AR7Xah&a3jz&8TQ5OH[4fM5yrAmcC.0L_?uLB;P$0kkF5gN;vk10ZcE2OWUC1^W%1",
    "4m$ye4WWvn9DV~38h_+uISdAXGlg1+au?K&Z4ZSI.Zv4Rzy#@*$zV4CfHqV;lE88ScvdL[DS+$)z(i69Qvu)x0P3U-t?;2v0:wxiYzN:O2Lg~e@y^Bb2c-l#",
    "=DTuZ7z#k-U;l+h8Pvhdz)S($0jYzUfS;1^I#UNV0Z.3vyrvFs0:BSo[Ai(.1-8Ca3Ya.E3--U;r7&~Y831q$YGCK?Gyv[#)dA38ZUN*XDg&ax.O9eKR0l.X",
    "-0Lfvs1A.,-18j-P#rD.ARq(Ts5)!_078UfP.0py0EhuKpz1Ia0U8&Ifz=Ct0w5061FXPU1b8Vc2U~!?2#]M/4!Z%E5h2j59fkvNAOopbI~)f.LI*-)c9-).",
    "nhxb~;QjtQHXh30+h8UER5@LbxxiEc=N6uDd4RkGFx*)O@W@?=V1%:^]sVv$0Kse:EDOLTg(_!Mm/OR]2vxvv=Ff7J9P5DL-7.Wq5f@2Pz?(#_4KIU=fp[Tt",
    "/U)dQ0w=dcnkW!YG1+6qKpjZI02zTDcsN[HKrjdL0C2bn0BQv@0O7C?0LT,n0mI,T0gx6]1Bbv!127Ay2M:Uh25;.a4kH0D3@)n198Lmo8N/m3IIIN#H,$/o",
    "aaamKVFlFy--.C_!W9Yt#o#OekRX&njlfs^AWkR)8GyJ00N+ptHvxDC09:LDb?]O$K~Y2-]01NzfRczf@zb[^1w]~XFdBep5UL:L-5GotF%&@@z,^G6HYkIV",
    "faC)Jno$QO0ni3ux_pwG1HcUd)kGYo2cQ^jT8KGJ55O[7MIdsx5P)$9:Okf2A?@w76hX[2NCD(3sRNh5m-/~)QU?7FKnL&$qz,2RpbnvGNF3e*fF8qvkU7i+",
    "Ks$q)Fmsp,0CNI0K.BU+0R9,N!Ovhb0pu8zgP@1=1K:lc2Sb3^2Y]MW4vPWE4.S?h9UcR)9:HNyI$Q@fL5BjEbhrorhX=rw:F?Q&5D;0M)L.q7Gzb+zs/!nN",
    "cn:OrSAehtAV5@IvjKnz!G=^1b?^aFfcaP*3.kg:0$Q*-I1YeC4Ao$E=E,tx2=2rs-35Gy64k,lz)S*sAglwnfUE=QE;5V10dNU$O0o];13(kNU1S~Z2OuOu",
    "8qhoZ7l26sm7s7qA%LR^OJLzJN&!k37XicIpaQH4u7iodTm:irT;ZL~=CrcHC/fpa&q9YF90.OF6#]WQI7^oNDF+I8aJUb?Yzma]-cyUu$@xqM!r&qRoGg:U",
    "hQLMvczmaW4_gpVptMg19^0%?pctSIMgm^B!qq$+j0E5sgqnajSP8%_3pDU;a1;,V0O^nZU=HLL5flN%z*Yf@KBxnWfUpBNLQn=80dNKo?q:wi0[Lq#jX)f3",
    "1??krB8WKL41hF%1psmQ8GvsADgfiKGyu*VR6)pKYypG@r~]F_+yfXEPzND?zy.*Oq7F*^unb?&KpdU_U:gG?h&en5fHws)5OTN/0A~W@0OfEW0O_j+LCWAE",
    "0n]dxgO^WW1K;n&2Qh$.2e4mJ4r2i=55Xp)9L=rO9l,%eIlKixK89L^b9f5Ca_UK3/P(xl:-$Sn&fqWr&=dE%pTJ_R&;%@]KY,8!(0Wn@g8]e)ATXv576XtD",
    "z;DoLJO?MNf%/#@m/AzC1ywL~a1elt4vJvuU;c$qJ[_-zz)S)#K&k@%fTRR49#jWa0cZ#yCa4ap0[L*xnNS?O24En9lBhb^4ZuZ##ZYzl9RP^7s/(_UJplj%",
    "Re]-yL-[3FD_%Jam-_%ZR^ju?SP2jyt[6e;=DhO*TpiW^U;zjXz&p$aKuU(]kazeF0GtFxAmDH:0a6x/fx+NJ0,zt3gNDG81rRPR2NQun3P8nM5HA9@qsXQx",
    "*t#LbLyb5bJO[i=g%WT$cn[oS00i)GFc1K42x-Kq-2-3T0=K05z(fIvCntl2fQSPq4?IaT0U!nt#GVct0#FSg0X!T&1fUo^B6v7@3BWT0H1Kg46aZ/pN#Npe",
    "DFDg~6T!sbQ~^Ijr,O:XtOE!nPzM!&U.S_6o(;ks-0%C*Kpb8I-2D5%csSez05XOG=Nu]dfM*YM-N!3u0K?uF!N*[T0lYX.1CPLH15gww2O)si25;$X4o3mF",
    "458;r9F7Bk8p9btIXnkIG/p,0a(E8@X8/@I.nSJV#2P99%HTf$-5*a,mcT#($VaFHEr5sv(8o]*UjZNof!;4F#sXju07*m~oCN;MfpUmBSPDQt1~m^K=D:1m",
    "4oV:AU=ZXV1yn)Kz+eIRU;@u_fXD-TR#FE&0iXxq:Y=&V18=(Z6,XTZ2Ou3l=]l;l4!_Bug&/fz9]@R,3P9-FApr~uRDsf9MgllAsRO3Km-=MbQwL9gPzbPs",
    "rVgh8zz]+1OdVbV03(7)pgOz-fJXzeKy_y*fQA9JpzE+30R#YQ0odR/0xTsJgR#JT1h6_*2WfzW36S^!4%,1R5_=X+9mWE%CPOh-JFEr3Ndii?cbE+ToC[H=",
    "=30(zIs*#-z+hehygZfxgTROaXj;3U4S?&D05MtzBLavDh%@h/wn4iijW[^92cQ.is%SVo4_d8Lq~LH?9]?tjiNN6SAOPGHlYzouKmoiJrvrq*hyxH.P6rEs",
    "5C))KoDLTOKny]0I2.+tfEdAfcsOhXKr=0e-BgoUfM*6&-NkES0LTgnfyCe@0gM#WgNVRT12[Zj2Ni&*29WDc4l4mz4d7~;99]y=7]hTmIJ?a*FaYX!ahMCh",
    "WCjHA.8T,N+5m~*#?5mkh!Io4j/*LCNI=rqAAryUP?;b_LjkA--J_??h68X6f@Xd~90wp9h7x!/SPp.T4:a&]=Ew3_6UpG=-5[7-GLyl]z.vRcdnbdGfPe$^",
    "BTxq[0T2fOkf07*0zeJ[,9Q^?1i&4?a)3FE3BW!8)c^uC6##w.:Hy_jD*)gL)IrT)Tmj$#C.C0pyaR^xQ3pAIkOy!xpbmQhKo0;+L:%=5-2y!%h&l[g06YV#",
    "5Og:W0DK9xAn33j0PGbCLDAqo0t@zH1Ejz_1b8B-2Tg#C2moPH4xa%y5CFWS9Yz9:AwzjcI--hNLkD[0b$AQFiw8w8:u;!:2p)/H*Wfn+C@9wFu)uTzAaf~$",
    "V_SGo(AiW6(*Y0(VXmkSt?!~afdy0=d.8%!g]r7KI19i?2@-~6Fd6[n5sJX;-5h*xGF8Fez[O!bV/IG!fe,_.iC6~(0!Rul#3m3Ip^E1rI2@QlfE7U5XgDkf",
    "KrMn&&~P]pfLICypy03[0I(k?LBZfZ0dy/A1B1YR18=T-2MK@L29UW-4if.g4d4Wv94,PN83BbjIBW!fHUKhkaM%d^Z3~3Z-jj]b(iJJd#9$[;j4RVYhrmt&",
    "AW.g+6M&/x&@+%NCjn3ffgGF-RsygL0OdFwtObA:1Cnq!cnd%?3?d;zFc*Mk3~9jQU=!p23]%0zz+wS_DklSufXo9B0Z#[T0hk7mn4Atj17Hmy$v7N,2H+Y)",
    "0(dzL4gfQOG~jYL9RO^(iNNG/I];lelflVgdI5k7r,PHg@yb5OPX]T02nR5To(=+5AP/BUJRGh9U:(CPcsYCofH(uP=N)PGfP4uA-N~zB0PGm)!OY+)0mL-?",
    "gPOor1K52h2RDGY2N0G_4tD[~4nT0A9PR=k9DyZ3IqU^2K7!JKbNCH@cmM;u/x[i:[Vq.i(BL_&]0CG)qriLtU/XN,Nq~R?U[bI2mjNIM!HS]^J@2A6Lp4Ml",
    "j0GSfhN6f%I12zl1l1sQ=E3rA3raxhU?4*,HB?Dtz,$5pC#i$3fanB3QBwzD0q@W*gr*M10w5E;xlkRR1i&UhqM$om3V/=pMNoG57l4oeDxmIgGXWqB)j]3h",
    "asp5?s]@5jcm&]1R^f%sAPNu!CJ+k(ro,b@9q6%P6=#%bI1C41E[joBa5xVDQ2-d1-BX#*rU+=E!C*ZAR00!0g1~$MI4,7x2Y[SBa1~7l4*:uMK(v^-CIS!*",
    "0:v~OTm(QGg92zcxCp:93&hZHuo8e?3.-p&U;l+5DN]kiz)S(Oex[$mfS:~a1WgAK0YC,,.eCm20,y_xoj4p$1z-Hf%4j&O3jj6,M9?@q7Jz98slei_F96-O",
    "lR;H]UIDy5rh^-Y!~-N6P6ru)m.FJHoDMqyKn(yuG#qvVpc+E;a5(G+z%~Se-BpuZ0AmX=pyY5I0L&Rl!N@1a0e_e81Czjb11J(F2PJ?-2B2k54o;C24xk:M",
    "9IgTYAA+;wIa~xlI):74a=Yv~dJlx).;s=K=&c*g%wQ(~]4EoKn7~p2/r$*VHGr=KfOSs;ZvkirU=)Ez,U9#+0-N10+y):X24Z+Q*bM+U4TSJ:=EZVn9tq&*",
    "U?xK#0h9sIz-*%1ODF=OfcOLGAW#QK0RRY)OrQ:r0x%H)!9X1=1i&If-)ptI3P47I.q&lk7J!NbN+9ZRF98^^R6*5XW&%7gDFdv)*aUDFQU@gt&.G$iqz/CU",
    "&/A2kNF9y;KqrE/m?&-4fJ_rUFm^]J0GbYEVD0b~0U]jA0o,6O0(dSJgS)@J1b@?x2YZ0z2@SV.RI8,"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 88 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block011
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block012
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%Hrm*_%os03qfdw!e[~yG~gtA~e7!JTH1(d*WFdhI/6RCjU-5,1PK2rg_z.L2d52gcxfcygJ22BS80r&+FW^$5S0sswx",
    "IW!y^1Rxs#%3wH52!J*P.j[/K5rAp]X=KEyBmmqO6G6h=N&%PxCWD5+oC9zyOa~8uI0g]/nhqZUfDGV*FdRk#Kp6woXgG[oz%&8?z-QSV0B#O6pyF?A0KgV$",
    "LB,%L0gx8cgNwji18=eW2N!@A29VcH4mSaa4dCdS9Bu.38UVdCINSz+GY2wgarg~DYX_6-.M0~*#u(^K$Y3_Cm?],#k,&5TAV;-IBY?A!AW%*RPXXu#0KS;I",
    "mIL4ofJHbQOauTOf(mdsxCnqg1w[O,un~ZH0I9&[U;u;ODAR$.z)k@wA14EtfTRP6RZa&n0ayoc[kW4D0;,b=fjAuA1??s@8gMzh3@w2x6!3GH8US@#$,w8Z",
    "HURz[)4^VRask8_Cxf8C:-v#RPX^MQ=CQJOo(@uv01=FZKph;eU;Bi$csg7JfI^gp0CczsfP;~,0O]_)0TvWW0o33u0vsz-gQ~z=1RxYB2U&p32oNDr4z~fY",
    "5Fsd]9ex9#BLY!GI_8WFNr#e%c322NoCZ_O;JyGnFdB+L+h8jJd;ZxCxxick/u9btb%4+W5MNXW@W]TWdWa;vt,+OoSu7k@10WVca#%a-27oFDB(Qh*4FFII",
    "iGc6$JOH//69K;rcmY=xCIf,M?a9ueOa_vi=CATgm.^g801ZGqFdP-F02qOxU?qMkKsJD;z-Jj7fNcfzfZ-F=0Kfw20m5J,0gM]c1BJjy18=qa2Md6d25^pO",
    "4j%zH4WJyD95w/Q8?e7tIE)1VFocp^aTp3fZUj[o-xH9_#sg[f#b7J^gf9~TiojX]Xf~z-6=a(]P&rKpGXa1GV5FE1UIP#f09[a3+y+1zg@:YExD3EH2&B+)",
    "=EZVR1IeJ]-5Go%F%tpDz-FSyeWnACfaC)ZB~1q*0oVpWpqdUx1JDg1;KB*g2f!FX-%GTM2mn3/B+zo05de4usi5UBBLMCUQ$fn$N&(-;rh_HioCCN^P6sc5",
    "PzS(Onhs^Hun)n$G#t(XpdZ26a5.a:z&rq^-B$BjfOi6fz~;X+0OSZsfzIGG0q7G[1D;Qa1E@W.2SI=32e5fg4ub*M4.X]59To%7Bf;oYIxGYrLj+QIbhrq:",
    "fdMq^:2MN&6cY*H)8Huq2qsg(sK8hPKno_XRe,.*zz0wVuK^z.0ScfFZUbNt!Wlpv:.2(02a.p~7!QC%1jP@[un:Ti7iu8vU;u=L36z1@z*YiS1E~YHfVc$U",
    "-8F)~0iX#0Bqk8+VT~g^EFGw+02D$YSUc.kKrDhXuy=!709gQJVDGRE0Hz8l!QbE,0YEL1gMh$z0+2DK2LXWa1(3H(4hI3~3!vVX91a8E7Q+cFI4lR;HUqL)",
    "a99WcZVZI5-P4QD+5t&[!eAl*q%RV^gup_r06C;D34o9T09Q-08v!T/0NR!gE&?Z-K?ZU]d.5Vdhx%AJ@zFNY3M8-@=DzY(4atDv-3=#fB=)5Jz*qsWF]T5E",
    "fV2a6155[M0dNM-nwSnN0]]#@wJ-oB1??pDT3^TL48Sx2RKRhV8GvL3iGbs9H2~NUlL5zIYypG^rUQ.?,~([TO9vr.$Oe%5m.~SyunpmQFdU8ppc/!CU?y%Y",
    "fHs5Dz-aj*0CEcyfaLHH0P+_V0m=(=0n9v8gO$KY1K0;r2Q7e.2S6%K4qpK]58-NG9KHgO9s#K^Ih+MxJ%ie4b65*Ne*py0/CBul:J(^9&R]VB)DsgyoWN)S",
    "&_JrsJ%HE)-L%M7e*wS-Vc;n$1@Q7UzzsMZ90$N11FCR3cnAPQ0Hok@=DYH65b40?-3feEK9hmcz)%7J11E#0fUpD*5KjkD0e_cV)SeEf10WGVxjY;S2EZYK",
    "=@0JT4uC.1?#FC)9][I4ssQXTAptHF)B)LGOaf3TsDrb:s082uQ3q:)cnJ]ABoN~Pg#%~A9T2BM7ejd]JKO=[D_;$[cen,sQxAlo=30Jjpcg4X,(VU5Kmby~",
    "zrZvBxL:6Me_HTPpb.+40^DR#p[4Ts1@RIv0Cg,J90$M[16o)(SP#G~0#vYYun+)X8%aRmU;Bj+29m+Sz(N6@G$n(BfQ$opB_)eh0U!pDyp^3V0#FQKu[C/e",
    "1i%[;B2YMN3BWQ2q@A+f6aZ,n:0sgTDFDtH(!s/FQ~[h/rGtpTumd0+O9v5vXa:M*mJTNY-0,_kEF4w:-2A;nSU9[^Krn/YuyJ;]0AvfaVB-@u0LTle0mfi6",
    "0fY$;gO0#z1880)2OWUe2JrSv4nG0F4FN8e9DW0k8i4&UIUEOIH,_PKaySnFX#nKF.ggzA@yy?J$:1OW+!d1nl)yp(*Z;L2DS(gz01r$DR].yoVQ[oZz5-L#",
    "K^wGad.7sM0.vH?7z%(n2z0/6a29_c1IeJ~-4lF6DANJWz+wU1S*8P.fXoB%Oic$l0k8*9(3lQ-1CS0uK]Oop2S6Ty=;bg)4_dv[w9s=I5CDk^:7eNFBLNx=",
    "6G747Oad=Hrh_!xpafuZO$SYYU.jc7oDQD:01$xmI2_#]Kp+D_a5_sOfJO$2-B_Y]0D%n=-OlT50R$3:!PsCu0#pmrgRsCv1o(X;2WNno36Q%[5ZeJzLoa3^",
    "fTdx4fYm4*%mTm[hr&oZm.7Ns1q7gXa0~!n6?TIaU:N^WFp=#vz%l@[S)~KLfM?29c_fR/0N=2cT9gj^0l*5t.tQEg2cQ,~=/!Po4;rsgB%p9OAAnH?sX*Xx",
    "AOO^_lEJ]:KmmXPr2~V&hyw?7O9usj7zSVzlnxUCFb#ojC:$mNpc/vXP&iBkfH4KSuyD8ufN1~(K-f@x0MHbvfx_/Z0gyWqgNMLU0^*W!2N8g%25]O+4kH0z",
    "4PXM698Lnj7]b*kIGhE*F$20,ad,:BZwaKJ--.Ni)(Z(:#$Yl4q&[xCjKF3A2o=!S8,UaUFkDLqI]~l-fC82db@0M7La]6y3.n;:0#aBx7!H6n52T/SFdl$p",
    "6lq_OU@JoUEt0]:z.vRMFr^Z&fQSR^hD!%00T:5BJeCeq0#FWt%[6.Q1mGNkf:/3h3II9/.gjx16=YgRsbJ.XEdb?p(*exjUIF^CCIgzl!~:[lO9wZApa,zX",
    "m/13NU/M(ZFdXg!02~7~U?)B-z&L^Cz-pNxfO,Z*faowD0SX(b0nuO_0x&%jgQLJk1b8ea2TOpI2!QrX4wnH)5MaWZ9X.lUBf)7jI*bM2K!O==b$ATGjRRER",
    ":o6Mt6a.OD*5Ek,JS7u:ufTi)$Z]tGV_OJNkmF7V%K.P6y$U1]p__.[X(S!?0:Bmml1Mwe1%N98l#q9L3xHb+/^Jx/7yzgM5.%YJFaba.B!j)cWCDmiNe6p;",
    "*afiEln(m.unS-9Bpv.%fEB_4P&=ns04xCdkZ:3e08^b1K-SSR0I~*2LBQZY0ZcX01A)MP13(!i2L*tH24L4o4hsPY3-.e[93BEN7]P%kI7^d!GXVlnaF@[^",
    "X$B-q-cycG&-SWQ!r&$Vq!f~YhQLq(czUFR4S/KrVADzmBLP;jfXtK*Mgp)6KxHT#j0J!gg0fIJI17L?2;U?VuowVk7YRV(-4lEd7*c[7z+;fOOC.w~fXo9h",
    "HA)8/0iXu3/#&mK18=!DMJOD02H+b4vQRke4nQ!4grITw9e[~P$w1?VJOIoPQh~=^d-zd2r2~.[[~yH[N(Uu;2nW#Tlnze-Fc0DWEF7i+pdP=rSUFq,z&ip8",
    "pmNv/fN:3?VCAqB0P+s0!OUPQ0n[9egP6cr1HcTW2Qz=Y2SB4s4sQX74_pG[9OeT+9svm~Im[y2JO+YTbJz^*aSbG_/kOf:::Y@.&^p3QEIAUvp_-=@2qh*1",
    "M_UX~5MfLQlL0UYz^NQsE&[Ac0^77]d.9=429jVp7z@YI0yNNduo(b~1Sz2E-5GpqB,26Fz-ps2awdbVfb-^~.V?/(0T2oBup^(_VQxeEARUOFpcTW,NIR;o",
    "Kqvw#kau@m08s!m0PgS$0KOS%LEYdN0dNNrgS=~n0.bqE2YY~E1z-md4)*_a3PA#r9rgjB7r=CRJM05sE(CH&clZYYQ3K;V=9++Qwi3x8z+gTAP%+X$fxvtL",
    "5KJV41Au=75I9K(2LS*EVGfcG76K3qLp:xMJOp4FgX%~)cnH8T3]-SCFcN=n4XGgEU;l*?Ez&]4z)k?(cBF%afS;0dqDco00Z0bmoRSV30,z1yJt!PL1z-P%",
    "=./$03qUXhl#p:47Jy+6X&~ZoF96yT5.$e?VgaNzq/SmU!~._9N(UE!m.G=xk[6NgPz^BLBphY~z#4.~P&nKMz%qd9pmEp=fNTX6Ami]H0NNgDfydxG0fYt8",
    "1CYRY14tL82P1&/2LRkj4o3k158&]W9G(IY9)d+EIZOm#I]]))a+nD~eguS^.!_/K:Kn-G%it*h%s.jWmcUj4h.&94Gk~xIz=SP8X90KzK~9to)&md?!v!cD",
    "yas;A0jgLzxD7x$4FsTba2x/28%aRtU?=W*6Vk!Yz.L4bE+vDYfPe%j%S#7C0T:8io^X/e0#Fd(6)YVd1t25CdRRJK3jjt2?uTo37l4QYDS+xQG64@~Qvuar",
    "Yyuo1rUR;M/mbzdOb1zj=CcCHBoMm+W[o*V9VneK7ekdGJFEhLEd/?NcUT1gTm]sC;yw4gpcm,;,QX4gP#zKiyTC31uxz9Qd4OO7-D1O5?8mmF0m6@D;g5Yr",
    "0!bhp+yg)t1OiAq@y)i&3FLrxunquR9Z3N1-2Z#^DUt!,z&rtbKBR,cfcOHqnn(u&0r&-b@K*$(0uT+Mkt7=r1RxjyIzTuq2!Jz(l#p-(5&&faX&~V6BmmwF",
    "(m_#tOaZV4qyvP&m-+d1Ne2mlKnBo^k[5aIkPRSyARIOVKp4ZtNH_Z,z%YR7kZ^_40AmG^AmT6.0NxP?LB!xL0k]uRgNeXi128b82Ni(81[roX4l4nW4S^G[",
    "9A*PB7]hTOIJ?dcH3Zs7akveDVha;I.FFfm+6&1b$6z=CoFGy[kHB-RC/sNCAAs,!K+H)8M*-8#p_dj~mILq%zzrlE90VX70Rm7tm.Yf*3)GNuFcN=v3h5x@",
    "U;%^V7E*!Az)%77MkIrmfUE.E[$,2a0bmDkK$H$+0[L#uu@zqQ1^S])a!=&_48S=81dwxh8vt@+$w21tH~]Py(t*!lb?+uSr30S8?aG$LN(VoH00/O^ln#dh",
    "AQ7R8C:.68z##)cSUNle07Zc?pmewj0D/r8VCirc0UQzO!PH.c0t@M&gQ:t^1SoW+2UmdD2/L%bJ8zm"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 96 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block012
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block013
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%HX)S.29gFY;0RbQ#oC07J075[JI0XPI1oVJ+unGWQ18D&6U/-wiH4(wxz$?i1W+Vf-fLsEw,$w?^0JsHUe2=.B0e_mD",
    "(HtG,10WSc[anC(27oIDB!G9/4S,w#2:^bK8~~?bk?$dfH~~x_qyxXecmm)qNC$s@=CD$HkPZU==CqQJARGn*02l%:KsX!(fHeZrfN(en0BHy$0N_6=0N5F+",
    "0m0xS0i+z#1B1Xw13+aY2MK@f1?]A64if.^454C:94,QY7(+!MIBW#~HH3mdaM%ifV+]0w-qVp!+zlxJ!]96cuqV.1h[;F@AZ8:36M(z_kOWBwD*/E8fn1Od",
    "Rs$dmLtP*oyar$xgYrN)cnttC3N(OmFdG133CSSiU?f8HJQ4xNz-XegNTdUffan8IH%SK@0pJEOkdO]T1JDhD1tc7X1OOd;f/D;W2tYjm?nh^$5dd,tX&~gV",
    "B:;CN(m~2#P67B9Bm.SepaZ~jNe3%]PzS(yk[7,1&.[L!Bpkj1-2waLNI8rJ067HGkaJiJ0C=_KAm-EI0Q;8(LCxSb0qiZ(gPp)^1L$d@2R(r72Y^?*4u1jY",
    "5Mh:*9R:mbAwuyaIvfN*M_.mIbeIW%fdbT?/[a)k8WQP1(@kzC1PIcBrodhT5O1XeQ,H@:P~_Pos]ybGAG9J6nPFKYog5s90$:,yVmLdD1b]CGBye])3IJaM",
    "$pG#!6acgVk,?.yDgi(YBm/p;SOTCGM+bL+umvDMjt/VpfC=oY939:P02BkEI6KS(Kre,AaCevnfKU#k-O_q=0InA(0p8#n0Zaf/gTBBx0[OTQ2YrBW1:pBb",
    "4*vk;3m^_y90mj68G+#(JNy6uGJ)bia5xA6Xb$9X-BXLtzy=gm!C)c)fH+aXg1^,r01~7F2Y[;R(Aq_@4*=U+U;PwXCIVm$faM;=Tm-_603tv*xC%fw0.;f^",
    "uoVDl90/gyU=HLJBN73@z*qr]TBC!AfV2Z3a!3ac0eA+m9*@.v0]]%*Ngy0f20$4BVmLUg48S&r6o7G98USkvX#nFeH2~BG(ZR,GZULM&Bm.1V.O6U.NCzE&",
    "&.2npkPbTmzzpD$ARK,Jz!.=~KsgKtz%v7~fO0qwfO[ql0OYU[0Okfs0m)z=0q@&j1Czi;1F&qQ2P/S:2S9-H4p#w44gmO&9JT@W9fFY]IeZ16JB0c[a~KPN",
    "ath:t/5QE*/ocvf&0sSC:.f_XoWN/UfMlctIe@2-z^BYpcLCT3pnj4L]sYhtfYl=%3.uyH0s2TfI0(Q(3IvdJ=Dl)s5=]glU;:3[Cz3(Zz*qtRd8C7,fV:1S",
    "-7JEh0gwpLWFiow!BeA;92[)VAQpl#I6I62fG7g8aCaC4fK:rh!0s:!0Ja*)!Q5aI0dNTs1G&H[0/Rmk2XlZ@1u#KJ4(kB03*j7&9o@+86~h=AJFEi$Erjwo",
    "cbEnMQ3bSc;/TF2umPyx,e4I3P#Mv^y_&jB$O=x@dw??LU^:fF[vBktL1c~&]sG@$!GRnd[~$!gg#tJ[7!SZN1*C9rFc1K20tn#XU;Bk1HPOMqz(fJCMk9lQ",
    "fQ$nOK1T,y0U!n,?o^Y,0#FUW-T#+u1mGEh8aOyi3BWRgv~X~k6aZle$l&2]Dgf3Rk,=[YRsob9ql1RPumb:BM+XmpXa:Mhjt(CI=C^@$92[ah02o5eI5;aJ",
    "KrjY?aB)_+fM*Ew-Nq^u0MHa=!NuS,0gyHkgN(pz14ug~2N]6e25?f.4mSb74Z(Ph9Cibs8UsxnIQ$2IGK3m9arh5@X#li..ZvH/:Jv!d$lxFV]4,I(lE6j*",
    "*l8n!CxDOxaO+10Qvo-!A?eUGt?$A#z!=MMYz06cg,SR%*b6]B0u+F9Fc$!F25A81-4uL13(?71z,9sTYNLaifY._*rAP,g0k]WHl#mX01F#MN[5+wb2cR5)",
    "8bCSh55PHvG/Ov%5rB-g$pGkZB:=5xQUTFmQUVAlqywYCtON*lNe4=ScnCmTA[qVeOyg_993YfY7Xf[3J8S^VE&=V0cNhdfTL&ay;eGZzz8NUM++Y#@U;fq2",
    "xWFg=h-yR=bAV6+K$J!Y/K!DuAl8fy&H,Qw0.].&tOCFkhx#x(cm/:N3,n,j=C*Q752(QI-28kC7SX_oz%&6!Jfj1:fM?1!$VLZw0N4efERGKM0niG,DHt90",
    "1E3efGB[Wz2Y=XAgkX304_ee%2-lGVAOOSw(Sg8VLIH#;BLjfIhy!qXM+XCd7zQvkj1CI]Fbu)092?z[z#4$9FgQE_fG~z~aBz4DfMWm=-NdV60Kf*Qfx@S=",
    "0lYd.gN49U185K.2MvI%29Uo,4jTbr3;T5197Y1r7($U4ID7=*Gy,xsaX1VBV,F,;-&2#%)&c0;#b7c3h!GLNi=.0BXmle37l7CUfDlIqGXb~-KtzrXZUcY~",
    "gE1H!+y@7ygJL*1@zwUz59DBR=E(9+1W4fHU@SuN4,vu0z(N7w9wUR1fQSRYY)1zr0VoGx@:2xu0$:gy4ICVv1pplY:Nq(_3cxx9WN:oW765z#XyE0rE&%cp",
    "QNhe$Vgbw%BZHX0%mdh2M+Y?4s0YwMjt*,9fDeIa9318YKpjHmI62%0KsyD(aC6uX0E[PX-OFoV0TLFd0nlJ00tf@B1ERo61Q-[.2T6dS2w(w75R(C5!z9Wg",
    "@:d7tK_]GPYytokg(5IJ@yhnh4Fphjun2%#87RQ*U/jeZIMG4ez$5[!DkB58fKURc14ajN0H6gho]SFT0YD0%br:Da0:BkO3NSmI1%N99L^_JV3xHh$D4@1J",
    "7yz&w5rN%cFaby]qJzA?XaeYUMhAC*&-/m9iVpVxzzQMa7#,#TfE0rPFgxr6Kq&)iV0YLD08j%^!0)gR0I~~6f#2XB0i,Pv1AxFl11K(^2LXVD1~8?Z4hI1c",
    "4Pcs#91a378bU/FI4lH!GXcsla99aIZ3kpv-P4Xw!W1aL!eA!/loe5dguqY%C[Tg$3xKEtpgKke7XerX-j)YlJ@4[^0A&~)Yz4p/h0,uM7z/.k1^(o]Fc.)A",
    "5,7mp-4uKgDiMLiz+;fWEu#a9fY1XNh(,q$0k8(3K8y_818=w0?%xvp2LKv?nlL!r4uCd:.X~~w9sq9#sKDc_JpkAe(SgU]egTjSBLk1XfCKnlMh7E+7zcoB",
    "j1ETuKn[Hg7#x,Yz#qfiFgZ*F05_ASU~,rWfPV=Uz~yii0P+:6fy,bl0qiT01DC*D1E5;Z2Qh%e2Y^yy4rc+F4!~B99Nq&?9K#V9IlKn^I^b4(bC;c*bps=D",
    "/dd1t=B@%-&)[1*EC[Xopuk1~PzED^Lx7Y7aMec#lL0?o;0@N/kMTd?!4w@f0pJ$GdN4a&1OP06L]N6v2mnzG/)mo-5dgRZQ9-^@Bmry[BLlX-NCLPVMF(+!",
    "m.14JiVoiZKnlTp6dlF?pcO&^C@9V,Kq&;yV0SnL08s&ipzg2:0I&$Cf!yF10dxuxgS)?m0)Qx=2X%mC1t2Cy4)XxW3IVK&9p(X[7eJvHJKO@cEP]e4cbEqN",
    "Py%FN=30Plv:K;O,(Vg9bO([vzra2LFlHiye_Di3AO%JT0^5XAVS0)V1@B=q00kHv90Xt*0ZK49SP1^&4x~@Uuo8f25vZWxU;u;E6H$S^z)k@AccO!YfS:~q",
    "B_NAc0Z0b$u!-?B0.aC;6&M?Y1%McUdMG$,3qUmm1W.6-7XWJw2*Ba+FaXd2kwL?=VgZ~eBLj%Q$OAYfMF$mtpa!t+j1DUSPz^6O6dYay-2A:sC?).ZKrn]F",
    "P-r.JfNBoJz~gWn0KfsLfyZDx0k8*/gO9*?12APG2Oog?2f)ci4nqL^4ngvY9F77o9K+/lIV/Q#KL@$Ca(D=VaRJm^.uDWg]sZX1%HS#h)GX0KmB3g5-2=&^",
    "FMzxQkS^6DV*!8%Kx&K*&I2$G0Oc4QtOlST0va$mcn$zM12kZBFdYDY1.1hX-5[8RD3O8Az(4]#MI!?BfQSSjd[1UB0VoK,I3f?,0Xm^F6dllvz!$/eC@7vM",
    "z$pW2P.FTj08s,JpzUx70J0G1LEB&u0b~&ogSNmT0;16F2XBBx1u)e@4%+~j3V~pX9mWAL6+=K_JA49wEde;xcNhf#PzU5t;r-i#z6Qvk+~5[fbR*G0y1*@0",
    "pj=H=bAVt1pp8Wb;*PCBz;@N:,T^Nrf.Y7/%mY9b0xBpwm.GTq2-=+Aa1H/j2#BEX-2i+09+5%bz&ZhJ9,=Q3fP4breMJX,000KCN]SBu0ssv[wG.o%1V9,9",
    ":L=r22*5Ugq):1e5rAwAsG#7mB:/zx5kbJ.OaZ(vB7/j#oC9DnMF$6fKnCEOhz/70pbdeT6dWD[KpBI=C?&2d05bs!P-j?lfMo:~py99.0MZSpLBrrK0gNY6",
    "gNVRj185?62N8h82C!O14krPS4M84;999EB8NitoIIISsH3Fh2ad,]DYz8z;.1icm,T[Q!#$Y,CxF!)nj/**S5E~+c9f0%$FjhqeKLPj#fV@$hh5[T&LD3W(",
    "90Xt,1TrW&SP1^/0u)ekuoD1z1c-#I-3xq0Dv;3Sz*GVFQzC.vfUpDTI7J670dNPvvWgB]0_u]i,4q.Y24EjTA_BeW4M04Cq):A:8,R8S$e[x%I]=Mr(Lv5&",
    "cmeb#qJy2lfCO+)MF%~A5C^aqAP^EAH3NC=9mtA76=Wn$J4?w.E(Tg4c9-WzQvyU#;QjQxs2u2k+TafWTrAN6wZI^)&@$wyZ,77oKsZDP*8q;OKqiU~z5yT#",
    "17Q#yd-(w/gu)-=@yqtj4n#n9FbV)r6NrHBU/-wWJ[n,jz$?hoR,yyBfLsEo0!0UN0Kf$RR)[Mk0e_mk-Se3x10WT]njky827oDrbU/4@4S,t=D4@2!900Bd",
    "kpbS^Iss=rq659abON^gL.f6,@ys[eiVph#01aSF5FP#i02zZZC@DTBfHVN2KyVlc0Bj3]fZ#9=0K?_N0l;rS0kkVo1A)Lw16XJx2L*tX22cz^4i5o14PkJI",
    "93BFI83Dl*I9vrlF=$0uaF@~!XbiMK-cylJ)*J^c!(c4]yabU!hrnC[Kvtpy4_iP@px]IYBLRp8LGXwUP6Hqef^(E-oCbgz209/(SPeih29!W;up5A3AE.!h",
    "U?oEO1W[f8z-pquR,yxqfb0V(&O[;r0q6!G)[$)_1Mm!Btq:e[1OOa?!XP-e2!KBaR6ue#5&(Guh=j*!CII3CkpaozPyxU!A@J4ar~[mmL.cE/U.VM$iVjx+",
    "-0~Zp5FEY&ARIw[C?:8fz&!!NKyx;=fN~6EfaY),0N=tLLCs(]0n7*ygPg#01LzSV2RnfD2oSeKCxcZ"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 104 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block013
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block014
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%HiI3Dib&GIJfxQqMJOQ8/0m2^Vcmsec2vk6JFb4oo8z@M7-0?$)1rY(,z#sv5eWC,jfItGUD;^rv0Eh)3;1&E60T2q]",
    "?$-Dl0zehO=)$d81i&hXgg^!K3IJUN/z#6-6ac6Z(E-3GDgjg%q64@VSOT~UL.ezzxCLNohz]ofa0-P75FOS502G0RAUmuBKrDd*KzCRM0AB@afbQ=O0J-;j",
    "0p4I60YDd#1H8aE0.cmd2YY~Y1.*%C4)*_)3ZXQJ9rgk66aeWEJM07CHUv?2clZE6X99FU=9+SC)((h(z+fW)h$E2!fxt!q2rME41AvqRAbms!3jr@&U]Ht,",
    "76M/l0cj8%JOuz61S%jnm.m8P1N1-_FcpAg3W$K/-41*aA[t.;z*+%_6e0tLfVcxNVMGTF0e_V^?o9,_0_u/WSr8mP20$7DiXb;g48Sr0L=-qU8h~jID1hQ]",
    "HvrHNkpacvZ~;FbA@I%S/mSt5L.bpw*apx$hz:Ua&.sGX3:.a;z#9Y6AUNy;KtF&/Kymm80DlN%faGuy0PqAz!N_kw0pKqX1ChW;1K/N[2Pc4@2cRuP4pRY0",
    "4_gk=9IgV-AHf^EIcx:MJ%+*.a=Y(2cmu:h._ew6@z1]/%,_Tu&.#,mn!s)W$QGglH,P8?K#oKQcLC=JZ)PA6hY/~GK=1(x0e_[mQXo4l13)VQWH5Gk27plx",
    "/z#3,4gjnO5W(7D9sxuiA@KF)JOaosL.ehtfCT??h7Q*N5DQ@=5FM=oAQV8s7&~kNfGC3?Kz6tUfK~*wVD0b-0IUs&0oz~[0c-czgSfyb0@Z=Y2XBB:1whh6",
    "4&wl=3m[Ix9nJx87egrwJDdXGDuAjWcUT4hRSd*1;ywAiz5=t/,QXGkcrsAIyTCR9zzZS+d4O-NkhMbx?8nxlU:t_J;g8Kn!mSJ)+ylTBgYqCd@y7Pg38XN0",
    "umAvL8-D=.,~j-E1CasWz(xV2VWES7fQ$n[=Iway0VoC@Jctel0#FU$H4GdU1mGA0A^N-]3II2NR4]OO6o70B$Y9][DgeqF(80oBSOKIVq637$v-z.kLkA6j",
    "a0XDyh7KD6=C;A.5F9oFAQ(VN7&wdufHHx~FmU([fM5+YVB&BY0K?/q!Np)T0i,8TgNndz17K942N!@g2H,.O4le/73@+=f9Bu/!8Nta6INS%IHUxSYao7*Q",
    "b[P]L.S,Bb=&!m:$KWCW#4QlPk,$g+fLS4fC4iU%08K*&O94O!VQ@]HrUH,-!C;#:Oa*[(g9-cqxC@8P3;wje=E8Dd3Fu(u-4%R6D?S79z,j?DU!jAUfZzl8",
    "sY3=f0ni6.Bp;uP!6U/f3;1l&fE2;;7&^Nh04ao0Fm@l2fK~,$VC/940HhTt!P(#q0caYKgR]UK0/Quz2Wfyf1.)Nt4%YyH3!s]Y9i]-Q7J?j@J6r+)FM@fd",
    "cDMvURtqFB;XU:^s2pfO+Taraa4_H9x4.X;m?z@=Z,7t&fICA6,vFoufbfP6#sN;Yfej2Di~[?k1R5ASI0e8i1B5Vla0~!d0jPlP-28j.4p70_z%&6sLm[8=",
    "fNTPoDMJT$0N4fK[i2hg0niFzfean)1E3c[au@;z2f!@Z1Tc5F4_f0=s9?7~007hp(81qe0s)L3A%nlbj00d@LI(kW7zQxph7SJ#Pz@,^3:*#upc@E(7&sgR",
    "z%T:iFmPB20AvCbVBoM60K?$6fx/)Z0gOCQgM+^S0_xE12Md6#27t]%4if/r3-=[M95w:r8bB!wIBW&rGy$;0aQF-BXavMC-xHKi(j90(#9%W3lpzqoioj^C",
    "AXOm)6M)zQz(PX=F9E-;z=ml=W&=xN1HA^w%m,i;fKnJZxDP,!36vmla326,1PEZ[-2-3_36R0Zz(fJmVIc#MfRF:w+d:B+0Wb$_bcPN[0)P*IAqX6v1t1=T",
    "5)e5&3jjWcWFT?w7XW+:/s=LgFaYKmP/U)_W&y,Fp=Wye)C15KLI*Q^xCh^3AP]E(9,_hi9r%KA6oAPLI~)OEDhE-!b~pmST;::T:~IDEx)kVO+29QTU?7sG",
    "vcMVv*cu?&XMi]YKy*U~(*SS.0Dy)LrU38=fF%qaOacHE23in1m-?v80i,Z;a0q_~8puHH-1U412oS-Az$5]9cA*2dfKUSHra_j80H6f[=[euE0Z.A+fe0PO",
    "0,zPb0vJ1d1-8nQq%e0F3xHAr2te*^7yzgr(1G0GG68TZA%nTVWCG^kLI,z%*aaY~h7RihzzX2l2p#4DfE7Yr7(2WJKraG%Fn72IfKdTtK.]u50IV12f!?RB",
    "0iZol1HQlj14vXM2YrA92GCVQ4g&!Y4Z$*m9sU478Gz9YI2-6kF=wqwa2N=IX#m79-II.@z!=k&!C)u/ygHD9gTPV&2u:jb2Y]#pkhMYw69HHTA/HEpE&^XD",
    "!Wjr0Tm[=w1%ePb*bBfm3zQ&m=E8DM4/6z4-4%QjBv66Fz,R%GOQ8dZfY1X7#6kxX0k]T0l!Oi^18=!C2;!ik2S6AC-t)8z4!^:mR3LGf9)Ms82tea,J?.JT",
    "kb%bFKmqg&Ap;%Uhy&nULI)v$AO_!TgbqUiU/LuX2po.A-2%L%5IHOafIR_r5OR150Cf+9K-,Zi0Q3vUfy&=60mu@j1D3#G1Arl+2QPrg2cS.v5Mu$TqbQ-v",
    "7/uw60!auQ3-]qDg2E6x7y[g93e+HWa0P%[4[=K@-0yq/Fi;Tmz!(8Y6Cs1LfHVS,T0#eB0B]9RXoL:S0PqXJ=dzEB0pJxwf)G1Q1HdbV1R!:p2!LD(2te&H",
    "5dgXf5P]lYBmqz+p#!zRNCLQNLI,VtpaoDKgbvpLKnlUk2pzrwfEU0q5IbxFfGmfaAa=uA09pZbK.)4g0JI$lf!yF10az#y1G&I30/O_u2XlaA1z;~-4(kBW",
    "3P7HO9o7M$7lLUBJG/vcD~19PcbEqNS@l*%;/TL4xCSUd,e4X8U?:u&zQ8?KXcVCXdw:K3a9KhJ[v3;Ap!9;e]s15hg3SmW3.O]q2MP!]@yGVn3A7,0a1#J+",
    "21r2Q-3fdx8@.Ekz)%64L;Hu$fTRORJ3.Es0Z.0-#)1wH0.aCC%;KPG1%Mj;S[au~3xF^!?bl~k7l3OFNI:CmF#ygDkb%SCWC4Hxp#z7&%mY9YK;f0ls0JX&",
    "gbpJCU/5&:1RPca02#y02so;.Kr#e!AaPg=fMfw/AmcC]0KgVVfyQ7x0h^fYgO0#@1DIo/2OWTb2S8:)4m$x558/Xs9EJiw9D@9kIUEF@I0o@va##ugc;V./",
    ".ggTg::B7G%3v%2?c^2vl)zj8kZB,-Er7rSFl^8xTLG8]vSc6,fMFGa%:*1k0U#7Z!Vo(A0:CPQBp[Me1prh5s6gy63jm,E5P]g:7y&:Hp#!nNGy.pvLI,1j",
    "Xazt[gbvF9-0qy62pygPz!kxb5IZ~pz$yVUAa,~I08t1uAnh-+0Hzgaf!W];0dxS61GK-*0?lYg2Wx-x1:gcg4%YyX3qYoX9ku~56apaxJ6r-QE[t&fcK8KA",
    "TL82m;eGeKunNdP++Y:_KnM@lxWF(0kYgZ&ae!O[P!&Q4/K#nBAee*:)&Zajz!3,;tOGz4g[x-MSO&l=2t*)vFb-rU6v!a&-2i+48Bl=Uz&rs^N+5&1fP4bT",
    "OhN~F000JH/z.RW01yn_wFn*d06,Z4=(4Tp0KheZq#$;L5&&rcs371lCIG=0P/UZ-OaY)3po4.IpaT#[K;ehXNCr?Cf(]D,kPYF21RNd$fEmJR2sk@i05Sy1",
    "5OA0a0AvibAmMNq0LB^ALBn7#0gxcjgNDFh10YeL2M:VA20%hV4j%!S3@#L;97Y3B8v&IBIGhH+F$8i5aaaxjYXTGy--.Zm,V:,G#$Y/Dm/91vjKFvSKysi1",
    "8G!r)fU,dcKLPj#!Rmkxb?-&]L+Jn.[~,j/14-,uI0/9_4)g$Wa1(%g07xL=U=8Fi6p%s5z*Yh5cc255fVcyQ[#/XN0f+~HCLj/3fe!-x1RQXGAQgkf2s,/$",
    "Kq~.1Aa&RR09?qzAnY&&0I(aVLD*mm0emKqgRsCB0)T#;2V-OR1wgYw4#xms3jiL39hLyl6a!=hJ1hafDFlKDc31-^RR:fc;Jx&[xD%)#+29WVOdildv%n$&",
    "-8mc5X=Eci0DVCR(*TeKfu4d6t?qI#f$-.#TmoPe1[,H6*aW~Y2&52punK=%7?ooa-1vM0B+x.Iz%BuNVW5MzfLsFjeL)9t0JsG_dV&t)0gwt^=dO:t10WPZ",
    "q6j-j2EZ;c#1MB@4S,z?C;M^e8~~~WP(j?bIst4pAcMTXcml9RK;iw&@yu4^f)4Wl01SZW1Rd=GAQ]4u2s[WmfHMNJ5O:%BfMy6JAn))20NfPFLBL/n0h_5T",
    "gMh$H15gAY2LXVX1~8yO4hsP^48h8P91a4I8v*GAI6MVFHGtv:aCi#9Yy/b#-V:2e)Ey[Q!eA_]pahUXg_[0[FbW[p4S:J]us/Zu9^4dCLAHPnJ@9ff1Kj[^",
    "j0T@?fFcMuI1PX;38VmVa2tSb8E63FU?)QGEYJbPz-pqGY#-,Rfb-[+(;ACq0q@Q(-(!h_0ss%7B:)@51VA3bngBTL2*5srgaC2)699Awhydg-Cjj&tkO9eH",
    "Q~~4%AOn%WumhMuKnEv)Xb13V9uQLj3c?q79H4x$6$1;bI=^#OEr8+(b/U$xUk8*B:+l4Cq6kPJ*Wd~OTqh7gu)r1p*fAi3VSp;G-3q)[!vJ6fK/6VNjsU.5",
    "LoEayECHYu2hspLI0HZ_4#W@4=CSfe5(psd-0?$)8&E-nz#su&5_.:#fItG+/^Bf(0Eh+PV1f;M0T2sd/:Q$30$:ya3J5z)1i&l;!~k~K3IJ3Os37fd6acUW",
    "kU[sEDgi(qpaZwSSOUmeK;iMsxCP*Tf)3*VfC@+O03F5w02f2W2s;_efGGiT5O+8R0AB@KAnvdY0H6ZsLET?*0Ynp!gS)?u0[LQ%2X_yU1t7pc4(^Z)3V@st",
    "9qs^_7/UdAJKO*OG6uo[censRYY(IV=2~*;#05wo,]1oPh!~IozQ70pU-v.l0f3YPfEz&v2LUh!0la@;4g!D-0p$Q390dRy1wsHgSPFnN3,kbR=D+e.9Ebqm",
    "U=ZXHAkYEAz*+&QPap$;fV/_3PCy3:0e_XuynqfD10W5c[2ZX;24EOL!T:mY4FEC&L-!IZ8vtMf$N/InH~[iZ&%woDasi^@AOnfO:-ph8KL-0p-06%rfDSJK",
    "-0/Jz032/u03SdJ065$PfI0v/0CCs^fOP-/0ORlx0O$b7!N@1H0qiKx1CYQ=1IPp*2PJ?02cVcg80U2"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 112 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block014
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block015
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005D=;XiL3rRt%%=]!qEU6+yLMe1cCrMxB=?Z4b%X2umk]K6vzPUU.m,a0T4mgz!U*YFrb64fGh&/k3a[u09XY-#DEUJ0I&-z",
    "1q2.20iYFuasWFV0]^)qWDs?Z2LM^IC;M:x4gj@RkOA3X9sz7NAcL~NJOaoJKnG[lfCXS!f)2^75DH*o03D@QKox.h2s/CifGYul0Cu.pfL8^eAnh-,0Hy=U",
    "0oz~[0azap1GT??0;..+2W=~.1t9f64&MN.3c*r.9lil=76XL.JB$M0E(JOOcNhjhQ4Lf8;r-o%xDrSJ+~67ja5PW:y1+OA*nXe[cYtsLP&Ysa:j3BlVYq+_",
    ".?j+OLQMc2%md&Rg3.sxm-eAX2SfmOZ~%a4703YZU-+T%6c7R5zy.,VJfH).fD8jTH9!Y]05Apsl7J5X0$:dx*!&z01mGIO5&$;13P3T1Bk*uo6o79G$N/DQ",
    "D*(t0&-h~VSOJItAOnNIxC0OvKnDqccn07&ehwD@01bi2]2VR/KpR8+@&96?fHVY/0C3n0fNBC%-NmbE0Nxho!Ng!T0gyCLgNeXy18@GV2NQtg1@0+j4le/N",
    "3;Tx399]#!83F^SILrsYIRwG=akvNocL:w).FF9[.?=OK$6zA:/p^3Vkibj.kPV,MA%L6%V2(crO94-?S#_,_d4T[^l:i+m0N=q;x&S)N0l+GQ?Z.3Z1OQ$H",
    "r~vD52:[ql5CPX.5&;J]AOo(zC.3TtKL/lcPzB)kfDXF/unXbF03C(?fEU8406Po-04W1H0CpGyfL0770PJuE0KOk+0oh--0YEcQ1G2yz0:DY22W5af1(3%,",
    "4#xm?3c)~t9i9OI7QuA=J3Im)Dun@7c9-Y_Uk3C5;Jx-^tODo&+F%j=SR4/mwZJF//nWtPYk*J!-Auby+W=EqVK]&ez5!qh0gV71d--JUfeHXS@yzzd1f&3V",
    "Fbn[!0q6kkU:N^Q5)c90z%~I[HlPE!fM?2nCqM?v0N=1x(0~r:0niFSNdO(*1Hcr3QUE)/2f#0abMSYV003hTXaMgp007nlkHOyH1OcoyAOpR;3.GEZKL:q)",
    "AO=hXfDZcrPz(T!]2T=Xz#9St06Y8uz%:Ax=NhT=fNBh5-NWl+0K?+,!NFiD0kk4dgMz;T18[NJ2M2(#2B1;v4i5ov3.08k94,Rj8UQr:I7^irG/%B+aM%oh",
    "Xai&L-jkHiz!fLp#9%Z4xIB,6hrnzBNHCv+6M*0YpbI^,CjrO;0rY$hRs*0709gDSya#^80Fn4Om/Az93xnWsFc1KJ1P9:bU;KqYDi49jz(xVoVIKpIfS3cw",
    "1V0BK0XPQ$JRT575d6b;03C35-1$4)@&Ur0z%7Si=O790fL-qj0P8RV0IUIM!Peji0Zcg$1FgUk0)QAG2VH.91.;0D4!ZzQ3V=z~9ex0y6vA,-I_8C_F9w.T",
    "b=&3nRRZJy:=WrZybh/U*x(HSTn?9yvA[MukV7B;Wq:#W0LVWF#]hT*fFOVlmH@Yy13dg4ECK)&0QvwscmzNx4O8%T=Cblk0:_XDU/jefIZwgbz$O7)2OtBq",
    "fJ@3I:pur-0H@5JGJX!%0Z.CTO#mIP0:Bo5Y4^&Q1%NMv.M4La3-.dThyd-I7yzIE&%xYaG68rjpM$u,XadlCKL:Mw*aaY[eh%jVzzX5Q]2kT,pcR5p@&clv",
    "fG:tA=OO9z09+0O-O]UG0Nxab!QNm10hkw0gS=~3128!s2YY_729T#e4*LKY4S/eC9rge~7(wj(JNy8kG6a$Ma2N=IVFYvV-4l+@!V72Mz~CqVj0TUvfxuJ&",
    "7#AOd1%RvrFhM?D4*@5Xf!KTw9s.w^01*5fOa.T;0Ll0[xC]U=3nSoga2SAT8z-cwU?4*3GmnA8z,R%iM-[,+fY.]@?F9X-0l)?ZEPM@p1CR];Q1~292S6FZ",
    "q3_4Y4*)X(li+b!9]?wq2f*VnAOPS94_r#DLILa#p977+kORmgJ@j9uC.l,z9uPkP@~Ow79k@I[7K7-cI--S^F9!+ub(jHwQ42Hh:o5a/z7NOX);f$#SQF2^",
    "tiTWfzz[q.U4S40&^*Iaw*W]5VT?tbb?xFXKp6lX[~g4~f@eBl*aE-R0rUWMFa:~K9B1I]U.;4FE)T)jz#0KmdY?,?fHVS#x.3bF0B]B11b[050N=IsIQ$)!",
    "0ss]OiTFDl1OO.6gYb4(2mo9RXW-Dc5dfkA55d[BBmsCfAA@]OOah2WKL/=mpal;Meh$+BKnnpH]2i@Vpcer+@&ZzzfGLE5=OIb*08^5m0PU~~0Js3C!Q5aN",
    "0Z0r@gSWsi0:C&Q2XTO81yCnH4&wmO3V?nL9nJx-7Xk46JFEj:D_n*^cUT8NRR.&R;(h!)wiHLe,C!O7kQGnCyubhfFn*r]d4L21P;0^e[v3;A-ih~J;f=@i",
    "02uro:-Qlng(:hm*a1K?12gb.FcN=b59h$(-0OTF0nfqTz)%6OQ6B;/fTROB)IJ9T0aylr-Cv1X0:BI)H254A1)v#%=$fi23&1c0!]Bh37yxAiN5J7QF#x~]",
    "kAcGAW&wm59^MNK&-wvMJ@iqgum%7Vd/4K0a18)P@#8$9AR54Q/s27Qz%d5F-Bhz(0AK/RpyKcz0LB=ILB,%c0o*l=gN(pH1L!Xv2N]5b2VlrO5IX=FqtMJA",
    "2y_4u!]GQFtN@3lh57J0SOGvU0(0.n=B=HS4kzI1U.Uxc5RbvuzzzX;2A@khfFJ@sS3d@;06+ymZhj880FVm,-P=SO0YDeS8TdNf0)Q.7lkj!e1%O/%C*bSw",
    "3jnMN&%xK/7y(o&AA@*KGy-%0KL/reXax[~fDXd^-0vGv@#Ku2z!w6]@&W:%z$pY7-C5I80ACEV!0d1c0H[0Q!P#IC0b~~s1GB&+0,$~$2WNmp1)xzs4$_ab",
    "3jij59i].56u^uaJ6r-QDS%n]cDMyVQwuZT;QjZ!xDUtR+u#/fOe@z9w!kg]fOQ[OZ,8I^=Ekt_-]eD7!K!/;#sQ!Uz%cwBoC9DLh2ii!I0pbL4wK+@unquO",
    "6bHcWU:*RhHjjbbz&,&-Iv)eOfP4bjAwLIq00-&Uo@r4X01yp-Aov~T0ALuxf$%%r0Khhc6X18)0)T4@C&2IU1?~tYkAdG]P641Ip96rvpaTFHJ@iASPzFF-",
    "dJYExpbP/v@#6%bfEa/N/r_wDfHH-^-BZ(A0B8eapy4nV0NxtsLBe1#0iZn3gN49i16WF)2Md7A2Joak4jTcW3-^kt96keJ8?WygIE)71GKI.LaX1b=Zv:Oj",
    "-&2=R#tsLd#b7,Em/VuGi=.sTs4pIa8GwKT-PX5OGXV$(%$Ob!azOAxi1,^60H75CQTRHX0YE4M)8KV=0]~kHXTa*P1?~7SPr/n,4gp*c9^Nqw90KrvJ@lKV",
    "Kn3v8d/9e!fD3?(@#I]dAQS@v@&VGHfGz;d=O9V%0AB!O!0WID0J0b7!Pj640b~kKgRj6C0;-cT2VsCL1yHL#4!-0s3V[N*9gYCd6#~%sI_8E9D+jUgb~poo",
    "TMOgh:~IHwun*@J*x(QVP%%$^vcMn#*aV,0XMjioz&_0*%K(T401kc*rU5Vu!r1s7OafpPgfZ^tm.0eW3q#-[a0,B55GTOx-1&R-DNljgz$?hwIUfVIfM5c?",
    "ojwO[0Kf%6ihK?/0gws,Jop]P13(mldGI=o27oGogWz[.4ggjMC&2D,8~~sZ4_slaJONY^o[br-cmkMyJ@mJx00uyydJgjd01e=?@#NH/KpR2O=H?Z9fHwf)",
    "(08~10B-SGpzm,30Nfpif!^-R0h^L*gTKHG0_x=J2Y,MZ27ur@4g&#54T02p91a4I8bU.$I2-8)G6jj~a99ffX$7Ou-II~e#ttW,!Qd^dtRGK7guq^]2o4?D",
    "34p[]K$txT8v&RG091MoHUmHm!1(kWd.LKxhdJOl@znOw4kN&DFdP739p[_J-5z[$IL[sZz.2;Ob)Ex;fcOJwbvy;b0r&.WWF8PNFzn(I@#DV?fEIyZ=H(6T",
    "Kr8[~-B[0wfL#aU!0NC90JI9nfz=CJ0YC@k1FFCb0/PRL2Uma[1%Spr4zmC@3qdq^9cBQ46aifLI;Mq8D+QtOb+[gRQU@Du:u:~sz8A-9*I)@&WG0V+uD_)n",
    "$Z8)0Uw^wEP=X-qzW[tb0L*+2egMD.0,X3A3.01OhpF&8I0Jw$12f/uFb4o%9-cw_U/IMKN1*Tc5CEtj4_sX/A?~tNp98bNNCMCUJ@luhm.4b/d/Ae5FbiPx",
    "@#LJJfE2*U=H.QbKqv!/-C8qLfKmcOpzUx90J0sYf!g2~0azqYgSWsg0@bO+2W?001:g[q4&MOC3Sdfn9mWBW7Q=)^JB$NhE[Z@icQ?+CRt%%i;r-tOr~oIx",
    ",C!O7Oev2+y1+aE@,P)4cYu5X-PpKR?8g420aSVp.?T]4!Ep2)%m82-2Px.~*Z]yY0+Y~pZ~_mA7l)wl-06HF77sz+zzzY7IG%&QfSdzJB^QfL0Z.0-c6ts2",
    "0,y~5i0~W?1%Met[RF(t3qUghW595D7l2@3C!pZ4FaX2=PXWSUVgalzo&$uy$OAxLJO:Mapazi1cn%u=U.?R&=EkS+-2Hx/-5dv1Ks5ldz-O5u0AvTlfZ_i+",
    "0MreK0mWcE0h9,igbKiXXuFIDOdF6o5L[Y7rvM,YVKRCSMgTwygV6LHoB*H]f;=DFSOGvN34@pea038c4Clb/-06GqE6+jIzzhLkMV^wzfE)t&(LD!Q06+z:",
    "WPA:.0FVnHocJAP0RR*M-qW=#0)Q,m!]Bwe1prn6$H41w3IM1GPl4B976EW1p98PJFanS/J@lcbU.KeBd/9;/&.h~c@#K7,z!!kb/sOGnfG,1C-C1)^fK~&-",
    "pzLr50JI,RLD/9B0Z1*+gR#IM0:FKq2W5an1=N]#4$A.L3n18h9i]-w7DBxAJ3InlE(clYc9-bKQVSE%;Jx:_ycy=9+TaxcU=K2SwZJX[@+lP^ZGc.;FpoV4",
    "+W?1;p:BE(z5$R6LtOM7i~_GQ1sUi&7zV&C1f$S*Fb#lM5l5iz-2i+E3C_?;z&ZhBWS)b$fOrDn5.LfZ000J]I(iQ4000c(aPS=G03aK~$:/,00KhQ/L(q4)",
    "0f24+hk)-J1pvkyj])A[3IVV-o[b%;90MQ&JqLe)Kn5TYcn$*rpbcT9=EisLKpVlN-5ZBg05gYaz-IX#fMEi^fZ%Wz0Ll~R0m0xd0e_%t1B1X^0^-B52Md72",
    "2Eh0[4if:G4FJq^95w;$8iU~MIBW):GyqB9aQF;tV+$j&-qV,Q(jSLl#Navrm=AIK3BY&("
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 120 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block015
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block016
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%H2*wCJ.%F/$!x-1(i~wL21i^P!7y$q&1-fyFFaiKp80Vns,~^A(B2PiozzP9-CLV*SfD]6NH$Deb05AoB0D2Cu0B]Sz",
    "4D/mV0N=n?A;P~10strlGthN,1OQkLC!p&v2mrnm4_sQT6ahp7o[bExC.3TrJ@lQXPzBHhdJek)unU2*@#JitfEGY#/sNrX04xUq-C1)^fK:uxpzJUP0JaOq",
    "LD%370aP$ggRsCJ0-oBj2VsCb1=Ndn4#xm?3*hQ]9gYD26+q1NI~)QaDF:nGc6bDUT:]h4;63&]z6^G_+29iZXem!Yw7=6.$St0OX=FD$u#!Co*8r#m0IGTp",
    "t?sfgz%/w7Tms,10qN*F*aiS81!K?5=C*Q31!th[-2Hq54i7/wz%&7T3Lb-FfN%n?9X$te0N=1x#CQ(p0niGeB/jB51K.@@!QeZr2f!;aL%;=f003;c2Y~MI",
    "0RYY(4*_j@1@6]U9s^6.3.FqQJO@J#C.Xw4cn.dfPz)gg=E!I5-2J:[-5+O905F1az.2lpfMf.!fZ#9[0M,u20l;rZ0lWrJgMq+S12^;K2Lph#1^UH?4i5o%",
    "4WY1h93BGj83HWqI6MX*F?9R:aJUS:X9*Lq-cyxN%o7J,!(cT4oDB_ahQMwCP*WX)5rE@a-4wP~BLUC[7s;zEY/Ggz//2,@0ALmX0q8n:0Kg~!bHH=;0svnP",
    "2cYTj1OT)b4*_HR2mxq4o[a~s6av5^JqJ?OFa:ZedJd,mU.$zG?c@^Jz!!kf/sK(bz$%2P&~.nL096J9pz81h0I(EiLDpah0c-,+gRH.30:~Sl2U&n51%P=z",
    "4z~bE3jwft9d,b)6+le%I=^$ZDh8S8b=&3nS@,4k:+lAEt@mlh*We5QNDhxdufQAu=G@o*VSqRS5V$,CzW]gzK+.]+jsWlrK+N.V90DL02VvklI0OJF0[t&z",
    "un7QN9EX7HU/jeLCJ#Z[z$O8BZk@^QfKURU9z6$V0H@5pmUs=+0Z.F!?za:~0:Bi55#T#q1-8tYL%;:p3-.pZ2cYe+833*XPXXKDG66?x9)q?PYy!]$JO?/r",
    "*aZ,%cn-$LzzcxN=Eyhhz!gGV-5(cHfGdS5z-]:&fK:)VfbOsl0N4(v0o~vL0f,Jy1G~Ti16UxQ2YG,924EFD4)XvY4FD2&9qs=;8bJ8)JL~^!F?19Dch~]I",
    "Y!9/r=9+cw&/SXB,]1)VoCMDSfxuJ&U=RSj0f4Xru*5qD3jtsTVCHrX76R_M0qE/-JO$tyfbrNkcnm,:17omoFd2Ys1qWc?-4_cv368.Sz,j=oX[KUxfZPKh",
    "&?iYV0mug6m:duvz_!Qt=EmYzKo?39-5uvofGmSaz-xIEfLsjYpy_[d0Imh+0n_gw0YDp%gQvg.0+/D52UCC$1z;&y4x.1l3t[%L9ZmpX7J%IJI--S^EC3.s",
    "byxv@Tnz)j:aYWVt?_u[)!+yKNE;qqtiTWfs8yZ/SAZY@fO^a$w*W]5V3:LiZUCSQ02K5c+yOuphT,5kxB^c[3B%BJ=CE/_8s~uPU.;4X3lBlpz#0K;Z/M6M",
    "fHVU5syqi=0B]AM.aiFh0PqSyjPM.X0pJ$[QQ$ia1OP4v.G?+_2!K)w/YZ?R5&).T4;)/ABmsB?9s]$$Oag!~JO?cfparm.cn-41Knj6;=ExWBz!d?4-5$qL",
    "fG:ryuy(iwfLIU1fbB2~0IU+]0oz~~0eBV.1Gd020.b(D2XBC61-9Z(4&MOS3m~R/9mWB$7QkHaJB$N:D_hnqcQ?+;UjQS(;r-x)vH&N5,C!R8tP0NoyTAYe",
    "IBA[OcYp)~fRZ~0;*I=6!9aEn.?V7Z!yxP(+yI~$hB4SX*a1K;2xG8!umgZ%21j7-U.d%pCyv42z)_IYbsYnMfG7hXUpohX0bmAT26hey0;,X$H0&G:1-7]p",
    "S.pBv3&1snv#=Yj7/T~@$3WpQGXT-I&Vj+-W&x_&odboy*aILkItL4YxCW5J91tG;*+WTa9O!8v7eHL@I$QuiD~AEtbhrS3R_CY-:F=!7v-v2K(@jMtTo/y)",
    "r=#gQz+j#OQGgHvu!_qgqW~ZUK)84gMgUL:0?sl+oB+TThpFH;SOGvQ1oOaka07r-11F&B-0FM(7*7G!zzzXqRUQMXfFJ@!]yYa)07wP!gm=0K0FVmdB/8+(",
    "0YDXkf#5pK0)Qz7L(p_&1%OxqCxGj)3jnkV&q3DU7y(cRo&&GIGy:RfJO?KZXa(:kcn,S&-0mDL=Ev]t-1&Xm-5!Tfz%2tgz-+k^0A2#qfb1][0Im!N0odRX",
    "0b~jf1F?s&0.bWi2W5av1:lW54$lCX3P6Z:9i9O&7l17AJ3IoQD1qtVc9-b~UJnzn;Jx=fpakcD+Ta%ecsP#1wZJd^$bFrIZGd0[&;!6z,vG!3p!#+WwgIpT",
    "z%/k3j00d7g_K,_7zY3=4l_TKa1MZ85/UU_-2r;D6VAchz&,(FG#!JvfB*w%eme(s00-(fN@GzK05A/~jOZQa0AL%#[Pe(W0RS+9Bd~Y40]~$G/V0$_1?~hX",
    "j)C7[5CN1k9Rt3/Bm)3*ItPD%PzFHXbPfXnzzhLO/o^(Dpcq1M&?R0gfHMU@pm10VfNum,K-W.!0LTjGLBZfL0gOG)1B1Y115hcQ2Md7E2Eg^=5ElWcB5?t#",
    "XlH/cz##A)TmT:!2N~EpxB!4C1LMGSumJ#60!M)9U-@ZIGS0!%zytwYAf5xJfDi(_2RsK)03Zbrn0OAK06+@Xu.#v50H76sk:EOv0YEPU1Hg4S0]~qF/YZ-P",
    "1?~JNPXW~64gpvgo&&1DAOeU~JO=]RKm^~Ccn+=sfC;aR=Eu+NAQS/Y-5y6!fGmQsz-&1c09Xjafa[Dt0IUi_0oLFP0Z/9n1Fpap0?ltk2VH.L1pp:I4!Zzo",
    "3IW)59d,cF6aa^uI]X2?DhHX?b=&6oQUVje:=Wv@q#Ng8*kBL.KnhO*vA[k$/xZH/V_L]g(4IR7#]iH8fQonyo&him!aVF9ECPTO1]v5pcm)724r8!(FbaTI",
    "6/z[WU/]$NHO^4:z%Bu3Kplg%fLsEI!#f9S0LTSk[g9K40gwtIRO_tD13(u,sn^Pw2LLXDv#=sf4gg-UCt&U]9RR)&4uRa=JOOMr9fP:Qd-*X#I^p=u00y83",
    "bPnqP5DfvG/pEJoKpMk9&?x:Uz%U2Fpm&%60BQ+iK.@XD0LB.+f!?Q,0gNn-1HQlv14up]2YrAb20$D,4*LK^4B,=X90mfQ7]Hk5I1B^~Gy)-ea5xJ.ZVj[L",
    "-BXfJ)*mMz!C)[^ydsW4g1_+]KzE#j34q80z.oIf69Je8w+b8(W$=5q$m^]9000yLq1ZZ106-2&W3Y6X0RUbL/V0k=0sy2Bj/^F41Oa3,9fPL83.9uNJO=pH",
    "AO&y*b[GBaFbaWq::WM-pccZo*gAXwKraW0uyq&#fLaSPfa)*-0I(2e!PQ?^0dP1=gQ:s]0/Q6_2UCC;1-A/N4zB.:3ITX@9aaE.6$8xdI/le=D_qtrb(jJ[",
    "T:&G&:o5fXq#4Ix);f+%d;n8TuD_)nh,-mLTYxMAuoyfCy8vJXp_ckub?yQ%0.[QM:-b;QgOS)e*aLtm3KOt(=CN]23=2dg-12+%29E*Pz#sv1Go6F6fJ6e^",
    "k2;op0Eh+9ly(ls0U!#YSnM5?0$:%u3D[Rv1pp[p.FIyk3IJCI/V0vc6#$^Ij/^aBECE~;orAQ%Tmpy+I^pfixCL,Qb[IA7kP83+::aKFAQyme*gI;kfGq*:",
    "pmz8MfL#wWK.)4i0J0Ycf!p950dz4/1GvCC0=!*T2XlaU1%R454(9-)4PktA9o7H.7]R3IJFEa8G6W&ecX$ARWdkFi;(hMC$@Qsb,e3d(ycbS?y_%3s7/Ijt",
    "dw:[NP!~D_[v5/&-4*X$]s52,10:[f[~g53hB;SP7z)5Q2qTbiFcyGk562+j-4T2(9;n6)z+M4@7o3BFfW!j-BRK~J0gwjJ+#C/Okk6uy/p0~V02BkL*g8A@",
    "KraHpuymLJfLH._K.O^50I(k;!O~y;0dy12gQdU(0*FwZ2Tgzo1z:bL4x0cN3m^=W9X0;k7D9aNI(z@tEdv;Yboc/PPzyt@:M#O-s1XNX)L-bwXf)2jslW?Y",
    "z)78hQ,Bx(5Oq5TrvNww0bF(tRse7dgUIY1ya50f1^irwcme.@2*a:,=C1NX8OLDiU.v=dCl0~Zz!U*MWSxVofG7gUqdNy%0AK~+pmq+o0I&-TwCo*r0iYDX",
    "A/o.H13)c.1F&[22LMt7hhXcl4gjVKPQlmUAOS!Q9fPmHJOY3xI^pHahy[FDb[HY-5DP$]::Z8)Kox)_*gG5oz%2qHpmtaUfL],DK.uyy0IV2C!P#IH0YDYb",
    "1GK-=0=zTU2WNm,1#rkZ4$_az3IXhN9j*a=6oQoKJ6r.*ErxN:cGw0$R0yM:;XV4iz7=wn+u$1jToz7&x4.^7=Hrg/ae#0F=Gv;D-]fmlAeM9v&H;ZWL4=cX",
    "tN-KRfQisMSO7pX4AYQzumJ#O8Ydv[,~#~MJB~r!zz6_LM-wE?fD]855jqEX05_Gqh-k150B]Uo5ab:10U#O!8OS?Q0)RCD?N=Gg764%fhaliEECAR54ne;R",
    "TmgUy90P&CyaQNUIR?uPhz4LG91sry%0f1.9Pnc:7J-bfIxGMHE&=T/beI4DPzlqZ/.oo5q#Z].(qI7qWHAnbq[(3Js1BWjOMnOhaO64%mjDn2V1],MHUKaS",
    "fJE#aYye-s0_0qV@yGVd0.*Am=B#o[5XWHYU.ClOGY)~&zzP9GN_YqJfEWVMW-+K]05An[W@Avz0B]N*wCo*D0N=mXQP;[H0st.8.FIvD1OQP7r$FlP2:@rP",
    "j/^Mn5&:Kz9fPdEC.3r5I^o?SSOwsgb[G_yunPdV::X^ZfEU1g&?p[!04N73uywctfKdW7K.lsu0J.D!f!AOT0Z/Z?1Fpax0/RG-2Va0Z1pos(4#NO/3L(gJ",
    "9fkoA6~aj9I_8FKD27qcb~prpQV)_$;63)dvIl2C*x(ZYP&kf(v%n^-&[TWyXMj[!&^NwQ&j7FmK;,yZrU7sYfVk)#OakB(1^iTp*aiS70kfcXa18)j2WLR,",
    "U:X3XJB~ryz%~J71^0*ofN%n?8#)JX0N=2cu5u3J0pJV4/-R&71K.@I[N%t*001;FV~_;?0Dxi)2O#dS0sz7dPC;yZ1@7)goP)c,5CcF#IR^,wC.eekat[wV",
    "U.[nI.Q;t+02#mpz&qRlKr-vNkaySu0BZnK0PpYx0LB$Z0pH*Y0kA7h1AxF,0~jux2LXV%24K861E+t"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 128 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block016
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block017
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005D=;X$o2F%9fKhaLBQx7EC2u&1*y.Fcn82B38SEN=Bn~b3#UNn,~a%+FwTL^zybkeMjZpBfCK[dVmb#&01yT6j&/=]05A$b",
    "2.RO)06,Ulq0l-90KhGV6QFe10svnNXF%z&1OTER&Vke53ISv;9fPO96at6]ItNjJC.PGSb[GNea0]Sf/p9Y~z!n3f*gBj5z$.~@uyt4g0AB!8K.cmr0KORq",
    "!PQ@00ZaxC1FOIi0.dqL2Umb71%MSh4zmDI3jw%v9cBQa7QjgCI=^$ZFNYz_b+[inT;#]::u;4Ds0[-o*5C~QU=K06uD~1t/s6t&U4T3SV3axszW]gz-gWO;",
    "h5+yjfS~9d[~n~q0(sCn7z98p2s5B^a0vih1--;@-1U459u9%nz$gJg5*,7wfKUR!OgaZ-0H@7P40I090Z.FT9ONCI0?k+Hnb12t1-8o,?N=D941ib)2SDvG",
    "833:a4nf-sGy!Be9D_yNYy!^sIR^Zk*aa_Lat@_B&.bGC.Q/]Nz!m~T$UBS!z%K#Gkarjd0A&SpAntGg0M,geLET?g0h^SngSx-3127Ss2X_xB2Jq214(^XU",
    "3;aa99p(T~7/l#bJIny!HHTTich~]IWCT,y;]EZw#uUc=,]1,WfILmXzQ7g%cqSYJ0f4Xr=bota0^9Ub7FHY(V4%cfbmSZW1K.+FanL#(2f!l%gP;R+003P8",
    "Cm[ss006ce&VkWj00D3-9RsAm1Ok[?ItNF95C!05bPkgM5DS1=/p7~iU/]*A&?lZIfGPq(pmewZfL02FK.Tgn0K5-Ufzx0F0cbA]1E-@U0+:u42Ty.$1%TW,",
    "4x.1l3gAd^9X.e176Yv4I,CH&DTX1;bvOaQPzWQS:Tm-qtQki=)nEt!R3%P.s/yEd*kPRmSAZY@5TiN/uK,X5fYfvjUI3s9f/uWg%mF^a2D#8WxB^c^15//N",
    "Fa[is3r9ff-0yq/3]HX8z#0KiGaUo1fH(qx7&,=C0B]AMymSt[0PqXIZ0H;+0st1kvB*071OO/p)1Y.u2!LMz2O#V)5&*av&VkrqCINgIoP)B!Oaky&IR^5a",
    "pan42bPme?PznGN.Q.*;z!kw=$U7@ofGURZkam~@fKmx@Anh-.0K5zbLE2y$0cakMgSEgi0[L/=2Wx.61-Dg94&MOS3c/[b9kv0m6hMUJJA4D6D1nj4cNhnN",
    "R1Kqm;l2Dk%pb/9+~5EJxGBy7xxfMeIAR.Fb$^#1-AA)l:i[%AL7H$5.?V7ZfVAKpya2!%1Yy8CxB,AR4O4J-Fav-U2*&]LU.m,yIL*P^z!U+jcN:GgfGh(L",
    "i8lv,0AL0%EF2L3fWd-u.Q$k?-1R/Y$T_PYz$b,CkaRc)fJg@UAn0%p0J0p1fze.90eB1!gQLIz0)Ty,2S.Pa1:oE]4vzo[3xHU39VP$_6u/1RI!pjSD~4gn",
    "beI5uSPGM%:97HSt]!I~(%/ICR1gk.roadR=CqFRO=I&r&]R4Hp8y~QU[TWhJ?)Y(!Pw]:i~ztE1).P7I01k!595$?FarQo2_eNc-0FMtB=Thqzz@joC!GVT",
    "fFJ?xBsvFG07wOZxO5Jy0FVnHi0B.&0YDc3(a.[)0)Q$4gP;Vo1%Olnhal=P3-;hl&Vklo7y)1i9D_XEGy-HjIR]&Sa0NiEat?lu-0htk/pA+d-1qy7$U6K1",
    "z$?mspmo:,fKdSRAnY&*0HO+~LD%3B0Yo?;gR#IO0:D^E2V-Ot1#n.F4#xnP3n4Ia9hLz/6ahHoJ1hdADgdd,c31?~RtUq8;Jx=fq#P#z+29udL:vx5wZJd^",
    "m^vU&X=Fz[=IpBU+W?o7VK#6Mt?u$MfHdSCd-=;Lh55ic@y+(i2a^wy=DBh]6NdopU:?Xe49)=Ez&,(7TO0$pfCK^b1~:.G01yTM,f#_*05A+d5ZoQ!0Dv1q",
    "3BWt70YEna18]ek0]~$S/HTxz2LR3)O~Kya5&;[On_fZ-C.91BHwS%ySOx$#91!~ezM]AS9WY#Q5rJ6bIt&BgCj[mJbT^iqNeBaw/x[5!k@u,a(BK~cSSyY_",
    "qQC$F@&l70MSuVT&]jDIivR!xU]rJtCIAo$!Pw*,JOCgS27$-rm-it-3Nw&&FaZEr9ETw3,~s=/E)GG[zy.+$3!MX]fDi(_QaT4s03Zd:I&u!506+@&)Z[sD",
    "0H72D:CifS0e~!l(~xx,0]~JFM.D7j1?_/bj)Bx*4gp]U9D_LAAOhfSItNpLKm^_3at?BifD3[T/p9x7KotOp$U3^MKrM#ppmlfxfLa1[AnPy%0H@WpLDk;3",
    "0YoZJgRH.70[PU52U~zN1.)rs4zmDY3qi.o9d,cV7XZBEI=^%kDuU@Ab/U*IPzj=u:+lEwqzNY/*WeHUd:&3gu)rb#xFH-aVSq:ipzb&a!vK&4Ku&TFjsY+V",
    "0SM$BECPTR03pabSOq]W3,f;:unK=u90vgG-1:X]0FFV~z%BtuTATy4fM5cUbvOrU0LTS?BybMX0iX*3c-Fqb17H*a-lMj/2EZu,Gk^v34uDVr#]liH9RRow",
    "O~Kq;J?=fToCCMO00U;wHwSZo00v.3ZVu,FAPj+A+#SvUU:E_YxI3%:05Ao;aCdkCfMo_B-O@7O0MG)a!QJ2n0fZk7gT25G0^*bB2YY_d1^TFi5c:c~LYvqc",
    "$Xigl0=&ak[~#p9fWgQ)7zcnS05gzuFb]x42!^l(-2r:q3l2fhzyJYgd7J~GfP4ZNRyhYl000FrI&uz+000X;.lr4103a0usmMAk0DvlnGmvzc0DxQxCm[uC",
    "0sx:5&Oy:(1@5voodcx63.Br@IR]OE7zNN&at=aOKnejm.Q+BufER.L$U1xgKq[gFkaYL~08t2oAnEV_0IV5=LDXOd0YoHDgQ&m?0?lwj2T@0/1z;*w4yOP(",
    "3xT+D9aaE.7ebKaI--U8FN1l/byxyGTnfXG:hJ]swi*W=);f+%a1RbatH2fk/s6sNS%5GCFeo@(vjAWPVAygFZUE2.0Epxr+yS5#hcUo9xC4MJ0#lH6um?x!",
    "9ESkwU/RSJ0S,aez#su^8ythLfJ6eYemDnV0Eh+fNOBIp0Wb:y%,^i40$:z=k,$3)1pq7rBY.[^3V:G(/K$/m6#%vv&H:rrECFx~90RhzU-:z2HwS5exCLPO",
    "a1PG?kP4v;+#Rj~Ko.jOz&lI:z$_8%aCX/RfL-%;-O(#t0Ja$B!P]UR0aP^kgSWsu0;23?2XTOS27sYA4&wj,44[gq9mW6v8v=+iJFEaeHh:wpcQ?pRV+F%,",
    ";(hMC%mJq0,QWcPxG]_?yTA+qNM)M;d4M1TfW9?d@W(c!L#[SST41-X%,^eg1E3NB=xVFk2Y=AnGk^mW4**6FX8[Ch9sq(E&H:P1J?:?roCBc1d-$o3IR[@4",
    "00mG_a1M(A01ClI.Q)zG02cwAz&bntKr9BKkaSo8fL#d@0O:FQ0HhozLDAp/0Z.N(gQUO&0;.aB2TOnq1=PQB4wC:F3LzwN9X0;k6+z78I&1)dDuJ/cbl3p?",
    "UjS2(:97KTq6z09)8GXFTqF)bsK5*Xpe[JPQGgr*KrA?2qX0MsfWC4LP5?KUfS_^ZoB-q90~yFVSONeo3bT,P=C5):9Y+A@U.m,U4?BbVz!m]iGMs~_fGh%l",
    "u]Z_/09XYe:TnLP0Kf_D;BE;]0iYB=!N5Aq13)MSBY.@d2LN0P/K$+)4*-$jjse$TAOTD#90RVvKmw3sI0s*Vhy~Dqa1Or!5DVc(-2nkmKotR-z&i]A04#xV",
    "fOZ%KfLH]R0PJuH0H@UT0oh-[0YC@jgR-OX0=!(*2W5a.1)%gd4$lC%3&2Eh9i].*7Q-Z;J4?#0DTe]LcDM#WS@*S-;Qji%s0)VR+Ta[jd=zl]x4.^7kPw=L",
    "ZGd.JV2C#d-]fml!MJP/z5(zG!93g=oB$vg2kEdoH~=e$3Nv7LZ~*]j0OsKC,~.557!85lzzPApTpI(rfEWWH3pNLN05_GKh8hs:aJ7Q=-2i*2pb)?/z&Y##",
    "Kp@N~fOGf.fJFu~0O#,y0Eh=j0ngwb0W1j)1E0V;0vL822Sb2(1n^Z.4u/5v3SmNU9S#5h7lGK^IvfB1E[_+.bXWiYQvqX-/.oo5vJB;](O:_pL.~+rq[(3J",
    "zyq9vNq[6fklQ#1lK:b606/mME&wnJL%iS_TmWDf1@]7AxB&n!50ij&umS*I3Fjc[,~^Av1I^IyzzP9)Zkz+BfEWUZAvp(605AnW+-9$~0B]RoWaJ%20N=vZ",
    "xxhM]0strnLx6QS1b^%(kazlUfLj710P64r0IVNJ0oC9O0Zc4T1FOIm0,!&f2UmbB1=Nsn4zmDY3&0X?9bN#;6hfHbI=^%EC.8ITb+[k7TnOWU:#zrax(cTN",
    "*I*9,Py~(vuD~Dxm:;VjUw_jc0BJY_!vK&4A!/;8egPl~fgIo+90Fhzg&DXz7zF;:0Rw.[unGWP9R_d+U/]$ZBaOk;z$?hkTN]J2fLsEoZ8ryJ0Kf$x0&Wh?",
    "0gwy9.lG&m10WWFNw@-q2EZ.Y?Kf:!4gg#RM&RwR900rl&4JrsIstSt8w0k$d-),RHV1Ej@ywTZY!2f95Dj5S*d4^IAREFousfUpz%~N[V0SnG0BQu&!0xaD",
    "0M,g,LEYd40e~!xggU;s/(^?jXceR?0I)X)cL3l7z#woA@5sidLyX)U:-s;=f%(8W@y:R^0poyk=DBh(4W^I,U:*R35)J],z&,&q1snsQfOrBBd?iU^000HB",
    "hHwst000UhRNx&J000+&5x@be06-AVBY.:x0DxHp/K$!i0RXxl&H:V31OZePoCBl42m,KBI0s397zLp2a1NIMKng*C-2kaiU:AY#z&cz2Kqv-[fOOaa09gqG",
    "0O@y,0JsgOLDOIc0c,?h1E^0X0+:J;2Ty.-1)!cd4x.1t3nB1u9Zmp%6vEixI,CIjDFczfbvOb5RttlG:aYZWv/C.i)nEz$Y$(nFtH2Zi$T*w:SAZx2kVZHM",
    "uK,]LLHceEUI4%fK:Xkx%mJVmhoQJSm-*p40mFcGa0dWX9LC[5-0?%11kM50z#sv5XPbkrfItGE]Wk^)0Eh)ZQf:~v0T2qIVB8&k0zec)!MHmN1i&kVGjMho",
    "3IJLK#?CHQ6#$^e4Z+!9Dgj&y8,uaHSOUN$HwR?axCKySZVt_;fD0fj+#Q^)AQXV~uscixKq[jeaCVpmfKdQr!0m7i0I(INf!g330c0Fa1GT@90;1^;2XBCM",
    "1+XAC4%,0m4PiQL9mW6v8i2&uJB$DTF=k_xcQ?omWe&4Y;r-GB!WIUg+~5QNxIPU*JHQG7"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 136 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block017
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block018
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005CH%HsgcSyZG3S]0/V2A+yj6Rgb_zoxCa0t4g+v/unvGs7Y5+xU:yLSD2:6,z&rs2cbkKrfOrB3zc&Xz0Pq9/9&iqS0pJLL",
    "wBQ]E1K.+=dAK;p001wBLx6M[003M8M*!$:0062C4gt^%00Be^90Q[j1Ok]qHwQ.65CzcTa1M(AAPQkh-2kCaKor5Sz&cC,z$k(FfOMDufLaIx0O=c60I~~*",
    "0n*;E0YoFt1E#.T0]Af-2Tgz!1t2y!4x0cd3!unw9X.e17C[vmI(z[&FN2Z5br/DFUJFxz:Tm/AumI,()L-kzTo8=]slX5ch&vnuRe&S]P%bzJs]lv?-Nox&",
    "UI3s9!%W-AtN~yZgu%EvSOWkr0~3ICFa[iv9OmHbU.;4J5zWEYz#0L3bQ?/KfH(qxrZ)#$0C)x9er?u80PqW8MBE*A0ss?OX_CJ.1VAbRlW/v^2!LM(rr@)F",
    "5&)tRO=Y]8CILh[n_e?wPy(nrHwR-Ys09!#Y!1f&PzwRR+#QYqz!bm$usbXQz$?ukaCTS)09OLj!0j*$0Im.Ff!W]~0YE2:1GK.20?lf]2Wfz41)yCv4%YzS",
    "3n1cb9kv0$766pkJ8T2MDS/tAcK8Q;Uk#&B;eGtP&K+i-++YC!uqDkwxWEDd08JW$bASv3uuU_w/KvT6T=V=&RS:M:u,qK*1Ar1h5x6.b2LK[fLvVAL4gf#_",
    "2H=v#9RQ3Njls[gIsptMn_eRfcmg-$HwQg]/mfwua1MI@=Ccwp+#Lo1z!JldxH/32z$AtNaC8@4fK3R~-OH.90J.Iq0np$80bmSHgQCCy0@aK[2Sb1a1)xkg",
    "4vzo[3cy5g9UcG:6=%Q^Iy;YCFNN]Aba()OQ~=)9/[aC+tO/(8(%/ICbO(+BrN9UQ$aI?7OMnmpkTp05n*b-Uf$VM$HULlyfRx_Jd-p*o0HMG,@yNEx0[q[$",
    "FarQt0OtVeU.d%DGflzNzzzXq2Al(?fFuIgE-t8M07wM=[fd)Z0FVno7~CCJ0YDVPS,3i?0:CQ,?Kf,o1%OlwhT!V(3-;DO&B4]+8Ubh#8,uIBGy:o_HwRgO",
    "a0SpgZVs~m-0nN;+#PNJ-1.FVusZAk04)a=aCNu=fLZ]f-Onpm0KNo.f!E*:0ZccIgRj6O0[LTz2VsCr1./Pf4#NPT3!$299gYD&6~e68I~)SQD+M]Qc31?~",
    "RR-55;63/fwhm?%+29uda1D)tv%oR^/p&m0X=Fz[fB[lK(*W27Kp1Qet?u$MgD_([TmzsN1~I5R*atu@2vbmYunz!H4[!h4-2!]]Cyhbdzybl37=C8)fCK^5",
    "PBjN]02l?f:KYK^V5%d$*d3r!U/RX)xH,H703v@?U~[xU080(y-O8(70FnlV!Oq^u0Wc%Y1D;P,0w8o72Rndt1YkNh4toIT3E;zu9R2~^5[n1PIs5~@CjvRR",
    "bNC0qK;y=_/r9j_oE!$/(BK~cToFydpuhkDz(X5=Lx2DRAka4livR!xAV6:q9sm#uLEPLOEC3)B1;jjtcmRMc36pSi=Bsi(8-0QMU-@ZKC]4lAzy.+)b]m7F",
    "fDi)cCO8L603Zc$5?fHg08k3S=Z23P0H72C!MHkX0YE7SLvVEX0]~bI2H=%N2LQSfjlt944gqL08,u98AOe@7HwRIGKn0+/ZVsmakPAUD+#OB-AQ!?mxH@x:",
    "z$ye-aCKM$09FL!-Oeji0Hgw=!PQ@30ay,/gR8(80@Y2y2UmbJ1=J644zmDg3t[=D9cBRF6aZ,4I=^%kF9xx&b+[k,S@$J^:u;AFxCEx)*WeKVa2;HouD~Jz",
    "pii3vUw_vgV7oR4!vL5C05)t6egQxV!bI2^90GtB0x@?VI0Zm10CQk/a0:ug1ZKeOU:5+k2~C07z%T(^bee-+fM5d1rZop/0MG=HP,+g(0iX(j5Y!!_1ArDo",
    "8K?s42LLF8(=/J_4uDVxMxgDm9ss5U4ME#r00Ec~ngh4M00S6rGzV]h2nOKa8W7@ErXr=s98goh5JGg/IlKd4AcQfnb9e?-Mh!z;/P(U[lorOo&R[q:ECh^g",
    "oxnN)Kx[WWJAiNkfXFrncL3,F-6QE-@5t7tL7;0m[~$!d1@[h?*av@n2*Yr5Fb=Di4JP2^U:?X04UNIjz&,&e2pfZ,fB*vEVmAjt000F5JZ/t$000XC)Z85w",
    "03a4YiMTo_0DvoklW/rc0DxZz#?C7i0syWH&B4*&1@5]]n_ejl3.97!HwQ@8AO+C3ZVs0KKnfrr+#MzWfENP5xH=bAKre)0aCF!K09ys4-OVdf0HP44!PDRd",
    "0Yn*%gQvg@0@a4W2T@0/1=J]T4x.1#3xH?D9Yz3.6oDMvI,CIjE(7Vfbyxy[R1U*n:Tm=Br~wAx)nEz$P&SQ$s/yclz.wJ8SAZ,6kj*v+uK-KT-Rb9DUI5Sv",
    "0[%A&%mKg?hFP#WxC4MJ2-*RNa0h=^3_(RV-1B=19*u$4z#-)i8k+-IfJ6e&ST+Y-0FVV:AZ!l50Wb.+sMsBT0$:!tL9jav1wb!;6Hs.I3V:J&2Egnv767ON",
    "jX~L9E&)&,8iTRGTmq.TH3w&a$OWKGY7WZ)kP4uP)E%AyKo:%?s5=K(04#v1P.EIH09pa#fbDP&0J0gz0ovdl0emz~1Gd0C0.dfv2XBCU22hPO5Z;d=L$sh8",
    "08ucdz.k&ptOH-X1NpEycm_]E1!G[y=C^=L7KXs)U:pF11Py[Cz&HT_Z.@-~fN%mp#x=5#0O$m8GHeca0ni9Rh_azN1E3H;F^ax82Y=4nV]miW4**30roiX$",
    "9sq.KO=YtgJ?:6cn_eUgd-$mrHwQt000lr[ZVrb401Mz$*c_c402Tw(xH/pFKrI46aCBGzfKmaI!05050H7V@!O:s:0Z0iAgQLI%0]A/^2T6bo1yDUV4wC:F",
    "3*Z879VP%U6hS21I$QvNEddd=bhrUPR0P9t:97KTqyk3Z(@jSvWEIW9r=#yW*by6pPk.Z(5aBilp8z,oz)o%sMgV]d1B_/mi~#=?fN8ioI08T_4f9_ia0Gx-",
    "0OsK8U.v=Z7tMjyz!U*sRT~4TfG[4:vo-4+09XYuN?B0V0MHA,yx1L90iYB=39vfM13)hW6JT^i2Y?[v/D@PP4*-^Z&4Je7AOU-;nuD#tKmw:]HV0dPhy==@",
    "Y7V~uAPd1,)E#yKU:8F[s5.,t04-^:P.9vv09XUlpzH7o0J-^=LD/9G0eBk;gR#IY0:D3,2W5a.1)w!G4$A.z3jyS49hL!*7lB07J4?#0ECrFEc6bJWSq!s4",
    ";Jy1ix)]cQ+Ta[jcpOauwZJ+7/tCL.ZGd.J5GynX+W[0lN@,j+PN1R#px7O,17HzAp]O~m27n.4lTdS54S,4w2EgX98~_m[4S~(zHUTgJn**D[Z~@Q5HU~L;",
    ",~@.7Yz_t,&.S8b*c^2opc28PusPfVKqm$HU~^^907;n,z~[@J0G/F1fzRL[0W1&AgPy/V0!RlN2SI:*1d!e~4ub&r3n6f99R:gZ7D5o%It%~+E&/(tbXWiY",
    "SPGM1/x@jlv:XP&(O:_pKrYRJqQC;JsDB#+M_P.dKrS~2lK:C_-Vf(p9sn:4!7SVzTmXO-g-_sVm-nGQ4P#(*Z~@2S0%qXpU.ClYJPm/.zzhL!SDOQ,fEWVc",
    ")HVlA05Ap6Y,^pn0B]O]h_a!I0RR@+:99JC0st+9?I&xt1b^o#Ccx=&2:@=QO=Y+l6ah:C8w04oC.3rYHV0LJSOwr!Y!0gczzP5^*d0~;fD]1[usXZ_KrDbc",
    "P.40%09Xuzpz81k0J0uNf!1IS0Z0N3gRQ@G0=!652U~zZ1u&pB4z~b?3V_vy9d,c@6vF(_I]X4aD_&jnb=&8-Ujy;]:+lKyqza~:*kBX=Xao&Gu)rz,&.&b]",
    "V_Mu!0O~Xc#]jqm!M11)mH_[I1N6[xJOdyX0@mVTSO!2S3X;!~Fbx1#4n~0OU:g9m3Jn3-z&Zg~7McUJfOG.&A~XkU0PqFySQ,%9AfaQ1)EsC^KoWv.s5zVi",
    "fFgsrP-)p2fJhB.pysd*0E[vpfz4nW0XPE.gPXuM0x)r!2RDFh1W,LT4s!tD2!JAN9OePQ5yR,zIm[o~A@eiVbJzz!P64xE/Wq?yk[1Q7&tM(?1Q5,Ep1;c,",
    "a7UX1KY(_wKx]S#e*pLd-BssZ]sHg@f$Z2E3.Ka2hJmm-H~-[E3WH#DZ~%Z+42Hny,~a%+FU?6@zytwML7M_jfCK]Q!Zrs*01yRmDr?pq05A)IVAvfV0ALkE",
    "-jlVP0KhGT.6v_]0svPAM!=MX1OTcO4S~^&3ITW=n**i57y?h@HU~^BFa=A-Yz~@MU.%.,*d0Cq-1:bNusVDI051XIV08Eb08j=b!0Ipr0H6@ufz-p#0dN3K",
    "1E^0h0:Bs:2UCD31:oy74yOQ63xF1E9aaFa6=#GEI--VJDTN8Bbyx!cR^~?X:hK1DtR4oS);f^*U;^N&tiT)rxG^c8S%5qO0F*Tcw*Y@zV1#N8ZUF!a!DQ4O",
    ":-fPc0a2(r*aUzr4l@V;unB,t2u7gmU/skmEsX)#z$gJ+T?a+gfK&pQ,!und0I&scB4[fB0dNWdJkTAE0?k)wp[be~1?@GqlR$P=4FFvQhJftw8UVTjjRD!.",
    "HUV%1nS,:za00kzGY4sa/mo&j9uU@6AGu~+Abiw6;3pA8RS-blhuNSw7zThL1mjS1a18)Q7UrPlU:g9OB#lAMz%~IWaGHaffNTN)wlxPg0N4b8Hfj!U0l*1;",
    "$kZI(1Ar34nW#C-2S6tVqhNEG4uD1hhM;zg9RP+M4S~+!Ispg^n**M_cmgO6HU~X[@ymw;Y7Tz=-0Ymk*c^o&-1a;BusRF@04sw5V00J&0A2#K!00dl0IUpV",
    "fzaRp0Z0.f1EIhI0)Rmq2StDc1z.=w4vPQ;3V/jx9Tor_7lFLkIy;YiECkuGbeI6ZUJsK]/.or6t[vsA(%/LDWChKEq[(RR&/-EnOMnmpuyi&Dn*cBcV2W%G",
    "HUMA:zzo.OYyiL&0fDeO@yNEv218(UFav-A8)l&D-0XY*In6/Szz@jg5gP,jfFuIo:oo?c08j-BkZKO60H6wBoYWmg0e_/kp]P2n0:CQ,V?DQi1?[(F2B7M&",
    "4FI$eO+nS*907O_nggrAI0E:8H3wIKcm;o.Xb!gk01JWM&:dz002ag4s5-yNKrI0IKy_yz096fhfa^ac0In0J0oPy;0c.MG1Fyg)0-pG,2VsCv1u%Xz4#NPb",
    "3m^f69fkp56+pbuI~)SQFM@$Cc31[gRS$zO;63:~z8A(^*.cv_Tr.qUv%oe1-5iwCXMk)1kjpa%*8t!J"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 144 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block018
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block019
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005HTPFA!Eci00001ekgz(^NsB^vk(wNAo;?~Gf-Ml4FF69W_xP98UTt0jX_)dGyyaq8UvcZYyud0H3u@**aUF2Y7TDzzzG3H",
    ")EwRcfDpm(s5!g;03rq.P--0E07;mSpyx0S0D/$3LC#.u0U$FC1D(J+0zeI$2R(pz1mNm54toIb2^-*j9QFa/5.pnkIs60QA%[KTbNC0qK:?cX/r9j_q#q[r",
    "&^m,ncn?(%p_+tEhzlD7Lx2PVaNjithX4o#AWUoy762d$!]pQ*EC4@j0Wq*TcmRMY50g,I=Bx5O28O[sU-@ZQ0!=L?zz6^MWtxMefDi)U1~vyt04N1eh,;m*",
    "0ALCrRMZ@d0H75=iKseU0l+B+Q($!11AtZl#/z.D2LP%AO+nOP5CLc+8iS^6Bm$sgH3w0ENCj^$Y7V0SpbJ2f)E!0uKo!Bns5+bhz$t]GKy@FGfKm=5pz3f1",
    "0H@8ALDgUl0ay=C1FOIq0,$,C2UmbJ1rW@N4zB/k3IWJy9cBRV6oQ1%I;Mt9DS(lvb/U*^TL+?+:u;BwrU!.A*5DEVSSSqvufQY$fH9f@Uw_]oU:,CFzW^?G",
    "0A6Sgh5/9ugG^gF3.97RhxwR0I0e8e3R5t4a0[G;7balrU:N^S91OwPz%l@)F[0w1fM?1MF*65e0N4d!E*/oie+zhcfE]eo^NVZX06YKx^NDJOAcz0^aktm7",
    "/=e1)k@HB#%,^XT94Jizn7_pxU=Mw~HGpUWAkZ[iX8@m)-Vfzn,T^,)fE;5utOI_$0uiV/cm_]F2~$vWFb)7r5T:B#U:yK_7L7s9z&ZgWP8x%pfOG,~Z8Zlw",
    "0O$lzglZ0V0pJOt7_y-41Hcl%si,-p2f!wS?H6ix4_eMvCZOl/9][3PjX_@000D3[nuDOg00Q@.H3va_2nEpHY7U105DP(S)Ey20Ko.kts5&eFKr01@P-?)T",
    "fLjSOpy-px0HzvdLDAp;0dzi%gQUO)0+3_I2T6bs1(2CF4wC:N3qh!A9WDS+6arM#I$QvtDT6VnbhrV4Q4eEK:F=&pq6_uB(@jYxR38mNr=#&Y&^DgWQGg%.",
    "z$Y~ap8!Y&Ab4sHMgWis0ASP^i~&Ft0dc50I0Aqy4.kTza0P%_8D=a$-0yq!H-n.*z!(91P#OcOfHVS@zBC6@0B8jeu4oRg0N=IN2+$p70pJ$F:7Y8i1OO;8",
    "13,1S2mnw5Mu6)u5dgjg%:mZnBmry[nS,vtNCK#SGzVRPm.2ElW)8mqKnvlp%pHCKpcjHLm?%CdfGmX(Fm=OP09pyNVC,,U0Imy$!Pwv!0aO]xgR-Od0:BBG",
    "2W5a]1z?[Q5X%72+3Xe[;9#6Qe-^My^NsB~]y@jc^NsB_]DJ?;^NsB[5=10O#OW7z%^XeiGywzw8UvZYXaW#8GzT$&*aSe-Y7S/rpa[HQ)Ew3UfDnKbpgF7q",
    "z$b/rP-*!Y07;R*pyu!n0D/zYLC#.t0UQ#IgPg!P0ss_72RVRr1fc#j4s!tL34wHK9QFaw6F]ugIot!lB7,=obJz!fMGDhU/kO1Jh!KXM&)?:bG!~6PpTIr/",
    "kWLzdL4W[PfM+!ag8%:pfpTgN4ge4f0tnO]8~[8_f;23KH~:H?2$N8BumJ#H7,pd8,~s=!4Glrjzy.+CG#Z1VfDi(pjx[5I02l;prfLq808k3yoYWmI0Du)h",
    "IjA~J0e~)plTdWH0)STt#,Qo22LQ4F%^X)O3-];48iS@5AOe?#H3v@CKn0+5Xbz(QfC:Ss)EzzmAQb:8pgN2JfGq~GKy;=b08j^;fa)*:0J-~30o33N0aPN5",
    "1F66m0;0^42UUPD1=Kxl4yyoQ3n2..9bN$76=b]#I/lhED1c$0b$A27TmeHs:o5m?s0C(#*5DBUOgap~t,v4w&],LSTYyLckh;Pny8xI4L7HX[egQBGK-X.B",
    ":-ixngn5[c7zIEp1cNYkFbaTK0OnxqU:5+a1PsC0z%BuFVwnT6fM5ck!ZHVA0LTUK0v,?];)Eq?fE-wv^Np.706YKx^M,7F0AK(A)qw-6lca?PGzSEu&-+1&",
    "Xbxilpa[Lg&:YSIU/o6;pgEiaz$642Kyx;,fJY4Tfab6b0E8AsLCs(r0T2OA1Dn7&0#Iz42RDFl1fUx/4s!tD2mlOf9OePg5Wy@eIot!FB7otjbGQdUK=X!q",
    "/Wq[Ilm^wj&tM(?6bOw$p1;i.2rQa^KY)A!kR:$,e*pLdzzS*(]r~@Af~eFS8~?^n0O6/Q7yv*i1fx)NZ~%Z)1E!$p,~j,n7tKM;zytwY5_JdefCvKUSv3bm",
    "02l:-U_@GJ05A)]kklO:0Du:PL7+NJ0RS$B!%%d10)STqW_xYC1puT44FS?N3-_RH8Uv,k7y?h~H3v(8I0XPvXbztMa0_sP&:c1a02YH(pgMd304s-#Ky;=b",
    "fK:,0fa&lA0Jst60n_g$0Z.lA1E^0h0+2qM2UCD71rRed4yOQE3P28M9Zmqi6~LU(I--VpDFMNtb$A1ST=SM[:hK2us23(+)!+?QTr?C.tiT[vs7slHS%5$S",
    "kf$:Tw*ZI*fWT%BZUG.)LD.Y4:-ga(fpM5R*aW~R12Zsn=CpE10ES=e-1vL(DvW]Gz$yV-1sQ]]fLsE&yD^r30JsHUOk=tn0e_m=*f/4EecJJJ2s[.r^M~bi",
    "5O=Fo^Mc*30U!VWbl5-asO9NL5RC!Yz%l?]8/3/]fNTOdbTkJs0MG-/&S(y20k8-wywDuZ17H$DF[zlD2EZT$qd-;54gf+1/78p~8~_tBO##i^H~^.xngg7[",
    "bOIP^GzU3//mcP^Xby7#&.LT]&:Zdoz!Ae,s5#sNfFb~yKy%m!fJ+YZpy#j-0Fne^0ngwc0USR~1E0V;0uX2#2S0#(1rQrG4ub#)3gND39R:gZ7l44&IvfBX",
    "EC+F*bT^M&Rsus%/&%6*wjD,*(O;1qa5T*UqQC^L*n64,M_Q0hu*ftAj]qPAA;9cfCICPS0I1X*TmYaKgn6Jkm-pd33zI,_a038T9R[5uU.LrbEX=JazzzXa",
    "H.^-cfE)tAr8Eak06+z:%4iOs0DuYru+SYo0U#H?!Js-P0)Q[q!$5Ty1prwACSd9;3jm,T48hc376DK[8Uv_oFao#=GY3@GXa!J.W)7zS&.bHX%pFz$z!d[Q",
    "m?!/xz%7HpFm,qXfLI7)VCygk0I&)M!Pa090YDW=gRQ@K0*DkD2U~zh1./^u4z~c13jwlZ9d,dQ6+[66I]X5FF9l(cb=&B9T;WG,:+lNzpbf=A*kBd@Xc!EE",
    "F~BYXDfR~hG,tS[CLsr9^NsAwOhOL,^Ns9!5C9kd0D/K.(#rWZgP&3h0%%m32QPqR1n[J74rc(?2%*wu9L52l5kj/kIjjR.Ab@!-b2tXTL.OTj/CBQbk@kqD",
    "&0rh/1S8D:o4@~$AZD5aIe:5i&@gr@Zvf~7feL62.?j+MLoCo7+ykH!1xcVexCekF4f8-Aunz!F73P5FU:*R9Ck+A5z&,&iXBq:ZfP4Zds5A#Z000FLu4oQ@",
    "000WX(9j(Q000%jVW2t-06-E:6F@u00RUeNCV/R00RXfRjRDZ$1@59+8Uv!h2m-VWGzUe17zN.DXbz76KntNV&:bECfE9xPpgK$dKrRGvKy-V?fLR4Ifax#,",
    "0IU(@0n*;G0Z1uL1E#.X0,yz&2TOn$1.+444x0c#3t+Bj9X.eX7l5$PI(z]jE]D08boc?5SPR22:F=,Asv3r1)L-q#Kq,vDsK6EhxL%oqQ,CZ20F5&TrvPXL",
    "0UBlwRsg?Yfq/]%tO1_EfoYgJSOdT/0-4c:=CN[~3Pxb+U/RSNKg=yFz#sukU:O6ffItF_,7*JR0FVXH4rC6u0U!(EfXE$g0$:%w5s*6U1pqGvLm+kd3V:b#",
    "CP3=3767gej6v97ECEn72Lvy[w$:DJ2T3#o^IbAs4*&oE^K5s19smFT^9upMKmY&#5D.U_^MmLt-P3zc^L6ZBf*/3;8o~p:j8aL]SO%H]F=R@Spyx9OV*t.u",
    "-C5&Z&H/CqLTJn!i~~Rs0]NghSO&l$1hYVMunqu90%m~bU:g9G7!3i.z&HUc8X5zefN%mxi!/u_0O$muz,SJ00niCx$j_@,1E3Rtxu7_B2Y=95?FVXB4**UC",
    "rhw-g9sr&ZO##nfJ?/t48Uvod00OX6GzUL[@yq84Xbyh:01Lrn&:aQ.AQXZqpgIfy04].lKy(,Y096Syfaq[m0HzBD0np$90ca(S1ERnN0@Z0i2StDg1#mMo",
    "4vPR73L$/I9VP%k7C=NLIy;Y;EP^.?beI7?SptJV/[aF,qzC4J(%/OEU-=nnrN9gU*mjwNOMn~#Fjq7Op8z,oL6&9;HUNMM1E^a$d-tIy15ubd*aAQ*2tzP*",
    "=C5):66Rp(U.v=X8-rr!z!m]eIT;effGh%tJ~IbX0AK^$4rUIg0Kf@$gv/dI0l*f(-gCA41As0D-~-fd2LM.O24L#&5CF6QOo7&5AOS!f83U[pKmwp*G6!3L",
    "kOg2vWDc@cAPc~d$Q?D0U/]&PkUH!F04M,KAa&RUfK~zHAnWi70IC=Vf*0TwBP8^%n3=mTkFt/1fB*mgKV/~Y^NsC05P$#+]Qgi7=Bjb*/i/l5,~a#r*Tu*I",
    "zyJULr-CsSfB*mg*(L%ANheK9;q&^=0iXz/]LCD@13(Z$(U:[m27o4nlQ44@4S,1xW[O2!8vu$2%)!lIHUTgxnS+@YZ~@:5GzT;+,~/E!Xbx[xzz85N&:Y;Y",
    "fDl1Mm?sV;Kqm%KKy!Ep07wA;fafp^0DuW50nXqZ0SF;?1D;P.0uTZk2Rnd#1P~[Q4toIb3*h[]9R2@R5y1%1Is60QDgfD@bNB!NRRtqJ/r90)v-(Gq&^m,n",
    "R2dBcp_+(I/nk3#Lx2PV001,xhX5D@U]Yuf762d$0aVZ(JOE%8hH02OSOEYn1d~8;FaiKu7,nGU,~.4&4~+rQzzP9eTA72TfEWUx-WGzG05An01ZWPI0B]N*",
    "tjrxY0N=nCNtilZ0st,t(/c=S1OQM4#$f5N2:@%7jKR_j5&/LCnS,amC.2%-GY3(CSOowjWDcVMunVEW%pFDmfEPd=kUE;JKq!V$AaytcfLaX0K.cmt0J0RO",
    "fz=CR0YoRv1FOIs0,!jV2UmbV1:k,%4zmD&3IWVw9bN$d6oC,PI=^(4EPx=9b+[n8S@[8P:u;Ext]EmE*I*O;crwgEFTg4R"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 152 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block019
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block020
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005HTPF0k@?Z00001z7T]Q^NsB_]2:TC^NsB]AP^5L^M~IY0Pp^*^Lf+Y13&,&;ax4hQi-/^AsK@GfMfy~q%#LE0MG.57G=4(",
    "0k8/]0L&c513(f3F@._/2EZVNqcC$g4gf;5W;.%U8vu+M4FSzyH~_OD8H1a?Z~]PdGY2.,/mdbtXbx[x&.S7-%pB$cpb~;Om?sV;Kq3XHFmsp(080-3fah/z",
    "0FVZT0ncC[0UQL)gPy/X0vK;a2R(p%1b@=Q4u1gn3Zcqo9R2@R7XXCNIt%~+Du/.CbQl0YRSXj@/r90)tRALd(BJ^9Kne]3qQC;J-82,?Lx2nd=V@$$ivSn_",
    "0nBC&9sn:4g9ywWJOF;fhdG!!m-pd81v4-o=B)BU8m3@A,~^ApC/9]UzzhLgHJO8=fE)twiZcgG05_Cex=HcW0DuaBV9Xsh0RR=jQII,p0zfZ?Q!sSc1b^Wi",
    "/3wdY3IMbM41v?O76DWx83U)lECSG2G6zwBU.IJPWDchQ&.kMz$Q=1qpcH~+kUFdZfGYyQAaz&+08]^OK.cmu0H@6~LDk;70dP7DgR8(G0,$#o2U&nb1(5hL",
    "4z~b?3t-wQ9cBSA6=u8rI@v?qECZ2.h1dkZz)WD?W]h:;?kg95^NsB=/*U6e^NsB.fdGU*^NrN#AP0Z]^NnneKo0,?^Nh:lHWUB.fI$HO:G=&m!OAIP0Wb_W",
    "gO^WG0x$=f2QPqV1OQbt4r2h&2-oL%9L=o,5CP!KIh+GPCxdaAb2tY8LJ8wA/CBQbf)FNP&0rh/2ri7lo4@~$U]x7^H,K~k-Ndd^a]%ZBfo5h7.?j+MLJ,Ux",
    "%mbhhhFO;7xCekG3llJNa1Ve@8b)B_U:*R3D,6NUz&,&Gbs2,6fB*ux!ZQay000H:8fFfE000X;0L&cz03a0uiI@SJ06-5*(/c/x0RUMHW;.,W0sy!YOu?9L",
    "1OY=W8H1w03.9W0GY3V0AO(/YW)6/4KntK-%pDd0fEI#mm?w=VKr93SFm#v!09FLkVCgUe0I&gu!O~y[0dNZpgQdU:0)QwP2Tgz+1)vx+4x0c#3W2(09X0=f",
    "6=uKzI&1+TErscjboc?5PzYln:F=-rs0@wH)8GpLL:bJ1sK6Ehs1+FlQGhT4K#MX5s]mjHfC?*^P5]sfKq$x?tO39jhe3!sSOdT,4bu:H=CSfa69ypa-1B=1",
    "EzCjHz#-*7F@;p@fJ6eIA~6S90FVVx:S7MF0Wb=^?f)1QU2Cu+2s:$.^M,3x5QqQ&[1x/k=Bjb*=9rc3,~a#r.J;FA^NsC00SkbG,r@(G^NsB~K:z;(191%;",
    "z$t;25ChD;m%uau2z40)FMwzQ-4w1;V*t.uK=esR&H/Cpfq2XuoC9DJ0jZcdI0nEa0K+hIa1DS.3x-6kU:pF9Ck(-Oz&HUMJ]g0XfOG.ILNf.90N=00AZ8A4",
    "0pJM1kjxzB1E3Ot5tup52Y=Gq6EJhQ4**IBMquY~9][#a48hM_J?:&hnS,9d00QtbGY36=@ykaYW)6P.5DNgv%pCpz02G2Cm?usqfG7r8FmyNofK:w1VCXOa",
    "0I~_P!O,9W0Zb3fgQ36%0*Ege2StDk1psw34vzpB3Zd*^9TosU6oJUhI!pk7F9&Imba(+kTL8l@/[aHTvIT_.(%/RFd@0VSrN9gUpk5gROMn~#=Q*SFmjFNo",
    "K~!W8HUNMN!N^xRYylt?gSn78@yRyK1(P6j=C5)/1I9q.-0pk%2MmGJz!m];eHeqNfG[5+@%R1j0AK~+a$*jr0MH5]V8k6x0l*Z4X?1+k1Ar/ogAjFC2mn.D",
    "#vtmj5CF6k%t6**AOS/L7/x;8NCKD,Fb7$HkOh$J8W6JpsyWA?9bC=d]ysc@C-$Kd]CNO4^NsB^%mA1V2p^9gMJ=UGI:j(OC5KUva[*-,M,2lY.;syvhyo?H",
    "%wQS,1U._wn7_pxU/taGGk^CUU.=+]X8@m)f&63+&H/y)K,^n6tOI_&gK3yKcn1I=4f7y#unqu85awX!U:yLG0Sv*-z&ZgaP#J=pfOrBR5-F%o0PqA5d_a/F",
    "0pJOMB+MM]1K.*Z*?oKx2f!nT!!UEW4_eSuhCt[/006EZ%)!rK00CSK8H1m^1OlKkGY3I]2nA3qWDbJ:5DLNQ%pC:*Ko:yJm?vH)z$yaaAaqy&fLsj2K.ID*",
    "0J0rs!O:s;0dNP51EatQ0@b*[2S.Pu1wf%P4vzpJ3jw=j9VP%?7X!%1I$Qw2E&~aWbeI8vUkD:0:2L#prWHm&(@jbyU.QnVrN9sYfEJkpO=Jf.-7c+Gp8!Y&",
    "Kq6!gJ?,K!f(XPNYym(Ohrx(C7y^$+4#N.2a0P%/4yGXLU/0AWAk0D3z#0K$K$wH6fHVTw3NZ&&0C)wkreY4K0PqW7WW*g@0st3)nSeUH1VAnZlK?#i2!LG-",
    "L7=vU:J69q0ntqO^L5yS1Hb;O^JT,#1?=s50PJJ]:qr5@^NsB*$pHjEgQ.1=G6yiG&-$==W)52bpa~!x$Q-H2KoWuokU4w.fG36dFmo6NfI^UOK.01@0Dv9l",
    "fz03/0WdU,1DU[$0yusd2Q[3f1n_K54r:752:=JX9Nq!Y5[YNIIlKd)A%:_tb9e@pPXHq=/P(X]m.Wbo&fp#Z3.r$CoxnT+XndIiJAixwK*%x&cL4YVA:;EZ",
    "@5tt+0L-uB[~UzJ2kDSG@y7Pd0-4c.FaUsA6h/Vk,~j,x49vmLzytwkQkesxfCvJpzcL3w01yRm+GGxg05A(,@]bd/0ALrwd5_6R0RSol6CiY00sv47CP3)$",
    "1pv4jjDgZ%3-^FT83Uuh7y[gCG6zY3Fa.z$WDb[Aa0@6d$Q::K02V,Kh&o&W04xTv5OlZ#09FrEAnC9K0JIrKLDOIg0YEPdgQvg_0+:-l2Ty/31z=K!4x.2A",
    "3m]Bl9X.fS7eUCxI,CK3DuMxsbvOe+S[YI8:Tm_Dv-Za[)nE.)Kr@q%s/yurfJK,CRe(SO0M#%DvjB(%ZH5]U&Q6(mEPx!$^Ns8KSpYl#^Ns5^-(5:i[T1l3",
    "^NsC0N[V9dm!_1VG6z@u&-$TxWDZ*ZkO;6$$Q,=@KoLN6kU4AvfFcGdAafW7fJF-4K-^$F0E!W2fy[hV0W:ho1DU[!0%%N[2Qz;d1d!x14r:752^.En9M%EA",
    "5QEIfIlKdaBm/RKb65vJKmZdk/P(X]k]!lC&R[w=AT11moWME(ID8ocJAixw(6_,OcL4ANAwFad;g8)!gJ]Sc:-M212XT,&@y=ou2NNK3umAv1A7()3U-zN8",
    "Gt7a^zybkmQW*oFfCvJ_YcdBx01yRmB4iGO03ZtC?vE3!0ALhCiI6%h0KhH*6CiXr0svSA/0NDM1OT)S41v+$3ITKy83Uuh6avU9G6zY3Fa,cAWDb)6a0;&^",
    "$Q:pC-1s^#h&o&Vz%GVC5OlZ!08t9lAn9,f0HPPBLDOIf0dNcqgQdU]0?mv*2Ty.~1)x;j4xa!_3ZOJ%9X.fC6+pPeI*b8-C.mE.br/HxQ4d1?:Tm]twim@#",
    ")Zh*Pd=zgws/yopm@L]URe(GKph++Xs]nunQrI34&km0[Km-I!^NVVq06YKx^Nj3-0C)fY^NH)u!2kdM?ZG~ufB*mgA^M37K:z=z?//ga%c-caC/85&mcTLr",
    "C/ZzfEr4hOuxBy]UjWbqAx2~l#sQ!RfN01Zd-:rd1@@WkI0nEX1Ct.gFb#lB55@:^-2Qv#FU*0/z&HUYNtpwhfN%mhbTS7u0O$nZHe;QK0l*0%9LOBr1E3JX",
    "0gySo2Y=1m?B]AW4**RF/0N8#9srmN%z=5eJOLCX83Ucbd-(x)G6y^;00m&AWDa[(=Cm=e$Q.;o02P9CkU9JSKrDmNAanQtfKUWOK.DrP0J00FfzV(90YDK9",
    "1E9bJ0[N8&2Sb1i1(1I,4vPR73SsJE9S#667J#tGIxGNyDS?;Dba(*(QUHS:/.ou7q#9,*(clFDd@D^8q[(XT/vx;rNq[svpvW,;mjE~gp-%%LE&zZF0i;to",
    "Tmb+S0U3xoxB:tz1QQT+umpfw0%joTU.v=T28/.^z!m]qZkPk7fGh%,._e3O09XYeOkfV90Kf~Oyucks0iYHEF=QRZ1As0Ba]zTX2LM^G.?bw&4*.9ZL&6nc",
    "(7PbngNT];^L/p42!H;oe^FFT^NsC09E2PX^NsBI2sj7,^NeM60H6Q/9smx/Ab;y10.?2J-FR%of&_J3%U~J+7(GlumcTLrARn0nFMwzQpcpa,UjWbqpa5hJ",
    "z5%cZz^hDXi~~RugW,=lI0nEY1=j.ta1H/Z1m,~I-2Qv*8H^C.z&HT_DwzYCfOG,~crphy0N=0Wu4E2x0niAbG]@v=1Hco4S&%u*2Y=Dkb0Bkg4**UHra.R#",
    "9sq.441vzzJ?:gInFF1[d-&lQG6y;/00oetWDb7,0199.$Q.;nAQwRhkU9JSKrH_aAanQtfLsHUK.F;40ImzBLD1j/0em$KgP@0!0)TuN2Sb1i1-8CL4vPR7",
    "3IW@/9TosU7DBwlIxGNyEry^pba(+kUJ4Ts/.ou7tQN)~(qIMvSRhP6q[(dV/p~qgNq[svplLA&mjFNoVZdMxCIEm7K*+/$Yykil0HKIF*aCnk3*!KEumpfo",
    "6Gi~(U.&_WDa,,Wz!m]qO&9~GfGh&^AutC~0AK_h?k5F30MHA,-J@VD0l*eOS$H~_1Ar,q0Fz"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 160 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block020
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block021
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005HT^Y05hOA00001yp)6,^NsC0[6&oH^NsC0O#l#w^Nr:-z+nIX01*L+fW!bu5I]f(irX$^b&7a-Ne;p+.**EZfEnf:%U~G*",
    "Bn6Ctm%uau7.,t5FMwzQK-^(AUjWzyfF5KH#sQ!Rfjr0=oC9DJ2Dyki7zY3+023f]a1DS=2@[[1U:pF33XFlxz&ZgaBpCymfN%l-CNc*%0O$nJBxDY60pJNh",
    "#K-[p1E3RtagaI82Y=1g-~-aG4_eVrCP3$K9][vF%z=6_J?:&P83Ufc00M]%F$X.:00rRUVh(!%01H84$Q.;nAQgb*kU9(ifG:by5Of#,08^KbAm]J@0HhtJ",
    "LD1j/0eCbFgQ36%0?mv*2Sb1i1z=i+4vPRF3ZVXC9TosU6#[JiIy;Y;D_!,_ba(,PTLJ;R/.ou7whJa8(qIPwWERXprN9mWkZG6$Nq[&z(5x?AlK;-k0rFrD",
    "HUNMMf,JxtTme8AgYkem*aAQ*3UdH,=CATd1LgqfU.&_Q1k3=[z!m]S7#IVmfG[5MEHDRA0B8kpU^tTV0N=LuU@2p4T-/oe2s?2p^Nr@K5O=Fo^M2ue06+i#",
    ";6d$v^NsB%IsgTKkOC0?2p_&JMlDNxIdwz*CIexJa.~RSP78w&.**F?njPjK%itLREH#Wlm%uau7+#ozFMw.Uz~eCoV*t.u0g@=4#sRPh!tlf#j01oZ0m+a#",
    "SO&l#3/.G=a1H/X9mXK$U:pFFGz:w@z&ZgK1sMaHfOG,;FER%/0O$m8aAFQ~0pJNCaKs$m1HceNv5+~-2f!o%-_CPW4**0B#vtc#0068Q3@-G^J?:6hn1i0c",
    "00Qt=F$X.:2nC;%Vh(/*5DTGT#2o$rAQ!:lh&lWKfG!0Y5Of#,0ACCfAn0%b0H@H=LC^0W0Z.kUgQ36%0@Z:(2StDo1t3f=4vPRF3P8YO9UcHs6oYKQIxGO7",
    "D_rH&beI8vRREI?/[aHTs1has(clLFd?ijNrN9mWm?&B)Nq[?%-BhbqmjFNofO/pKE&z_U!EnGGYym(P0HJ@7*aCnk0Yd.E=CATS9!22k-0yq$IZMIQz!(8g",
    "QWt_$fHVT/Qx6DHPc?IyLJrbq^NcJ2I0yg#@.IoucmMzY?7bMS5C8xF[WgTs^NsB=9RLEqNC0SncpLx(^NKAS06YKx^NVFgAcz0^EWD#I-1wSAk[]&@%U~G*",
    "EF-W8mcTLrU?^$DEr4hO5Uw!;UjWbqVJKn@z5%ca!wAG2i~~Rt1#yTu7zV&22vZPqFb#k_7$zX*-2Z#gB_@rgz&HUkWf+5*fN%m(2QmjW0O$lT2x1Oz0ni9R",
    "sKgxB1E3JX(TF*[2Y=05!w@;r4**UJW+3M.9sryX%t6jzJ?:gln1h^bd-(ZOF$X(.00khrVh(!%01IIj#2oej02BdOh&k*4KrDm75OeqdfK:?TAm_gv0KN]U",
    "LC^0V0dNk;gP@0!0[LbI2SI/g1=J8~4u/333ILX39TosU6u:aVIxGNyDhA.zbXWmEUk]T2/.ou7q8P:i(clIETp.hrqreOSh).XUNq[&zfN3xXlK;mcK-mEy",
    "E&zZFL%@TpOaTBEf?mR4*aAQ,4RY]wa0LKV8D,$.U.v=XIE%s4z!m]SRhNUOfG[61U=r$x0AK^mnjR3Jo;tj)gdKFv^NOoHfRF$G]@Ow^^NsB_=B^;5^NsBv",
    "-0QtA^NsBb20#pdg5UtO=0Ra@fB*mgZyq2A^NsC0]yabq^NsB~I1oS^[kL6]5Oqq9fJ@4eAmwlj0G15~LCatn0Vos.gO.QF0x(3F2QPqV1fXp(4qpJ!2w.pU",
    "9KHdt6M@uHIgA5fB;W.qb2tXTKm,F2._eNbh!]p7&0re.AS/v4n!q]%5IUHHHGpseAXPC3YXIm3p#WkI,T__EL8!zWyaT[zgi(k&m.NC(1(OhSFb=Dg5Jn*9",
    "-2!]r7^cP/z&,&aMHqvffB*uBR51rV000G$JYo)e000VLM8q8S03a2C=rXJ606-4MqY!iW0RUVBCIIL#0sy/h%t6oK1@4^P7z3fe3.B@bFb6^[AO$eTU/D[:",
    "Knua1z#SF.pclf@fI2JyKrRKr0Cac(fL8_&0O-=n0I&.j0ny+G0b~_-gQUO/0.d_)2S.P)1pwnO4wC:l3ScB)9WDTn6+.k%I$QxDE]0inbl3ubPzi$Y:97R/",
    "whYDK(@jk#a1@hIC%@f~OCyJbGbff#o*=TQ^Ns9lJVFlt^Ns7.c!VAQ^Ns2]0JsnT-hG:J^NsB@9Du;9=Nhi9^M2#G0Pp^*^LNys0pI[s^Ig0Iga7~kvIGzb",
    "j-MDC#2lKXAQFHqh&fyXfFS~T5OUZCfJOqdAmy+O0D/u:LCfG80UQ)egO^WI0tgP62QPqV1YiO&4qpJ+2tgoX9L=o,5P]&tIh+H4AcA3tb2tY8P67iE/5P)G",
    "f(nKp&0rk:1PTm6n!q:#AT*eRH,LBoz.MzUa]%ZBpb%mX,T~kUfZ)U&%md&Pf~kl(xCekE0?.-Ka1Ve,0R^xF,~a%m2TVcEzyJYkewYKEfB*vM9We(z00-$-",
    "$Y2hC01yg+.iH&M06,Oj=qjt_0Dvq8Qvh=r0f1Bwh5+br0^2_Zi~,PK2mwSR7z3fe5CXVVFb73^AO!$vU/E7@U.-szz#SF.pcDZRfI2(;fGGmm=N_2~fL]([",
    "-OOuJ0KOE30ny+G0b~ITgQdU@0?mUx2T6b+1t5ek4wnE(3*fk39WDT%6v1e[I&1+zE&%CxgxCVW!4x3yCT((c@k.wn^NsBz;+8KP^NsBj,VlSo^NsA^E&~Vu",
    "R)[2d^NsB@ATWRbz78M.^Nmb@fF1w-^NMPm06YKx^M@~s0C)fY^M2yK0H6Q/1P~X9s__gy9pa?K5Ch1,Ia~uEB7s4Oa=YnyOaTKB.**F?iXCPE%U~J+Fb0f4",
    "m%uauC.7RSFMw.Upgl1MV*uC$fGA/P#sRPhL#V(Uj00d10QrbHI0pbH1d^YRunqu72F4)fU:yLS0!%?8z&Zf]ZI_a?fOG-F[Y-DI0O$ljVqy+&0pJKAP]bVO",
    "1K.z.p=2Ee2Y=98lK?v/4_eV%1@0,9005]P3.1vI00C=27z3Wb00N+6Fb6$/2n9gnU/Du(5DI^Oz#R4fKokRXfI18SfG7nK0CX4tfK&%V0O&9Q0HO#60nlIr",
    "0bCXg1EIhM0+/)y2StDo1yD6G4vPRN3jhjW9Tosk6hLsmIy;ZtEQZN/ba(,PTn3Wx/&%ETxEDp:(qIPwd:u/]q[(dVfF:7%Nq]5*AWkm@mjFlwASzxCE&z_V",
    "0DQb1Yyn?tx![z0GdUP$q7ZZw^Nr&.L;G^~^Nrg#00BS$001Hb/]g[G^NsBt4j:0V^KGvB9smFT^Gm(FJOBUx^NEf-AOHXV;t_o~^NsB]Apiou&:(.,?./OY",
    "0O;gZ0Du^B0m^SR0VplZ1C@uu0(fnh2Q7eP1Te!e4qE[w3BUqk9KHdd5d)mSIeY@PCV+]Ea~KA^O9?8D.;s!FmI3A.%,^aUEI,TvnZP&!cx#vgGk^ac00%J#",
    "YXIm30kU8Y)&bB70.6FstOKAE2H_7;cn3fu07DRSFb=Du5~cv:-2!],C[.v(z&rsAXP5(/fP4Z@voHrc000FLh+qzP000ZYIKUkC000z%X=EKG06,_NlK?wr",
    "0Dw?lrU2*g0syuPi~,N!1OY=D7z3cd2m-s^Fb6;?7zH2_U/D),KnuW3yd4ezfE5FzfI1uiKqvq)=N[%KfLRR?-OMXd0Hhg(!O[Fa0elw/gQCC-0=z%a2T6b&",
    "1:id[4vzph3V-k/9UcIH76ACXI$Qw&Du(%RbeIA@Qw@r432+4flt$s.Oy1+o]s/+N^NsBn]1Ah[^NsBL948U~]y*S?U-qFAeGm^U^NrpzLBRk2^Igw$1Hb;O",
    "^L4e%0ssI1e.DB*^NsC00O0?5^NHVJ0l)wM8Uzq94zCwwz#M9+AQ1wffH@.PfFlHn0CKnnfJzJV0Oha=0D/[_0n1.,0XQ^x1DC)w0ys682Q7eX1i.Dn4r2h/",
    "2@b_F9L52#5JHf?IgA5fAO?93b2tY8N(z$z/5P)GiV.c2%,^gWEGY~Dn!q:#aC4XgH,LBoAgVA2Zvf~7VGdvp,T~kU!C1f;yaT[z2AP04xCg)[1-YSyFb]xB",
    "52gU-,~a%i4vYcLz&,&SI2Z$+fCK]gLof$D00-%_o;s4p01yjcRKOhm03a2:v3NQB0DvloQvh=L0f1crCIIL#0^2B0OTp0K1@4+n7lWX]5CZUgF9$@]C.Q:2",
    "UJi!.Pzs;Syd4$*pcFwscseWqz$/6K=N];q09pd#!07M-0H@_&fzjXx0cbPJgQLI=0/NVh2TOn-1wfiEFwYn"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 168 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block021
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block022
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005J5Bo!GFv&00000]8)$@^NsB_@?_W:^NsB^fxrMS^Kr7o2:.]8qmlv$^Ns9lTtE*0^Ns9#05~WA^NVV&0C)fY^M:di0e_Dh",
    "8~@Ob5D&_&*UdTvs-J(vLMXr-Tmv8wgVBIFxCVeD39^rlund4h5JmvyU:X3F7YqT*z%&6IA(#V_fNTO@$_k5l0N4c3L^@hM0k8-R-J@Tl17HyW*;:8W2LK/f",
    "!vJ#@4gg9AMgZn-8~~mbOaaYcIsptL7z3KXbOKl_Fb6e&=C0y$U/D8p-0YkGz#QHIzz~4sfH_Maz$F6N0CSiJfItT0-OB4-0E[_m0nT6@0Z19lgPy.u0:F6_",
    "2RncO1wafi4toFy3xFtK9R2@h6~o_XIs5/XC.Z_zbNB#&R1C84/r92Qq!Xp!&^m[qNH0slp_+@MkV6,PLx2zhz(+3!hX5c2-GA9#764ES0OY(KEC9e10daUb",
    "cmaSZ3sT?8umb:47zM!S-0FM]G^Pd_zz@jIEEfZ$fFJ@sEe]As9~NxDL/IYJ^NlN]I4A%A]du7fPyhe@c:%xx^Nry(kORN_^Np.[AP0Z]^Nn2x0ucZI]yue_",
    "KmY&#zyS~#04f6qNC6NS1P_lMvv*_$9O^mB5P@([Ia~uECW4uOa.~S7Ndgl9.!_sunhQn%%U~J+Bo9mhmcTRt7(EyRFMw.UU@:wnUjWbqK;YzB#sR.x!~DD)",
    "d-;$-gaLp#I0pbD1@J.da1H/P24(/_-2Z#)7fb/nz&Zf]7Z;MYfOG-73NQyX0O$k&]9q1i0pJMWOu!uG1K.(:$$&Y$2Y=300pI(W0cZ(~gPp(t0uXW+2Rnd#",
    "1rW(E4tD;u3jvB/9QFVJ6hgebIqU!+DF!)sbNB#&RtVDY/kNglx)H@T&^m=pbRdhtpuh+Lz&sa&Lx2ndzzr[4g8(1_zz^*z4gf$40I.9rEC8SsfoXU-cmaSc",
    "3sT?8umb:552e89U.LrNBnyGjzzzXuEf)i$fFJ?ZDGvxozY%O5L/IAB^Nma3h#mj[^Ni^*Fn^C5/Q)AE^NsBT?biBT^NsA//pYAw^Ns9@a9#ud@5OkY5C8xF",
    ":e:Jy^NsB]1c(AZ0K@H$1Ox$7b/qD52&*5ha6~W%R]+Qa-67jut?tq.Ks3M]TmwK5f)Ri=*am.j0kZ&dunhoD2qpmK-2Hp$Hp][wz%~I0B?U#ifNTN)FE9r&",
    "0N4beC_0j@0l)^V$iN)N1Aq_gk$?dz2S6r(g79,V4gf.9#sKDU9RP;53&G9cJOK.mm--);cmgN@F9$b(=B^:#UJh:n-0dADyd35M02Tv;csa_fz$OO~=N:8a",
    "09Xs6-OB4v0Im:)!Oq^S0c.QwgPy.w0,!w;2R(oU1rUBO4u1d$3ZN[r9QFVp7s1%PIt&0]D_m]FbQl1=Q2+w)/r93*tN_&f(BK3BL?(=/p_+@M&~z6A#eft7",
    "B)A:@0KgQ15pX&j0e~)q!r*jx1Atcqf#C=7-i-A6fyvCv^L=!ggTMd(^M%f?2Y:(n]~rY*1ONa3ycC2S^NsB^cqs=w^NsB?35Wo]/b!/*^NsAf8h^@h1QY;#",
    ",JRuuR-v=OARjOXR]+QafDm8~t?tq.gN(c!Tmv8y24Q$PxCVeH4:Is@unhoC1f~Gx-2Qvj0Sp1lz%~Ieau.V@fNTP21uzFM0N4Zo&Rz~.0l*1i48R/51Ar00",
    ":3BJu2LK/jqVRJ#4uC,nCE(@89RP$Ji?0ucIsptU7lWF:cmh~yF9$b(=C4AVUJh:n=CbpXyd35M-1Pm/csa_iz#=ZT=N.^409Oct-OB4v0JsdL!Oq^S0Z.,G",
    "gPy.w0+1k/2R(oU1waWe4toFy3t(Vg9R2@x6u^JjIt&0]EQUF7bNB$jRt#d[@%H#0QkMh2fDi(pr!EIW04N2Zcw7#P08k2GJh&YW0KgUj(QrB_0l+H&aNvYk",
    "aFfE7AmnCX^NZ17LEr!X^NqEH0e_Dhgd76?^Nnf10AK(AXaIx?^NqCxKotM~0_z-A03;9Opdf&r?:w)H-O^vq0FoOe0m=(*0W.,OgO$KC0!T@12PuGL1mMaq",
    "4p#us2qEHL9JT;V5[!$fIcx(!A@bv%a=YodMGi9X.;s!Fj2A[V%itRTI5o;[n7_pxKwTGuF=SIaP=XRbV*ua-0d[&v&H/y(1AM$3tOKACgK2m.I0rx:2omsf",
    "unvGk7G:b(-2r:$Aj[qcz&rsYPZxumfP4ZlEH4K+0QdyZfL-!70q@Yxl)N0~000yLQFuAr001b1Lhy6g0Dx8ih2ZCK0RW%=3xUsI0s%,m7XzNa2m-W0E(bq/",
    "7zJR*Tn:K#APd2AxE%%nfEGfua5=YC04W23-B*)P09Xc6!02!S0J-Z,fzaRu0c-RU1ERnR0.Z/b2t^Mx95GZ5MrN,Betbd:^NsC0Jotni^NsC0qc8v$0SFKR",
    "^8K3(DgXcf2mtiJZyNwXD&*;]EsMd=z%l?.LYIS,fM5bh$S(&e0MG-/mR/550gwqGP[n(b13(kQk$5;527n;3qVRIq4FF9D1:ohd8vukCi?0p@HUT?%7lW6-",
    "YyxOCF9$Dx,~::hUJhdbzzBhIyd2H_fD*wVcsYy%Kp_-3=N,xPfItL7-O1_+0D/sq!OdVD0W2U(gPXuS0%#^f2RDFt1VAe.4sQVX2-hod9OeP/5I^tOIm[p#",
    "C.l:nbC:[CUJqj6/WqZ3r~oD4&tL!mWI2n0p1/YDs9l!:J%9)TP/YQ8djJpx-R-+1]s15fLVUO!3-.vj0^]@C7y!U80_^kLFaiKt2c?L1,~^Av084;-zz6^+",
    "ZWe/~fEWU_Q4R/0UjQ5zLJmS?^NkDggdP9;^Ngyf02lxN:trC]^NsB.AOk]w5P+To?8Bp-pa1]/B!J8TfdC;4y?c?I)qr)A2&LfS-28jd8%x2,z%l@WP8Wle",
    "fMfzNelG@r0LTP=%w7&x0iX$hB)lB113(Z0ad.gw2EZl*lJIia4FF98W#Hwo8vu$9i?0p@H~^DF7lW9.Yywy?F9$Jz,~;btUJhdbzzBdgyd1?:pc26,csZN]",
    "Kqi9[=N,xPfI^Z?-O4Ln0E7Ys!OdVE0T2gEgPXuS0tg0^2RDFx1TYsb4s!tb2-szB9OeP/76R.JIm[e6ErwZebGQHiQwjp$/WqZ3xD_.q&tL%nXdp^0p1/eF",
    "s3I2wJ%9uPU_[Q0e*hQ,K*C%O1?@S%1H[l)[~YAV2k~e*7y$q*03zUYZ~@2U8Rekp,~^AtQ,gvKgZ~c85QC7J^NpnVAqRi^^Nnn=3;KjhgWv#2K:!?A^2_]S",
    "^NsB?2dV(;1GWb!^NsAgx&#pa&a+p=yd8;MAP~TqcsV/+KqrE?=N$;2fJg@z-N==(0G.Km!OCD60Td7mgO$KE0zfa92Q7eT1Yk[s4qE[&3BW:L9JT;V5kV_x",
    "IeY@PCxa1qa~KA^MgT(a.;s#wjsu0=%wQY.BoIr%nZP&!I1rbEGk^mgAoDH.X8[B~U-.ta)&bB7!-rWftOLLihxu;hcn5$Y4AS6p=DBh$93]Z!U:?XAAd7*]",
    "zyJYAU:5@MfP4aYXD$aj000H:SX:Ts01yfR@@!SQ03Z^qIdD1L06,]$a?Q2/0RUeD1-FR90sy82i$Txe1@4MsmV/+b3.CIgEeAn:AO*0]S[LE%Knp:D09mF"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 176 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block022
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block023
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm6c7vu04N^B000005J5Boz.zQv00001]#1k.^NsB^]HX]#^NsB[NI_5/^NqnF2!Q^pr~ncG1VUf]q5/:A^Ns6602BZJ37[bHus8q@^N8mO0C)fY",
    "^MT(U0Pp^*^LNnzf*/3;uKC*lmsWAsFa]TcCxB!E=G&n3Qvk:Wpd4NfrU8%$fWW*QTmv8xfXR3]xCVeB03z?ma18)Y1O;#bU:X355zE2Lz%~IiZkGd:fNTN~",
    "?)3f30N4bOMqUnI0l*2s]J0#(1Ar3)nQ%Fb2LL0665w+f4uDJ#Wx(ce9RQpd3xUkwIsqIvmjjx:bOIn+E(bM$=C1O%Tn/vl=CboSxE$UA-1WU1a5/mKz#]_]",
    "-B%M.08j:Uz~;Xk0JsdrLC)X+0en8o1DwDB0-nXH2R(oU1:hzw4toF)3L(H+9QFVZ7XtvaIqU#nF9#uLbQl1DSqc)+/kNjmpb^x(5MTrV/u!iMnV.aT*$](~",
    "^NsAwLJkT4^NdWO02__R[yvo/^NsB+1VjN_q5/:g^NnkLfP4S]ZGpi1^NrmYkORN_^NrltAP0Z]^NqZ93;Kjhx3D09nsu.Z1-FoB832GCi,F1DG65(t7Xy:P",
    "WCCb(F9#[r$OJGIUJh3Ppb5YLxE!tlKoCQ0a5,E9fF@5r-BwdofK3guz~!(F0FEA^fy:^.0T4F_1DC)y0w[FQ2QPqZ1R&Bb4r2h^2@fEG9L=pI5[o~jIgA5.",
    "A%!@[b2tY-MGG;E/CBTcf)WM5&0rn;Fc,?#n!r2(NHmuNH,LBokX9_SZvglNK(bs8.?k]s0Km8$%m4ru2ia&jm-eAT0g~WzZ~%Z%0Y$*)U-qHPF3UmBzytw!",
    "S(byHfCvJBwk,!e01yS:CRz=E05A&SShO7e0ALouC~!gizj=z?5OPy7^NZ:pAn*VG^Nr?KLEr!X^NHZZ2mk-7[G67wFb6.jd!hmm^Ns9!8GuXw1AqXK^Hsx@",
    "2Y:(n^8G;w1ONa3eN/!P^NsB_K:+^Kk7:~$(JN5vEG:(HlfW.mXjK-jCxB!Ea278IR]+QaL3UgYrU9S]17NruTmwK8g@&;UxCVeC2*TiUa18)T9p%8~-2Hp)",
    "Cd+_#z%~ICUY7%wfN%mx!Y&6d0N4Zo&Rh-,0l*2s@@!Rt1Ar5OF:pDI2S6i*g5YyF4uC)hCBWuz9RPq33xUmGIsq?S7Xz8Vcmfa]E(bM$@yoXJTn/vl=CX1z",
    "xE$UA-1Pg[XgSOSz$b=c&~umv09g&fpyx0E0InRRLC)X,0dy,%gPp(v0=ym12RncS1-B^d4toF)3c(6m9R2@x7r^JxLHqz.+rk)dlQ+Ls].08q^NsB]]bV5T",
    "^NsB@4im(G^G(Bk6aWAJ4glx;*0exE^NsBjKOh8udnLd)^NsB_@W_TS^NsC0fPx1.*K+IS1BX[G0vJ&j2Pc4F1OU)34pRWg2!PaF9G(G;5kn,nIa~uEAcKi-",
    "a+n5yObGJe.!_uEjuwT$%U~J+C;,pRmcTXvFgTY3Er4tS=PjS~UjWzy-Ido_z5%ca0u-C$j01oYg6VKM7zY3$2U6g3a1MY?0p,BvU:yLO6N[b&z&Zgi1D6Au",
    "fOrBhMlJ@40PqALzFH1%0pJKBw6q,71K.)v=n^[[2f!i)!q9Vg0031D#h~Xf006ie%R$cI00C;p7K5C;1On(fEeAV*2nAq%S[K:vAPQivv:f&TKoo#*a6#+.",
    "Hs9g?a;:=x[S5_uKmY&#!U%!F^NsB%4iEx/]~i!TBme*Z5D.fa^MK?J0U!VW(%b[x^NsB*j35Vp^NsAw7(fpH^Ns9#Fn_HZ^Ns5^zyM$WJ^GH&Dli~[v,RV-",
    "Wx(qd832kA%Yn(=FaZP:mjjc)XaaCaE(a,q$OMpKTn.wJkO?THxE!tlKoNn/a5,E9z$1du-BvSI06+#Jz~!(F0G.fNfy,bU0X!EA1DC)y0x%^*2QPqd1VCFZ",
    "4r2h^3E)~:9L52@5kLgEIgA5.AO^66a~KCeM*^^=/CBTcf&t~g&0rn;95+irn!r2(cvY5zHGp?mFv2YdZvglN-W%0j,U09k!jQBa%m4rv19=mUm-eAM1Cr2l",
    "FaQ8h3T2;=,~j,v5([1jzybkec$Nd6fCvJpJ[M-wf8r~PL/IwR^Nh/eh#mj[^NZ/w02lxNm-oR#0CWZqnjj$s^NrCi2L/EC^KDc14*&oE]y$Ja9smFT]Jx,o",
    "7ytkN1OVUw^Nr6j0fYbl0O$,)tN;,r1/se*7Xy)3WCCClE(axm$OO.tTn.kFkO+X*xE!VdAQ6Eua5+o?fF%Qo-BvSI07wL)z~yia0FVTQLCWA70XRQP1C@uu",
    "0zfhs2QPqZ1fT?j4qE[&31F~X9L52@5ku6pIeY@vA%FpJa~KBzOAW%%._eNbkRN5B%,^gWJTl8cnZP-$7*!U7Gk^ykP?&EmYXI-BArM*))&bxNLTt1gyaV78",
    "gE;q9cn82G1@ID;Fb]xD2PL5AU-qHR3JXEbzybk44i.x)fCK[N.17a^00-%pcpMOSkGwX3h#cI?^NT7(a1a0g?YkJh=Bjb*:*z#4KmY&#01JQt1tb9J1P_p[",
    "]~tEi9smFT]]IYsJOBUx]eBq$^NsC000KZ=0O$,K2mk?q+vvLj)m,-q-rdz*mH~hX!L+y:OamYj0AX,Bcm@Zr0#e]^Fbsf60mZ/OU:X352+M)Wz%&5_0T%.6",
    "fM?0pEiMNu0N4Z^:].;60iX%NM7SKb17H)tnP=qD2LL9Ag3xmK4ggIIWuWEo8~_@Q3qj0aH~_0k7K50-bOIPmEeA1x/mfx.S[KFb-0eI-v:eU:z!3s8XgRC]",
    "fFp!q&~tbPfItI+pysd,0Ez_hLCxSF0Wb?8gPg!V0:_)O2RVQM1%U7=4s!qq3ISMHAm#u7FTCV9:6kxjdifAJ^NsB?@3^Kh^NsB-:*PT1^NsBv013c.0U$7Z",
    "24Dz)[=Q%$^NsB_]qg]J^NsB/[]V%c^NsBz@s9X;^NsBj/m3O2^Nr,.02BZJKmkw~R39J&2muiQqho-tuII3QA1((n0Kf!*6kHBZ0gwrRoU^OC10WIu=n^@b",
    "20$T)a;o-?4FE+BWx(Yy8UTg;3qi[=GyyC*mjji+YyxNiEe9/t&-):$S[JqLunB;4v:d(xfDr-]XgO:H040YR&~q3E07VEwpylum0GbgcLCjzr0X!y4gPFiO",
    "0yrO*2Qh$j1mKM/4r:7L2^%[59M%Eg5x_IhIjjS~AP2c%b65v_PytfV/I]Ujm:dOw&EOvZWH?ffoWKA9=Ku%rIe,8H"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 184 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block023
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block024
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000001poj5000005K%M&VG6P?00001z3hk@^NsC0[[HjX^NsC0z+eC[0Ne%@4gd#8](qH(9smFT^9^L!JOBUx^9]Z]cmMzY]Qsf/^NsC0fS(D4",
    "@MHF@^NsB;5!3.S5C9_V0R#*Iu$7wW2YRm41n^Et4od*Q2tmwR9G(G;5W=@#IXnX(A%@[ga+n4]NDUIu.uDBZo*YG:%HSFRG%m^QmB2IsU[iH)D_ZPMkghEU",
    "TL9Pup(t7owgIpS0/Tpsd-=;H1F:j1@y)ir2y)PJFb)7p4CSEaU:yLS5lcbLz&ZgiCzgYlfOG-F9xVqm0O$nJP+AUW0pJLLEU+Bb1Hcf&S!g+&2f!qN?1yR/",
    "4_e1r.$&h!006ocO99Q[J?:?hhXfnI/%v*f2Te0q^G$@b4*&oE^GzLqfB*mg?8[TP^NsB@.pYF&^Np1eAqRi^^Nn0mLJt4[^Nj0ggdP9;^NVSe0AK(AKm:rm",
    "5P.+X=%UW-pa1]/9)!REfB+L9w-jMB73cOQ8pWXK-1~doBa1/Fz%l@Ga~6Y/fMfzliY*5z0LTPzz*,JZ0iX$i5VRbw13(Z$k!U$g27n[kBG7WU4FEs~#h~SI",
    "8vuk73qi^ZHUTIbmV/hSYyv1bEe9[v,~/F5S[J;TzzE.]v:d(xfDnNEXgQ1nKqr9t&~q3EfI^V&faY)x0GJ-^0nFeY0VFbu1DU[)0&r[V2Q[3r1Yor+4r:7T",
    "387M09Nq!&6M=jMLA(RtUL*i$b2L6]?AZqs^NsC0h(W.W^Nq0x1c3klIDjeuKopn)5P.+P[uYt3,~a#r2LRLs^L,v&UH^^8Fc3k2dmY(t&~R$]fJF=Qpycoj",
    "0G1VHLCN450RSRPgOk8A0vIxu2Pc4J1fX:,4pRWg34pp.9Hs%F5&[J6Ia~ukB;Osha=YpIO#@n9.!_vvmIx)F%U~M,BoT]2m%ugw7#Eg.FMx0YkPs~gUjX0)",
    "z#v).#sR.xgTSyHj02z%h6!Lf7zaQh3.AJ&a1MY)8wG&oU:*RFABzFaz&rsIQ.ejnfP4aQO)LjD0Qdxu]u&T#zmpgCgdK#-^NcER2s]7(^NQ!C05AXl5CTA8",
    ":Hs.uNI_X0^NraL0E9pP^Bv2iAOHXV-5z]H2p^9&lW#_7I(2,VAp=Cca##jHKnIf0.nRmtkPKy=$:13PC/bg)lfW@ocrq4)DS&7KU[H(nQvlEeK%[m=t?uG4",
    "z?JqwTmwK80r6,#*apBR4syV9a1DS-1tp-6-2Qvh1B*e+z&HUUaTWuYfN%mpwk!uP0N=1hfLIP+0niCS5U;D?1E3SbabP)^2Y=04(!g?#4**36C4lB^9sryU",
    "ivi7GJOK~_hJ+cw-@a0[2WvAM^1W7F1ONa3eWZjO^NsB^NI_5/^Nqb0Fam%7.Tn5ppaKvd^Np.Q05AXl0R#kgunph#2X3#M1R!xO4od*Y31EU+9F@rq5[eU]",
    "IV/MpA@5U-a(D(nNdmIa.nRoDf(Hel%3v7)AQTHhmB2IsFnpE+DS&7Ka1Jd8R]+/q-ksB3t?uG4L,;:9Yy)5tfN5ws@y+(W3X-HbunmAi7NvmY-2Z#oFN*/o",
    "z&ZgeN)[i]fN%mhcPs_n0O$mO@*f2O0pJK/D6kyP1Hco((O=~82Y;]_-Lw9Od:*(bAnxX2^Ml:MLEr!X^MTGp0e_Dh2tp13^NsAg0Nf_45WojW,]+tL^NsB~",
    "Acugv9Jjwv/9U2VngNBN$lw;NBnOK=lE5$lNG2A8CxB!Ea40PYPXNdSU.z6eo&k?uz-v[6Oanj;hq+)mm.E6$4HCd^Fbx1r9L0d--2HpqGs?+Wz%~IaXqE$&",
    "fNTPIs4NF90N4aDWLOSc0l*2th@D:K1Ar01xnMbL2LL4mV!(444uD7p.$&fe9RP;33jxevIspt16=!@-cmfD~4G1xSylc~a4hCoU]+~cXC-$Kd]Q(F#^NsB[",
    "1R&ra^NrOokO4pc08#)B2$%voL.Arp^NneD1mFMv4p0^Z]~tP1AOHXVk@&,?uy3%.DJ/(h0Kf!bE;N#t0gwscps*a40]]~P8E82y20$SI!oYHP4FF9JWq]/H",
    "832kGivh]tGyyO*76X*PXaX:FEC(xq&-%gBSPoYJun56QupF)dU/V=yU?!d?z##+Sz-f6I08R,4faUNG0Ei960n6YV0SFLF1DC)!0uUn:2Qh$j1dtXi4r2i5",
    "2tnXhAjSdEZ2^N&iJxBJ]n,dO^NsB~[;3&s^NsB~fWQD:fFfW7[;3&l^NsB^5U:G%]#Bv?^NsB~0WJWq6f6f2^Ns9@gaU8:HG]ALJh0cX02VC/O903OVa!+#",
    "mH~hX14ytOECV1B1%Y5WSO!2N3!/bs=C.,N8byHQU:N^KE]g%mz%&62NtOeYfM?16mMjM-0MG:R@E,*A0k8.*NU$8P17H(=QD8Y,2EZYNV!(3v4gg04.$&d^",
    "8~~07ivi2vH~_aGm4lbSbOHc*D+e!t/mfC!3hE"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 192 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block024
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block025
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009Jm000001?=s6000005K%N=z+s#$00000zg&bI^NsB_].#P]^NsB]MqmIhLJklI^NkGZ08]@_0ww]e(E$i3^NkFG0Qdj=1B3:a^CiwxZ~y/Q)B%JB",
    "L$S?EEC&Lyzy!dxSPn,3fCzyqupEv7AQ1w*U?y%UKq3Yiz-bv7fI^vWfaLHD0FV@$0m=(*0W/y51Czis0!T@02P/SR1TaJ@4pRWo2:[TM9IgSd5W$GBIcx)9",
    "CV]bFa=YpINCA;,.**I@k]!ih%U~P-7&!]Tm%umyczqRvF=SUeGJFjPXQ!_:.U$T!^NsC0%!D2P^Ns1d,~bo=-r;VGKmY&#-0~Ap1Ec[X(E$h[^Noz10T/)O",
    "?Gaam^NsB%5ttsoOX3C)#IDG8P@P]m0]]^&F.;0y1??;4vcPg!41hohMS$e6832$Jivh]tG64)9mIIT(WCB.$EC(lm&-(FIckfRCLj@X6.!_uEkOxJ8%HSIS",
    "3/K-GmcTXvKy#IYD_ZbQ=ZT#3TL9Pufz(zGz5&1pgJ7&2d-@2pOW0?ZJbh/~-vjSL^Nr?$#6a)/^Nr&jh/Je#^NrB^00sa5VgN[C4L_vdKw.!hfDr%!;uZCL",
    "^Nr[X$O6y*$Mltf^NsC0fK7niv]R5k7BTi*5ygPv-28j(B8vgYz%T(cI~D@yfMfy;MJxv-0Kf#WuviXD0gwm)1h5:Q13(Y~F.;1727n^1-/pov4FEs@MS$fn",
    "8UUUJO99H=GyymOm4lVQYytptD+eop,~[ahRt]GHunA$r3;RM%k1W(+K;$B,0hzc?00006=_eMc^NsB-h/IXB^Nqa*27v$n7/Q]O0K=;hA1WdT^NsC00Q7(n",
    "8XzGE^Nr?(2m(L.PiuS!^NsC00yqOl$e/+2So@&(FO~zPfM5a[bSwuW0LTP=h*%Cw0e_bqxUd^S10WN;d0-s#20$TzBEWK34FEv_MPTJH832SIO99E;Gywzw",
    "m4lSPYywbqD+ein&-,EORt]GHunFOO3;QxnXst*bI4PdK@.XSdhyVZo2Lr&M00006/%hg4^NsB=(MW-c^NsB.0]]Vk0O?1dzz-%bX[%uU^Ns8K4ZI!y^Ns3x",
    "d6+x=^Nr_W*cm@nkO&Y7e#^$8upBbU01*K6U?yHE03m[Az-ajyfJ?]#faGut0GJ2G!O7qm0VqBSgOb290$6+%2Pc4J1i%6-4pRWo2my9h9G(H769ZJNL0khs",
    ",w&[5?EP~s[vL%V^NsB.@5/X$^NsB#5JG^.002BIkpqAL^NpPB4gvrF]+@_@U-qFA:;A.o^NsB(CLjd/$$$;0+xerxKmY&#hFXAx^NsA^$?i#^^Ns9lG,3^@",
    "^Ns79[UWrmK:$#LNcMWNC4lMH7yy.7%K?yXFaaz876XyMU--n_D+eWj$OJI/Rt[%5kO-x,tQ;*JKof&@SUEfcKqZA)AcA,Xh[Ih;:t/6w@4z~q,~a#r.MN0B",
    "zyJUL&*cyUfB*mg$fpSi0002c$UqJN^NsBLkboWk^NsBLo5(x/000I9!XR(_^NsB=gh22A^Ns5(L(G5weej4J^NsC00]Q=@=BEYp^NsC0g75*S5P(ks[unG#",
    "=Bjb*@4!~R,~a#r&(2GM^NsC0C@]k7McNX$aSJNDN&sTO.ZuiClpMui$lw;NJUt4*lE5+nC_=:~C4giCV6H0%O903OYpeti%wGYQ7y#oe;h2sb^NsB*c!EM7",
    "000~@kOP1K^Noc&AP0Z]^NlS#Kn4H*fWmkTtQ,IY00RLz5I6t-^NH#GAb0/&^M:ZWg8%:j3@uA1!NLG&^M%?t6=UN#H~:)~[2YC-=Bjb*073)-^I?LTgTMd(",
    "^A*#)2Y:(n^9]mg7ytkNz=ZKU;JHuF!PG3H0VFvJgOR]60uX4G2P1%F1hB#=5K92Sb[@2U]LIepFmVC8^MUNq1yBF"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 200 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block025
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block026
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨512, String.intercalate "" [
    "0^8S*009JmB@$-#W+f#h000005J59j!63FO00001ykvwN^NsB_c*zJm^NsB^=sbdC^NsB=00JOCV7Y(^f*/Gy5g-%C03ri0q.^p=^NrOtfI-8;^Nr0f0E55(",
    "^NqD5CkKE3^NqZ!u-2gx0000V3J[t()0eZz97=gJ5.,BiK=0,[T+O%-Q#E?b1BeF8^G$u[2Y:(n^KE8Z5dZ)GVL8^m00000Jj]d~^NsC0G7xZ&^Ns5,WFYVV",
    "^Nr-qFaf]+5dcyHz%YmfLDT;r^I[2agTMd(^M%yB0ssI1o(f0~^NsB~A6f%DR^5zT^NnmqfcgLb[n4c&^NsB;=.ZV7^NsB]]6az:001B$5QBgK^Nn/lAqRi^",
    "^NkFOE@46;?x@b4^NsB-2)F~E;f~S#^E:oH^NsA/q5/-8^Ns8K05_K#^Nnf!4R8PdAb=:f]%%^h^NsC0fx,nR^LgVCgTMd(^L4@=2Y:(n^KF/05dZ)Gz_4&$",
    "00001eV~LK^NsB_dqD@0^NsB]zyc8-Fays4]&Sc)^NsB?]U8u[^NsB^M;t@p^NraCU__H/3.uOk*tP(^^NsBXrVeHQ^Nh.#d:#M)^Np,b@&fjq^Ned-=OS@J",
    "^NZ.yArJrm2nt@ezyJUM:);n%zyJUL,=y/r^NsC0h/3sxfCE4Pa)1M#^MsJR=Bjb*:H2?m,~a#r&,DO7zyJULzuSz1^NsC05Pv^*zPK@7^NsC0]z*g~^NsC0",
    "]?.BS^NsB~qu_5l^Ns5@0)ij?04NSXgMa[4^NqVq2Y:(n]^_uZ4*&oE^KB)5FaQ7lfC3O0$V;]zAPPtU2=wEtg+L~lM*+qG^Nr0TfP/sP^NqzO4hjGN]]Dn4",
    "L-wH(NM2F]7ik0t^NsBb:?/@v^NsBr*nA!T^NsAg0XPr-2mwNZ0000y+mM5R^NsA^w-:0A^NsAAZbA.K^Ns7f5Ew8221_R$KxhC&oCm,M@5/Xn^NsBt?_s:j",
    "^NsBT6bA@Z^Np.CftmmR1mq8hEvEzs^NsA/9zYKN^NsBqJb)el^NsAdK:%O:3IPE=zyJUM.Mc:DzyJUL*XWRg^NsC02si))^NQ/m(4YVR0Oyba:._El^Ns4e",
    "zz944^Ns1cAmN^;^Lx=hK0p8e5Fiu4]k@+eJOBUx][o,wcmMzY]@/tV5C8xF"
  ]⟩
def data:Array ℤ:=encoded.decode.getD #[]
set_option maxRecDepth 1000000 in
theorem certified : verified 208 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block026
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
namespace Block027
open DiskCovering.Exact.Certificate
def encoded : CompactStream.Payload:=⟨2560, String.intercalate "" [
    "0^8S*009($B@$-#RV5[Q000005HU0ZK/~dh00001f2=QY^NsC0^5*q,^NsC0WFX*Q^Ns5]KmtGiE&(oe5)N.^^NlO)1RekX^NsAFaaaHU?ZLNh^NsC000001",
    "p$4nq=&05W,~a#r.IhNeKmY&#Ged,g0000GS^A4i^NsBre$Wp80001;7:FDI^Ns2FF%Ucd^Nr?-0+Fx(H~.8I[gk!AkN?MwU:ZaM3;/_MSb!,o]NbSB^NsB.",
    "@P]~k^NsBn3I[p3^NkE;0~i1QloTNS^NZ@jNJIbs0^WYiZ~y/R][WEf=Bjb*^L$Y_fB*mgVg~@1005v_L/FG^^Nj0!h#mj[^NcCHh!@9/U.g0_dI01K4hexl",
    "]/ZNp9smFT^9=_.7ytkN]lE_#^NsB^Du4kWUsenb^NsB~0vrY_EGz@pfB*mh@r;$dfB*mg^BN69^NsC0FerctEdzj^001x_A@o8f^Nq_QL/OM^^Nnk-6c@*h",
    "?P(Vd^NsB^As@*N1#l?VI0@3-](R85cmMzY?!;xvU-qFA@kcmd^NsBbDnJN,!N35,^J%uc#sB~RFnB]i^M@~Q0KfnL07ri4"
  ]⟩
def joined : Array ℤ := encoded.decode.getD #[]
def data : Array ℤ := joined.extract 0 512
def zeroBand : Array ℤ := joined.extract 512 1024
set_option maxRecDepth 1000000 in
theorem certified : verified 216 8 data=true:=by native_decide
attribute [irreducible] data encoded
end Block027

namespace Block028
def data : Array ℤ := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.Block027.zeroBand
set_option maxRecDepth 1000000 in
theorem certified : verified 224 8 data=true:=by native_decide
attribute [irreducible] data
end Block028

namespace Block029
def data : Array ℤ := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.Block027.zeroBand
set_option maxRecDepth 1000000 in
theorem certified : verified 232 8 data=true:=by native_decide
attribute [irreducible] data
end Block029

namespace Block030
def data : Array ℤ := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.Block027.zeroBand
set_option maxRecDepth 1000000 in
theorem certified : verified 240 8 data=true:=by native_decide
attribute [irreducible] data
end Block030

namespace Block031
def data : Array ℤ := DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port.Block027.zeroBand
set_option maxRecDepth 1000000 in
theorem certified : verified 248 8 data=true:=by native_decide
attribute [irreducible] data
end Block031
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
abbrev Strip:=Fin 32
abbrev Part:=Fin 8
def data : Strip→Array ℤ
  | ⟨0,_⟩=>Block000.data
  | ⟨1,_⟩=>Block001.data
  | ⟨2,_⟩=>Block002.data
  | ⟨3,_⟩=>Block003.data
  | ⟨4,_⟩=>Block004.data
  | ⟨5,_⟩=>Block005.data
  | ⟨6,_⟩=>Block006.data
  | ⟨7,_⟩=>Block007.data
  | ⟨8,_⟩=>Block008.data
  | ⟨9,_⟩=>Block009.data
  | ⟨10,_⟩=>Block010.data
  | ⟨11,_⟩=>Block011.data
  | ⟨12,_⟩=>Block012.data
  | ⟨13,_⟩=>Block013.data
  | ⟨14,_⟩=>Block014.data
  | ⟨15,_⟩=>Block015.data
  | ⟨16,_⟩=>Block016.data
  | ⟨17,_⟩=>Block017.data
  | ⟨18,_⟩=>Block018.data
  | ⟨19,_⟩=>Block019.data
  | ⟨20,_⟩=>Block020.data
  | ⟨21,_⟩=>Block021.data
  | ⟨22,_⟩=>Block022.data
  | ⟨23,_⟩=>Block023.data
  | ⟨24,_⟩=>Block024.data
  | ⟨25,_⟩=>Block025.data
  | ⟨26,_⟩=>Block026.data
  | ⟨27,_⟩=>Block027.data
  | ⟨28,_⟩=>Block028.data
  | ⟨29,_⟩=>Block029.data
  | ⟨30,_⟩=>Block030.data
  | _=>Block031.data
theorem valid (i:Strip) : verified (i.val*8) 8 (data i)=true:=by
  fin_cases i
  · exact Block000.certified
  · exact Block001.certified
  · exact Block002.certified
  · exact Block003.certified
  · exact Block004.certified
  · exact Block005.certified
  · exact Block006.certified
  · exact Block007.certified
  · exact Block008.certified
  · exact Block009.certified
  · exact Block010.certified
  · exact Block011.certified
  · exact Block012.certified
  · exact Block013.certified
  · exact Block014.certified
  · exact Block015.certified
  · exact Block016.certified
  · exact Block017.certified
  · exact Block018.certified
  · exact Block019.certified
  · exact Block020.certified
  · exact Block021.certified
  · exact Block022.certified
  · exact Block023.certified
  · exact Block024.certified
  · exact Block025.certified
  · exact Block026.certified
  · exact Block027.certified
  · exact Block028.certified
  · exact Block029.certified
  · exact Block030.certified
  · exact Block031.certified
def stripe (i:Fin 256):Strip:=⟨i.val/8,by have h:=i.isLt;omega⟩
def part (i:Fin 256):Part:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
def recorded (i:Fin 256) (j:Bin):=code (data (stripe i)) (part i).val j
theorem actual_bill (i:Fin 256) (j:Bin):check i j (recorded i j)=true:=by
  have h:=(of_decide_eq_true (valid (stripe i))).2 (part i) j
  have eq:row ((stripe i).val*8) (part i).val=i:=by apply Fin.ext;dsimp [row,stripe,part];omega
  rwa [eq] at h
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Port
