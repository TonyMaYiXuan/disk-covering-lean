module

public import DiskCovering.N29.Lower.B17.K10.Single.PairForm
meta import DiskCovering.N29.Lower.B17.K10.Single.PairForm
public import DiskCovering.N29.Lower.B17.HermitianSchurBridge
meta import DiskCovering.N29.Lower.B17.HermitianSchurBridge
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open Geometry.Basic (cross)
open DiskCovering.Exact.Certificate
open DiskCovering.Energy.Schur.Exact.HermitianSchur
open scoped Fin.NatCast
abbrev Node:=Fin 58
abbrev Polynomial:=Terms 58
structure Rule where
  equality : Bool
  cost : ℚ
  terms : Polynomial
  deriving Inhabited
structure Book where
  zeros : Nat
  ordinary : Nat
  lines : List (Rule×Int)
  deriving Inhabited

def times (q : ℚ) (a : Polynomial) : Polynomial:=a.map (fun (w,t)=>(q*w,t))
def Book.terms (b:Book) := b.lines.flatMap (fun (r,w)=>times (w:ℚ) r.terms)
def Book.bill (b:Book) := (b.lines.map (fun (r,w)=>r.cost*(w:ℚ))).sum
def Book.valid (b:Book) := decide (b.bill<0) && b.lines.all (fun (r,w)=>r.equality || decide (0≤w)) && check b.terms

def readLine : CompactStream.Reader (Rule×Int):=fun p=>do
  let (e,p)←CompactStream.readNat p
  let (w,p)←CompactStream.readInt p
  let (rhs,p)←Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.readQ p
  let (den,p)←CompactStream.readNat p
  let (m,p)←CompactStream.readList DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.readMono p
  let t:=m.map (fun (code,h)=>
    let a : Node:=((code%58 : Nat) : Node)
    let b : Node:=(((code/58)%58 : Nat) : Node)
    let atom : Atom 58:=if code<3364 then .norm a else if code<6728 then .rod a b else .cross a b
    ((h:ℚ)/den,atom))
  return ((⟨decide (e=1),rhs,t⟩,w),p)
def readBook : CompactStream.Reader Book:=fun p=>do
  let (s,p)←CompactStream.readNat p
  let (o,p)←CompactStream.readNat p
  let (lines,p)←CompactStream.readList readLine p
  return (⟨s,o,lines⟩,p)
def parse (p:CompactStream.Payload) := (CompactStream.parse p (CompactStream.readList readBook)).getD []

noncomputable section
def Rule.holds (r:Rule) (v:Node→Point) :=
  if r.equality then eval v r.terms=(r.cost:ℝ) else eval v r.terms≤(r.cost:ℝ)

theorem eval_add (v : Node→Point) (a b : Polynomial) : eval v (a++b)=eval v a+eval v b:=by
  induction a with
  | nil=>simp [eval]
  | cons x xs ih=>rcases x with ⟨w,t⟩;simp [eval,ih,add_assoc]

theorem eval_times (v : Node→Point) (w : ℚ) (a : Polynomial) : eval v (times w a)=(w:ℝ)*eval v a:=by
  induction a with
  | nil=>simp [eval,times]
  | cons x xs ih=>rcases x with ⟨c,t⟩;simp only [times,List.map_cons,eval] at ih ⊢;push_cast;rw [ih];ring

theorem ledger (v : Node→Point) (items : List (Rule×Int))
    (signs : ∀ r∈items,r.1.equality=true ∨ 0≤r.2)
    (actual : ∀ r∈items,r.1.holds v) :
    eval v (items.flatMap (fun (r,w)=>times (w:ℚ) r.terms))≤
      (((items.map (fun (r,w)=>r.cost*(w:ℚ))).sum:ℚ):ℝ):=by
  induction items with
  | nil=>simp [eval]
  | cons x xs ih=>
    rcases x with ⟨r,w⟩
    have h:=actual (r,w) List.mem_cons_self
    have paid : (w:ℝ)*eval v r.terms≤(r.cost:ℝ)*(w:ℝ):=by
      by_cases eq:r.equality=true
      · have same:eval v r.terms=(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        rw [same,mul_comm]
      · have low:eval v r.terms≤(r.cost:ℝ):=by simpa [Rule.holds,eq] using h
        have non:=((signs _ List.mem_cons_self).resolve_left eq)
        simpa only [mul_comm (r.cost:ℝ)] using mul_le_mul_of_nonneg_left low (show (0:ℝ)≤w by exact_mod_cast non)
    have tail:=ih (fun r hr=>signs r (List.mem_cons_of_mem _ hr)) (fun r hr=>actual r (List.mem_cons_of_mem _ hr))
    simpa only [List.flatMap_cons,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,
      eval_add,eval_times] using add_le_add (show ((w:ℚ):ℝ)*eval v r.terms≤((r.cost*(w:ℚ):ℚ):ℝ) by exact_mod_cast paid) tail



theorem impossible (s : Book) (ok : s.valid=true) (v : Node→Point)
    (geometry : ∀ l∈s.lines,l.1.holds v) : False:=by
  obtain ⟨left,positive⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨bill,sign⟩:=Bool.and_eq_true_iff.mp left
  have non:=DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound s.terms positive v
  have paid:=ledger v s.lines (fun l mem=>by simpa using List.all_eq_true.mp sign l mem) geometry
  have negative : (s.bill:ℝ)<0:=by exact_mod_cast of_decide_eq_true bill
  exact (not_lt_of_ge (le_trans non paid) negative).elim

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block000
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨9311, String.intercalate "" [
    "2;0^:;ITFv*$l%4jC7U,@-!MI.ah3Nj(OU6+-#AC;s:^0#0KC6k@FlftGJ4ns?Yi:q5/M~GMs@qbD(+1bBub:bog^Hb;$WfcII~Ec+z-#dcb.T4+#eXAsiSL",
    "RaG[ZSBOGDu!ulKxM2bSdeOB;#Nq%J3-qLAU?2i(SQM_!mIo]hWrB+YX.)*?9#_ZA2$m2m!exYuu&H4_EG_4Biwu;+!oy]Tc(CbVAS?yuh:H,GVnW1aSeUUX",
    "mMAPvWr~XwX/1]~URb!X7;v.B#$_9)5vgNBsY#WN46y,_v^%Pe5?fkt!v6KbNCN3zD-P+qgpCFgc^M(R5&*bWs0I;BAu54]4JEEzgn%x5EwO~Q2up_z:bld]",
    "Q6LL~Ojuzt!V;=A.PyxqKu7_O6HypVaD:&yTG%0##S#Fygz.(GTp:KMDQzFW00e+8VL%aumk3Z4q6IlML$M$W7*OzG-ldO=7faKJ!j8f~=,U-gNUMY:1.[6G",
    "Fq__3$c!f,f)e2g0dj*:3=KtHmSYN8%ZRu@09:hbg9~+ux2VG1;g@3CKo/GQ5W.=RDaJ6TE4nL$kOju5Ixwi13Xcpbn01ojBmr=4tPCogLaQSR#o0/=i2z),",
    "vSSLw5UilW?v$,ef.PA/u5iM*ge#sf!k$J8@:cv~ED^uU-R?)_lsUM]bR+;B3nC0GxI)OIRDmPxI*9-W!q4Lit[M]UB$+R.)*;U[FtyOa4TLRrJhf@U0e76*",
    "Rlr3;v7=zeJ:i(c!3ijUzaZw)s@88P0bjvMG6m[Z2oMK/[/%sI%LD/d0Qi]_+Q$e20DM_-Oof6$[2c)Er!im[ia-NDg8Z-R1^ScKqnKPrfIbYvkzj$8Kpzlv",
    "KyZM]2g!]vED%DF1L6/M77!sw0r5?t%LEjp0Qzg!WrPY+0DMOJHo*od0rBMBO9&XG0Qi(/4T26*1L9U_mJm5eVc*0UKt3#+iC~G8Ko2qdWUxYtAP1QPz*r$/",
    "kORwvBP.ZYNCD.Btd.CAqyYDUii,p^QUG^-+Qot%DF8f2VN$?mlz.*5eBoe,ia,w-iqNn[WZM;sbHV[eV7)DfsYn6iij=[+2%/4OTo6enK[RB,EzP6LAQa*N",
    "6$%kU--BTr:MejUMZ~oGfSgP5tdv+m0v0dz*g[)-c3t/c5dpXae0W13*1#Ew0W!O2SOYRD/i)e+7[Q+XiruD87WX?&Yx&)]sM0@f;h.?L00jow0FuA_%7GOj",
    "QlN!E9H/o+g2YZ@2)[8,$yBR;xLYO~a9FKbsV9Y2$wVK7zu;S;szEVk03Zwh5kLR]8iEo?fkv,IY^K%wMH@AuzClLn7-#8Z0:K.vJ*!HPRN=3UMYN)X)DuuW",
    "eL/Ma3DhG]5q*fYr^=;iAcGHB6e5J-j5!!7qZ*D%Is!0OqgxE::N&99@M?K6YCGC62BZ51:O96VSu0=%Bnte34bgB)fqZ~2upoy=y8:(n53n_C[8xz[3+RFi",
    "o[1Vx7z@&hE(P%.oy_zc7%mhdh#.eYAcFqJ1UL9z5NVmwK?6V22/DZ~AmbOJf/m0l65sK7LFO^/1lRZUC%?LX1PpG7ZG+6)#jOp$E).=V3zR#I;(DG&WNA=;",
    "v,B*^njw69K*rzRnDSidvj[H*Zou,D#~]sb05CRf000003SmG1#t*C)0wII:7(sMlG]z8?VG!Yjd:BO_gkc5^BNfQOG+MbTidKtOEnNW,Yep+N7@I2Fm!j3p",
    "i&u1F;GcLhDVi,?XtjSv._nzsVw.AXHe=Eiel%@R,^szyj,]Ua%;TCEFqXcE,sJ5,dmE#i3?x4cpY;zyQf&MD9Jlw&v^h4z0D*xI00000WeNZQUKv0Sm)C_0",
    "cxCnBUtSq~-g]EjeRyT]hF=M8@2n1WO;[Pa*OXsgMfK#=UQK-=*VmL?c_4Z)UtUdp.k#1feR)OolwV#/@2k#ryMuv6jz2I&gX@l&t0dD]$p;b==&&FKb1Py-",
    "o/qO~zO.R:#k^JfFyF=syW,,c(N0s5jfq~n0000200000#SDNzUx9sm7uVoleg*aTUtfWJ@!rmUeSQV;-9p-X[t!Hfz~5d5t7+To-BW6=Q1tEn/o-3sDkhz+",
    "y#rj.#YNM!y[XElSg6[^G!1vO6(3I127#~ZVx(!;&?6]URGm9b??(P[(zr2Ie:;)c;+.PqN5W#bCR-&xyjCe]YtroLY$@U:wa!]2f(_1zM[5:L+G%LNL$B6d",
    "F-/dR02v2e000000Du4h/mLy/exJ=KC+Y,30)C*nrYGtXA-Ny4qLL=,:Mw$RexnE]cZ,pNbh#/cL3.iE:u9el,2om8MSD6c*6;2sE8EdtH,h+=US5j#ycfmM",
    "@q12L-J!ABqP?bH=$?=j74Po@k)pm0d5m~373S!#Tfuyt@4kDQnnQ-L4nH9xf5I#QIrE%%uW!1)PL#U2Okk=ahYfa&(%K30)5ZqhK2Q2UW$E@4J5C$BN7_F1",
    "0000000000Mg~AY&L=,s2!!&Vg6N)9P;!@SDjH&W.wQ77JgB6JCzTh$1oEQ=jgj]w+Z*mmm9]t7wOeeD8_5LLwny39@O)7vBkk:tnyp0J?7h92R,)~Z+hcv*",
    "QMSnYzVB$OWPHuBe?sdaKL*&_D%6d#Y-U~APT3zfv0~L~92Khi[Op-752z;]qxB[m+uC%[#OXFL[YL-:sa4/&X2gCQ=-3ife-g+kii;rLI8R6JC428g000X%",
    "00000[T@s^bKnXv/g-RD&!9vwpFwnCK7@!,eGM?([XR#(?ioC~/)Md&(S#Utxfn3#:yn~^S[M+GZ:?^l9drb74?Y-0I=aRfCZVn9b.M=TT^,OI:$]75+J;QL",
    "dq)/d4KqR4;k(~48wP[~99!gS,3MM]x5;BragW8gIAY&l=!WW9f/O[O,82!Q;2r*(dj2m&ByRTL;AWlhXa.+Lm-[P4]NXsWTvUc1%5pP!E7N)]002;300000",
    "jgWi*oJJ=D5eUUU1.=F&p)eyAR5Zk5iimKGF-PhoMk+6Y!GA?&sH&d.ja0tm[C6%comI6^RKDm4da8Y$Uu#aNRX*OTxu-Z3pD$G_)2c42y]ebp)f,h$OYZiG",
    "s-A7/@w;$IQ_Ak~Vs%K:byEAxr0S]jr.N=[vB2uD,.4*?oT:E&j@kMZ=L,@TOrtWcm,Hkdi(P8(/RjDkufZd4f1]B54(&9wXMxx2j+m/g000bw00000qX*C+",
    "/N*aw1Vgb-L3DO1s7wyU6%8=iVxk-7:]L/m9g2(KgRxPBDk$rbYZ;~0+K!c:Kt:w+9cMz.Y&G!pI?Kn;*lXfybiE5)u,C/Z:)IB(VXuv,G%a@uUmsD?Xj/Zm",
    "zDA;4wdOH~okva3]96rtHTCu!VqR?8U=$BB@!q:GUZ4-ap%eok(4j93J-pHhtMui9@.&sj3wVG@.^/W*+CVP_wju#;Ud4nxc:ukKZxADkl)N_0NCoFg1VAPa",
    "+?~nYAQ!Fq-sh~od.O(A0K7K9hy/oE77+I60[:ghK!z:kz~F@v7lxW.0GM4M!XDlcUcdu@5XHQJ91ypN=@8RS3/O0L.06lYA%0jxw~!0hyg()VFbLp.AQy,F",
    "5dfHdQo.h?fL?]Fh!DlR(i],C0[b:&AQKU!SVQAt3)e*c0vNZDt%4Tu1=9]$Kqe.hu!qM47qT1,1Tk+QTLdlQ3)ZQ6fK0xSVGoXoFK5yb2x8tq4hUPsc&l%[",
    "p577x=!/3@z9/jaTgV0L3wVSaYgDnqVn8n@!UQwi)+LAqc:uj_ju1JEyl,qkqChW5?!US).$#:50KKkb0$.B]4hUPscy5nx9E/hH5p9Mw:,W;w]#(ceg5Dq!",
    "IdZLV(gAo_JrnJUU+63lKZphEI6,eD-!$B5]%1%9ut79W7q2/jypc]IF38~pAQy%j(Lou#-ex:hcz^BOgckBfXI@f~-[D%C1RF&Ndf?5O$sXbX.qi-A0eG2t",
    "6g8gG5G)XVhz0A)L2o3FLuF@.Ge[yILNrkxt[Z2al8zu32-l^17lhGAMVbvD0:KH.fL@EY7V/AY2e]3IH%JBRMz_*Rv:uGHac:^Oidw/PmS1iK-s@[3fWA!x",
    "JcWoQ2Z^]G3ZILB7E%CtWETJrqyX^YE&v[d0pv3A06b^(#sL0YAmWe%v7n;Zt:Ku(VgT?24-4270prR*L(Y/m$P^DcUS+=oDF8fl%YX,w0C/uB01qTm=XwQ%",
    "h)cu(@9W7cgzC6+jYZW+rqc3_[Bcw,Yj7kvF5U_i01JI&6aWAKmA)LIgmLJ#qZ.*?KTYL!miGb&Lam?,06@QFB7gt=GPK7OD/bRS3dYW9.03($3uHmF16j]u",
    "o7rb#TriXTvbsxRVd4W/Vpw@wC4,4!9r%@8yPnz,ZTOoaLnXqcV2J$-n8nSxSY$pK2iW3,SwZ,+ClNMek+TR[g8)x=]6-7~$o(HiulhcZxX0%EbV2=;gdg#I",
    "0sfcAW=k;.5a)-n#Y5TKjnI$[A3?#),Vp(rfd~9vKwbUugQ:B/z]Fpe;JH=OeME]@Jb~h9!*:qyWTpZSs6JEPocc^e0000OMF?k(B9c/HDBz=/3QDdixuTNE",
    "DKJ2!I^=vOB+tVWl4:^OBE$qzk%mkJ87v[@p~)ASLgf)HHqT.%&t,f&60(SLNDvEbP:KK#sZz3rgfgNjz+c*BVmF8q%LHWT0GN.V!5KRgGM[xnGF~JB:0$:m",
    "AQM2mABYhOL5Ji-nRH=hG&frWfRF~:NHQ=X0?iMgF+FSq1%w~eSp3kEROlBTiRcP75B@]9qI*DM=B!-=83TiD0000070@4UPznvQ3jV=~76oopg8fS)3R/pL",
    "P*;Li!jMs7.S&~B-1L()s.sOW@s%$/x0sE([jjo*I$HpPR39PlMtv?K00004xE1&S14FhzzqFzhm2(Gzzfzmnp0cJO75vWP^3naoE-ho67(w_WUl/I;KLlkz",
    "a)[Lh]?e-_!h^Lu1e/cJ(H].100001C--35U^@HAv=S3Nst7OCGr*~/:s$qYaAaMh-+4I[stWN3kHMc2pYuOEb-5;mfP;Upl/qn@lV&Op00t*MZ~y/R=4TP[",
    "q6@sZ.Xw9zEC6nqgZ:hy-5R]7JSfsdxVi!-/(?9XBrrkzLi3&Q.k4,$000BVp%efBF;IzEf,.Zl/sr(vT$o5G!WSnPj+b9DVG9(3IEUQ3f.#gZ.zEd/sS!vh",
    "7d]lQJE&5?61-*wSR&:F1j4?;2)T%$iV+O9als%7mJnOf60~L,j6R$si9(O35h7TmmreAxAYmX4@/p=*2nD~I7g8oTX-3KPSAq~.]z@p:3M=(rQ()Fo3OP10",
    "!C%,;:[J+V5MOak0Z&)FL.-?+LjR%&Xj&U#*is5P2*AN#d1zc.SN0HJ]!yV*N7lFsp.u;lK_TQQ0.QZCuwWp+/~V?S+2X(k6oQU*P:mbb(+&v33OHB5h8JNH",
    ")UbuvAfv8sw%9[jf]w-GFyN7tqlnoH(xhb^2wmh,[5xFy3[+6]Nnne$fD-K_*dpy:CVC:AMb*TB23SFFkV;=qh%o*bl0u3.*hG,RHq?tONRUK-YvLp!-2-+M",
    "hd@#$0)[,;(FOMu-S]xd+W=1aqs%pxAinaTVxF(/U/Z_9M@1I*EBi[8i~$%J3,B!qDr*KJ0Y?%zbH)*t=3f:8VhiyqJY9PYEC6nnDCPe2*3D?1V2o0TIZfp&",
    "7n~9bu!ZMFqo^gw*h3]Cjv]F4V3HJqIWT_LDo9cah3y3]kBrQ)#IGQa76[o]0WhkKf,g!aV$BkbUPwp+#e?301g#g7-_8D]CIF,Vgh@%aW.Sx5iSS4Rz9M_T",
    "0s(L4vw@DBC_IjY5MOyf!An:8unIa+qqT]26a?L@gCPa=rB)R6l*.5zR35q]8w3~PmOxb2*en8$NGRsE.W/8s@9/uH,7ZkN,F8;2-*e3z-1RdFp/H4sDB!NY",
    "7++jS0:T&Af]uIOSm6y6qnR0-xFn;=7Nk.FB[F0Q]o.FEm=HUASCB[:1YdY!n34ZW7vB?BHywe&qCgWEAh)9VXM,~/faFLe#UMHuPr*q(/-RzCBmuGgTna?Q",
    "xAR]S)f)i,5K+q-]0ad:TEUotQPQi5/@tj3D6s@]h%dyTh?MSJSOh&RQPJ_@iUZRS#W-fe(&dVpb7g:0DinP-93l(zm/s,m,z)%bNGR=*h~VvcSm2C_qlFV)",
    "VSynaiwIy$=of#WAvZmhX^RUM1ss0J*1-wz6m*09U]si,VGI/t9_]p.fr(y0k1P:?Py%EM8w6lv1kFA9/)gdbm&*t(5(!!g9Y!E=Qd40@TL@fg2Hc3]DHo8C",
    "&3r_XYy.+^M^9EpC.P2b4Z-iYOC%^4ofZK]#1wWdzaoI5p0Q9M5cIi%Ksmu+4=?NvLJRXK3=U3J76C@06m)7jLV,ravN#~W:5v82qcea8%2ab(!f23DgfN?i",
    "9QSkO!W_6Ejx+FrV3U,BM;S:;B_vLb5W??==bKxD7;tD?LcthP049PUutpTc37Ac?(S$J^yfzS9AeD$wsA3M0C2.sku!&rS4Yj.;QZmsXn)r-k*a!u[j!_1@",
    "Pzo4/Dnu9Lmo!q/fGh%zh$!iCeq]kgJ!6bPA;bm^Y~P~59+,lTL:K5#1XR]XECP.1DCe9dUILAX@Ep3W,80y@bY?e:I+ZNb7:E)Iu!bT/qpV#dSVP4iQN?rE",
    "EE0l]DCXPK$f,d]!Wf@wJ][eAgA%,gx:zF,paj@Q76[-:0W#4FdNBMXAy&c*BoeW1l8iz~q@u*O77-CI0kyVaibl]R?Is9P8vy]fQORpr$?k.V#~@0I(*z1y",
    "iA8[:u:~D1FVLVUr:u@%1U)hk%oaje1Je*utOz6AGvKML3^IvnA;wSa6oLgGmmpnxGdL0MtcMx8VTlDCLl_b$%--8FA=Yz:-]ety2_wvObHb(-RHUR73~h:L",
    "5A;ZViC#e-ED;,h0%pI?1Y-afnNo907[YMvb72L&30R1g1^eS(UU5iR2$!Hz+dJXQBcl/kuZZadfPh:1.u=xW0HKH^d@jJNki])zBETr/f]ufvN8l7#J!ND-",
    "DCwU;U)U1BN4SEHctCpKfQ3zClEFvm4@-x4,w,JIz+&sznZOiuh9)i1@(&+~82/b!MB[Gz5EO!rTCIU$N]T?8d7YK8Dk%jVBEp&#::5_=SCB[.1Y[hWnAglp",
    "837ak@c9W_Jw$*eSV3.@O40WGF$~a.5eh:#M8sl~R_S]r@k=5p-yv+5AQt]:[q:L$C_IjYp#]T$eiXHpivXjh3OYsPM_bG-??t)Aho(Ff+ujQR9?wi)kpb(0",
    "Jry-PO8_#$J$g53Xh5Un9_BN!X8-Y-3a=b]-s%;0QsD:FfF^hc0%Vy4DC5z]LO:IEk)XmwB_i[wKob:KJRtiFV%IQ#N@.EH-S#7AHaX!A546Mq%xgQskOaco",
    "#4wi7*VDo!fF=7dxIy.AO-7G)35tmTJR)O*WOR!!A9-uZu#%?Q2:;w)YU2s0ilsavhyr9~cZ45,f*ld_JW(JCgikDC1z#k0CLjrdlI];GKod_SD8hgOjZX,m",
    "0GfQj-Robmr48&o:@[G)6h9bHAL[ZNhyq_NTZA8(1kGYsFr%/LGr_nHCNu4-LHZbgZ4G?RVgQ&z,Qfr5V2)#[C@Bgk)5IqtCYs5DMJ$AXULi]]388A~[#69m",
    "G8cG30GO%XMHcK5J$Qw?m~v1d2kznklsft0yg(C6CcGg1OcL30%4[V$H&c)VfF;5OctQL4%)L#,sF-uh6*&M*0%*2[gdfL.IL1O(-UEcuasZiBF:#e+?Wp%Q",
    "]~@TAKof8-0Wz?7b3WYUULXmPYF,e3CI_xsWpM.6Il0IJKodo[ydeJk5o~$b^A@!h?N.9_CT5uBLH:AvuPrcm(2xY#IRH$tY10GeAMc0)/&)CWAPItX0GVe^",
    "2EI]p-sBT[wc!W,VSZ.8TEs]K?c-XD0WlT2%Q9djUUP6SQYE.h;+wIihy,WxhlCf6j6ozS-w&iuF%3TE3w?[@T0G-zlz:Jq0mX3?Oh6+#lsq7@1Y/#WPZ4oQ",
    "8Yth%1$E*9voN0Fyrcp*/p9:#ix3Faz@$o0AQ8RwyWB.vfJTJ&ctJ_z!=b5pBNC7Z5kd#.p$tGHyWl(?NCaVvFV@)~!~!ytqrwTtMi)Z-aT%0/8t#.81ixYd",
    "VSbk3(4+!4BLRe14Y;r&0[N%~!9lQMf]c,HKnWO38w=xLB4],##Yn(mKW#7pj0Qj#,_PKnfG)!qxTzQnPWI[1Fc^.[2=!Ep0J#n#-,p^Q@!KBoz+;e(:~+OR",
    "0?+iZijjcG1AT%k0gwg9ffp4c3ysTuDn.h!GNzfX20#_WKU[FdE,xg!sTd4?@ED0!830]O.#AFlxvp!jq+l[t(i1_BBmr]GBLS(x@b/BGAPb0:E,FR;2Iu0]",
    "j0Qj#p!8f+fG$AGxTzQnlu:+uFc^.[2mNtU0Jzll-,p^Q!CdqTz+;e&$mPXI0??6iijjcGG~^S.fRF]pM2rTtTVLHAaZ)fEY@,za7)aO*QLs;.Yz9kkDHseS",
    "K/J0,5Db7mawym,]D3_KKlQK+8326v1+Y:e0DNi9vBCl/A4a*O6o:]u6DeG5fXYB0LE%tv0gwm9pqm9EkO##3+XW&42g&Cp1tI~E$n&S$A@0&GNch@Y0gwmB",
    "t6K#kkO$2)+XW&42gs^=1tI~E%1B_xA@0&G?++29f]+K=O(^:-3P2wg/qa#*Bzgyo*eMtc9,j87DHsfZI/yh%7z_@O:[vGz41gX.TG%NVfF4#XI4Kwm-Xqc5",
    "k$_hn-n(egfXD&mT1^qH$N_TPje;PY0prbif]_p8.g@2nk$_hnd3+6mVx(X;4+[WfBsi%Up(KQ0hLM2CZ.J9:$4J0qh~4=D+Z[hTz-h,Oti]DhU=^ni5@sdJ",
    "k$~n&Tr@2l3;z&P$SH]zWrUG]j0brONf!(xVvY_q-;Tp2c?x(gu91M%Yq[2BLP)=29M2dl:j=SOi&Q%bq&^)V/=.,1VdF^Vp(J22h#.d_U6~=mq0tA~LIysX",
    "0cWxtHIgtIo**Pt77SXs7?:;DJ^fl~-lN@O0h2=kMMGI5lV4r_uVEs/YwOA]z=qx]f:uaXYb0PX:%d5-k_Mb,kzm!;h#L,q0iCZ-/2s0Pfapg%BB892rOfdG",
    "Bv:)KBEhS(BEB633^GBATDWN#1^hx=6%AyJ;q[SzBv;BeBEhS(V_2b4$otddxM:&-G5if44P/Z4XNU.EBEf?M77bmQgRtl+8XENYk#N#53@FfVDjLZc+^Lja",
    "NU&-[MT1vnQv5m!srRSFaMCauNVVO)8p#+8&kzzSMS__mEE:Bq3t[YwG.E6mz~Q7^z^07zBLRegh@Xi&fL#D1aS^]X##nYNBLR:L:@$fw834Q=NpVszcuvWF",
    "q+l[uOvp20U=[%FE-8bz0[qf!#Yn(p@JlO%NWf$Q@&CMI$OYvQ&5DtL1;:&1ijjcGOSBZL0gwy9MB5c3kPF)cmlY!cg?yiAMgt%h/[uDd10WZ)*e)tYFAApZ",
    "RE!2dY2q(zj0Qk2fizrHfL-~j*r?x]Uem7JsTd4?N28Fq834R04Y5)%0KKQOaZ)fDLt0DqU=[%C1Z!fXG68#2I?v]Y=PwDfNWf$Qsp1C3z+;jUr%_a7Kra^-",
    "98[/3=Qr/GNWf$QA)(R5:^ie$03(5(z+Mr1U=/12k-34l0[x,!#Yn(p@JY.nNWf$QdoGp5$OY]SZHkeA1;:XgijjcGsCL840gwyLS/$vOkPF%n*A*iHgP,Tt",
    "Mgt%hX.Ifb10WZ*+pa1[FC#29RE!2dXnu=rj0Qk2tqNRJfL/Oe*r?x]UePqFsTd4?T2N,V834R/ov~6d0KKAoaZ)fD@h(mamC?xtQLYqkXpx0%CVW6I17eo3",
    "?bGC5Q4$zPfRhohC:a1e*a6?D@H)tJNT6f=8(-?41J3Lb1tNivHEn.%Ko2mwcod2Tse!ft82~(L+?^tVk3jmHHXsiK2Z;533Pl4T9NPdqfF3ZF=F?4wQwwYW",
    "G5~nM1HhzEoO123K*#~&zz+hE@rtUnh)cu(9gh-=Hi^^A(EF_nn8JdOq*yXmicS*gQY-(tS+FQ]lt]2;MS~#?4IGXtsTK@Iy3:l,HabOvVB+j%J41;*STJ87",
    "T,#;PsTK]m[Xib+V8]k!7lW3OMT3:4=DL8VGRBFri(#Z#77h,Wux:c1%Nik2LxPcDqBBv5sTK?eJZ%WrV8jVvye):2&-nwtLxPcDCLlcMX%,BCoq-ge77Rcp",
    "e]wkq$OC2k.BpMFqA/,s/=tyJuHLZN77VeXds?7(46&kyq_b?eK60!z*r?r[--q+G%cdTCWE61T(Zfiv!Hke?G+PxSkWtN:#^0w693qxlQY-w,o;6^pEExoR",
    "hxD,0gFp$rZ;+0WAPJ^O77cPyY:;PV41!k6GC1iL17W%wj*(!.FsM7j77YT9!Z@He4Ky-)RM=E&Ho~@0*r?r[Qk)20sTK[6dFvk7A^89.6mcU^!$[1XmC5h1",
    "TNNU~QOf/q1tP(a+EHy/BEgVR1v-A*!H[GIr-80DGyt1k17M@B0GcVVVWe0xTZ,!^q*yWu&~y0XgCGrr=D4gf3OOq).D?(Jh77/XMT0:]$MQBRgH5on:?3Sz",
    "PE;^;wkkz~@;zh8GJ6M_83i0vNO00Duwt#/yB5VrWE6Dk0l[SHM+-y%REq]dF3%=yiv~d,-4mySV9)^:;5%:4$O3LcEryX[C2Qe)j*(!.9pn?)77TzkXc]/@",
    "$SCi/qmGeajuHk^/=txvrm/e177Yik)3Vs94LMSLYS?h3d*X8r^G?4g41$ghFxY7pMT4iXNW@jRG734HGT=^Ga7KCaNU&rS?B4BTuw)VOeip+:XaO,W!NEwd",
    "6CHInG:Zm6Mb.lPiv~d_ZBZO@WC63gVaG@YM-LiAbc+T,b]wm0iv~eQ5O]2K20/$j18j7Qg&#!cY*dQ^=lk)L]rKS:AfvX*wi,o)o]pSf3Ppn~#^a_2STYJY",
    "Dfr,^AfuehHY!DfkBXP68byO3j!QqbMT0-II023dG60y.(@y4o30f$j.D?(JpiuYdMS~y:1):f*G734lfa9cCql5(=Iz=vZs9b!uMS~!tUNp8kgCL[-8Js#r",
    "4@lf&V8^%qZViT!$SCCVt%8wYDCV8:f]^dz;]%jwkzmLu/RZY;EExoSy#cV&8UReJDX:y308K[Nu+l6Ut&*+H(kvMS/kUOB!H=:Rkw+aO1srnsvC/FV9i3T$",
    "(kvMTF0eJREExqI:7B9C83i2:%-C~329crY20/#,m25PNK_Rj0Y!r(IM.!Z.6pIEyT59KPiv~eQ:&+_wV8^owiA]!)&-n,0t%8wY0%yb^hLK:%Z#tumkzmLr",
    "qv4~D41hKffH:(EDC46?j*(!.;t8ZFkzmLun&u6TV8^%wH-s-w(Dml$X9^&EYdVicG730#[(dP53OP+KV5C;wIc?Jsq*yWvTpNR6STYJb2q9vm20.TrplmdY",
    "fD.o,Y!r(I6GpI?G:Zm6ZH%~Viv~d_T+.wMWC5@DvByZTM.$!rbc+T,XwiCXiv~eQ11)TH20/$VT5NQShp#oCI8/)U@OyC4kWtL6TMZ(;QOGZq1tP(aB@pxN",
    "EExqHTIg@6kWs~++Z7@gN5w0+4I-si$UHb3BEg?pQVz!j2:;tlNU&?r%t~g$uw)Xnlwrq6KpPt(9CV8Yaej9;NU&rSY:Rfsuw)c.=n*+JWE69%HpfV;dh@gd",
    "g,Eby1bCA(G]ais4I-siWzqZREExbyX;AeZkOa,shYcdZOqk@u(kvMO1tsBdG60xd]?6upG6ckUNU&r9Lb@eU$O2%2.A#x7CRwR9X%,BC*9()@77TzU^DCvL",
    "08AQPaMCOp%fivFBEgUZ)BN[hAPI#E&KgC7n)N3Mq*yWlRcmD7gCGf&d[/og0Gb3+-iOnHx!54YMS~y,$KXyHG60*DjNznM37^,v8byO3z]-r3STX:aBBbG=",
    "APKYTt]O#y1#tq5iv~awmPTwe20#,buG_.:CLN.CX%,BCOa?^q830U7d2rG!nE=1pq*yWld-H;zWC1b9eZxqwW.7CdkzmLIJ5=[DkOamC08FO]nu/vPV8]Yx",
    "Q$vQ4fF[p1*l89FCVejvX%,BCtEfiU77TzU-Bz/:$O3HqqlS=SCLSefX%,BCQXYpmV8]Yz%u9xm1i?DL4I-siEs0s=EExbzFU4=u0GKD~-iOnHtGRU4MS~y,",
    "-)?aCKobRWoHUCDHLY2_NU&r9hoAMs$O2%llZKICCcEB]X%,BCjNg*D2:;tJkOa$E8UlI~77TzU*nBu;$d//e!,9+eMj8$hX%,BCFCwfsV8]e#TH_I^fJPMv",
    "IB6CPX%)f=kzmLKyG7%I41h*7vN&lL1a6r&f]^dz0tgrT!H=]SiH8j$0E_J]a8fK8$&V47BEgUdb23K@832q+hHz3W2*dOh4I-siN5*dlEExce1@Q8C832uo",
    "ba2uv2+?V31tP(a%;25JBEgUd2=ppO832tYZg5g82+0rs4I-six=X%5G$]a#02"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=2 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block000
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block001
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨9307, String.intercalate "" [
    "2;0^:mLf:of@02?;soWg+IZx5;sWQj(st%[;s~p:-05gk!wkd**#+7RikFfFxCN[Y]-]g!f#ae9deAbQciMIEdB%6#dc1kabD(pKa+rF+0swNV7!L?tWHcch",
    "LO=hQNJ&SC5Lj45r9JGn1wClmQz1BjG6?yrG7&NjG8r,zG9fY=GAS_8GBGkOGC49eGC;vuGD$K-GEp*3GFdWJGGQ[ZGHEhpGI26(GI/s_GJ!IEGKn&UGLbTk",
    "GMO=!GNCe?GO049GO-qPGPyFfGQl#vGRZQ.GSM:4CZ00YH0z3^BL.mBNwuVt86=1&wO^v;ikN?bl0^JKXvrf+W3A?3B^gLfG;Jicuf^DK%0Xa25Cxn[ZKRgd",
    "CB)K8%g7HIAPWTUvq::lOmU/[ySW_RKo$#N7LsZVn!8CgG(J3JfGj5z%@Q+yJhqZ_&,Qr909Z4@T1o&hfUP9_LkRJb0I,QmG;Y7H586r^1!3bQ0b!Q8X(-T(",
    "JhYT^EfdB]0:rg#(oQLek!dF&3x^x81%f~Zq=]_xX3^p08qXOi3mD~]Np7^v)ugv$gPt-57Ax2olA8/b8%a(k7d&LAELY6TB_ABj/8~hWgm_qOScc*RN~bXZ",
    "EhSbOfbo*6u[%TKm5E]i8cNBux#J~eVRH+ED~QAaw3W@j1I9^]!q#0iSN(@rX)F=bhm4jAg*bv2vC^L*(peFt&lxO/3spA4XI3B!q@g[-9x@=19W-%&)(k)v",
    "No%H(v_Cp0l?9;EcLSS8L[6gaU6T.zbHg!(6%vsE=~%,uu9DCz75o&MAYPylApmd#I^L1*P:/@NEo=p*jD&zZ.1#W*DhVV3h~B!&(!Y/gF6s7&(m).9S?%P-",
    "NdS0OJr.0EKpqMU;4qF(0C,;lB8,Gd0pa3:N,7m32az*nD9BWh9vQuUqM;#NdBdR$jD^=7-%3XDDjg&Ni,jEu$aIhg2(AriAtV9fc121mgpdb;yu=h8O^Yob",
    "(jXodOK75[NdP#yqymbHBmm;0S4t[?kOPRS%@ykEKn?+/NTQ/s06G7BVv3GQ0ODgzN,8_h1BX5WD5(UH4jvR0qNGwlIK?%xijqkHEvCtm4i,(ZD2F&84tkL~",
    "qa]*6C1Up#Ndioy-+[rJ=]S)b04Q?483P33%P5eNhh.VF3/A^uD7chaz)U5?h3P2B2w/b4jFI^jK^P;hfY.?$Ji(AKq727Anen7C49h44Fn-[?gaHnI+GOF2",
    "bH9kKo!fzLBmsuMC&@w?P-H*!nE(I)P)SgdP:E1!P]~lKQ3+7#SrkO%f,lD:vQ-YJZWhUgoE9rqDoNp0a#082ulO;_:X1xX00-vAgpdFLrmq-3Hd9]/+jA+i",
    "%5J5UA7wYlPAM]+qNf&[s/Vur5WqM+Wh5l0nt(MtW_uBgDX2qGK57[$/Zcm&qX$8xECB[]l0ryMDif3j36$sqI(X7@L:z_TwoN6;!N[+SP^]=79EvqOhbGNU",
    "Xvniu@?Eno-FL%e06ZI@43z=-.N;S*IRtV9PC?[m3-4$&MoSoi#jtgYL4d%o0pMQ_N!,:=]08DePPl:#H_?mpU*T~Cq#VQ%ck&EDU+HlK#3aNLxAqJ]U,5AS",
    ".S4[w@x6lIU,=wa1T4f98C?93v?M/LQhHAoQ0@3evcxDZrA7.8(6dRAh4Jps8,IFe$#bOxAWJf11Ikv+gEhUoz_dGP00000i2wiqKCzrhX&/tgF0@y$Bqkb2",
    "/8@t1ic3il(nay4U?ycQh0G:0Fu8OA#u+Ywj$,B0i-=gvvSE@BNhU5[n7Lra-)WS4WRzm%*?8EpE;hB?G)75g]H/FR!ao[^eed@4/0]S[L_rAFpcqSE&Tn#d",
    "b3KjG69yZ8]!jYA.*7D(JC0lXhuSY$002P1000002cn4pr[HW2Tr~RO)9Z$xt]Q!CY4yWT*9^@nr265f:yw]cQhjoB?~uk!CqB7J[sF9rl%HIjeR6Z@$.MA*",
    "KDkNt.tNuCpIn?!y%2bm9DZa~2iJ_lR!OF=k[D#*.O?Ie/2payJeob^eQ7h%i+PQ^VZV+Ocg4j:qMWBA8xp-D0000500000k]JU4uY!Gf3H9(#*TFu%1p4;V",
    ":)=YXf@-1w@3%%x%^Bejf4doY8Hf9t)5c:UFvl_ZkZfcVW*X*cY;+LN!z9f&!Lg9cm~5G*C_uJt45KvOM#e/mVYX(QaM-Mk%reZ/D-p@%7I?VvIR1@2ao!%:",
    "=Q-MW)J(R5(^D]:G_oosM%Yv_+iRS(zXTk9evZR#yR@2L9*1A7x;,(e001%$00000[UU@1jxYrfnBza4b&fO$CK%&ELrsn_G((u..3%Nojx/8w4C6),gvRe?",
    "@l$1t;tnK1;&uQ+ZVTWTa~0h=7r[,H.^~kVFN9*cS9Zy[48;LxuEFqMA&Tsn-)dY970NMPN5OnkE4E@04_$o]S1iSM9^[x&PaX?F#[~X)ivUB9/N-eh;yt?#",
    "F0O0aD#%l%U855if@&k@fw%Ow]*W~BeXmcGhVI#VtM*RQ000s800000kYE4+/:SmyJty.A$E5,$81$gJn-w)V4r9[WDJ*(XMe&bHD8e!6WPSrZj:h~a/mRU4",
    "&;d3I$OmM7,*oYnvOYQ3kZR,-A6)EjWpWYOb~oL!4D64R8^)gnc1PJeiWyvp.sFUpu0/Z^&c?#jBOQ@UV^~L]&dB*?a.QzJ6rT;jLyyNaE,,yTrhOl&v4,B$",
    ",Bu;@0~gU#=ZCzU[l~i0IJc3vjuZIdKXg/FdLhDkS+OhM0000000000Q3udqJ42rUCWk(Mtqy$x8XWoyv?n%9XmjXk(C5((q0gd]L!U+QhdzuW-WN$yi+$rj",
    "$Qz&y26;&!Pa78a?BmAO9xd/p/DDC[Y+K.OlR(^Fx5G2cCV]YcZ,]4[19+ja6wfk?2GQc*F[jLj4a3F0?E_Hm[p1lY1k/YB+wo!qp=K.pU);kjMC@0e-ClWq",
    "v;Ol!x$M_m[Dg~0vzP:JAN/7scwAJ5Ey]8-u[APh0000]000000*R1(Kb;k1C/oEpB;Z.QWT7y@43sq3VUmb*j51M45r#=H0l^MpzX@@J$7SPGl[pygs,JWT",
    "JY%u_j%t@P*#y-3HB00fglebP@iUK#Q].YZ26jU/@DxdzJ0cpXseR&xO-q@tzR]hLs(rImaL&laK3S;;XQlI1v&8JI=iqbil^G/[,Io3H3/^r%lx9[l])B[n",
    "Ypq=K/nECG@#^!o?l~3],KLh0=H+ir(,ms$00EG300000K:8Q_;Xo_/iMC1nF1E/)35MAyp]Cm.ltY@jl8Q=gvQd0(@DV2~I876PLtl8(GDheF0ite!)5eCr",
    "M8[CZ2Mv4?iLPlGni_].B+=r*HSo.7$)s!;YvLLvNZu%D#WYN#k+g8vjA)x;BXHrbe9.z?zOlof^KRb43j8Q,=gx[w1O.Kt0LT_pCBsNbX+5-c(u$tryr+?v",
    "]I;AvBHTbFDqJn2=sJCMZLok;IrBzOAQuFsaRM-666T7FKrSG*!T_%#;HN6^ToRKC2twR^o+:TG5[#z9ASOUAJ,WgHq&[I%EyxAVqTE1)Etl!yWCGy7%pej3",
    "%2AWsfL!bD#0Wy%EuJbZE(xNEhLC1J@]%BrKvR=tw-&fg+(0G#CPCt&0?pzMAQA].QIq3LT.p*82twR^9x5%w3wwQ-Af[YrJ~qMu!KLLHEyxAVqTE1)Tr:gV",
    "WCGx&j35#WY*CZrfL!dN#0Wy%.]m07E(Ily0V2jg89q9~&mne2ge_Mg-,cI=kSU=uyu.;G%plf13]g^#fL!U6#2~[lw-nPrE(utwBiw92hy]WK/V?@;au(zQ",
    "c!3xoC;zc*keL9uA1Im1KrVJ@-(noS$PE/1fLu7aqo$^~::46@0JtXC0WambZ5bBgTsb$[]6buSS_Fj.xF)&6FXg!a85ZIJj.rwECLk9TF+efUz+#GlgaYS9",
    "WLuIe8%)kT%z#]X2*m^K3s(v%)(]Jw=sVywk,aJ$7cv2Gs52BNbu+:!BltirqsB$K!L8h~.Rr)iqM,~:xz?K!.dR@kXipgy7YW3bM6r@~=[]Bq0@Ra!Tar@R",
    "?sYQ)fLt9$#TP/1x(X?75DT4Rk#0$L(mF8lG68TctQ2n:KAMzKJRlc5QA.#hB]_^B#9#?hBKahVjuvx=aHNm_Ju+ATq.^b%GQb0c0OkjB030zS7P#_4-i([8",
    "XP~eENdP#1G]TIIW,%!bI4i1nn:]Fi(m)Ov(O;0;0C4xU01hCMhjM3&aTJgP@HtMNB!C.$a/,(L0O0^&Hi%1vpOStWL;:0ljA^~b?)]E3&&sBIOIv].A$IUv",
    "003L,2@OIfY?~twm;Mrp6Pjp@/jphL(%#=e$W?o!00.uXgpdFL!d8&PC1nX&F.6j-mJrPg=*t7%p$WL[W.moIN$gG8K/Ccm5&ogZ4jhpKC5I#]STL3paLHgo",
    "wwOUoOGvH9hD*,m:7?!9sfsE[hGx~MLQI(tDFeuI%Q^GCAWkf7$!Vq#(WE8(,:_IC[ER4:y8lPfdyT$t$5.ckd4d0DL;7-ak~#okL?#3$4Vmu~8:S![K8?H!",
    "yut$@3/jJ~fV/zSh+C$Jz]FqE;JH=OeME]@Jb~h9!*:qyWTpZSs6JEPocc^e0000ONeLhTSyEFmql~FIDpht/HI*!rOc2VKGNwaipPExUInm-&f/EkEm=r9]",
    "CQe#ReCbr9B@ug5+A:[tDu,~faF1ntXsWb[.!mviX$c;zwMwf.Mog%(1qmftN-eQC6jaI62;_a#sgt%qz32]TUc:.*L/HtVl4?~~LkN)oenpi0X,ufnc8aE5",
    "8bO%9l!6REYpOw(q97Lj=A^2&B!OWE$Cf[dja51Y3SxQ!7/!.x+vuLq+k60e00uzd@y7O?Y/v^cA^wKXl:)!9$i-zMQea.HXJ$-.EJ@OgqS#Uj-tn+@3E&YI",
    "psKbDy7$gF,M5&HgZh*$;:bum%v2vC1V():00000K)4n7Bm+aXg1=yQ*p+h!U^&;5c2L..L.-@AME]_)SQ6NyKt:RMPuIo=GY[QTR,B;Ph(EbnxiFy#mBA+C",
    "0CY#g00000[-q[Q0T:u7?,T+mO@fFkujY7Vw0&!U+)6Bq=dx=?pAo7GKRb[XhQ?/s=RN1InJIvSDi4(RCq9#A00006AOm0k[lWZhuF9(d4U-?xH&tSQpsYdt",
    "X(I3&0Tdn,XV%.ZApUe+&iE1,w&Njr0poIL000001cs23R$,WP-:L/ZK_HW~c9P[GxhTnUK_K]z=S[P;1sNZ928yCdMhb1&5~z^vlIP5-St~+ODO[d)QBvj&",
    "BpqIsrOa6X;_H;wjxhj9qaxi)shiepPp2?iOsCV=M7C6kojPdB!~vlm2W3PIZ^1zBgc:3N1sHO0CI#(Erew[]#GtR@EoC60n,sdr]/^;[Rm:g/dy-QrLtgQL",
    "EBQDX])izEP4bNkBot+&fr7uW(73/6@F!K0QKnSa*0:7(qQ.*N86m/OUF/B(V8Ff!s*LNfY=h:V1sMC&8Z#@OXsL##VB;laF2ckVjF)0*4IUPjCK5qL-Z?jb",
    "qe%rAU#)hE(m@TDEUQweE:V*2f-;sA;M*3MU8qq~*#IOP*rKJ]07-8+,Ak)6wk)F_u:[5n=fuIzRFJHvXv#/tpyMr[M1sTtyrM#7A?~sag3.0-6d;r^SQoh.",
    "g@AY!v-vHia87~K3*M9z$]POc0S,zwl(dct];w3B07eE1d/o.BQ((n[D9Ke:7-7Ow+L8(~fqYWC+1FvMKnBTUG2b_3s#/l;QxvQ.KQpq;afm3wFFMj*&YtZV",
    "q/JkX(3wU^k@s]%]@Pb/f]YVaS0z#-qb2Pbc)Q_b8dA9gSfZur07yMuMN87MlR$Q1my%)tDMm%Q2~$JEw4eTBFd0w(l$b23*2,AX=rVOKMEc5!0?iMfte,SQ",
    "LJBgNFM2:ICTsjK1sN#gjZ_bWqJ$J+U^$4)W:DBNPzZ8Wtg8f00]Eo^GN!^0fKigjWGn~rcex_KGXnV~.uk6uVt=?j6l55uZQQve-,)wl:](#:uEZ2zm)L19",
    "MfviKX(SY7[HEUHNd*^u!?euHQGo+)?r_:lWWReV5o*.xN:;C]lvKX+2=ACJseSf9l[My7n#2JjjEi+Iq^hHCKyt(qvY.L;KN(Ve[x&Dt5C)dr-guD-znb!j",
    "m1u^s6k+wE1b^S4*fU?XGF5g/vVhPE2q;h~z9^7kp^IM(5ahBfL3CiCJs^_d*cZtlEtNJY6atKwk0)?oz[kihtn0DDpaW#U8JQg9881l%sgbrEC^v@+B*YYB",
    "m/kF*U$/6MJ(ck)Cek4[qanegWROvU7&K@ABotwc%E2m[B?fYOBf]P;Fw&LCCZ!cHkOD,b+A3gWNIA!AOaw6i+=m7h1gTOIT2MMMrp%_v%2Re!9mcO].ir7=",
    "qVr[%0dMBKrkk1~Aq5z%7sVhHlQtWe0*sbPI/[@L1r#8oLjw6E._!xGqJTq?6lBR)G/TJk*y3PcGGJy=.m6Ba(1MJs3+Rw2&buRw05(j3m2DZA6k!PZX)v0?",
    "l8l&66k^x;N,_jMQHlm.D5[XjMqg9TQmN8GlMJk?B9rD(DO[d)QBw*]BzX[3rWDx#3Qe=4A+Z2Sqaxi*f+=2F2TKr2%7dw-a%D:5[i6^9KpF][/2T?=]%guI",
    "X[&z&QHI&uk?w:xVx=t6$#YpVa8W/gLJBi7FPcD6C~R=C1UWD_P-$&D4=f~q)&/xPL1j&m1puQaD9FWOTmp:.c2(F9Y;.wy+A_Z!!axmfVj+kq88H&l$B5lU",
    "Wb#NT5iLiQRS6)Yq?9-!R3w6oC:dEL2!x^1xdeDYrXw0sB(!LvMzR1&%Be+6VgQlZMY=/N3Tg93Mj(^12[fqx%9gQ_jTuW;G!VY9sM-8S*OYB6L@jV44q$9c",
    "0)!x/BLexP1TtpFR)A5HMhHp;ND3%Hk:&-TCPHNm0%ZV)2q;)U5$pl!l]Quw0*smQAMoUq3OqyCopvc05$u-CY_zw0D8d/a(qj#X1sO4jD8/.)6lD5HqZuwN",
    "QB?4*jO/T8rBtMXCN^kwMj42sQn:@pqNXvLNYSOJOk/VDf&hs]xncm4Mn$=qQ?Mydp.iMN*,)=Fy$q:&mU7XQhyy[!NXm^l,@3bPW3)s93NheoqChA=Y:%)n",
    "88RCtNYE$+C@zSYz=y*@tf8]9pcG[!88~qKfRAAX#[6I6lL0cO!*YU-h.fA!#[?(BlL51;MrHs_g,H0H%t1y3kM=%vKk6vS5.x~GY7wI,kWq&ilxV7;6l6X?",
    "(JHAV88R%&!w0aX(v[:~1r-&;0z:O*Dr5zad1o2gdNBY.qaxi*sWZXsP^Yy_OsHnsVm4I7@62Cl!~vwy,(?R.Z^1zCvl/1+1sGg3-eZq&X3En7QIkJ1YZ9V:",
    "kAxIw3.8b.c*+^iN&yZ[QIgl&SP1qIY:coE88PcB/k6#4c!#b[;2RxK*)j7vQf6QP3JS5luz]pcljNcFL2eioNs)*G,L!xt0Fg1;G;FS_]:e!i5.[c5Q2OXV",
    "[vPCG[w#;(N_-5b&Ji^BLI9BDkCKPk0t@pPEv6s^l$R4pBRAuGp#VsPj:$vq5-$*gl47htSt&8bBtdBJq4!XLTfLWL1^SI:n!8CgM@%ldgaIK1yCo04NSLdG",
    "N#d~pWTf)iD~~F#eiR=H[y1IPhyq1;3er#kvO6Ux07!To$wTp:Hla+uhipI+DMR*:$_)Y~l;VbxN4[oQBnc[zB?]W6vQm#NjgBHSKROTuu,bf,07xEf$wTv=",
    "anz.aJCFo]QcgvbVXqFhvSI*[N;Ed$L_;bvct8;5$FflU1d9R:l(%CLK2lrN4/Ht)[*46H3Pa;f0z*I$N*_WbVzyB_7/R/($O1(+O=l4ly9feCW.E+EBr#,S",
    "MMRi=&R.9ZAPF?d[6z!3GjgjWPGSI%,5;1SB#!*9q5QCb2F)X6mLLfj(g2ZIM13.?AJYf^]C&1cVgQqdAPE)3ib]uF]jh)_iG$:!0zi#GBv.]2r?NJt!T?!(",
    "ZIXxhB/?@$MUI$&c0Wi0APFP/[6z#?B4E65bz%UJ]U8YzB-:V)q5m*^.C[mF1^SJK(g2ZbNuO@2WWk66mdIa_whCfFWi3)f4[~fIUNj&P4kp.sNCZl0E?MV=",
    "0w9A#B=2Co9W9%itw]ihOQQ]xkbp!PYh.Bj5i*8M=^DRTMbM&!:x2RznR@J)0Eznit(31xL;$E/p-S.S-WZ-.2@O+03bV475D0@4Y;LWxB[ZO=QpF;!AO_5G",
    "P/p]67n0d1NCZiNNi3z3Kq7cwvQV6OmS%;OOEi!Oy8KVs]Rjk1s=6&pAQ2MYpdXfr)&(NPi54xlu#y+_5g;%S00KpuvJ4&r69u9zDn*M49cfq^7C-szY&/wp",
    "EGD?bsTM4NL~Js6SpZnG-PFx]uwN50q*$?5^4zN4#gGMxQ4JL$fGlp-c&QdFgwfUpELi^qsg&@j0I,hl-,pxz;9R2(v19:Zjq_Aw0;LC+ijiW,faf5G#gGMt",
    "lTQ?Q3lvcDDn*MRkQpAH7C-sv?*mIIEIJ+awM5u_QQ].6Vl@FwNU:xABMhU($O6PhXNr+xilU/8BE?se.h0KfAPW-!7A-=q)zWy009aX_=lq?VR_^M!Sh4[H",
    "bLrxw0bwmoMM$w?%Na]UCW;@@#hN??9!m)t/B?3~!bY)Va)Oa!0pvXsK_fM/=XniAiZT)a2acfP=S::=0C-YFaH1Fa0C;T?P*OZuJUCgjMnNQi3G#RwM~fg2",
    "[e=1uG:[][VG;,A0C*9HP*OZuJSDSODIP3.6O#BSixxm0,8D26vH.YKyr8650C-M=P*N-eJbW7tDHbe%2uS&8v19;?v1vg@vH.X*xuB$2kzxq/kz&F_j?46=",
    "v19.@$Z0[HvH):VNT8%x0643,P*N-e99(UFDHbe%bc^gnixxl*;=g2xiy#LbCdvv$kOPHx1qC9,0mBF3f]^j#-pwK*NU:x9U99-*XsH%1SdexxRMAo@p#eje",
    "hLK](tW#S=M=X;?#%$LsB94(@EL_P26CTl0q*$~fMVIxXM=X=1ELCK&%aDl]ixw(H;Jksb1d(FJ?@0]T8b!,$EL(L9(%MoIx.!jrDhr*S86w4m.~u3V3v:mf",
    "y?Kmm(~:M(u@p*dVXLHAv0_Wke]]x3]udBI7%V]zZ_z##NU:rGkEy#;w2=,Z$6.2mpe!.6Vp1;$kz(EKGHy1UX(Gjw[sC,/V82^X#rou/yw5ozV#ACLr^Yzl",
    "1(.%hFZTf:ELrIo,Rxizhp:=id9Q)bblOO.cQM!(0Fi:lj27q%2?K8$v2OM,%mdg+Sg?djZ=O(HA9Ee70V4(37%k8i5,eHiV%@XuGUu;7v0[2N19aL*&o;pI",
    "3jmRV?o$nhFbNhcNU;7A-Rf?ABv[Pll[pz&s,JTm76Bs#/=:20U/l1=kz(EK)CwoCNU:qU*&_q;g3&iI/nDXmEcA:P@Am(+*hsN%o(-z]VIXL*Sw%:(WQSa,",
    "NU:r8gMq[u$OXXvqKc7X0@L5.#YnMaHl3!!V#o!,=#2b+WCG=uQ?iQJz^p03kz&XNr:63Xv19@~q*KL61-F*;ijiW,/AUa~NU:xBl*Xe)iy#*a;Aj@t0JtKw",
    "(NZi~!zH6Ukz&XNu)ao$7C.ftRXkLSTpfBEsTM4NXrf?#ixxmGmApJufLw3WD5(_KE=zm?REriskSVr2EPz~WQ7EYvKrUyUJXDJoGFrAD7A$~V4?Akl7C.g&",
    "X*?VmTq7QIsTM4NXmVI6ixxmG@Rl.2fLsg%D5(_KE?5euREriscqVK,EPz_bM._TlKrU#pJXDJoMCI,zG1!1yV#NDLrb2:^gaYP$BE?y)rJaujAQuHO3Mxg5",
    "3z^jd6(YruH6v,yiy#*cjY/v,kPDgrZ51NLTr,p+sTM4NiA_a:v19@?D?o:CAQuePu^trTwV.R_3xX!0q;lWf=KP*TiW2c$Sh4^equipTSpd172/P)Za[;3/",
    "q*$?6oyh#6ELi_#f86m:0di!9qNG=^xt-znQY/]jHz5vDmJ&RR&y*BIAO]leI0]6IeTpjp7C-U$0B]tEVC4W,5,flmtN[FCII],eQY2XbAy=&x0C3@YprU_X",
    "7CcRK0B^IEB37tT5,flmtN[FCIEfJ4QY2Xb30MKZ0C4TxfTT#W+fuLtWB_oM2LVWt+w#R/mk0sDZDfxSkz(NQ&WHA*2@L1RR&kZ2r/(!AWD.bcVNpoIF)#Q7",
    "k_z0FV##4Zjb=&aBE?&a!#iaaqoi277VZ/z&==zwV#KmXa8jI+QY:5UgCGLYV#o$UFh,V.BE]JRTvtzBENBEe3K~U/v2f_8V=pLyENBu-S@(yrK~NI.QY/^x",
    "H/eFhV#EnSFM=[VXaONj8$n312?0za8bymBkk&$qBE?UV57Dh5EPyn~9%$(njRbU#M=X;]1,42]MT-zGghz=x#g-T3OU)f3K5!FcD5(_L=N6sW801;$Sp?th",
    "bWqYPMT?k/@V&su#gI]!:J0=Vf]YrvD5(_K9wQ:lG:aBN28/%xMT.ZQG))/[SpY~NwouY6f:fp1Xz3O#p(~P/NU:xAQi,cai$J3lWtu8QXka88QBo]gz~LtT",
    "sTM6ZQUTT^ix!,y3bPbct)BQEj3j@~X%-Mkf^SE(QBo]ejF,@-DHbe(up8HCv1Alr$k9bevIy_&q=ko(07xxSP*N-fB+)vswbj?wprIsK1gUCe(b6ngLD!:x",
    "kz&XLx*&Fr7C_ZQ-52lL6mU^CqNG=~fk%)uQY:0+blj3r7A,kYA-~DITRreL7)5ic(kxj8.~RaS3Mxg5QIeR71tP@e6?_cu7A%5]Z/NWr7C]~*bd)rUKnVsw",
    "$@hn[1ewNY4I-&mOBct5kz&Xt6e8A+7C-&gV:EP&3NiS@qoi1_8R3RF(kxj8fwMeO7A*&;j+7]/7M!RxjTBUip7.RqY2b0siy)%]B;/lvNU;Nf(5:=Diy)&5",
    "Ia&%u1sLV*QBo]fJU(e&X%-Mk688isixz+qe)TjIvH+0G(4nMQ1gRK!(b6ngM[j[#kz&XL7So1~7C_ZC,jsBUAfqrQN-*Z0QI5Bd9U]e$$NtL&kz&xJVw56?",
    "8ZqAm7~;/=(kxj8Ijh7@7A&%O5hG^RWE5b*Q$a^vqYfJcDn*MRg[PA=BE?tL1/vLmV$cFaU&exwKoS%(lr)PLl@m(.Iz=]h&5dXpELi^(KWx#[$SA]YB94(@",
    "6lEaSM=X;[G3R4Jq*$?FB[WZvELjB?Xw1RV1[2$[MT-P#9Se#Y#gI]sLInjP$SB1JVuF!k6lQArMM$w?=Q5.Wq*$?D(L_tVELs3a%-Zo~n1CdGBv[f(?OVG)",
    "ELjApEMC#l$OAz$MvjqUMigL,bc+?2D9#BKMT-P#Li9:H#gI]ug~c5r$SBDEW)6]JD/ZsESp?taTu].1f]cpMC=B?!Mj7lz6pI!;ABY*0MT-P#1un[e#gIpY",
    "[b7-Q&-m,2f[XA?0V3y-LrAe;1)tF)MT-Pne?Sai#gGP:HO(C&f]ZcxDCrg~MsW;kbc+?2CAx)@MT-P#IU~wC#i8qujLa1xk^K7tSh5N*C7@^CSp?u^YEV)v",
    "f]aD:C=B?!MpDsERErit2p*1.MT-Phj1h@&#h;U[B*g@H$O1:J7KV]xDhPktbc+?2K=#-eSh4[nGwq^KkWq@Mg&iWrD9.vTj*():WT.))NU:xT=7EDWShPKH",
    "(V2pzG5YytixxpfErt]]iy)&CWf_=a1sE)y&]8Z_!#[)%kz&XwLk^Lqv1Ae9;O]Vmv-dJ2!JwpA1cR;t4I-&mNl-sbkz&Xt$CP%C7C-&yV:EP&3NX!cqoi1_",
    "8O2(_(kxj8nh[!x7A%5]wKOQ]7Kg4#GcZ((Yd(7?Sp!Lmity4bkSb5]q*$?5NPl-s#gGJ@C=&2n2;7_38bymBrYeLwELi^Z$$ik$$O1[OH,;d7f$5-)BE?sd",
    "RNws#EPy13XeenGKoSaFbTo;/l4Nthq*$?5qTaEg#gGJpb?Q$=fFwCt/xG)#BBt3,NU:xAq)HP*iy#RMLLM4L5()EPG:aBMwmf6JEPy0Eu-?(P0VgRBLrAe;",
    "4szQIMT-N@5o0.USpY~h*6[9SkSsy^q*$?5eJ:f^WC0,;!$U~12;%*K8bymB09FKE7C-gOK0GvwBnpkEX%-MiWTqJCv19/wHABNl0zj*7hLK](Y25MNixxl.",
    "DvLZcfFuoj/xG)#B~;DDNU:xAX9H8ihyp-VfFx8+mQav%Sh4@.Cb]9H0U&ZtLrAe;E_O,lMT-N@5~Q9QKoSH)JT!^IH0w+s7A$_ygZOx907zTi=X]..TwTi?",
    "Sh4@,S*hWq0U/dM5,a;~V!/8.SpZ1xY^zpy0#C9UhLK](6@8q.ixxl.Gk~,,vH+1w@o1X%1dmM/4I-&mgTHyL7A$_y:hx%7WC0^auR_.&TOT_?3Pp.^pMbAw",
    "BE?sh.]j+~EPzD3&ZsFCKq7Okv?0wr5~4b.q*$?6zNJE,ELi_EU2M;O$OKD~](@NWB2:THG:aBMNK9ZfSh4]S#9yGKkO+ewO$]Q&L[3,rDHbe%p(SMKv19=u",
    ")w4rLAQ2*M$@hn[2$V#*4I-&mkGrF,7A$~7j:2duWC9;b6GKR[5h.9I3Pp.[u1leMELi_Ekp$4vNCZZR1ST"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=2 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block001
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block002
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨9977, String.intercalate "" [
    "2;0^:+9OT*jC7WF@-!MI.ah3N[gz)T$aU~?;s~j/-05gk!wkd**#+7RikFfFxCN[Y]-]g!f#ae9cib^ZdeC#AbcAz?b;$WdcII~Ec+z-zc+h&j4hI4NAsiSJ",
    "RYWv2R(C/[5I[@VmckYmjjC1thyc?pA/NSyWD,LEWFll5WIALjWJ+X0WLjiWWNKt$WO[(BWQt?hWSV4:WU6GMWV&RsWXfd1WZGoXWa;z%Wcp.CWeQ~iWg2A;",
    "Wh!MNWjbXtWlCj2Wm-uYWol(&WqM@DWr_5jWtwG=WvXSOh[NhhGLUH#r6xuVZfQximvzQc0:l@dX,KJvjT%xbe:HKG0I*~(8d9HPDu$G(&jnm%fGjuAwv=J*",
    "ONpf^JU3SvAPWtSS*0-nQyghb[7Oo9hyu,6QE5#.l,1f(xXdJRD,Z:hr-O5[.0.8^AIZ?3Kn5TSX-1~F)y7l:&sJGFQ0.5U+EhGg6:*ghuvU+2RCZzjmX#ga",
    "SX?aCEE6?:l-W6xMWs0gy4M*@3lV2&rArndvuRSvfhERN0:hPgX.My[y-=f6)xB^*0I.g$npD@gPBxV^uG(B:fGjC])^EuqRC%RQwv,ncAPWpkVWm]&Rat3O",
    "qYlN!hyug_lWA5Zm1P/LFtGJ-VgRvIbDCAeWnA[?h0O9;*nlipV3w7C8CWT$F((BVmLLljSrMgU##TjXq@U#L)rbPaR)1+(ah0GNy?FT_uwnqPm9Cmr9A#??",
    "X^H#C;guuHh:C~-M^lz:&kV*LR7ykv%L@QPT@vDb75FJNAYPylApmd#(*~iV6$t/%#B:ntXvjzd9y1*FW]RXh0pdofi$pKv0P-qKO%()?1H,@m9Apwm-$&BI",
    "Dh(t7g=OZG$TW_#*G$wnB1i+lumiMIi69RPdu,8/q._nF)RRR*k?u2W)r_bnNCU&:NwictAP*s0SaFc)2Z:$lXsCpc9u?DK.02A3MAI@B=Um=(6(*4Y#$@5!",
    "R8mL*722URQE4CtS#o00MkIh74vb4h8j/8V%b!OTNdPz~GG:a7Bmm+Hx:@ndkOPS~nP]m5Kn=rYX[,Z3064Dcwu+KTv2AU=APyEyvN(r00l[A99Av6UV7w.-",
    "Bncu,sJN&_+APfF0in&KWDFCCmQf)jhh.Vr3c;N]D7dtAfS60h@:j;&2w1.z#!:odE:4dTfY.?$9$_C$978eRBEK_qLo&(%$7^cPxIhr+,KI@$@dEEC[Q5k]",
    "X&;+W2^i2I0)uS#l*j,82[Z9/5h=KT9V!(noQfeT;8erJt@ULdm_=0cwPxXL6.NVzJ[$v!nG/$TV$FZS7ynd(0000$#H1vEUb3^WD@-z)+])RTt;]z9lPiPl",
    "xU^yZ]FXL~7~uA*QbJ7Ps1s7/Y7Ep78ih3o457@KRKd&C:[U=o2r%?zNJ$fmX:u[/rcGRx3rm:nIW%hM4n!K8(~%~peB^+^V[)HYXCjSWILZ=I=muOt-FL%e",
    "09+fQ43z=-.O#;=IR.hFjzXM,1?DM7.0cG2#mn1JAi!W(0dOygB.?b]$i]IYlMq3FULb.~7/j!4*=!faFAzn3OhFy_bi?D&:IfviHT&j3@xij+eF[xIqWrTE",
    "IfMux?tN)6o,Jr;VQ]4MP+Xzh7k6cdlOsxu,JhXm?wA6Br2[v&GGobeR;Hwvy_JX,w-Y2t006+*00000oJolQ/V;B%ln9znVWkDuP_6BbmXt%9Me(H+8c~F4",
    "RfbO?mP_mo$:uu;i/Ke6TQQQ+#z@V)B$&ByV&&5rm&^0mVUq!iqZdA7T$W/bIE.J~?2$QQgnl$@[[@.9%#Nj/h^LKVKroiRoZjT?/6f5X69yZ6]!jYA.*7D(",
    "JC0lXhuSY$002P1000002cn4pPp/Ii=YCzVKD-#g!%wdb[tZ~14L,ay:%&j4oci*UuO~jdbL+_ayrlZ@Pp:CF=?kCTKD;y*%1?H+[toz=CqBHS:&j2Br26u6",
    "7cSMrTygR(#2-Qb%~:Xz#z-IDKaeeOqnTS0MDl3&ef6ZzCl:P;ki&l*M(:M;;;pLI3N^Hr0000000000[I0gQKEDL^=K3M7[ur2;!9KqP:+nyn1p53FufaaQ",
    ")Ai-b*P4F3##b]B[?[VzV.4G@$TLl^Y,A%a8767CO?k+S!+6a%DY20ZG~YHdMl%irPt0t@b1/#;X@jncK*k&.%LdAQHe*~?hacEHt~.lqUJ:w?T8Wm:I&T$.",
    "rkeD,h_#N/+ii1_:+nIx7wGIZ%ezf2(dc#h:!vEz0009Z00000kDy/x:~Vl7B4dsGg6kY[93~j!IN@$pvBwbR=s2p8FpP1.+:B$6a#fAqy?_Y0EBTJVU~qEg",
    "qZR!D2LfWfV!g8m-EY$0SGZu]8H(~u@e:ldF.$YCDT9NA@skp^G2a1:8v_!e.ruH;I5/^?6BXr]y+Fdg9KnNy),_W&aq&kp]t-jZ&z$4CdwtdUbfwkJV+C0X",
    "IBT;Gme5a_PZ%41[9J9cm#5nF;Kp1jA8Nm30000100000h#3X^osUQY2$/N0!F7*JOePrg?utY$k4!@D81%&=5syq;BN+6;m0(#nWWi(HnCuH4E0[:sJ.t^c",
    "vSy4H&0K.D5MZ(9.Rb,:1&/stm=Jr+dDB,RWX~8Znz.0cdGl8yWY8Eavbh++V6pEpa^M$Wj_~g/ESeJqte-RYR~2%:#v18wKA=q-kJOhKZ)wv$6QtO~/&A0j",
    "rB]KAn,TbK.Zb-[]y0u86&E9faGsCdO84G~000(j00000?cVmD4!]Z@J3pO);E)qQv/:+q(3oIDLrsAW5at9sQdkh_d^*Sg5rGcT#soV;O0nn217y%XXP+@I",
    "76vaaZ5jvA7[zFdAka3.#o&zdCV]wMF9v6sG!4=Rctbqii?7-O4Fi0?UKr0f56o,~b3Dp4WtcH^G3N/OV8(AyaRx6iLnE$]NiG^Frh+suk?(FHU&ZL1jo#c3",
    "n,&&;0Mhq8fJWaf&J&9]#YkcQrz1Coy*HxV00kQo0000010jF@VUhr%CK)g1U15?~35FRkFw.d?lMv.?88Jy/VUrie92fC~D!?4:$$;Y3G1v-6S1:BKJD=Cf",
    "s;8V[nb[!uAi$~3$VLTL1x^3zFe.SobEbAfRh_:?GqNFpbLMtMRiH2[W3n,Uz?UG2.?=(LPAtyIDzqjAJwBjdE+/J!h)+p.RQiK&c3bz(Fi:j8QJGhG[VtVP",
    "uC-f^pe$C!=JQS9/-S[=yG./0-C1=LrYhCh00SW700000LG&-H;Xo_/MB63&3$3zXVKCb!CK@$BvSJ+D+a=V3jk03+7~3W/$yP,9By5?T%=gK30:FmlO[_Nq",
    "f*XM_WEw[.5Zn/:B+=qwhTzQ-#*w-UHwb8(A,Gcn0i.u34Z^8Ik=.~*4rrN1jI#tc21MaB3/r+/E+B?Hh&,O?L4d%oE8t%eK)pa98bU_0+f1TfD)$:pJ~TlZ",
    "zYq%~$hU^D+ALPMnE.#U+Xw_V.JvOzkPDtJ=d7Zn$JZ4W7Y2~10FV.PMqb/ubG&7PLKgA;-,cOlt8prN1Y[o:+pHiG2KH#n,asyRTf@)Lf4*E)fLsYZgaSa!",
    "4H.iR1.!Jpfe2g3D~gMFfwj%&q#/+C8D)H7Oj^_==&R+q!~$QIJ](kA0?$l?AQB2:ILqTq!7mUl2wTVnii:!GK@#&RL5zT0d~JjR/*$Nhc:uU2ZxA61-YD##",
    "0dS)w5D5n^G,dI^7dvJE1R,xAE,EeJ5E80WBL+Y&zB.AIa+]WnE#v~]MZ7;Sgs;Tmhy_rkAl7;%XshGQE@bf[Ai~~2Tx46sY~UbDxY&SP1%d/8Us*.oE#v~]",
    "0x&=2Ee1@,VgYc5naZ4%cNHCILf$^wR9nRT/@E*87/T.9$&*(jt~6A+AQwCfKqdKamBvN9!&FS!a~+5UP$nnZ;Dn+LL,2rH7a11v25&Db=uMIYih;me/XrN#",
    "k^~4&&bY^8xDxK@2!t5[G*lUi7d?KnypfzB[L)JH1-VgLP:dwVQKF#;0J+,QE#!_3ok9*WG68VsPCy!,;Qr6uAQuGcKqdKaF~&u@E*%Gp62e^U4k]SMa88:T",
    "P8RY3.09TE$$l5IKx6]rQ06GQ:(ETmOR#[k7a11vGLx.*=S[9XMH.0IbFI~L2]Xb0[b[wIpTbk(NhIPh]C0=GBmm.=HUJzc2OqgH0O4sM?^(:63[qbuM(uzH",
    "NCCxEYydcF4j#g0qa%@)T0-Mg:Yf:l8Xyh^1BV(d0C4n:GpCl/h$Mg..L1BvBmm,)wg4PO2MeQ30OCm;Lu6U765#+i-ju#Et]nP-by6WZyrg4MGvBGS1cyFV",
    "!EG&WZ:)ve00001gQO&Y?#d_u9WX~6j4ZivbLqYcX:V]KWGdPV00a+xLP!7r.10vVlCp%Xn5.~w%Lr(Y9Edddp*!~mvd)ACK@~GyBq7AOAZiH.g.,/I!Gy5n",
    "W/jGRw89Eu$0D~qGD.q/O([-*@,Lv:8Jk(p5=ZHONFGCyS[$-dK]&H!mLbd@Mv#-IzhROe.$;6kuLsjd.6wOAb%Xuh.[4UPL@gi_k@SrL#5lqM5=F[CH%ve:",
    "[Y/A4d4vW;h7bFD5Ep-((,DYqxEPE39i;qD52%q#N02-C@,?6e/1O27ii71niO-0j00001l#r4DDuPO4!l)$SS1N*0St6(.CCw?/f;$HEs3t/yEP[iZxTq$6",
    "7k6Ng5=jHg%S$E.PZ~1Gha^T:x.pDq=[xN]mGJ5h(jme.lPKb.00$;AT0/,lMU^:m/xrHgK$H^/PMT4;DVEVz*#IOf&~a8y1c,MSiphHr5!Q$tA?]_tmH37c",
    "s9AnR%cYP?vBwnz0BJe0$RrRcdV)ccA?~sBbX$9lNEQ%&d1LcJ)l-BcrYE2%#2=+a,$eF++u#G%05S&#zyJUMvK7!*h:!]mDg_PTk&6PiNr8T-or--^i9ufp",
    "TM9u%x[dq?JOU#46-]DvUirrqw(_9UKT;Ie?QEu^#X.5OL_$^M000001-DR:AQ~OA3jL[OVpYr=0]v2Nl^#y#0/?SFKj;xH?&e/@2*MBh[uM:_VfZ5])09QV",
    "gZC:+lL[/+ToP@O2Sj]100000xgY~z2*AN#s%Ttbc~oFu!e=f2KDEGChZaTJJ^^vajZjyJ+.pxBH2.0To30c#rUDOyK2zRg[c0Uq000/A4S)auE57uAs.1EB",
    "XOg/7O#mALLHnM%=Ef449u#RJ++6@@bX]lG2=DW?ki6%7xinjG0002,NJ#(y%sGNX--gGM2=Bw0a%Lc,8C-#EB/*P$mPrK^cgc2)i6j(caH^d~k@s;UWmuI&",
    "TSiwt2/QazFlkEiU!z4/WB[zIGeuW10F!t(y-mG![Flo1VhK^:)7oE71c?mgkVuwQ5SR#YVvq)e2P%Rf]MX1LK-j=4qZK5tfqkh!ikaRCL0.@e%0WemQz9H%",
    "BotttgTY@1P3%g!ykK8)P6DWRLLgVd8W-T#&,q#HzhX!zz!8ChzVy(zRPXG,uY]vTw0&!UHQFp^kWrJX!7IMR]1[AV0#!n~P-CGkNGQk(FwvP_fa0t*qY4?J",
    "rFIq^2N@+77%oW1jF;FUWKB3[Dvcx*PVldeMv=9Jd1YFaj$/kw=(A&VS88cWXt=hTYh(bB$D2i0VgQqGMZH&7S.eeb!(s@jSMeHORRoZwaga$2gWIO0BodGY",
    "B0;&H7W~)9@t4=XAfp$c@ap*=XM5HKFeKqBdTekCpreC0;!dnEqh(O.ngI;3QIw-C1%A^!aeyNOfqn@0N~z$*0*nb&Acj#ieW=U$U^)(;.#qUL05$_%j~*zR",
    "Qq+)9SfydD*dPJLj6p?hyz5HyBvcwQl#o%MP?)Ok5.x~[8@43RAfpE6RmoI^v_Jonj_(9bMwG80I5bsyKnVwz994Q&Ad/PmuO!3)wv3B.5~bySw7:ksFbc2#",
    "lLV::PPpSBAPowvRRm9kuaHFg#6T@iQmFS)1qeY#3/8i@I8=I6pcG(A8P@RkASj?)889!wDzQ]Nwtz!]J!FlHFfYX=fmJ*.fKh/gWAt6N=3^xt%nR~LD6YR0",
    "KnB2.GDq=*;p%=zs~ikAcmmS6u:_^-[wc7WYVK&tl0imGe.0%~AfpzxxN%geQJb3w?r_:lGQWE&hqhT7N:[9ankv5Y1coF8D!%(5Pp%7&&0+wNMn%0:QfF!N",
    "Kyp$E1P4WsP)YVx83dn&s@u(Nw.!Q/D_tyZZ@RvyR1P8m3NXipf.P!jcr##M0#$ORc.lhA2q;]reklP(q2aZG90@DfN7l3gq#&at1?FZgDyNEe3NR(hq*Cb6",
    "[K1axUyc;9U[z?EBk[aENd+16wj3ER*&J1o6k[BLw6G+?y[wA%d^IuWh)s[W4mioQD8Wk@991$%VS]-[Dw!k]uvE&yX~vd_mE-lOim))!B4x:=urkO2DPyCG",
    "7/R/kk#AN4s?w@WIuwFb1F2*X5_Or4K[FUZuKyv%ia-75%&G]y?Isr~V~BuTj75InkO~lj8.,d3mPo0d.3K3D3Nu@/l0Z:Hc&K1s0$jqVq)h-a2q;(3erW-e",
    "spE,(j0u5;J;_IEG$5lY1?OfkS6[9F17J*m1JRj)j2*/&mJ;WlG,ZV5qZv+X(UYklj7MccMN@1LGPu$6l_;fhSY:5mkDh_=O7aNsMOad4k=_[.SW]#GHdw.&",
    "Lt+4u#znnY2[zVFI!Zw*gQ&6y30z8[AeG3f4%n#Ur63IjTvY?R[LB:hQN%zkMjFThNCgN%6)X$#OPW-A?[I1B1sQ4B%?)bDJaMoufiO8#W-TFBgcM^;zeIra",
    "RPs8&Mg+(uHD($C8W2&EupYPtvby_M02/~luO5ud6k!Liw6PGxDWfbz1sNFoCXAj*6k*wD8Y,bAQIeo_B&vjvGQ^Tcgi=LsN:[9ankvL&1eD#xD#U9bj%RP0",
    "!^M.P4l*t3P+!tBLP$~x1SF,9P)k=.83eVZAkB:jXej@@Hj/0#Z@RvystzIn3NX6?nm]N*c-sMT0$@rs+Km9C2q;^aeu)7?q2zgi90[z$*7P(2q#&atU[MbA",
    "!m4:#0HXqD$N)a/0*;?&S6@,ok6/rX.I$Obj3%@[mN3^YG,ZrNqaa8z(Ua*Qj8AQ.MO37MGW;nIl~R%lSleZ0luvU-O7aNsMOemZk_jl!SjS[l2+X=hxncm4",
    "#znnY32nn+SIR*ug=CdM33.w(AeW%3gJ7[ZWgra%NL2)M[LB:i(ZoP4Mo5WfNCgN%BkT+GOomj;u-3J6qXeBM=C6hgd0Ajl0%y]w3GD!*2q;;U2do5ps,8EP",
    "N5Gf_WTLx4qr?RO*W,PF7!v[N?k!fMMfzA8]KOPsEPu4IlA#Twph*Q7:xiR@B!Y_IhcU%fK_J1xtrDt^Xv,qZ9vKlm4Jlqh[)I2mfD$ESIIAEmL*HY5W6@8L",
    "Z5bBzB_xhNK=8DIR1nRUl^eBP9Apy@q,WU7k9ed32/~gM1,~[&V+c5i2q;p=7YqQQsh(DtD8QNcPGy0:@(4Vqz$oA,g-4S?0S*Mmn3@$R2/)+BjIa+@G3ix2",
    "wt!KAdgczk(*Z^@J_a,tzyYu(Ej*-m8b;.3N*@xIG)$&-CPp9$/]W#N0z[S-X,KJvTgg&1fou2*KDrPD%3VB?hyq0WsA)/l3scEbfFv!/.e~OZbn89oTTDO@",
    "N^zH#6U(WdwuAvBsqZBZ5(G/uN=A/)o/TYGB[LHH54wZ@ZI.sPKoTTFyGm*dSYAq+Boj8Pq4&?$zkZ;QtUwYVo;A+I8El;PgaISSPbCk+kw6]YQ~+WC=:Ky?",
    "46CQ0el#Enl/XQi0FXQz+EhDYZt@(RB0Azx56XlA&ihX#VgQmI9$Hj(sR6Q8p#VtUgULhlBzh#Iq505&P~fTL,aryaN?&frqrh5ulMn/psb.QhdHC0qAPEDA",
    "*(iRzB:w:tRl68~Jf&^^Ns-REAGZhsLYJOOgaIUfFC[Dz1gxRen+!k@K5@t(1dT)pls^S5nILvNO?5.bPCyb/l0a(6hw#Dx=cGx0APE9307+ElgXt^f%LoEX",
    "0Uk-p0VO/(2[duB?73aOVE]:(%gICff&X!ft^JfxZ(M*RBr~2Rq5ZIc@ZPL~hyp@#KoVE^l(eeu7(fy,I[UBeA&(RuEONvFA7:y507,Y#$wU2NYRS$?s_KZ%",
    "oPZ:/Br!LL5BY/vUY!pmVgQjdkOY:niO~FGOc-P99zy)4V51/,Qq;3&-Y?sG#)JYOl#e9~0TX=0J1JO@2$CnMlr8oUHCrM)YDff3ieK!dNI)V;[0[M*5jU$b",
    "=^DRTMdyw7:x2Rz3]NEr0THtA4/G,f5V.mdg-7EQ7n]eDNdSo6#pjf-0EkD.$wHQ4q&+diSfqeNw;w^m5QG9JwGSl.0TOoZ4/H4l5abwwgyX?iTz&@VNdSqp",
    "/ckmj0Es?H$wFVDJ==CsS^or(:jDLa-Nf8m4A0PN/??z2B*-KuSSU3tjF6HnbO9pm:6Xa:DVGVB?qg?*MCo))ijlIy3iS9(Wsn7tiPse)3kE$pDn[p7o.Bw^",
    "mOvIgJX_.bEDx+.sT(YS=yourSpZm$?:I/*u=Tzeq,;SP^JJhNWC39uWyMI=$YFHdk+R4F%P_L0EPyQI*tn=1SmTnNQZ[utvSVp+vH,Ex+Tx?aVzqAwNZDio",
    "Bym-6$O6K/3yP7lhru3FBV~]UfqNGfAPWmLt^~?$Gdqn?jg~+bF-QGpfGjY%xTzZ~MtwWHHdz2z]?4-@0I-2**:*Z&]UyXm0:X-?ijlI&Bj&CvWsn7l9@.w)",
    "q,;RREGsRdEF?7~1_G;gNZTx]&]8&7JP2A$DH^++=V(e5jxrJe=lNK~q,;SP!i4ysh+oJ9-DHz:NZDiog:~6M$Rv-loxqT^Spaw@j8IZGBmv..#f~x!0PtJU",
    "prmZF1Hy&uf^0Vw4,Bzl3P#HyJj2V1DH^++=T)c[6%3L9!C8+jWHLwtcvEx~Qbt(,9~z+0BP=VCNg[+^mOvf?g@IPLSpaxm%urHBk?Wx]prnkj0mmdjf^4=G",
    "2Ofh$3P]T!9DJ6@DI+X?av8/bq:Qov5,H7~Mp*zj5=JwN8Ds$BykS8_Wsn1fJB0,#mOu?[+msZMSpYb4PEb,tQbt@S5m3O.$^?^9ig;v.xM;FSfks8hv~,b]",
    "GR9;?m(q=sijp$$SpyJu]L#[zNXr+LHouBG4S++RXw.5e]orMc/XUZwLr=?sbN3my35qJ1lOO-9B@xcpGD!-/3mF_XvXTl(Qp6-Xz49[*fTJXoq;EO!]CZ)l",
    "BovaC)/4R9IV==bl#+7dSW^z,=YT]zNy[gOoVSt+,+*u/f2+h3N/pz;RrMN*K_ktuq;DHOv5Sxnvf;q4!8VkVQdU?5vcM2PaskqkMp9NXa*^qHVoMZMLP1Gs",
    "4=8!i!&uEQ7zr-d(n)!76lcU$fTX-,CFOuBV!Q**F)UZCiE$VS?b/A?DKReNiC@w#9su)6Su(~8U;j_2NhW2)BD1@lP!yS#q^C4d#(]u&NvUU/O,qQt;.5+M",
    "0ZFNIO,le(DsTsyfmN0-BLODmYDqUP.:2XR0aOJh9%(l$Cb6VoFcNZFq;3~3TDf5M.gk!:AF!gNhy][#EfFUr1-!W(ij$Ja7d!IeDo#rvW.fO$.gx*9D14%%",
    "lE;+lJ64L5WCG)wu^,MAkPDrkZ51aa1-%Ufij$Ja7dy7]Do#rvln,;pCnb-zbYrCzoR&Z;XsWbSOCT2/uZk*8EP!0:j%cYlKrUc16jYp+0J+W-(Nc0*Tu]PX",
    "sW~iwbI!CVq~x*z(G:Bba#-YlbbwJ($z%fOpW8)AvH=~J/%S;L$OX/xR*I970@Oc!MM/qI3!J*a6(/Q,#R[zklaj~.JnaICPD:yc%n#ZsC6Eh]Y(*6(mOw6b",
    "H5?o&0?zdEMM/qI3!D!L6(/Q,$-e$zlaj~.Izr,#PD:yc3~3rFC6Eh=0i@iumOw6ev$Ry4AQv@MN,9oEfL!JnXsJ0YE+LB5RGgMTx$x/~QgT=US;*TR#f*Sl",
    "laj;6JXa!ulPn+;Xel[;E,p%rRGgMTx#5fyQgT=UYuf73IV?x&xGE?A.gx*C:olUIVI)+ukwHaakOPXp90ew&q!tx[YFPj]SOLIN1BxB#1tz7Cg@VFDSpYbi",
    "0l,pfhhYI&7,f(HkNc$s90;+&Wz,ZvYFPj]SOLIN1Bt3x1tz7CZ54nVSpYbr0l,pfhd23HCZ&)A6=VNC060Php[sGuoR&bf5+Ah[zLS!~SqQaOR=72*fYc16",
    "Ajvr@lGB8:%[GQo;6C$UaX6x+qonM-;70Q_8115=N!el?Z?=xfqeV&C0gyo7rKIe#m#Ovrl?t_QmOzMDLrK^X*:nKWg0n;QvdbVt$)Kd]Wsq75QBrnUN(udv",
    "G=X@pNLf~tQg&JZ871z_J1l=CaL6cW;6ClnZ3UzxSpaB!aM99svdA-DXz4pFWCsx9be)!21Fx7gPRlH?hOHVpWvBBK1&tLaXV8F#Fps(Wr0lW?yd^ii*[lQE",
    "1sD;.&]B3-j2NFjsXHu!=hlZ6r0lW;L9djdld]kPR!/5?*./AAOsPXjWspjiqir20$OA!*wvLms6k;X(MM:FcU^whgr0lfSIxkJ4c3N,H#E4N+*/f@pLuo_x",
    "M$e%U6l0UfLrK^W*;KuyLmNd&vI-Q)3819x1sRsZQBrnU5#pgJLrK^W1cKo41t(:oLOQlhld]MHDUsraPRk&b]w?9iWsnAkeytrR$SBDlc8,&:DB$wvMM:Fc",
    "]TP!06(;n-JVoB+RGpTc5a+y.0zho~mO(_lDU:vwRGpV-1N7ZAPRk&psT7(DWsp&XGzAqWmO&mQ%#.]pS?!8iI;z&ffFuxdC__$?2~wIpqonMzXi7K*(so$=",
    "xFL4YJ1l~XyizFX;6L^o(BPw@ve0@TsbY$g%TAskYsxB49(=RoV)8h]N!er+at0AYp~XqrMh]436rGkqiI(~t*./)Bzd/PwWspaQb%hNlmVgo#GaMA10U(S2",
    "LrK^WN^I0!9VcawHtvK6c3A*u-SkZ%EP]*~S7@,wK_G~q6m*=I1sPslQPOr.QRZ8~MM:FcAT6,,u8kP.$SA~TVuq8lEa()E8VXL!QGyf71t(:Y!e8udld]Mt",
    "3%v4*PRk&VN$5%%J1qbtLNRD5mOv5:@LMZ8Sp/y*sL^4PfHXP*Xz4pFMj&#Hbe)z#8R#e!(so$^WanH@N!er+mYOj~CuNXPHjK.2qXoel8cxd~jERTJDLX8J",
    "F#gvlr0lW?$+Og-ld]Mt2~FaPPRk&Vj!jA$J1qbt:h35h;6LrnKIx&PSp/vPVA0ZcfHVk[Xz4pFMhy9,be)z#8EwiG(so$^WH1s=N!er+l6@f6CuNXPwv5aj",
    "qYEQ-8cxd~jM$xuDLX8JFw2_Mr0lW?$I1+#ld]Mt2~gsSPRk&V:WRu4J1qbtpq3~peqsQTLP?.pP&obDr0lW=O?vLhld]MIufNug*./)87imXHWsp&pVdWhs",
    "mO(~5KNNJGS]_IK%)wH2Z_7Wl;6L^lXDp$lvdAdOSwe!7%OIl,kctXUEP],MUMQ(MvIy]=grTJD&-m($a)OhxAPE:D+8R#FN[ZG79Vcaw8g=Lzbe)z!1_la%",
    "PRk&pu1!ihJ1l~X;/&ds;6L^m!L*~Kve5O%MrI0/hXX@#CuNXPESIGXot8mHddU.Nc3A_(SrX7vEP]*/vnZ)MvIy^UfT5)9&-mrj@JWhL0U$))LrK^WN^xDK",
    "9VcawL0tOHld]MIrS*1:*./)8eo-qBWsp&sv4tHcmO(~RLKJkJS]_KS%)wH2l.3oFXkzIQmRed@TxFLwF~uu1cNl[aWu4ZR@$-Fotm,iXJfkAshyp,^KoVzF",
    "0Ft)s1ew,iB&-(KCUw^/D)htworWL=#W4U$WrzYxN.b24fFuYT0VZ~sL3.peXKjcAYRW(oynrMxR(aY(Avl~,v%JUw1Q?1Ko%TQp61.dE=G.~MKi0ymo)$m_",
    "5(Jc0=iG8NfIOnCjgSIB;4/cFjDQjZqA068WB[yvQAJthAOwW[3M$Vt03-9uQC4~x0U(0BinG$l2]oy5j3^i?Xwt^gCjcsff?ZV3YtzPzG/!N5tmhV(%wJk3",
    "x0G:#nRMK+Ff]$?S)XDMrj_;L&m3i%AZN1#G@)qf2E#21FCaxcRiSo~0VKs3dbAwGlk*IVgV/y1IK%,a1^SJ9DF8]K0FW$w1ey@I1ifOAp(Y:+lqmp7WCO5J",
    "Sw&hEAOwLLN,EH?03,~fVOEG)AOxS!%qq~sWB[+1AjMi4hM52)QbJKyHpl=Wwc;7j#y^,K#*^f^vH(bBq=t_3kOE6CWff;7fD#zlD62#40FX[:MOq+a1c8n5",
    "D$x=lBpTgHR*2aEC*Al@Wf39)h*.:K/H*aLPH.HOO~O%,G/!NC8fNNPY5f[_w~&F7Pb2NH=Rn~;sQj[5cB-FfepvuWd,!nFkOYYCw+%.,2sn_#kINtl6U=#U",
    "vH+0BwBe_y2;sf$8js5$g#w_OmOv5.*PJyU0V1&k!%@KU5G^p_AC?E8utA(PWC0;!EyGdyK*v;_qw:fCC26yUEPx~$BRFb50!W@WhNJSxTA3l+.&Xq]#%B#j",
    "07%W)aMXTTj6T*zN9B+NRUtPGAPEN4&Ki%)lOhvysQj[3S6SnsepvuW/n[.$kOYQH*9_MI1NP?ZkINtl2f6MVKoSNw+%+GT370/6KP,SG#yGfY07xK^aMXTT",
    "VD3ia]IUR$ezM[H0U)&&!%@KUO8IOFAC?E8/2KiXfFucFIBGvEMY-jyqw:fCiYo(#EPy1mAvkJ30!a+rhNJSxA]_2V.&Xq][_Yk-2;T;d8js5$A.bScmOv5-",
    "cAPaI0VBm(!%@KUi*ZwB?2h/_VWWnlfF$[XxN1Kv6ho3QepvuWTYGTS0FXom-i&wwN-qfobi=H5XCMhINkE,@)P7k2IHgf/vH*_MjNz#K2;(i%8js5$k(S=C",
    "mOv5+fwVOrAPFh%3L1~gk&M+$XevJ_A[=D(H6NBhCOZT)kINttH$$2V.&X%03C#?h$OKLW4uYfd0wAdQLs9u-6S.QUsQj[4;/95e%ODX6K6)CDkO+eg4FyN#",
    "1VZK?hNJSxB6^9!QTb#7n(L/Q]IUTM#;hguSpbO%$Iw)MfJ6*gXlg$!A~-ds6(5#Bh?knW)P7k2YawLNKP,Sm=P@CrmOvs760^iRAQ2Q5:9UrI0EiHh$wH1]",
    "Aai,1vgXJEK;?sMAPEAab)_ug:Te_yBZ=dDlo-2_%3LHsIY#r7IZ%K?zR~2NfD$[z*()@nBt)iemW0=VJe8qFLKpsLCCW$%"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=2 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block002
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block003
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨10345, String.intercalate "" [
    "2;0^:j3,d(=N^T8$amazmU@H,f@02?;soWg+IZx5s&bfl@-ZeO;sWQe/62+D(s.Bz;s~p:-05gk!wkd**#+7RikFfFxCN[Y]-]g!f#ae9bD%Pubb=,&dB%6z",
    "4hI4NAR87CRYWv2R(C/[2nz?FQ6d=EW[2WL6Nmw*e~^Q.4KfKK6*3Vr9Wog*B]Cs0Eix%GH8L;WJu*2mMKVD$O)?O[RWeaBT]2lRWinwhZ8B*xbuw[:eKL76",
    "g))IMjWUTcl[=esoidp+r81#1tum/HwKB0Xy)wBn#WKM%%[(X])iTjC,7;uS.uc(i3jr/Nq#8!gNs)t0no=0P74ejtlE=4MVgRwQirP]tWg^wEI)j2,:@8SA",
    "l:.ssjHOW0Pii[/X=~-PQrl=uag;~4FLF;+im;D#N=C3?E-5+o6mREVH3lFHX,!3;1-$fXW-ST~r-5Y=Z7Jh45V*:DEKek:l:iuk6]SEHq;Z][1(?ou(xKZB",
    "AGD_/+2Z3W0I;!f+EjL8N0yZx0R;.zFsniX-+TLer8x$a7a2_PnQ&j,rHc:+w5ep$TH[8Nva5R5R@kH@R+YON:^AAU7A$daN_CKo#;q$~iz^$&0:[TFX-e*!",
    "N19a~ynS(%09dpk4JxNGs:=2N;b5C;APY05O]G^tRg[H~;L.^?!~tV[/QOK[%DL;,eSXZi*nlipV3w7C8CWT$prlb3(+~xTtccRF.0~Sx[#;Gxbz%Upm7m&H",
    "TxDnmLr,d3)(k)v(zVk]W]j.NquLbW!~ki]5fze2oFyEsaCl_g6%vsE0:1NhNvi2B0D!N,fEfby.rxSANCV8O$Z=c!ILJr;.d4P#u&P7:$OFebY]rORNdR~V",
    "fx8NVK@q_YjNb*uBmv/2r9gZQP2t8tAP*umDgoe$kW4ZW3X%Zw#wKMIWGYAl0puuHiYgf,kO!OPL$JtXI!FV?IzSXukm(/~Ji/g6g+wHPKpsR1yrUu#lWaRq",
    "O(Fs1ih7DFsHBhs4l6Y%qN373064ACa*B*eBmm-kl1eHy.d6fI%zH4XRC,7O0OTpy3=Sk+k?pilPsSA=l1TtLYk#te1C~v(+9B/-0N?YziZWFsi9(cnp(YR]",
    "bJ+6Yn=6;oiNpZYBqWT1s!4Ln14J.FE,eTuz$wv+LX3z6Lk0X=GLO;ppkFas2n~QG=#Yx/yF=b[KqLuU:j,99fJ2^/)T)&Y-AM.xcJe-[P$1Xm@ZhcCiYl0M",
    "AOHXfs!9=*s5Gb~s8py#sC1_gB9.tG5q%:JlBrh&aJEb_-IUe:Qcnu3$wVIszu;S;szEVk03Zwh5.ma^T7qJdhE_gxY^WLgSzB&pzD8E+WpI6!7MfgAL0C~&",
    "7#tqmQbJ7PsAE(]Y9Q1(nu-^N45JN2RT.0FQUJ,cCl,SbX]eBr0BShoQXG#pQU=SS)RD-(H70Th%~G6]V?XIe5Y-ismo*A.^3@ksa7rW!g1!yWc:.LH.RFd!",
    "ISz6djzpY=!-xnqW+00E7Yxyqz+hLwa4(4.;rSIkX_pk.0_w=iULcD6n1Va@frvJMFAzz7j6p5?OvD]P7l.amW+0ybs$vhI%fu94Ll9Gc#W4s@M1l&h7uWWf",
    "#jOp#E).=V3zR#I;(DG&WNA=;v,B*^njw69pkr?^OnEMJ*=OvZw@tfn.B(:z02muK00000$uS=R;I+eVffGsmG=!cD8f@:](ui^PzBHne$_o*6PBD?c#mELO",
    "G8oA[V.Zz7luTTpF:-ZN%4RY[n8]GZBr@K:j9jW;b1]sSrZPk?$y~+A56l*bkH(F=d-RCIk.@!@8KEM%1[?lNo7^nK&tr6RV8d?m$?TdawI.KMam#-v[$g*~",
    "00.Zm000001W@OW&cUPs1WX!VV7kGkrV^Vr8eyiv!KNY1j2dE+2*IW/Nv0ZO896x0B/aXAOq^GNa)FePMp98SNeIcxLnkSjoXTY,sg#h+QdTl=5XsEOCnA^i",
    "S^ufOIQmYc53d^9tdmV*BpwUq$QHO[%&mzZc]F:[[qF2ji+PQ]VZV+Ocg4j:qMWBA8xp-D00005000002?j+bV3*c4HVJ.@:tL7:Og0IEhMQoRn1;nA35rW#",
    "V3=u(o(YU2CULN4d9q*^V/)?B!8T4qY,D3#8Yao0jf];Lg9zC)nX!=$uxcA7.u)/&HViXlnx=7^X2Gm%lbG1aFxW8,vSOPVP%]R(Ga0g.fI(jt:X/$m=b/,y",
    "d;qW7WwaNB#bTDCy)Mq1!l9^AT-,xR5OMa~I_N)0(=RDA9e%RzinVll0LVJ&000007ytkOU.#w;qklUz%?V1shG?irX^qQO#5tNcjwvkBG-w=pO]0t:9A=uh",
    "yaP9Pj8~pu$Y9]-ittQV3:+LWUWtnIgM)[L!ZBWvaB&7JhAY!B4kX2T#eAj;#Tc&)uT-UovlZ(Y?B6cdV!T5YQwIkaSFU2baJQ%!gM*@m/1(+eBES&iImdVW",
    "[:XSxORJjp3bGXG*J#AXpr1H!FgE/yf6=k;PqpdtaNXN4)qcs?0006$00000G7JC!9*@l4G3kFh:mHa9Ofl(#hMOLkn1;ax:55Ap9+.u]ndyupIKgDb=CFMW",
    "$&WBtHFFVy34+I=k&G5h7CeEgV6tRP.c(a8lLTO~YUG0jLj]i_B$zCjEP7K]!DPXh%9?.,CRo8?)yZZHh6?5-OfXq6Sn#H.0;C&!n#uJ8($QBjp~u!Jml!?v",
    "(:]-X*u!sW;yD1^fs5#/@,:@F]Z*S0PA%kZBZU4qkKGj),iUCX7HmrQ00000000003Ze8Eoq,O(CImY@SP..3U@,PQfez4?1Uo_b5bY4/L$p#=4$*vIJ4O+K",
    "Hq6rm3.Ge?BW%w%au@js8)gZ(K*5W]+cZtXMhspY*=SKyFk.lr%^me0gBOW5VVj337[#!oSll&C#p2DghT+U$FBol=Hw-q,:IQ7r/*$;+;b-y4TsHY;1ZZHA",
    "1XuS:i@tqIy^?B~EG,EerS5w+jlNm^Cl+%6ki,9+MsEv:Z$,II3N^Hr00000LjV8(Bmq.gGGETa!zKhw3?HK4ro$!?A.QyiVv=rqCNGRKFXITqz?cGI1@e$y",
    "k1#55vk[$+fm5V2j0&s;oPnK=Rb)&GjO:nJ1YlI-WP.]$0-eWtm/#$/I#W9&s//5Qnb^17Siq?u$z_ys1x_dGFe.QyaHe)lRhKX,:GcBv(K^7jx6oIP/PG;c",
    "W4kT-ycj4oQz*/..?2f/V%J)[[Op;Cb=(K0kMwdMVcn*d;C;7ManluQ0004y000003ZVKJ]&v^QFd_V^lLgk.*)W)GZIcZ)mf0~5d~K5y7)IGKbj:_Jz&DKJ",
    "H%#+*A%YvCx;r2f3/rHg(;s4hV20t%m[3rW1UC;F)HjVYA,I!t8N70s4aFO#jpJ0oZY.q3Zyd%5afa!Lc*QV7pl3~UjKL1xEusi+z?]+;UlKupKp,pNNCrT;",
    "qFx$88%x@vu8J!65DO$Vw_/G4e&J_y5s(XnZLok=SEQpa3wZ#!QEw0.9i6@:kYgYhUff],a*a@&LKgA;qN3g)E)$ep0U+i-jJ:+T0@9dRK!h#igGEKWfLthD",
    "gaSeg.r#Z.$OX!#c!3C82v&,VnE.$&SH:Ddlx6XjAQvf5KqdKadqqXOfLtb;gaSg01sQy4$OX!-c!3C8:Sl@InE.$e+Xw[O%8D_hw~z~z7V!cQc4KW73?D.5",
    "=x~AdE2tD=A#WfTDlOs!-OV]E5/LYK%j2vdE:~(O2twXKG*nx_1-ZMI)@Zw~tK,ZdE:tZjAi~~2G,O,E1-kr0LVJyfD1cZXKrT_11P(&pByA8QG68UQQ8Tp-",
    "fLyMqiVTIk#b~IvkPC(;asbq6hJ@VGTgU~.Zx9K7[nYkC$OXWKj8H?8Ldc;@jNt&e+A/NV0?zF6C[JNgyiri*uz*~r85Z(KaGp60H4!oaD5!%JKrU5Pi+Ln;",
    ")Sb4Bff)d_R7r]:7bxzOypoI]BI8Cy41ioPD8&].l=v,UNp27eS)(G_KrR$bVvS&CrR5bC%LoO?(UET;7X^[+N6_*,Vv3A0gaYN0$hVSjga%z[cp-DrqLE-v",
    "0J&PIY/oX+C9,/8NyKUVCJ_(rNdP(K)@;~JNdP(9@J9WqNdP(7hJXhQNdP&]c7O*BNdP%iTmuY@9vO?B0B~3Y1Cgd,0C4n:1Di!;0C5D61DUC40C5zM1C(HB",
    "0C6Oc1B/XP+956w9QazWQXx97q+;Na,:I~[hdxy?Z7psDtcBab0004Rq$Gd.12V~jFh;BqaiGy12R=s=wwCt,).UhI002PuBqV;U7Ba;%87xRkxr*3]jIf4;",
    "lSqS4fYb[eCiYwqmk1:OfR=*2D?;I1q$R5)LRxT?TolP?XSSF=;[5P]Os5QjDv#4jX43&mnE]c82hik%mSvJsP)-n@TkO*a52HvyXy35Oqw:J^dDnyK;]Tm[",
    "zB.AF[11$,?r9c[-Q+^C:1m/IOh7UMFg_@$ga%0Z5Bqz07k__F6PD2sa4]FqJ4)JRA5kKfk05xO=ZH0@%#?=E6$i;D6Q4/500003DIp]PN~Dy.julBbC08nv",
    "s!JqQK~$GCWHPBRB+kWBMM.BFNnbpp1@;5dWaXukR_=7VM6?SaLq.!ad;yD2LzE9;?F:vp02~r/X$:JH7FMZMs=P;f,XKa1t0zq-0!SAy6/dy=kSa@KSubJ$",
    "B2fd8BtRr=vcC^*l;yM(lP-D;Gg=^v5Gep;NHSR=1,~[wdAn$cK(K=2%O9E&s+^JkF+BlBApg&W[X]so,vA!A0gyO000000kgkHhM1W9jP%HK%j93,9Obhi)",
    ":]rh!i9ugXTM9u%=KWkD!gvHlC=QUjZoTu4cWve)5Pqc#J;Bec*=_bY0Eo^_00000WD9][B0w_dJQe#/,o&ezHU-]mcPs~$gg~#RG*9].@$ZxP6o8B%GM_%E",
    "TxK7Fw5:Tr35Y*(.GC/Q!.E4%004AHHUIzs75kC?#sG]A1?T9iEGLylfUl,@i;n=fanG78L0%yF@%q=)]%7ZLxKP-B2tE:SPkEA.He#Up0Ah3L00000[@ce5",
    "z[s.kO6&5ffDMVBApYBOcn#224+/DqZZ3d^Ixe&81cnGd$X-]4+;p,80001Zq$Gd.XFS0n(N.NMqXQ.2rE+E.Wf=$ZNGQn0MwDc,Ng$&+Qryv0Ng$&F/2eMQ",
    "#MotXmE-lT3a((%03/R3QB_,YfF$@rZ&k+@fR.5@)0l!(RrL0kvZ*3b0=0F0APoXJ%A[QW/DtXQEfD~:3NUhhm:1fVn6I7S5[w-xwUmO3fa/v~e#DSbD&[Lb",
    "eaSbm0p9U_E9p23])izEVfKv+Nd*[XFfdo@nim)X]g=ZtlxVP:?]xWGD6y]5K_J&51g[rM=L.5diB$?g9%6tEu@P2=8klM9zl@mV79gVsU5TZ3$*-v3WWq/&",
    "!5&yNRT=Yr!+-aCRT=YrUFDT(dFhrJG?Ke2sKTqYwm/CGR.u/ihyp-N7WG^SN1bIEe+[Hwm0!eZhANUmzl^9rQUK6O2&zPaerx23Y^#)4AfpN0@ap*=/X/%#",
    "MkL[YMsXSey(lQ)JNvLNaVXhflFm:F@N0Q00T:u7=J$PhPX-Utj7q9l84HvGeW=U$U^)(;.#qULKnBFI3NcAZHac38XsZ-gQGrlu(!Apk!i/vvBot&notiRb",
    "BotsHf*LB3Bots&%DF0$I_ERAyn-N]Rp_a11c[iMD!nTpASTCJuO!3)a*T@5#1f.2^FpmSNiYhpjFMoLXcg$TB77+T=.jSohy_kjhWc/50YVT@!vg!#jurF2",
    "r2wN62q;/=ehC3Z0pQ7jLy1+3W0aDBFU2T5VLUc43Nb8!j9p+*UH2q]nSp*u.rUZB.p3KJNGQfjFx~lbXyUAJQGtf((!RS8B8-!FBot#^I$APmBot$4vkoei",
    "1sE9)uS%s!!z/f)AdfB5edd&_BlwtAufE6ulF25D/CJ=sqaxm[1gO(&Ss*zn;5aR;C*f3+A46!#a*zg)R^QflTk~HeI:v~AAq5x]FTo%bUpyJG3Nb3VjL,g1",
    "kQ7jY8(0@OmPD[~UMK[ONI?zG3,U,0SWgt_0*p(Rk0h!TfqrR1mDl5i02:nmD9.=1-^Y35qO6UuMi8~dO9D(mj55HRmGK]wkqNLp5RDl&k@s:&/S:w%k@s;N",
    "Wnh&^O=:%1UO?s2s]-)w0!?r_6._qMkS:&sSO]VOAx1?LQVCJZ)UrV6DX~.6l2dZ21^]CnUPT_cNW99V0JrA8Wz[K4C@)M@U^)(rBEEQTpcG.R1sP-m$sj19",
    "JXA0*aV_wCbl6Y[9*_~Jm:1=d7@go/C.PdpK_JJ4?hgwFzaxwb*qH#Xv_RxcMgvQcO9[w&iZa4-kWq]pWU$H9I!GwY9hMYTROuk2hE[T7.4M;M(v]:90*bJt",
    "$N;i2qKdGl!~r7Ki+Zqzrj=dcgQTPqsRvPHMN(H1$fG2#DFA7pTva12zcunkN=$1$5K)0I]E[7e?TkU7qY~zo$c4oK0YwNXje&k;fy)8o=@.8$gcM?FzeIra",
    "gz[GTD8$GmF_Eo^0HZ.*m39NyO!ik@GcW*b12e+fh/w4e8Db=+D9Dv%7,aHDBot))7s=K3gpg5-11lt^pv*GGO7aNtMOch!0Fq,@MOckw0FglPy-y!;nM+1R",
    "6oOO)B[lDVOITGQWR^q54JnkAq,@NtzDU^i5dgR5Fd[a@Kqx]A.X~T#V1mAQ2%r:Vp#:QUFVP;.U@6g72yrqIj98jbz#fo,.zayyiJuDzijsg)M~Hgjuf,z)",
    "@9e(GZ5fydQGq5](#9JQ(u_c)Bot!@nCvorQj!WX#%^:mRZ2)GV]Mh1c-iMHG?Ke2WTLENvH(cTjH0Y#u:eS%BHpZAsq-9aAzvv3szSh7K~$HVi73f0%0L/f",
    "(iKSPZ@Rv::Y5;_gcM*$zeIpgeDXfPD8$HRG4feJ08v5-m6in[CVeai0m/bJ@7G8vFb[M/5n()UP*L$P4@sH;,(V:5z,4v#GXN-WMow*[]$dI+mOt89QJ/hF",
    "D9QwoK_JKok)o/SK_G@.trDt^Fv_v$$Ro(mWC5isNv7r%tbnorNrdR4ta:p3)T1KaDFmqoHd!H:n24%F$uSvJfcn2?J:rlCBzxsjfLrrl4$vlu6d;r^(*ogu",
    "KNa)J.p84,2q;(z1snw*upUMj1UQ)RMmc:bU;bQ-=,o0Z#K)zCCDA_Aqr?RO*W@t]8xtQDwv5aGq(I;AX/R~]T,sS@QUP(61$ecEtt]:@Be2UmQHUSJ85Z;t",
    "07x+A0!,;$5(nXklRC?mf$;Gh&btr.eVBkGu*3l%wjc:Ju:eRPhyqOPKoSkz0FygR1ct@9B+lCqBr#Zk(jDXhQwp/rnE)hl;O^4T[yd2[Y:X.,-A8,h3wecE",
    "JS:0[L7uRyXNiykNG@%otnsn]2;pZARh~vb0U;5z3bV;]03:oNVODvWAOwZF:;+SgWB[!4*+p6DkpPl%l4!z+3Z&7cfR#zW+jfkTAtpizImM.8A-yX8c_Exu",
    "mrctHgrtb0%:xjDw6j9e&7&-ULIxqmt4l(Rn/CTW67mF4g.2PBKoSVOx2r+SK,)0LXg!DmH^#(X5Mlt3+YkhrSb!uG!~rIRAPEMD07-/H0z+ys5=/0[kkTwb",
    "X%6xL4TV_3EPxUn=Gz=HVUPkrE2b4@46*/71n9!8p]76yAh%dmv?K~ABqKu#R),k;1cu?aD$wg70FpWkMOq$Y0FlK3g.2nEfD%eAFsnoikOD$Q#uaFZvH(b#",
    "w4$vMNPtOG$u/QG1yXEM&Pt=[li=~58bVBljPrbqL?f:[7V-1/3FLjQFD&z?3NmXT;pr*R!~r2aAPFSMB%^JkikN?Tl@N%!I@A?7tbims=/z$!jSbKAl/~0@",
    "lBH16PFgUh)~tXe9[aBqkiF3zQrcnw=:IB*kbK7M8&!_5Se]A+0FZU;8dDWw4DwXR1d+3_1sm0nc?/+MKoSHWyGm*dd!9-~0FooWK%.JXU/O:/hyp:y%V^#)",
    "fE&qE0zl_30*,3P1i()vF#t#.fUPP3j-nbp07w~_pi$LXN7#Mj!~r4JAGD_-)dl3L0U$&Hfk$-=D))zyn1CcpN0yZxei6KtfFu.SP$/=Owx_ZVvH*~c$v~sZ",
    "N4V3QJIDe,DNaR]KV3,gCLjp~Qq7f1a1gI4APENjlnOrUf,$4K7/R/zZ&p:iynMW+fFvu%P$:Vb(3(c@vH*_J$v~s@E]XTcVTb_jPCyb.NsFxyQUh54#uenC",
    "0U%.y2[VPU0W!BBkOYA#N(CUbNCDwq%s:(easZO4O)Qv-6IlRA7382&A#mcVD,y&3@~#%AfF!lGP$:.pO4h3KVgQgtkOY-)m=Cg)8pr_buO$MJ1i=%HU,lpg",
    ",njrtBn$mBDHW[M5,Rdg0FXb[1eQ8t083kt$O1vwB;6I_hO1n!Rv,xkIRHs#Bfk9mNbO@+/~t401cWrfB(-MOSwpmd!H5DwWHZ[iMl%#u8!2j%0w7oEB=D[h",
    "A(5wBQn4fg0wRl/B=BUtA^O?.Qne%kKu3CZ7-y*$bQU&Ba!3S3$GhyMz7PnN66_-OkO+gUTG:kUAQ1#@*(hB!5e38!vX%)TA@j[jP@=[V7NCi-EK)!s1T^M:",
    "VvvADnxkZ)B!EODYBx$*S#W;v8:;iYq._-ts*cK8p#X:$X30XJ0EjcNWt6l=2n0;Uc1jd-0zg:fC1uT!=:_BX#vlm/XLY5WgrDyv/Ml+Y5G4$2eDaqG2#;gi",
    "lqV@:=1ce~R:%P+p4F1GQHTOcS[_$%3g14,O.4gb0^by%.[[iNK-pK#Ae/xnga!?1m,50)0Zgreg:eCxpeAy6RK]5$Vqa,,SpZn#&2d!5S)y2QRK]5VlqC?y",
    "SpZonVR2N(ShJ8jRK]5VuC8%$SpZoh*:P0HSt3^vRK]5V559GASpZoL:2XxXSs(ZxRK]5V=uGQgSpZoG(Q#D9S!_=qRK]5VL.AM@un/O=sf=A!scpjIvH,H9",
    "O5&,EvCjE2sf=A!f+],VvH,DqO5&,Ev3njhsf=A!em^1pvH,H2+Ty8.v8!z$sf=A!zqC=~vH,Df?5UtCv2%uQsf=A!lopEOvH,Dg%HpYvv3$_(sf=A!L6U&t",
    "MN/7S%i*ru,j))EjD55eVJK]_BSBLcfILTyXewhY2Z&gWZqbmCAP*Ad+6tJ.0pa_L%S12afIOJtXewhY2ZfXDxX2[s7YnIgV/RC;QBP.pG:[][7OXhPWC7%#",
    "t3gv4fIK3aXewhY2a3;#1x#g,=a5_[sf=A!AV_$-F@u6cqt,MPGROnO,PVGpSpayQ*3eYOAP)~$4hopdcp:@mRK]5V2]pjbn9Cp!LCV;+u#^pY$)Kr:Kn?7Z",
    "G!,$H0mE[*f~GRaIFDsERK]5V6;4eYn9CpsM5T=jSpYZ[($G_KAO]spS@+uU0O8n$K~ouI969g1Dq_2wiEe3VOl6P*Y/o=?XsTl@8FpG4)v;7:BAN*lt]Rxj",
    "+*xo=1CFLLWrQF~673yKs$(usECb_YI+)8YlQfqOv~=9,jJ5**IGL,dT_)+)Ei(44z&h$.##/JLUOal#sf=6bEtfd!^5F)Z$8~G5WB#TxWr/m-HHZC7nA@]b",
    "z5.v6z!(66Ol?#4hXG6h+mX8:0+.4rqYF2VFa.HU]7D/I3S(]Y+Bgbe#=vc!a1@84gu2SarZUPoo*edyu:i6^u-M9.3x%_%6,-H2b8WCqsf=A#*&1NtWsnPv",
    "giRGpvH?1=pyH]F3zJ]V6,-H2a~Y)Vsf=A#T$zC4WsnPzN39i1vH?1)2-!,X3yu+=6,-H2b0x&:sf=A#,OsS%WsnP!evK7OvH?1%7~,jn3zL+c6,-H2a~VjD",
    "sf=A#)6.aRWsnP!ku4QWvH?1%$l^Gt3zRRt6,-H2a~NGssf=A#ip_8SWsnPy8m$#fvH?1+SmLRS3yz%q6,-H2b0i&&sf=A#4P*%7WsnPm4(%08vH?3aaN;.q",
    "3xi[y6,-H2bJ9J]sf=A#jKXr@vH==/.)W#KKrUfKTvaia4AX.[F@u6s0#CG6GROtYr(/qyKrTOGv]f-d1.ZpQil#EiL[K0wF@u6scVo0wGROtY;.0z)KrUv:",
    "G*vN]1.Xf(il#EiZ0i?!F@u6sLQ*tUGROtY[(uixKrUv,v]f-d1.XgCil#EiaBn8VF@u6sKVGy^GROtYXl9D0B@Eb*Xerbz1B=q91xw^SGBto4$N^d;4g#g_",
    "EYcdl[D6g&U.UzGaY:lXseG~k2CxHw061Wm&]Nh~?2V(KAPxkh-T6+bQu$-64PXZW0C1?#fT;[4;v_6vSpYay0l,wgB&btZUo3zetN[FD4h^8;IE1)BSgK4g",
    "cyv@8jIfH]%E.4jQyFDAy_@~3zNRw8imLyEZ52#qV/iN^AQ5Ql#Zwt;Mc(#NY06@P8Ei/phq1*^AQ/UTj#[+=mX~sPC:;b%)Zn~+p]b0rWz,*a&aD+pvhX9u",
    "IN+&@fdXI@6,-H91mZ:wn9C3)I[^qI8E63?h%v!aAPEBkni[nP0VHRL$Ws^&2b;z%n9Cpy=+_TJS$GgOw$aqaF9Is(S~]4?-6yvWM?hPP%fNCYF@t1mUTw5h",
    ".fA0KfrH_!Ol6Q!gt*5IDwxX)VhcDLQyF9wqt[n=V/RJ.vlD2lWspaSrVR~Dv-dH8DWIv0KoU0Fv?6o7B~8=_j-1om1d2.eF@u6Y-JO=jv.fg*eWIz1pG-v:",
    "G*vN]l)G1bQyF3)o,X4:mLeU;@q0@pqa;Q$0,hM-Wsp&VQ?yTVn9CIF[fQpi8Dtb.?-.zxEP]-X0%)pZkVlMS%;(Ut0FYtRps9;s5/D3UH8GYzO?E=trZUJS",
    "sn-WpmOvT/6C8Ch3NV.L.Ef0YfrP0zOl6::,:MB2ScoMq($Q4LhjQOQ6,-G@Et6#JJUJ,I6kw0A!&4b#!ZhfS28yOK1sQ2[a8$,wz^YLMrZUJVs7Qv2##sb,",
    "V!qJS%RmVRSego$WC15X6GKxOf:f;6IO/08pmyY#QyF9d)y(0;%OIm4nOZuSWE5xcOGi=~2dt44XsTl?xo#S;rZU7s*HlJ^T$E&%2914_F@u9@D/oA&--D;e",
    "kDmEBOl6Q!?)]CUkWqn^jTKB~2/L%Ep]b0r5)und6)~282Cmc[jIscc$nl_6mO&~%OB]7E0MWo!.Ef0Yf^64xOl6Q!Ox!IUjIs(dpjo4,mO(~EbhLFb(4)w%",
    "/8C2/WS4@do..y$vI-Y3#i6N-T3]Pr92GH?Fx/d/sf=A-2/.uZWsp&k/[9sZvIy]+J)x.LfD#*-92GH?kljK3sf=A!KX@%KF@u9p(r+AfvH-QhkmIS0QHVa]",
    "9ZY4A2!wY:V/RJ.gu[g+Wsp&oJ8d0IvI-X~nS,f_A-;3~mO(_b/QK4j$SA~oR)VH71sL4i&]W1*qd#YiDwxY4-M/mAQyF9tQ21j*V/VwAfgNZnWsn4wfh[S8",
    "vI$b&*yE]-27!H^9ZY4A9kMb.V/RJ.tzl?DWsp&smyI1vvI-VNX[[u(K_JG6Fm*AO%Yb;@$SA.d#)hUc1sJ1g&]W1*qZDi63Yg0vW%7wyQyF9w86x]dV/RI?",
    "WshiTWuOF%&FuwDvH+3_t)Z!mK[LxV9Cb04&;Hp^sf=A!l00zZWsp&Wz3m,LvI-Y:WuvK#K_J5gv~=9,?~PXu3Z?p9tB*!z1sEHW(A36RqY^.:3Yg0vV-i1Y",
    "QyF9w/v5-=V/RJ.c))0;WspaML5&Sev-dJ;QJ^=eKoU!_G&M1nB_@-Ij-1om1wX6fF@u6Ys^6f&vI-P+QKPAhK_K7Tv~=9,D8_#oj-1omxWtDhRK]8!G3d-_",
    "qZ9J^8kox.Vb(;(QyF9w/N-j_%OIlzp$,a^1sG6z(NxA+j^t)i8kox.A;c~wQyFLhaz-VH%OD8?N*WrNWD/xKamP~[4GGB+I+)8KCseeK##sdz9k9]V%OImF",
    "Ct5m~WE5k5qeoL24@tpyV5(y+PMGv&7f6DTn9Iup%PmX@TQ69+n1Z~Dnl@eZ:_51%ZHOPhL-?),BnH/eCTAFcc@pL)tUwY1(g2e)2:~HkNtxy#fs.(f[w#;x",
    "G/L.[0zgbK5=vyjLdRM@Lc];e;H~y/0Fa2g1eu~=KNI$lhj]/.qO8[m5+F[Ft2B&&gc(+7%@^=TYNHw^OvnKsfX0fmvH(aB.)W.9fD!_VXsb001c1jGD$PqE",
    "ATnH.vsB0d5T2Hb)v?FcnsuVAjDQjcU1+N]AOwN;nkvn60U%t5inCtGNg=6QAw)/kXws/PB,h1~#YwTtLK,Zw!K5U_0i;L3@@huuc_Ey1-sGzq/blO_0[cCj",
    "-irVMgppOOJSC6:&Ug0:kOYFPHw[/[fv0[+JSC6:mYEj~kOYC;Hw[/[hSZY#JSC6:!1Ol@kOYJ3hYdU:B:%#jY2hq=9c@O&31k5xJ;+C!0U(Qt!%qohYC$$V",
    "31k5vFkQn:0U(=O!%qohXx-2x31k5vqV2-?0U&!h!%qohW(]tQ31k5v:HWh[0U%[8!%qohb?Pi531k5vjt#;40U&B3!%qohUsixU31k5vMy.n70U&Mz!%qoh",
    "79]%B31k5w!Fj@?APG5t;izSY2Cp+AcuOD&D+R6?APEfct]Qkt5qg~jcuOD&hF2~cAPEuKZW;$;83U;/cuOD&y27p+APEfa;izSY0tgM-cuOD&dk8KXAPEEu",
    "P8xViNvB]))52K*M9n2^SpY~Hk8sn%NH]A0)52K*j-Zx.SpY~W=?I6@0!RkghMp404^MA*637BU5Sxac0ziuvhMp408C0hW637BUiQ9&r0ziqnhMp406GAyF",
    "637BU8XJb50zi$hhMp407*Bue637BU;^X)x0zi+vhMp401vTkw637BU/^hH^KoSP495nEj=R8qMr,ZUK2]O~5=RmR#)4m)uvH/kJ(BP+p2!Vd#4Ll[~M*Lrg",
    "-Vghe.lHzZWC9;:-lob_5gko&3V2H(ztBp~!dU/[w4~6_OCS+85];RZ0EnyLaMQwBLYU(/o)X9eZ*.dwmOvs1AsjUD0TEW[pr;egB5MmrH1L)]6k6vTgt7q.",
    "Z113@mOvsVC:%8K0TCzf-HQMLhSN3lJSC6@;6rptEPzBG3g][_5D0/d(#p#NB?]Kq!T?yJmy(3tgckKC%+nAAo5)O=vim;n,61D90I"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=2 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block003
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block004
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨10043, String.intercalate "" [
    "2;0^:j3,XJgmaE@+-#ADym[oXjC7WI@-!MI.ah3Nn0eZG@-RXp;sWQe/62+D(s.Bz;s~p:-05gk!wkd**#+7RikFfFxCN[Y]-]g!f#ae9bD%Pubb=,&dB%6z",
    "2;qiIAQ%%5R6^rWR(C/[7(^Fk?oI~&fyHfg$vA*03-c(KkZF)fkg1S~km,/gktvZ0k!g[hk*Sf1k;E1ik^~l2l4+7jlBtr3lIfDklPQx4lWCJllc^%5lj)Pm",
    "lqr,6lxdVnl&O=7l.Abol@[_8m1&hpm8q49mFbnqmMNAAmT8trmZ@GBmg$zsNqB*AWgycql1z*mb4e!FAY5dV7DW;dl0]5Fqe&vRO.ZJ/78!u*l2hzJLrE$I",
    "1$..cX)q80n1C#DTWut?$u1@6WPCojSb![MV$CGQ$uY)~R;%R%7/SEdYAqzx$u)M89oVqASb!]_c+Dj7$vn1@YbPkU7/SEvfGs5e$v];-z_Yak*nljbhm9o-",
    "$wT&%UFSNun1C#Hj@oBK$w!uw*owfon1C$*at$Qn$vGC1h/E^ZSb!^8mQ5ur$xAkp;K@&d*nljL,Hj!:$!_JY1_TQP7/SEYoJ_P*$xb$s?Epts*nli%qpc,G",
    "$x,H#(^#(rn1C!&s^@Vn$yJt-2gruFSb!^PvTY;^$yr8]L%Mjl7/SE#xy:bU$z1l5.AUzE*nlip!7U^!$zZ0E=UINGn1C!=$c,hA$z)cNJK?=YSb!]9&+R3h",
    "$!G;Wt5IOM7/SE=*G(m;$!oTf0],f@/F#l^6NmuNxQMEf6e4KW&kV*LR7ykvzDit@s@88PfUm(x83OeH83+S@9wZ1w2_MFckOzsG6XsEnszd;e=lhQpq8IW2",
    "1H_NS6jTyO0C.Yk:x@a)!YXNkR2oPFcuHIpjDtx4vZs#AB1i+kN;jCGgh:E+6-E/EP?lmf-tz09G8H5NJV[N%MMETj2Z;c6D9B[x0P%qs#T5:cKpq_PD&ry2",
    "=JV*&o)D4%qaqTZIv8CY2ZfVtD5*4v0C7r]1r,#MKn=;@w4$QYNCCs)C6rWRNdP#o3#N*VBmm%45y~n#q.^b%;BPX61ds!V0^qFmB9Z[cF7AaDq:;_m+M6t*",
    "94wn+Q4erH0OhiLS~686K#4#qCD0??bvojqN444o5CcP,kjNM(E;Go[3@B]35Z3vk-_l$4$iPe[],.Xs:7*fo2,,470G6ChWDFoSG0%=MWjMHlKqLXaWe]dr",
    "A.w66RZ51yGR8D&c?[i85Nq;hjN7586,+t%000EVB;(E88dMThDpVp/I#e/LOB6y:ivcAOD&T=I$%e93D?@k6-Z:X#gW)Pk8Id@CCM;(d0e^&K00004Oj1Hf",
    "tJYIcl,I*4+]$dto2g^s*,i2;icF?msl_#~RZK)EaSU*KMp8mbL8x.76lx?YMjDGX)C]9dXsR/ldi3kY3B[mMIMhf.fHfX+sSZGzsRNKkYDnaX8k0E&hN(@U",
    "v8hv#3Tl^,OPYo[CeceqB=zXEUk2#7fl7cu5Jvz!h&c]&B926y$itCm5Ji4zL1=Y^z?]bzUlKup)/&cAc@Ag,Ad39sK?6E01b6Vf5N!f6Ad:w9f;N7th&q9o",
    "5KVrWK^TI2#2,Nnh$z2QAg2G9Vi2IF1QlP5NG&jlXl;Qsr1YLGq1.6[Wr$E*N]knGp/OgK3*+6N8,DcB$#bOxAWJf11Ikv+gEhUoz_dGP00000i2wiqKCzxj",
    "X&/tgF0@y$Bqkb2/8@t1ic3il(nay4PB^k8#mVL_AegxTV&+2[lni8qF@MXkNM.fl7[aTw/2ICeOk]]+lCg[GrY:eNxfsSs(HSe4,xJI#*hk^/=4f!:T*&HK",
    "/#0:j)B@1;InC_)&S$Z=0We]/,]k+SzFL!Klep!,2z]dU000CG000000D:rxPv:CLN(4+AX+d:?4Jb=7!KDp0STv#:-^7#cgkaK(NyZvc896,4BoikfjGV_2",
    "a)FePMp98SNes!#LnkSjoXTY,sg#inQdTl=6v=oSCnFh2t^cXNz:K,/c-Ru!nrje!=Lx4#wZj/8Y)Jk.qu!2XlRXp3%x(A9]BWFGE,FI_.vAO?mFv9_001c1",
    "00000$QS;sePd9NPv:kBN(4/U2^-zR!6,~N*d+_%TLhvU.6x9hglrOv8OMTA2Fadm!Gdg.kl4&d*f5QgXd4+E8wQE8O(SC=lVHO($)-:%lx!M;**Q&&lFfq.",
    "8z!l,GGVZ5Q)K2g#!WU1u56gbOVkX(iy4gB$ABQO.L*wT$9Q]i!afrfQ8L-KP2#aj(@WWn8(~n;ZLV@Beh4[G]T+tgcWI=fJr2KFbj4b@003ki00000?b7z1",
    "G++v$Ge&.q:ojN)OfyD-hMP2KXooXKMv6,[G,$pv8%B&Hd5zx3-27Q9V!RUt$b1vTitvnAf$&Z@E737tN5MG-uMEX]p9JKXy+al0d/r#n=eEhW=J;BZ),hhG",
    "!8wL26vceU1m:8pa~0zsy+Fdf6UKZaL&vT:A-,W-=AyT4/RR^eHSPCTDbkl$iHsFwaN(_e[ddLh4Lo3N)8zl8wqBoWleFQx1bwRg00000000006+mPd]Oo!@",
    "K#7k=C=!(,r3r:T?r5E59+X3vW73LCjCxUgIL_HjXFTkO:_LS%i0p;1jPe;_osi)jodZ[RvK.q#q,x_YLxy%U&0Lapbq:aKtCEh$A/u9-a#[69I~mnAOgkag",
    "V;4&Lr([&%XBgGVtcP6en#p:BC2;0VJ@4p]!Sw^W?nRqc8+%TfSe+)uUqw%Kbt/3Jtk]pkZzFH&C,K5=/%~3ILxl8xVpqQO000290000051@yRLyiEdLymtt",
    "LymzHLym&$Lym-QLym=.Lym_ZLyn3^Lyn8%!-Xw2XPahmn_z^n&k;p=8-2p]&N-SWn_&hn&Ox;ln_(6%&Pldm8,^(U&QZ2%8-2;4&RMo%8,_Uk&SAD^n_-#t",
    "&S^z]n_#vs?#e9*&l%$mR$FM^CBtv=&@-#]Kt+Fa@[MUdyW4?5V#3go8eZqK2-1eL!f^IXsSH2).Yw=/ru18s0Hb1800000kT;JUhDZXbFv&li))?/fFvBGU",
    "G_vUJh-s~,QAuHvN,vBuzeW*-YNLScfNGPTqk;La4D7?eaE(%VosrE]iK.S4vO%hjHA&JlNi^W!sXAtMMyfi7CzQ?~)khH3:Y3RrsOuV_V::1q98*,DXJpe/",
    "u4.Evy+F#NotVt=;h[g:RQiK&c3bz(Fi:j8QJGhG[VtVPuC-f^pe$C!=JQS9/-S[=yG./0-C1=LrYhCh00SW700000f%Gr]+hl+$6Ks;DU2T$q6AiLZLru0y",
    "D2F!5B=~v~WTN/n;37?_XPc&Ro5lgWPZ7Fc8?.BTPC2;?o5q2^PC:e8o5qpDPD#398?)Q#PEopQ8?.ZbPFcEQ8?)/@PGP!ho5wN3PHDPgo5nH2?#eL.PZ[6G",
    "WW-F0fWWV~-9n9!y+9x.LP!QcOrl-I;lzO#X6z[b-sIob7V!X/S)wf&h]y%Rw%9,]BPgRMTgU~=i+F(-UW+!04rBu3+l(L*(y&pJE#v~[MZ7;SN1rQ22r:b2",
    ";bZ+pdow7:7V,geqTV1vFt)j(gqZ,j@VWk;tiBXv3wZ#!QEw0,hM;xrB8,4smQ&*mdnn2A=&R*R!~$QIdNfp9AQv9UVE~Y[f]dRUAQv@$-shaYff@0-kPDTC",
    "uz*NmSw:HdkPDir=d6OHqwN(I$OXsT7(gU67?5f0$OX,Yc!3C8(,w,0WCG&/tRNCbMp2XF.O1g4yg,C4hs#ApVgYiO5NjUZD5:%00drPuAqE!m=uMQ%0J%%;",
    "5RY,O3Lq8-fLzs=2pomH?jaWBkPD8iiJho.7dB18gCTDq8Y(T~3x#G]0Mv1i.rPG7KrVQcfJ?e-ri@bt0?!-eC;W!6JW)]QgaYR:$hVR+FwA9WU[9YL6%b-C",
    "E?Xz,c@Y^Bbw,SfWCG+3CMaqmz(i3^M_z^AXvnvcE/oG7h~Q:G1r,!xKrU,fi+Lp&pECB0C_aZUQD!Kz/Cwdkl3RoVZ)nK3KrU_;VvS&iw.Q%ASU=gmjEi^D",
    ".hk3n[YdDuQBkHS0@L,bw~_v!1@o%zra&$,MS@vwHrir_lguC&dQnY~PvI$.Ng]C/]&I,GNgxLpbg%&7NCC-bEC4uK0CJjL01g.E99-=a1BRr44H5Fdk-xzj",
    "Xy&R:0(fRID1bOD0C1XZ01h6K94)a61BfJm3qaz)-wc~pP/K%il1Kr.]44,C!T=k@N6SPdR_Oq/x~UMIUQ#irneWuv0z-oF-I=]xx7I=K00000!O]]ydV!f@",
    "9WX~63Onx62psxvg4$c$,&qQ@000349FUR#ELh7LBxJE6BIYY%J~F_=gW5zI5E@K4#NNw,65#_&K]T+f6][phQWDjYp)EK^t@).fW7^w1fx)C#GMq9aQa;:8",
    "v*Q#^lOW,leGW)TGeqSePAqK8:822%8bTm+[wWnM%Y6/w*ZmHU;l$;I9bkXC.@G.s5P!MxGBtz6XoomJG6*$HIyX!_B0i1uJ,osL-^ve[L@l5peFIa^rdI.I",
    "DPy#)iJ^opJIL^_1Ro9Dr=YBbn/w#)05LiAKmY&$recy3QgE[Q;5Rf;SteAfl[d-4hRT:BrgmjaMN:aCCW*k)7$nL-CoLvSW[I$XmXPGNXvuVl4xk3v9HZG?",
    "S_Ls~1D4C?A*3XL%GD~ZWf;M_1fZV9bkdFDlZ6#BY/9CIc+pcQfFv@g$fir!Ez&4~2$2AiMU;zQOsLX+il$v=qe1B/NFc,kdZZa;A?~sB/2Z3;5.swn.I5kK",
    "Myj0xg)uz/1^a]:w)!WuHs1gq00EFVz5oCKZIG?lBt(Evxlk+iOpI6+DohLY%.RvbqQs!DN,c#TL^?C[*eoZ2IO2k-Vm9mFP[7s8wgCs~K11Gg[dyf)000P#",
    "74QH6L$*M-wIU.~xr4!9s!i,l*-8O&erI,o(F7s^98scwj3E5EuZ$FcAA&NUIYeA$KXSCKFrf*E!6xImbVtLL00000k?nXUj0@d~riI1-l^_]n/6GmLKDEGC",
    "B?E]6-t%3UJ^k2Wes::(4UIqM-U;:anJIvSDi4(RCq9#A00006AOm0k?,Ax(dn&98Y;.YqgH4nGbQOp]jU,+Jpdy39toqxFf)CD%obQ1li*7O(03J6cAOHXW",
    "Fi2;$m1Y?sX+UVH%t1y4a(0sByJBd[l0ilVaa5xv5/bb-m6eoLqDciApE9gU#[#7^SCB[FRJnsnNH,-vOPI0%l3O[NxZ=B66l7b_1gWqZ+E1r3iA.,]%0#wQ",
    "1%5YZK+HfI$]//BAQt=BG;UGu;Mek0n(#~uugOf$Afm*e#L6vYB!Y~,FnBBWNxg^z@lyhf$,vMWAcR1#$__(ff]dMo7%TQ93yc96%nR:LG^,y.Yk-rHENirV",
    "jEp/AUG?k[!GV4Wsxz,(!hj8uAfp@B!%pRijTJD^D8R:3(p[m!tr-%FD8aYAlw[t41sIxp!iu9wAfqjCRjE]ID9Lx02/S&dYH3RHY~qTSwm/C6Z78XBVgQmE",
    "i+Yz/JYm9&]5Bw!l:Q=049b!fQEeGXhyy?DgvyBp,.tVEU$jI5AfpD+@ap*=&3o1bqa=*HeT)SF[@h7r2EV%kLz0cOBk.CI]iz@M07eE1]1ZasCc%pWQIe](",
    "9IB##eW=U$U^)(;;CaQTpaW#FD8[Bu*vV:0MNCq#FfMq*mz,h:MoZ4LFfpU+88VUzMlxsRqNx%/D9(!ja#bQoGG5V=JXkKu8dAK1l%l2SkOD!!3MyWefFzng",
    ",lgQ2D]!MC[G@S/KmO8xvZTOeQ$^u;0MITOvZ8!q/Dtxrtq_mXD8tN_/:VY!U*Um$$wwLUm%%@NiV#tp0]jvJGzP(wfJ2h2:mz7Vfqp4L8WUl$Kq$#%QI3tF",
    "E578AQ!p:dT&8vGHc$bwBot$x7-fyja?j]qFa.y.m)BwnMoa88QIvv#Xvw6IMnRoq--B+W21?,YN^FjN;[2+.n.9*tuON:PseR?=kfR7Fm)~Rn._%ibn#2Jj",
    "85Z:~Dn%Nllm]$9+bRR5lkt=&95h,oyATGHis6+N1,~[&CO&A02th?*3,Cw.&zlBp0Y*x$jOUHYkQ7jY8(0@OmPMd80F(k8Aq5#MFUcT1LTpp81sN@^=:/:R",
    "7v@]GI[%kN0NF4rGi6ICx;YkBQzL9R&~9GQ1ek)1lLBofY2?S:Ha(T[qbAZJ7/.m3il#]gWxNq~Dw!k]FjUIH6pTd~DPBPyQBwmA0U[D]6),Z$L%hc/U;GSC",
    "N,]0#f:et&ttcHBQ)W~SWhuKVA946JFD4)j.rkYO5DR]5JN1mw3J[*fm:1%ZNuM;wGy-s4qXHF+Bn1:8iiQRGCCq3IaRmT_NI?zc3,d=1(3:1g0Y*#/jNs^Y",
    "kSNfCM-I6AG6OpHW;%r:8rG$:Cb0z/CKH,W#NP~~Wa:yL7_,%2il.2hqdx9_DOBko$%a,^=N,,!X,e[4a*CKzKnWKrD5,=u0Fsm.dYD6E)1r)vmLQch2UAK8",
    "%9X]HEg4GW13.YP%8a#$n)yatG(,a5qX%=TBm#sWik1cWCCz8eb:#q~C@zSR3,d;]&:I^V0S,(KjIZ!YkRFhNM@3o/nFXOX1C#/cp#:Qk0qcNKXI]#;02;NI",
    "54McVAfp3,OG$[?e3WFwNd*^LR6:lN2@T~v%M;*np(GS$K+4G~NhKLEUO?rWQxT0RBYw.LF&fALN(E&V56nOkQIT&[5~p,xX+lWE),s@bDQj6$6T]7-v=rl?",
    "DB4+3fLrrl@S%MsP/pj.z[rzr4EeFhpcG[m7!imWASj?)k1#LMG7~?,Bq#(qLJBf91bYB@Xib%d0HY:+t~kQwFcf%)hIQ-xz(/xN:mz8)VhS)gVl.e-a2ZBS",
    "?pH[B/I1EMQj!WWj7O~%N/PWcZIzl-EebMYyn-L(rZJjQMS~ckV-ztJwyw%5E;9shqaxm:B_^Jr(uIA9/Vd~[QuH#VGZO.wqhbKiQPMJ@0JrA85Mb:Qp$I6%",
    "fqsbq+4E$5Kq$$OQJPc%@yUR$Y?.-,88hoZ87n9S9:NMT.?k&g0%%Q*1qB_@hpspmZ;F[2U?aE?%)kmVdQ^o3#1vo&^7kJ&iPDUi2@T~mC1%l,B!Y_*-?oCv",
    "6krJU(JHAV88R%&9u*K_4Jlqh1W]8U$N;eLtrao;0!63c:SNJ_zKSv_n1WP=Gi=klDq.#7G,WXx4KPkEDm~?PYvmsM(GUxMj1+]*zzPt8WodzM$)B0;O9;.I",
    "J[howFbX&d.3MbTC.Hk%3Nj-k:j56ZO@7!Xqb5CQM(9NV6nKZOb;l8W0kUJ_18B??/=7/Xw3%RHTG~vokAmYS3h;gEw3(V:(MC+okUxSh%?OIU#$X8)2]5Ud",
    ":mUS:%UD#*d5]7]]tPN+KF9$f@C?&mpkx4$pz8]m(6RtXn[MPeXqf-ceJ-YLHLQRVH@A~]NXP*p#)TC#tbh@N8c^a-$N;cW@7yWsWB[,:OA48%G5^;IC524X",
    "SpXzw5W/QvOn;$BAz=QBwm/COEwHJYV-_?Pt&~*FG5^-;v4u;6*#IP,kfNq*L-?^ll+cVK?D1aon*EhE/+R0t29T2:%(&DO:qS7AjxgC1GcFeLP30oq-Va0T",
    "LOo-!I+v1x1b_$GNRuNFD;@-efFuT+jU.Yg7V/U;ka,YTp+d3%Tl:jC0zhtO(n=[ZZzUyA0S(Ra6)PYKX_pvQBpyIqB(^7.=/]z)h-L]HVzK~[JIO$yKoDUD",
    "OjU:iB@/r1n2EFRD.BB~yp#$T4NlzI)EIyyQfloat[K(evH*_6$v~lkv#wX$6?H?rCzjGrS4!@CAPEI,lnNOuNx~t#7/R/SfUP9_3I@600FWlDK%t@t;;pSw",
    "hyp/9e$r6w7jGpf2;GP23L7gRoS(dufFuq#EhQb8mhw[MkTYfhp~A8NVQa_i0z!Px0*4C7(/cx(APEG=ITldw(xZ7v07wGI*,BY4HRUBNAl!OsL(OCX(6?F,",
    "1b]70l(%CLUQ%1t4,ZZ(KGr_I9eF4eNHoYwQ1=8;7q#S^0U,xm5,G669sO/VAPEg#lnNi~@WL=#*nlJ*$O1(~PAtlO9b?F=my&=*f?i2Ws&fzohq(YqBqtVc",
    "D2J;o[l9ks0FaUe2?EQA7uq).kOY97N(B*ho.KQXj6f0#.N+eMBdXutKC%Fi3&_vDK?:XoSN(@r/,hxL5(ES.6iL/VQdM~.07xJp1dAOp9?TuK$O1r)B;5@h",
    "Z&tl8Rv,xkasZKMG^So@H(3Bkwd9~tAn+[=Envg_nA$)R5Cn,-$4JS8kOgg!sz_$s@rdI;h(IC,y^Pfm0Em;@HI%GLKq3]PvQWSHh/1D/l&whsK#]907i^ax",
    "Bg3]z$siFFRg1EfVE~Dd,pNAS0w7h%wo.($5ft;CC^M*R65+MkSR]Z%aTVUm+k?rjotq?JkO+z^YgtPagaRZen.Wa82#A,ASxY340wid:B;;J^ifbubOEi!O",
    "*V7f*KoEdL?Y3J#k?vD6HESto=PI=u$z,86AOwu3Y;RAe5=xH,lQT:_c[2E-9-&[CV@!I~YY,&:APx#,u-L5=z!RL@a)EFhAaHoeaZ]XG!w~MRoLK,@vt=Bp",
    "09dn:aZ]XGq(Y31oLK,@m$[9M09b?laZ]XGTCVp?oLK,?@1$q(09fz^aZ]XGhc&[^oLK,@%EfV009gJ2aZ]XG]6NLMoLK,?1Qqd9qKrtWII-k+EK/g90JB*n",
    "-,=&WP=n)pII-k-6td!]0I@fo-,=&WyhR!sII-k,Zi;ck0I@vV-,=&W1r%=MII-k-:w4m+0I_n7-,=&Wc5k-TII-k,AG+eF0I?!Y-,=&Wk~rl$II-k,5#r*f",
    "0I]n9qNg~r7BPdtfm~GQ#fl?vN(%[vC434B77_5LxwI7LAP)lsN(ys_fIKOKmP;F-1Hc_lf_G-W4+&lp8X.om2Z4M^1v$l#9u&&u-~.hiD*(xgII-lnSID5J",
    "8b^_e9)J]NoLK-QmLgD7abyAEZqY$b#gGSuSS.xP$OFKLGJ:4qAP)&(E(&vt0G@NMbBiDkIq(V!&MbgDsHrF?II-loZ#v+o0PqS;pr.&p1HxDsf_G-WSVGdK",
    "IIxpc&pe/~-:ZEVo8p3-iy#LcvI+[wEPxz!sVFJVvH);:WT2,w$N^jSLV_#)AO]VD3JP.JfE*?VC=Ib;0C2KCpr.&p0mJgVf_G-W-?V;X.yMNEQ/C^XMj];j",
    "PH^*Ysgfnb)0^rS7+kv13OaL(bBnOYv#MGuM?15KEO(y!)F^oB:CP.&ELjpNA1dk2:CP/psBFz=ZLK,QIIy4OHvy_s?yd~8$I-^BCjOk@oLHwC5H8/,0&^.X",
    "g1!Qn2~jD40XfaVqOAc-Cpou^RiG(//Qn=*v-]B(/Guq*fTjSP+(^~J6u/XlSM?rV&Mcz.eb?^eVgY1@.3vtz0dbG0qNg~r1.lpGik#xe/J-sVPH^)cnx;Tu",
    "ImM6*#x5,t-:ZQY3bKlviy#*@u$n4!kPDF,MHM-4KrU:iG*ssn7ax-,Dszh.T,r1Wsm;5bBL^OY/N3RN$So99oLK.5b:h)eEPz~VCn%_TvH?2(O[=kb0J%9Z",
    "QB#~*0@MMzMNV-Ka(4U?r#P^!&3+J~oZ[p=p~mKlabyDJ*Lg)w#gGe]Zp]=r$OXsgQi[17AQv[?8Y**(3yZzY6*.L@E?jMkROc2zAIgEWbBiDs+8-@P&Mbgj",
    "k0[jQfLsA&D5/gY0dq=eqNg~rxfSq*Q/C_./E)LKPH^)cZj3[kII-n9fDodm-:ZQfyk;4/WCG!FDMe0kkPDs]4HY=X1-V/=ik#xe7d*gHDszh.luk[rImM6*",
    "YtCgA/N3RN=o+R$iy#*~t4b.!EP!0p4rr-)KrU?*lvL*y0J*B5QB#~*R9UzJr2Mdx#C:;6oTA79O27?RfE,A)-3:*1r?u[TqR0WnzzzbO97@R8DatH:-H&[P",
    "$N^Ht=[9COnxe.CN+1pdfE+aq-3:*1Zm6sPqR0WozzzbO977UHDatH:bgTg2$N^FV4g#E@9l*,K32/ZMATLDGT8eXvabiHKmGfUtDb6f-h0XA4O;?4VII#mh",
    "*vz7*qo+8$IJaMzN;D;(PH^!&aQ=j&6GcvO0gyZmrKdQu7brTN*j-qzP!prSH0Kst7Yr*DY@wG8E!a5[t@pLD0IB=WbBit5IN3=n-/~C,OTvbni$DnqnJx,*",
    "2:;I_8gq*vB!]g?3C/7)a20?LEPylu$Y^,#Td*=HG.4;]*aW65I&+IH0wtwdImMRjCr#HKL=]Aaik#xaSXTEYX3^h,f]ZB]C~3^t&Mu3M$7X1$7C_Y?@p_t_",
    "AfpJX$^[e.f-:UIC~3^t0FYu1pr.&rNF0U.)0^lVq_*yyPH^)sg6L~UII-lHALXN[S@K%FB+*lxIq(rkXsOOEKnNGFROc3+A)1X8Q/D3UTv^#^.kC/Rf]a99",
    "C~3^t&MwP1#U5y:7C_Z9Ei=G8AfqPZ$^[e.f-:r6C~3^t0FYDIpr.&rNG,Q*)0^lVq^ek)PH^)swyTRrII-lHLp7tPSp?uPh^$xW1soCUD5/gZ=&dzxqNg~t",
    "=dvgXik#xpLfbNO,8PbgWE5cSDML.iPH_aDF]+D2II-:b67is;Sp?tBBvDhGWD(*g(L+vgpag:fEd=En0zkazhMeNal@*hyI&+I4gID9)ImM6$,z04v-:ak)",
    "&4P_ciy)&ncFH.)EeEW9?eCy$wERJ!z=n!(pwPFTy]0PUvI-P1@=Spbr#QJf1rY(FoLL1K/?b!W1sDf0QB#~*5#jS_Lr!sI1ceVN1v$l@L@l#3oZ[p/BK~rQ",
    "bBiFAFEN=r#gGP(/#3pY$SA:MQjVPBAfqhoN-,3kf]bv~DCy2DDDo@ZqNg~t77&JQ[!tjqAfpS#$]KTvv;x)6C=Ib;3Nr8apr.&p7#)70Q/C_?-d=X~PH^)r",
    "i4+M#ImMs?ok[6F-:ZF(NOFdpiy)OM!x_nskOqRC%?f+#D8Yejj,2Aiqb9bZI&+I4jCv9Z:CP-IGM@0Zr#P^,cF~!G6kxWkLr!sIQIg[(1v$l#Mi%Ww6z3K_",
    "80oqcQ/C_?-W21YPH^)rlMc~CImMs?DcnT[/N3Q[Gyb$Riy)N)8j3n^EPyo0;[Y_HK_HFa6m-hn1sO*wQPZ4R6l8cBM?15MQJ5XU9XZ92hqjE&AfpH4iW+l?",
    "f]f0XC=Ib;3NX8Bpr.&pD917?ik#xej^kd/8gq*vB-$@;Db6hbkz=/gr#P^z9DNC)oLK~=7uZqLaby9egu6#hvI-P2WTU4z$SBWo!j7EcAfqd7N-,3k4@tp]",
    "V5!b6]ZX[LSp?s*(ooZ!WE5lfSwT*5kWq,oMFly.K_J%IlvL*y1b9W8P_7[Q0VGbsK~8aK1dvkU4LQY,K#3[hoZ[qOMJG0naby9Y6GKN%vI-Q+DWj)21sD)A",
    "QPZ4R6l9nvM?15M:yMua6*.MB-I=p+Afpi3$]KTvf]aU)XerJtMhKhe6z3K_3P83rbBiFOD_f3s&MbmF6m%$QIJ5wfKvkfpSpY~bpitACWD/yX.3~.$0MN%&",
    "qo+8s7%%wE)0^laX42+SPH^)ul.YxAImM7sTY4oO/N5-q+A_azL;&,eCRrG^@LD5FO1R0Eyh^=YCTEy_VUsiMAb%BRlbl&E2=+&rshOrA(lE%k+Ykhbu:eTS",
    "5CoDq07%T?kdx6V8J%JPe_y0k7Jy.1-usX;-;M#^y9)xGoLT=#C1+q$bBjO-Bb%%WPH^[fBy*vGDb6hb1d^mo1v$l@5(uir6z3LzNJ[EWQ/D1/BNjAJPH^[f",
    "g$$[dImMs?2mplz/N5nxN(2_boZ[:^NwoU]Q/D1/AfhTzPH^[fly]jy7(^E!(Jd*WDr@cHlw~#:CPU~7w&o2X4HMV#IKryu;$_$(Q7$)-kQaelw+%VPfORA-",
    "ImM6!:V&rqkOY9jHw[((g/JjMImM6!pf:jnkOY9[Hw[((fU/VxImM6!OPx0jkOYJzHw[((fmt49ImM6!$/[PkkOY8B@YFD4fmzBFImM6!hf4PikOY9*Hw[((",
    "fL5UYImM6!048=0kOYEJw+%VPfvqr$ImM6!mI?%$-:ZF]H5,PU0zzPMhMeNaEbDN)-:ZF)8k:fk0zfE[hMeNaIatvf-:ZF(+.S(c0zoG9hMeNawNsZ1-:ZF*",
    ":3fEp0znm2hMeNaY^jCk-:ZF)stbmk0zvd[hMeNahxeEp-:ZF(5DSK!0zvfwhMeNaoNEs^-:ZF(TT6zV0zo*mhMeNacc-Vq-:ZF(po=l@0zmMRhMeNanP;i=",
    "-:ZF(R%;cw0zopXhMeNa-W1zv-:ZF(1j~k-0zqBIhMeNadG$pL-:ZF*s^$vl0z!^vhMeNat%&/3-:ZF+,YbTj0zwbNhMeNaew][8-:ZF(g]y]~0znMehMeNa",
    "g#:~d-:ZF(jEjbx0znDjhMeNauj%*O-:ZF(,V27D0zo2MhMeNat_R$A-:ZF(d%K35*TF97f_G-W5e^/H8gq*vk,-MxImM6&tDb!Y-:ZL*ZWe_^WCA5*&p_Rc",
    "0T5fQp]F:qi6,aqQ/C_.t/-QzSpbL,&v4V6h!R2*Q/C_.AqiwqPH^)c8v7GNII-l^NqeBDSpbMA9MIF8fJ9hNXerJtA@dz:H0KsT7X&agbBiDmc:LN5#gGVs",
    "l;=F!$OK0E&Vroc0wO!LLr!sI5d+Gzr#P^!Nc,NP6K=Cv9wC,Wx3U09KdZ=10zn1!OJ-e94de:kSfSKZ09%6"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=2 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block004
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block005
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨5324, String.intercalate "" [
    "2;0^:j3+6~=N^T8$amazmU@H,f@02?;soWg+IZx5s&bfl@-ZeO;sWQe/62+D(s.Bz;s~p:-05gk!wkd**#+7RikFfFxCN[Y]-]g!f#ae9bD%Pubb=,&dB%6z",
    "2;qiJ9TpD[R8vzkMu&qiSTGC_A%g&C4A8+J5CF!#pmbCxR0x9ql:]mV.w1&qNl/2I7E~yxhLsE^q2)u0sEJVmDkfA&ii(vKf_,U[XsF3i94a.cM~aS:QUasp",
    "REVhwl@V,g.w/T;Nm7EOR#d2^mX$0jrR7VCsfkkpDrQv3ikg))f~Mt7d=0FOE]a72Do[=)YDtlUo0?hsm/W,#cF_96Bvix!jY$/;2:4P)6e*0fpJD*Jq?KH@",
    "0edQj+LGF3E+(Y56/eeZq]W((d;@)-e66GeF#uhTYAs2q6q:tI@R^7BfG+()W~A^0Pc5lD(g7a^7fP;8Qh*FV3e/zrY=jb@q2p4AUub?RQjW_??3.cdAdiJ8",
    "t]BRkIHn*AYED6?Pz$q:$*D?gl(TA5%1_qb1/.M;)VEs=dbKUsC;nxZ::!zIQ(/e#+LYpI5%8rrD6HkICd2[BN]+QE0[]ZLH7cCSt1U]b63PYkO3Ae/@)=Zs",
    "wQkx7VgS4GbDEXJDO~oY#5)9h09]s_ElU5fuv1dOH]:1?hyv(+L~2-+;U7oRS/E#U8kT/*lnd:kx=ua%rLNkRE,,xXIkb4e(KvtuQ=_,LFOnPy?d1;Egc3pk",
    "zAyB@s@88PfUm(x83OeH6c7iX:/g/z3;K*t2hr6*yfB~-Kp%dgOW49F[2c+yBmw#tM4&%H0#NXvKp$j:ln:_+6dn[^1L$dT!w3+F0rX)TBMJya0rY[AL4*oK",
    "0Q$LrA%z7Z0QxZA6T$[_eF;yyAEOZf1N3rGK:m(OC;C/ZSBxk=n@)YyWFQ_GvU(Uoq96yT;AVMTSr7x$OeFw%!K9!sgNXp1Nz-,rLF7OWqkVB0?#ULVUZP3:",
    "FocOfh_X]ifIYHp$izM906pgIAi^1~lr5qK5=Deb89?Tic:Jq_Km$3n5XcyuCCey5fMMBE1yeu/YZP2YKqo+@[J4.WpoR.gJSiWh&]D4eKyHARk1)s:389$p",
    "U:TNh&y~XnN[_B8#x!bGAAayMYxBE#+o7lsOga0E00hMq0HUA(WdRgY3Q!;HK--7z5lgT?d@9.BsaFIMwoEmWv0AfmPYSHyL:~!K-LM51K[~~(APfJhfB*mh",
    "pqQcvXw~aRW?Eeyv~9VgzDAAInm9hu#ipkemKDYkz~J@oq6nuDm:9%F5=3S?Fj.0(r:GhXgPsu;hnR1IgyO(Kp[_6y.?V8p0Wl$/Xo,XkGeC;a5_GJs7*x.R",
    "5X8odqUHrO]=yk)f:9t:74UA0$P_mqf(Y~jXgQ$9MueIWm_ps]Mnn,[&UPaT3.d:$9^HK2B=JD]rQ!&H1VI(~Y(W+HNP-[~K![TbO?77F5fDp%:5&Io=v#Kg",
    "Lm~.9]Zb(N^280?XoNvcUy4K@VG~3ZDtQPV7PL0@xKesgE:P^-yRyV6k)/ip&(O0-Xod0afsMa.G32;=W)LNr,GSvRjzOB.0AOs_00000#9-sc;MK!#ffG?u",
    "H6Xgw8f]2S)QEFZzBM9_(lCuk(Zpgjc=_?oMX3nHX#z0.NQ@94BM;Md#Gw^G21Thz5ouB_T9_MWg(DDzfW)~L2N9^#kH(F=d-RCIk.@!@8KEM%1[?lNo7^nK",
    "&tr6RV8d?m$?TdawI.KMam#-v[$g*~00.Zm000002B.&)/U~VIffEK#lowbs452W/Fl7xkC4(r3FN@&QQG]U1#G*8YCV(W,sR/_R0#O1.lt@^k5JZ^tp(c^h",
    "NvTOhX-M)Jn3PKrB=l#~M7bt~3P6W_3ywZOScB[w[Ku(-7^92MNAd,(?m8j:/$/g-Z=#pdgyP-~QW$UJ$ldXAUFfGN0Y/2H00000zyJUM#,N5k?R=)~K#8y;",
    "3Ja_)U]IKBn*xTLlGqeO7skM%D8e/cabTKomPiGX#Y9*q5KAUPfntU%mI=[3$w-w7q6,8fp/735EKwzb!3;rxDwZgsSzxSLESZZGiZHN5E0##5$$Ej9Uj[~N",
    "OV~g[-m69JD~^B;7leE!mZD]_&YQ(zsiwUyqBg:z@S-.Ly8IAvMfy7pvhLGMbb1^rI@ZkF0002U00000Yv:pNJ2XHQ1WeI;7%sC$G+]8!%+ZFMq@ajLV))G%",
    "(TpQBiM!a+z$WhFh@,nK+/qgAF&4ohTR[wm$0FJ!i)kJSIRsk:5p6TUCnSq%GA+t=1mzKItVOj;-GD88u;V*=JQJ8jwz(F;gnv*l-lVs,h]/XoivUB9/N-eh",
    ";yt?#F0O0aD#%l%U855if@&k@z_xh-^415mKG&zo!*?[GRr=Dt000R400000$S;o?c:pTVW6AvN:mE/dCK&R9p]B/@.q+mPk0@+EjCn/z/99[W#&eC3?J6#$",
    "wGpx$CdPRRXk%nJO?oOj(B]Z/8yV6nq79JYHZ!JGM4KVhY,g0KiZ(,r*v@d^7Ho%Dv7TbBFxd@vV:qQ+2C?M.sLI9a=Kih%C~=&vCB@e?bkC#pHZa=Td#c3g",
    "-9~kJejBM(e?qA06N[Bp$l*VZqxVHc@o5sp1)CDR00000000001zLRu[Pv+C1WgV*1/fcigu@FR!%d-b-vCT9=kwZLc)m0?JYgCfi)7OdxIiuwo+8-iCBq=b",
    "EaMi)Q7#k;ac3O1vJr5kGmAL^EtLy_GMrh,QEY_:-Z)+za;5367YxT1vzS]VT)0IzAJh!lV$T[I%XNr&NpRcYG!dbKkP%.q]x3xAZua1M*s!!D2A8;)0yg.*",
    "aGY7pDnk$cIT?ez:Ae/?04Ug%00000.PHD-VTb[%6AVx17g%C_p)kV~#SJzXhA4+Hj4;$egkg#/a2/QNsX4@^c~qPN:WHe25~)0d)G.]YB~o+/sB)=0ilpfi",
    "Q3X@R6,m/4qDrXhDwE1iMHNxQRVP%Piz/h6s!uUG7*$6QRGd.E11gTWRAln;e;y)Js5ba:zkKCS2CR2wm3M-$Aqr&~SA4&r#cW#ZjlVhqL+,x:($W5oU#vT]",
    "tzDi6G7dUo00000LjV8(5CW^q*q@eZw#5P@VYVnP8f~#cQ4Vd2Vv0*@+Z10LY1pF(7m3Bvbe:)yki$.Ai/,0qiUt~Sj$J61yizdJoPy~Hh2oipG~^~[LoXRj",
    "VW%j%(y=4^V+_cFE^CkyBA98+26V1ojKh!W[8*+~74b9m-z%$U1O.Ex0LT_p39!f@HmA0l#s(4Y1/.8&!~$Q4#vT+d1;Zo4KrX~cFsHWIFJk2K2.dh_&j:EW",
    "?$F2X6GkKgQ[;Lnu+5GbG[k/d:/$ALCXP=G=3&Y$4KCCR[vus638WMSf9:WFfW07F5Fw=5#XKOp3(=ZcFw[WFr?Z=7Vmb~m[F21rg6u#g$fs!VqChW0G]ONi",
    "5ix~6vH?P:b^6DbF#:o&AQz&8VE~$0Xu@Wx0KJQY5Fw=6Dh2erj35(CY6bV::@CQ:jHoZtj.A4DU8pbL3$X$kGnmuDF#x;T2sPhtLkRfu0[;toLJpT;0eeF1",
    "A,:~e/zv[i%[VIZ#0cnt6aflD(_=7RgcupxAQ!Q5VuLihCr5,A0eUwb&-tgN[6CF3WCHdj!~$QJZ5^XZ1=CGlP)43eVi,WgAQ!Nkh1nxLK@~@G?l~UiBzvj@",
    "0e-ZCMGa~tP#5eFp:^0hl[~B6B0w)n2@lH_hooS@DCq#bo)j+0/qJjHW~fL77(ql)7qsEO*(JRo-[73V0KE%yiZ#&5v114.qyqLu?t&X:[&KFi1=yuwyCmPL",
    "L=EpPNV+K:&X@OJVw*IR5s?j^IE)1Tz+g7fJu)$12c-1J*[lL:mP7#b(+fZzz=ESZzys4rLx]m1iECV84,Cd91JPg@JfES6Pa*(%zy^-ihym$gmViA#J%9(O",
    "2dNQ(:4H6gDD%W6!/DLFszfJMl#FUFd,XP#kmt&#Ev2o%??m)G0000j9D*PKP%^u=PKe]*vg.rY/hLuK(%#=e$W?o!00.uXf*/3=:nv;JOA^;ABDOUmEFq&-",
    ".UzONgSJCyxHN#)N&cs79AaEFfY#;fc7nBZC8;yfX/yDzL0*bUuJ5*(@(1?3sYXi*(S%3oW?BOL1XN=kG6&jmWs)iqEfb42e@$De2hpe.9yjbU4.DBLe9rCt",
    "AMW/Xf7^1%]@l=4JwO;uj0R^j,$TafATwj/f7]#4yZ;+ZghzmYh[uK-R;]nii4;Kg1H]n!;j7WLrUDO!K2zRg[c0Uq000/A1V8[)5:qZwFA]LCtFID]63H(T",
    "FB0ajA+HkzlRGaH!X^!R&,g=Bf+^oVIcj9Vv)IC!*m74_D7grhb3KVX@E*C4WFgByksNqM00*xQD.H=sl=?UkUk]8a*nuqqMoyZMqf#6gleRz!A%:n2hyrNB",
    "4s2w,R]iM2!VrK:.XS%vNtG9--S(-emd9H[5L^#ZNHV/70JrAceH4!Y77%.,WAj2tQ/nXVC!i;RANla6MD~Eh,~,m*G6x3R0000070@3_APNn#fnTtMV!*A+",
    "m:blj*:_!Vi9uhP8wx:1D^#6[cmzf8Dy=RTz4MMJZRR6xex(a]/SyG?ii6_mh^i@j000003xQt%fHXT~1%A:Hu[1:dU~f[4b:KNuA@abDqJPl=l1?~&1Yrlj",
    "]d]1gF#HjeY04twLHm[Z$%P0?t@e3C1EM_000000+&_^#1YlsV:QpW-Cn_5$ugvhgw0&!UmmUm=Ao#BU-x$2D/W+Nm*wg,J5?lIql9&iSp!rXEbLlo:0001D",
    "0B(Q))R()+,c;u^yEDq_zRWNIg0Tnhq:I3A1W.TUpIdQsLHW?jo$w;uZN=@L1IFah00000z/I%&t1!,e&4BQXK_SH[J5uD#0EQH~h$!px2nG~bh$!s&%#R3&",
    "6m$!X78FE87*glWkEPikgHl=]-sXe^$N=AzV8Sk908PUryNix7a%dP(.]*[/eLbo4yhxP1&k9JEv..B65HjQe/=2?c2nD_3L*#mR(m.o3H,cbpeoAHE1r]X*",
    "MDS_VM;j6=3jKsZVpYr=z_:[e3&3x9L.-.zLjR%&:;8@10x&RF;.yA.6Mtp~SLGUB+CH@wp=RlBL/.(:,UPkacJN=p4cS!_pGm/hY$6Ie4NNrmNRd1v5K+)q",
    "#MHYBZ/r/QA@@Y(8s~)/3OWP?6T%_R9R$(pr4f+=6uZks:9LH))RxF2h]7(?08I@]=QbywK!S[s:g+%hMiegMC2MKOYJUxgLa!ghl0z:N0Wb5yxd3ehguFz8",
    "Z@T.yK%/4ocMt?)[Mv7]qq1.Wl8QY5zq.o:vW:3+5W=h6L/.(WU^@G:R4y.C1_qKW%Bs94N(/&y5K+^Ec#[*N+rwJ_H)W4q78OPSw1@C[Qn1+VG73G6?Q_wH",
    "Nd+F#Bouo@NGSFsjTaP11s:A&?o:bvHiD00v3gdac@u+equLj7)c?A!z+ON8B*9)J#n4ghC)MI73w~^VY7boy8=zxhcg@A71s#,ev0FSC3N0X[lLL4Vt1kh-",
    "g8+xJJ#_1Vj1A&QAiO6H3.8eJQPgfz68CWs#WMqWWy)RK;Zl#wV_XY6U67-fm)L4wG)PhQDIrJNq([0+h$!pB+Ak/S6n&,p@nMO0Z3-fcV*Bkv[K*N:kF+l0",
    "NDfy*uMizCelHSz/u!5P!toWlzc%R/es~B4qo8z+5Csh&!J7kkva7E790LHOq!e~JZxR7T-5cny5cXLWtHhLGJv4%j:.#2Vmb=nvi~?3!N7hmOus4^=Ro%RB",
    "paXVbHu5r$GB(4Ei_0huF$En80&PqQ?M)8x;5~OC$U.&[6(Qk9f]uYYIPi&xM;r0sfkebXg)mgn[Zo-GH6?kLb_).#fD/m%JR.[v&?Weez(WuOF=+1b30l5_",
    "?nuZGvhf3^DZ23~lX5&MkOt6tYs6kl]M)2nQQ#mJj)P/ZKom5B4a?PV%Otz!pNs-IkWtsiyod!Bfa0NnL)mi^sNwN^?wJ7CFgKY1GVq*nFbX:[M@RpHASl]F",
    "k-Vq_%z(SMW@3c2Gi(9sSb~m$gyyCbxbTcA/=3!WLL3YzIS?6Ozwd;,oQNpu8Co$YK-AH:wm~075rrnCYKagAVNH+%ljTu@Lt+4$FrjxCD]td!kaVs/ULfjT",
    "a$Y5I9r1,Fasb-kxp.7V,.x!dnLGpnQP4L+hysR;-,!JS*:hKXDxrW-(h54zH..vU=Emcl3Og[5p#b#NoQ^+Jdol]_fkxF7RoD++GurOnnbjV.Mcn79VhTD3",
    "B3hV-in1[K#6d;]vyd:O1VKkffIb*Sf*@,*plHaVCz!&R*#vzQMk5,Mu8%1gh_J*_*we,l[G?8(!iC&n0tB98NVx:9gq3.ic$Tqv1]9XH18gyC-x:iIZPGTC",
    "9S]qCfGBDOIT#zvm;3x0QEG_km:bZ533v[iYL8u+2/@pGyeBIRN.Pf?kDz+:w~9sr;#qz7v_SY:j5aYx+G7!?X!#(c#Uz4]ib(^;V]M_]Euf:;:^+@J)F#kT",
    "DE2Xq;lE%6bQF6+0[!G@FFNrHX)i+Y(XN7zk.u:@fLrr!Lr]9;z_^!bYrb+mRHN+3QThUl-5k[f6n1CT,7@.wfO@a7mxSYaf])pNQT0z/cJaQzQQ3gk@KePe",
    "G5p3+[%Hhe;I0v5*r.=BQBfgBOp7#VCA28_eT-xLT7/pZ3O:d@UB*2bE[/Xxn@iI3CL&%T;It5$J:_4&(mnO!5DR]7C~6s.ObdrV]JZBX?,o?R0Y]*tUIUSa",
    "0S](8@0:nZ3CPO-qq82b:8Skx1s@25cW)z1t]s?9N7T&f.Iv.@D-G%6GR)M/-Y@$Sup,&nc36VGDV;UK&@!1as7-VR5rk)T0Gb7?cNx=TtK/_DtUwb$WC1ri",
    "CV]6MZgrS^Mxe+7u:eg5kObW8niO9Vx!7U/)MFqC$Om*[*upcm08ItTFpTap6G7_YBRuSY&[W=f&hsDy51^7HzQ@SID)@/PG5_2kfG~]kfD/J(3;n/&1kk9G",
    "2+tEBG-CI5GsegPX2xK[=,hHTZ]9GBtbh^q]EQ.!AOz6R!wAna0W/(R!ZXmwO%KShjP$YqW5oV2xP%_RDSAy3oAr2@6r1?Y1a2q:mJEU@1AP0sK0)gbmt[Du",
    "AawU$wKG7,HEm4L83Yc~p-o4a3AGKoeT=sXjR!IZ1P-).0&auZ3_P/xqyaZVp%yVKchUfxP0*7Vj6mrCfF^fo4[w3t8yXgBwF$Hh2Q7?dh8l$0Z3E[UV;!,M",
    "p*DgWA+e#R+fbW9pqkjwXmO_bCeS%,HZ(faY7/N55Zf9a548!j+6fJf#)uk(LTv-N2V+D]Hla3xK;AX(uSu~NoG%k%lbo*-$jBgeI&q(OuS:KL=w=1K0exS1",
    "1sOB:.RjlmhyrNqfF]Y2PsaniQxF8xBxux-.p7V-3ADKOqe@1uJS*t]08K544M^V2:H#)Yv/nPkCA7)^7_-;(QMEs)vH~rDV~t6Q](!S$(g8-F;x2C!P+^a?",
    "MAh1pS*#2;6#hUH@tF7Jn(.4glf@~H[b6?DbR:(SH2y#nx6%Pent#%LlmKD;0&M^WDC(co;UV-,v@EQ4x@;kH1X_:3T9kHV0cOP:0*=*E2x3p9.N,HjAQX8^",
    "k6~kddmst5+D/8FrIR28wv=AIeb49vG.@fx38T7h(Qd]d52Y:YHZFx)f6wFrD_5jo3909!qxOFw03+!D08O4~1lnvd[#E/z=&KA,kP1L&PqUaln,B!nc:qnQ",
    "spVYP7JncKP$!@I0Gm^iT[~sp]y,CI@5nytYZAx@3f=2y0%@hfDGi?.eOUTHKoey)0XDdd$EmU8]D3C#qymu]fRDP5]/=+]/0Fo[0&9A&DHWf]s]%SeOh6NN",
    ".N,FvL9xIi$O38m/qVYW+0~Q=KD:Y;1l5r=QaeA8G6H:okObRUcQ8z6Fk%3j?cn5Boj?PNO,PZB+6av4WoZD7635a80U9nRGo:sd0ydI;NErj9mF5?9w1=-~",
    "ebi2r#*hfoN(6La)n7@n1Ztw]urI$zQu07YaPL6++CU:gk=SIdMuW#1/_ZWK1Q$Y?uIT[c-m6Vi0U8^Hv!yX20yT$rNERuiWgR%5$cO_JaVI]MkO.H#1awwj",
    ",%4gmXioIsDho&iG$jOj?,?!8qyjbeA4n8)Yg@PrWx.dFRy)t6!~rx2;KLy9nx*uN&L=T[0$Lc;52ZLEG)Vmv6P2U@gxY~E[bKKnK?uGuLX1EYEzqk^0,Tb8"
  ]⟩
def forms := parse packet
set_option maxRecDepth 1000000 in
theorem certified : forms.length=1 ∧ forms.all DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Book.valid=true:=by native_decide
attribute [irreducible] packet forms
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Block005
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
def bank := Block000.forms++Block001.forms++Block002.forms++Block003.forms++Block004.forms++Block005.forms
theorem bank_ok : bank.all Book.valid=true:=by simp only [bank,List.all_append,Block000.certified.2,Block001.certified.2,Block002.certified.2,Block003.certified.2,Block004.certified.2,Block005.certified.2,Bool.and_self]
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
