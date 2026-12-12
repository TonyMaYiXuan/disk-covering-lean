module

public import DiskCovering.N30.Lower.B16.Individual.Rows
meta import DiskCovering.N30.Lower.B16.Individual.Rows
public import DiskCovering.N30.Lower.B15.PositiveCells.Gaps
meta import DiskCovering.N30.Lower.B15.PositiveCells.Gaps
public import DiskCovering.N30.Lower.B17.Base16.Geometry035
meta import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry037
meta import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry038
meta import DiskCovering.N30.Lower.B17.Base16.Geometry038
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.OwnerWindows Classification.ShortSeparator B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} {z : Site→Point}

/-- The four-rod source path is exactly the same ordered chain before and
after regularizing the orientation of the complete owner circle. -/
theorem four_path (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) {C : MinimumCell M w}
    {j : Fin (2*C.pairs+1)} {ear f : (original M).val.Face} {F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.Realization M C j ear f}
    {rev : Bool} (K : FourPacket M F rev) (i n : ℕ) (room : i+3≤16)
    (R : RimMap M z rev i 3 C.first) (slot : Slots M z rev n (fourChunk M K).slots) :
    PathMap M C rev z (four i n) := by
  have size : 4=2*C.pairs:=by simpa only [F.band_eq,Classification.OwnerWindows.LengthBand.steps] using C.steps_eq
  let X (k : Fin 5):=k.cast (congrArg (·+1) size)
  let q (k : Fin 5):=reflect rev (world M (C.points (X (if rev then k.rev else k))))
  have ends:=boundary_slots M hb S C size (by decide) z rev (by rw [F.single]) R room
  have P : z (node i)=q 0 ∧ z (node (16+i))=q 1 ∧ z (node (16+i+2))=q 3 ∧
      z (node ((i+3)%16))=q 4:=ends
  have eq : X 2=j:=Fin.ext F.middle.symm
  have middle : world M (C.points (X 2))=originalWitness M f:=by rw [eq,F.kernelSide.witness,world_tip]
  have read : z (node n)=reflect rev (originalWitness M f):=slot 0 _ rfl
  have W : z (node n)=q 2:=by
    dsimp only [q]
    rw [read]
    have idx : (if rev then (2:Fin 5).rev else 2)=(2:Fin 5):=by cases rev <;> rfl
    rw [idx,middle]
  apply path_of_slots M C rev z _ size rfl
  intro k
  fin_cases k
  · exact P.1
  · exact P.2.1
  · exact W
  · exact P.2.2.1
  · exact P.2.2.2

theorem six_path (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) {C : MinimumCell M w} {c : C.band=.six}
    {P : Bridge (original M).val ((original M).val.boundary.next C.first)
      (path (original M).val ((original M).val.boundary.next C.first) 3)}
    {f g : (original M).val.Face} {F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.PairedTen.Six M C c P f g}
    (two : C.inside=2) {ear rev : Bool} (K : SixPacket M F ear rev) (i n : ℕ) (room : i+4≤16)
    (R : RimMap M z rev i 4 C.first) (slot : Slots M z rev n (sixChunk M K).slots) :
    PathMap M C rev z (six i n ear) := by
  have size:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.size M C c
  let pt:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixSites.point M C c
  let q (k : Fin 7):=reflect rev (world M (pt (if rev then k.rev else k)))
  have ends:=boundary_slots M hb S C size (by decide) z rev (by rw [two]) R room
  have B : z (node i)=q 0 ∧ z (node (16+i))=q 1 ∧ z (node (16+i+3))=q 5 ∧
      z (node ((i+4)%16))=q 6:=ends
  have l : world M (pt 2)=originalWitness M f:=by rw [show pt 2=(scaled M).w f from F.left.witness,world_tip]
  have r : world M (pt 4)=originalWitness M g:=by rw [show pt 4=(scaled M).w g from F.right.witness,world_tip]
  have mid : world M (pt 3)=originalCenter M P.middle:=by rw [show pt 3=(scaled M).c P.middle from F.middle,world_site]
  have a : z (node (n+1))=reflect rev (originalWitness M K.left.face):=slot 1 _ rfl
  have b : z (node (n+2))=reflect rev (originalWitness M K.right.face):=slot 2 _ rfl
  have y : z (node n)=reflect rev (originalCenter M P.middle):=slot 0 _ rfl
  have inside : z (node (n+1))=q 2 ∧ z (node n)=q 3 ∧ z (node (n+2))=q 4:=by
    rw [a,b,y,K.left_name,K.right_name]
    cases rev
    · exact ⟨congrArg _ l.symm,congrArg _ mid.symm,congrArg _ r.symm⟩
    · exact ⟨congrArg _ r.symm,congrArg _ mid.symm,congrArg _ l.symm⟩
  apply path_of_slots M C rev z _ size rfl
  intro j
  fin_cases j
  · exact B.1
  · exact B.2.1
  · exact inside.1
  · exact inside.2.1
  · exact inside.2.2
  · exact B.2.2.1
  · exact B.2.2.2

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

def testAngle (n : ℕ) : ℝ := (n:ℝ)*(11/25)+133/100

def angularDefect (i : Fin (original M).val.B) (t : Fin 11) :=
  testAngle t.val+2*sweep M i (16-t.val)-2*Real.pi

/-- On the long complementary arc, each actual switch consumes at most
0.44 radians. After subtracting its true turn, the accumulated differences
have monotone sine in the same frame at the first pin. -/
theorem exterior_order {w : Leg (original M).val→ℝ} (hb : M.diagram.B=16)
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (eight : C.band=.eight) (four : C.inside=4)
    (t : Fin 10) :
    Real.sin (testAngle t.val+2*sweep M C.first (16-t.val))≤
      Real.sin (testAngle (t.val+1)+2*sweep M C.first (16-(t.val+1))):=by
  let f:=angularDefect M C.first
  have n : (original M).val.B=16:=M.trace_initial.symm ▸ hb
  have period : sweep M C.first 16=Real.pi:=by simpa only [n] using sweep_period M C.first
  have window : sweep M C.first 6<53/50:=by
    have price:=minimum_price M hb S C
    simpa [Priced,eight,four] using price
  have inc : Monotone f:=by
    apply Fin.monotone_iff_le_succ.mpr
    intro h
    let l:=16-(h.val+1)
    have succ : 16-h.val=l+1:=by have j:=h.isLt;dsimp [l];omega
    have step : sweep M C.first (l+1)=sweep M C.first l+assignedArc M (afterPin M C.first l):=Finset.sum_range_succ _ _
    have cap:=(common_gap_bound M (afterPin M C.first l)).2
    change testAngle h.val+2*sweep M C.first (16-h.val)-2*Real.pi≤
      testAngle (h.val+1)+2*sweep M C.first l-2*Real.pi
    rw [succ,step]
    dsimp only [testAngle];push_cast
    linarith only [cap,Real.pi_lt_d6]
  have zero : f 0=133/100:=by
    simp only [f,angularDefect,testAngle,Fin.val_zero,Nat.cast_zero,Nat.sub_zero,period]
    ring
  have top : f 10≤Real.pi/2:=by
    change (10:ℝ)*(11/25)+133/100+2*sweep M C.first 6-2*Real.pi≤Real.pi/2
    linarith only [window,Real.pi_gt_d6]
  have lo : -(Real.pi/2)≤f t.castSucc:=by
    have a:=inc (Fin.zero_le t.castSucc)
    rw [zero] at a
    linarith only [a,Real.pi_pos]
  have hi : f t.succ≤Real.pi/2:=(inc (Fin.le_last t.succ)).trans top
  have paid:=Real.sin_le_sin_of_le_of_le_pi_div_two lo hi (inc (Fin.castSucc_le_succ t))
  simpa only [f,angularDefect,Real.sin_sub_two_pi,Fin.val_castSucc,Fin.val_succ] using paid

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData

def keys : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨5685, #[⟨5685, r"3jtF=1pzFz5QGeX2!aHJ1p=@w4GReeL[4w~K~RQNR)2tW$Nw8m]I[Ig/AXS?$9xe#fLs%SKnTBEU/eU0z*GO=19.:Bd(wyk[0N~frN?~61rhl7Umx(eAAt1%1CM%8%mmP.u9QF)xcDao.KUY$d/q)AHh@uzAMm0E-Gex-KLn5C1=M51-7Y(Ow1j~Mz?ao0R7-P6-sQ5.1Xd*xgyYCW1FQ_OQh+mN2gU+rR)@+G8$#ey07C$]z?Dqji&PMAWzYlH2q6N%=nF0@B:[9fO95~)TY@/zLZBK%MJj;KLVti9$eauD1gMR[se~:E2vGpls[wle2=nP$3CE2tkOPB$kRP_b2/WTM0sbHwz)+KmF=QNFocvM%emsOj;7-%W4gpXRz$^Fo0iYj&tpFqH4WUQ=ao[1f-.Our1R5=&;gO9-^CaP)a0@57c(/oXHi[iEi-V=u.KU73z+K[;0g#7iKwzR$BDnzA-7^mJ4N;UqUy2j,@z=q1@6Eeb7m?YQfE?,8J;4KLAo37%21E^lKpY#$fi66Sul[^NAr3.XVED5Lf@?_rAP5kSk9dZE&H#1C6Mz8=H2^^1wJU[d0G:j[L&.mpArwF)Kn_nWio$;&]Bsqtz9F0h#t3#opPNtw8E/dUK1~o4&ZS=tNGON~$^WFShye=;!!gk2Aaf50FrG#rNDhxB7#iAf&Bs6koH5HGKfqrDN(eQ&CEy1@xI/uwM&6W1tGN!NHGoKfV/xM$E(R2sF5!;/k!jocpGX98AVGEskO2LrAU2E!J[EjqXa[Va5f(rBKotB?%2.HNZ9xwhkOslv07Sr^3^^9#98d!g0zAqfMSvX-7UTnt+9eSH5Df;#augtIL&IQ?N(F,e.Jh7A4s^Mp2B1oy%_?W~1N-KWfj[I4C/;(BK1~n_aD?ZpWzqo%Ot24,3xIMG7wD,ce1IN^tN^#(m;Hy@KNVLzK#ULspxRAZqPGML5Tr_thzbl0suD#K)B/P:I4GpxBi.l6aUclBlR9(?EHDaw4Jt!GK=MgtJcR(9ZS2x67aW45cyI^Pyg&%S+!WrxPPM/;ADb?A)pbStssOm$q*!4wAVxnRGNqdA(IRL,f/t8!fdPcA-1&L86#,u~ygSjj3/oQd1L1,:Xf4EW5tHzMkpfyL%y6We,pAAll7$9;,NVfw]zGYS0K5V*DgW[fQ3-OtLwNugjs(B;Gzmljq5wev]Wv8/0DcI*.dBdZa4iZ%@JFI14gDem!I!_P8o(Ei%j86E2;zp$6GY.B-z.jF?ri(jL3sdL0RK(@5k@h-Q#N35t%z1q+C~!yEJ1i8acV:XVJ-!Wa/@yOj]+bcO#Wj5.]]*~2fzSMf*P!F3*t5b:eNt[aDYHdDp0&c06ajB7X?UH1q4zQs1lHzT4Y85j6s+)F-fikz%&Z1i3v[~NCbitm.JE=VC%3Ljo:r~7aV~pFk8QYK+J#!1F@+h)[]k*1OZ-3CY&Ic$#jY8Cp_9PfDj,y3n3RAnCDE8C?ay?0ItWqfEYlH&N9ge#uL-jFtH#AYeE1uMT$^:R!t(f1]4,Z8!#+DGy(z,t-6EvS-^ZgK!D&xqzd8yggJy27y/ErdQCtSK%kN!pdNFY0f:%;9FQ!&68,)O6xQIFz&i:Yj7g~:5o$mbNK_ArqNqTd1M_f8+!F]:z/.3h9]]oUS?xe_Qq~egAQHGzh-2*,Uj&NXbONN&K;rF12H/ReCBVXz2q(NMQKb,u4d~1TGC&U~=PWiY0kBZ(D]v;i=fgq/gD;pW.F43eL?/q;WBYc27!Lq^5DZ#Ea3#.luoPfxED(SY1-PQMhX=4:01nd/Ows_nr~/v!?JI[K!vQdpNCb!g1BC;.L-@3&ssQp4g+L4hVV+1ED^%ajs2c+d6M$Sv15qGc4KRVRBrztk1RRS1Z(vXu:(a~!+ycmwM?,#ygaA;!AUO*Ha1bV~8x1C[0C9vN1~jR)(8sJG(g8Apz)v1#71(sh3m]Y^h*r/L7/W4pG/u-%+EfBViwOW24Av5sAv~~4fDRB[i8RqL6:LgfLI?IDC@ob07~;U*vb2CFhG3q6V,^vup&:C%8G,S?I.~~QH,Ic6L-*w[R5pxDgaBiyoJpiRMi?9PJy3lVt^$b,4.A-]my^-g5#^-@AOr-xHy!]~IY8+Dz:tCkhsnAF%m^bLpkRFEnPRHOgINCq8VlwP5CmOEk_BYUTAdc)q9ErnE151tOdu,22:@UC0Z)TTOSG2/kPk.i0@Or.Si_xm0FSB^8jKqUNr*Xw0XP5,%K$8Y*Sr.~z9M_K/:-RP2kmY=d.gzNQ[le,E.Qd4smI5.34DAFPb&.Z!yXGW9[vXHC?nxrKp-b8xrP_,g#qvC03,PMp+E.b10O^lE)[k[5@DQX6heI9mqsW*Xn,-Q8GusF&?3lR0#IQk)TjrTIv[69ix-g.fq,(P]Rw*s--sTHc@aXbz]ns50U.ZAb&v^/jgZc&VfAQ&:HN5ZYg[%@6&M1Lia,bm0,#G]p#X)Lc_MXBeVm337p$g-S0Jn~(h33$gPhm@OcR6vJ4i$X]opuKqX1AyVgO;Y1%gzhW?zLi5,LI/)4Lu#k-Dc7/s*VyjwW6_2mzvtCe]!N0NH:j=)]8WIW2tH6+C"⟩]⟩

def positive : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨220, #[⟨220, r"0^8S*0^5ct3ke4WGZPOD07XMXM*sx?90AicfZl=e(F5QMfII.i1YR_+5kvsXpz*L9Q1_itgaSgm?mYQg]z1md3L/OA$PthR#)L!whu&)Pc,RVn5DG65fD$Yfi-Vy)#Cc.04O0N3S~*_22A/;VPyr5JF##h1F3_Hw0&sxXv@uBNyi=VATO$C]D31Zk.t%[1lm&O9?6?_-Oap=fUXLgR.t!jj=vs-]0G](hgdTn.;Gx_E:bC:Zxj+*Y3IyZ)^Hqg:!CnKC1xyG@ir=sxhF9vrey&0oK5$k"⟩]⟩

def billing : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨5685, #[⟨5685, r"3jtF=CIKw91c(Ta1cwHo1?5Q/4zLK22bc+m1lSGV4CoHn2A:7=43[k?2-d9I2fqxM2JaB;39wR@1h5I%1*i;+6o3c74Yv,jMTZfW1pg573knGb4,O3sf,?NVV2Ff3ztk85&Vk7/0M43Sfdrr8BmQ:g,ZljQv:C?RP.e_)!5qS1.~ss^pwu2P%Fl~l73vK?)E;aZ91h.rS7]5BE64]PC@6dzK0er2fkBW2&m:bKC/g%iTf:tb/A-1tpwu3j&vTu;,p]1-@J+AZYiV1eDt4s0:^ZRfWlVsLe9X8[6dHrd;AI+Q*^-r,B^5%:C@K%m2hQG;P9f$j!4k$Bu2+px3_tlQ1$Af:;q_Wq.;9E_T@?;MVY.gAoR=KcoM+W7-=&8.4?7x6Vx~ye@Q+c^SJo]^SQmP_K~28V3Jzh[x#Ct:[Q@h_RXE#4C??;zV-]:EpzP_t&:X6s%Tnh!&W[+7Db;CJs5#3[]]@_8o*Mp*[t#OP&RB3k0E4sFevthD0Dvp&$=DZ?xsOqYjs*u,8,m5SY$D@JY7S^Vz41j*q;_0Z#+rkhze0f6W9=g%5?o%:V9*pFwC_dgN+oqdw]sHj,&VXFl;NgT;9#*zZp?QVZ;dk!foFH91uKbB#f30$pJT;YL*h/J@),Y&z1mBaf1.lOMOf3?Cq3/lZ1lktq;Ka:UIgEv*7!c97Ut6W6vS+2&(AjSXE!UfYLR8Z5!R4EI(w26$U/^a]fih!0Mafl=w:rmmYW(%W%1Iq8_(+nnkRMm](6jWlZ?d$%9jhL[TrV21-c]RZgvV5*6^(rKq/]0TE9Qkcl0q/h2=6-V1Nd[8uoka1(m8GzWO^Vcs?;2e[:#sXUYx.e:)XrA0,eYS[4qE!;^.H:#N]DJwSES/~!3eAe+4*CPK6ubtXcLzEQ!;d4zML)y(4NfEK#819jr_s&l58pwu1WvV*KtDo_HB(iL^mXnyqll~8jmC:-aTX2EthSpZ_s?@1qy)E@FZdC97vUlZ$Xip9=;IrMJQrbYXi$%VN+aPG,G[-WVAP6!UVdY%HwY;C?1wP;L4ym,4e(99Z,1Zm~RUz6oVpQ,-Qt,FU+Pr!;^kmKJ:I-R:@mowQFbT:SP5)[L@dV-an!gAmSLY[+LPC[X+]BYdMq!FJwxpiQaIx?]_#mJ%tI0hgac;Lz~YhK,=F/nKVKQx^k^4j_F4(*K]z~[C,jo!y!kI8xr(1g41=NtVLK&Tx9)!?+3Ip&]TS=!MEIp,HjaBsQK41y2=y_!%W!2edqE$HtGb)+%&&beLoyS^@]1cL$a0k22%y/BXWhc1u=;CWOs:u!?.o!buBe]#$Ke]%pa8w38Q$bbSIWG;g1dk6roAZJi.Bi;IK[=*O[v#x%3iVgA8FTB[?/pS/MMW?4~bJ)W29DAYO$,-9G6+w*t%hCI%Z,eP/4fJ1=[W?Yh)!psIy*gLAi~LtwDRi!^sT8,V*B_vO+5O+_;&[rFSE_d?@yIEO;FO_-WN^d@P[/5#IV6bCG^l/g3h@z=[::3K?0xFV;?@4GeJg~T.y33cTDN,KHQu]lzVKH6PHd%&&q6A5d,4hqh[J~,l(%mlS3#2/A8NMdJ_[tZr#^QP[qF@p!kv8JCOV6)ApjRpLd?ikHJxw9*bp^nIrQHD?1GcCD&q)iNVu)5V1pw[wEKKD3r5#^OY(bOsTeLkqqt99bIg:0=_Lu%b)eiU!jKbTVP4O-V(AXy7c(%;Dlk*x.7~tjoee##3C;knImtDA./&0/,OkCO/TON)([ZpsshA7cSn@uEe_j2s$9jRNBZL3$R4g~,li4IT8d,UZ]eW11/vG4X]o0W0o*.hX:zaR0!~g(W)1M[8eI/=#ZCYjeyPs/IfMCR(oSQ@6R6G*=0g!05geHHp;m?x?g~m[,QFW-LcRuFG.l+UP.#PoD+:FJBf9W42%4?Z)I*ZDC9GzB-F8vF.7Ivo(QpQEs(4I/IOa.l&!!.i/(^zkKTJ9D5,q%lwQrFS+NfD(gIfw]g+F_/yq!gd9#gjl#py$JHZSB1V:pZ(zC5=o[^0Pc6M:Fb4i!k+pvR20($oLRXS+ah+*&?02I#Ud_m^qfjeJ2=Yq(H.L?CVVs01*Bim2+3QgW#P,#+#-N1Bw2$v&+nWeq-J#3Oj?gw72nDaU~QA+F0xn$!P0$#pk~Ya!q1ek@;@$WG~0rhQiGQk5s2;XNEwlQY~/4fy&fPtRhVkA-zitP1o~%KDRBd:+pn=*JavXCq]+jBG)!J75CzZ^5NMebR^Ic/bD3@QIHcnWVU(9/yqS$VfRHMZX20;e%R~i@e:FAVVZL?(&cW()S3.C9!nG_.#*scSAWkMtd:xD^2^1AtK1XAc@zPQ=8.&C!tt*fo8ak[w.pp6Sn665q9tZ9CPBt;CtCldfSWw9Zw_*7,MgS,f,r/OpA&N=F~7tDY7fECYIc%PKi$tE/m&=cBnk!Ki_R3J+C$L[U@AHHp6Mg2fF8i^=7#Nsus^Nb?uw6K=5FnV)35*[[iaf(@sl[POdkKDIxMB+$_&(F3rgfya+d7~R5dF8XK#/J;DvCU5Jm4ECgZ@gLxGb%Jv8@L=BxRu;s0!#R=_M*qfj*Z%e.a+@HSA5F6Jd9Apl3nJjp.e@UOCQ@Xx*f$4T^vK,%?+eT8?@5,M_^UQOLsP%ir8z*KG.A9x5zR$tlz;*bZqHP7PvjetS!0&[A!U2N8xoN:Th5,)C(t@1CJwkwR;3OE-pK$ARtub=tJe7oWv),iuW?II9%$83[r8O%[!#&/:b0[=aR#^w5v])SLLj?LypO48-9%LH5=,/@$SwNNi(LG6390WNtU0JpsqP+crgc[cXU5L23SL(d4-pYs;7j?Ru_m+ZF4OP~8PKcDb47%L3[r.$kp)nO(Ff!x#UkI]vLFY-H-0JCszd-Sf/yn+C(M)U*N5AN6j](1rt/Zd,k@B^*&9p:XJft=wnDMj*Y2;kaRNlPfZDQ1p;tk?TR:Wi!/$C;_OgjJKBf6HJ[son1#!)*gJab%%f:ypCA/s05&VRMgnXEC6s=v^^4+4ns^x_[Smykl&]odYURtaa/y;?@P=eh(bOK.SIGSLeO^xgfz9$6JLe,e6w@7*Y.07f19/z=40MaC2xVYxSd%g@G^I#myFUFE6p=b:Ja!t386/7s8AM&&OU-&e^niyYyHef!AJNn%m5M3yDrS(!wrlc?S;MCq_JhE1e*nn$E6dkKOFy7XJ76?PKn~HZm;Y,&@07,uHwQh[A$%XIi+hasf;wJ[dbkH=gC$4:S^s)?)wXG~nf+bF78vn6f-vb~Sg[:V(-;i?pRG11]n4avSRK(,b1q3*3M054(E588kcJ80%2ous=k7xUar/XQ.gw?[SJMWGUhB#t%%:eA(v/R=iA+z9K1ZYxjWW7Td1TLg?m2+w?$Cl]Z)2Y%tKJoyV=rSMNQvqk^Q)^G#nTt[gn5SSVkA@)awVyEY;?4a]+X=jjTl($J#YogxRZzIAj(+^ti@z7dLa/(;%]drszSzh/SCEpb:0)$mb1E5Y#ZD/*0y4FmbOvMaq:I^hl*LW^[4@u0FJJ9sM9][#O8?:YNSH#a#+Ljr&~UG(o,iGB4L3myJKKj(YL,N-BTzyJz(n~+;9REwr8?JMnJ)v/x+xC:9K8ucmZ0[:mywjL$exRa*7akel:P%*l/r#Z./)3.q2/825(uG$Ci3:RE#,,;Laf~P%3;i0OBQ(kw,dWyp)N#?71X2I@JEkS8Hzeo~yAYB8_Tm#v#n=DK*#$^reP-d3^e0[%n;-i[PG4Iy!p@FPZ[Yx[xL3Zxa5ofO;QFl*v3vDyFlJm^!:*H%ep&RF,=J_F3b5A&#o8(m3/mQ[04^Bgo;xVU^69#?yUX33)$J)yw7ewp):dEEU;#+$_]M%)JnZTu,,H0?vaJv[a,wiP5L7j3HI[($a#czpCGUS297J1qfL8SYloJT4[+k3gno(1HubmjWC*3pp~GE=BIlyjPDzd2(e+rM0BOf_NIFsfYI=%I+S$+n]o6FhO_*HX%*r1F)ZU4Ali0AiXzfMAYkcnuZd:Z,-vD[$EQ2VhtBZ02JJX,?mip&yJ#6^#mc7BUuNpwF~ux-axVNa#507?hkx2EybuM$jje@Y3Bzxvar1gBhi8?L@AhWRBrcVJ/]hSI,v=VM,]C+S/7yhc;V+Z[5@276Xxgv.KMh&A*ufK%flf3-bYh9sFD4](B8;+FgWL/*@gAz-52y#b/p7/rTXQ*spT.b(SaXCP8durh*1@hZ6s^PM)M55I=[9irfzf3~^cz;me%&@Yyhh*T_*)&?Sa~y1-T/*JoLv$OWzATTUXC[D$E])C1%^7Qn6PLfq!O0Kj=(@?]Gr13O*5,Vi5v1K(5juWUI7$)CdZ#RA+o$p#5uz^bfQ)#rndA5g:H#8W[%W[X7Lo![T;Xn01D=flEdtPOYgm$2@3bZHs?S~ZpaaqqII@;^pR4$jR8D*J]uqVtA+&rVu[iFx)o0NIyuv?Uh-0hCElUP4[q8e,5^Z~~M51,Gl1P[8P%m@Nn0$SiP_3eLH2XM@_.w)T^$q+1R@s?]_Psa83g7$5H2QV4Op4t^Qg&CVx&i#T_23(NcL.LZ~k!9e?UMuc+/BtJ)KnfyND+z!^QdJ]sTdgs1S4uQoF.^;3mI-[4uBi~Y%9Zxv6tA]wt8_Tf4FZfN,vDEn&xPWpzXDxe[Rk)b8RQVnEyqwdWocbJh9C~i(yJ37JAldn~7zcOe2ZrhgYZkf6:RWZvlvV948nu;ozdxa/BqDH,uh1ZnEeSc)=nkdG16+2;/8e#8?1arFaHwV+PiAKDa.kohPOp#IdGObY.yB&Z]=+hlbk#Zcrh@6c4?TFCv?7!f8_8:FVGRzx7qXY18Q7Y9+LD^kF,y18JC60sDARNlE)/)rN_fY7wN7^TpQnQ9Ye6mxJn5x~,PJBe;e/sBD;HOuTrqR37Jk;@b/SXmAm(5Uu,v0#:Tv)Y#FFZhl/]-mtN?B54X5A~tD^h,H0c/Y]0%f.a7]?CZ0ss[ctdIAFGf$t1+e5Ad6)ayb3$-(CBv^ie~1COZa=s-niv8A^DbuZoIoYQxSYa4g=yr[DEP0NBdz[*zDfZBJlQ0CO=JT/fIG_SfrNOt9EG^bxC8@pbUBvu9YMn[;x4atz))ixV(&S(/*JttA]+c)&%P)S]L82yQ,uEVe%W]?yyIcRgQbH+$!sxFaj;d#.:MNU&w9WJLCVhv[&hIM7yvPn)DC;O/2HPd#QGzs(ej0vY0ZL3L,vSZ-SJncZ6m8itXsWCS9.SPSs+1+JZjuz;UbE3Z6(rz#k*X]rd^Qvq0M9_fZ&Rk#uqrY-E/O!LSu2YSVzDv-&(o.ch$5@c$2Vdi:Vd&jZ.CA&-Q0Q3X.y)=j9@^d4O:g-Gq#O5buy*ULY**ZRUZ,cIsXPZG/9#ZRrn/&?wA:[hM)f4uSmw=6l@No$WOQQ0/rYpx,GkHOJbwR~8]B!pqPUI.BbU1HPD;0%US@LbLi?$M5&s6mm[i&w%V+PimV;&N8opvJ%NcE[^)BU+1]Gg4ggNXWoEhbIss^Jj0,#&ouhZVFa!v7(pY6,_HYJ=z(,_wOY42/%8)d]LPM&bmk&#jCe:FcvBMBbB?DiyTNZCm/GTLq5?NC5E%JpyXCqD2psn?13v8UE5LdLMF;QPM=P*9BLFXM[VDH)P)0hbb-XJqo,WfR/7Q[!v)oeTE-;zyIkJ=+]NJ1v=@RvrZ[Pz2c&u~vPHE3@n*5l6pVOLiF@3_z1QDO*AC/-;afQOX&W~=0@uq%N0eTNXFdud2!S:#;b%oH/18DvFva:.C%,d*Dq!U,cVl~Zq?Nj7*-_mi%!EacFi^PBLX3[yrrcV%i)8yD/oQ$YFT3UqXTj2K3mKj69)y1.TdiUKudgmSS!]!]^dZ*!IQ0Z5pxeu?gn!#0aO$&jELiFD7K5V5,pG;FD:P6.BFX%b?pJpk_DEQSo$6YpX+%pX,GpEh3kFBv24HM1LogK^6k)?d^rpIs9:@hiwv&h/vhOWrFk8g[:9yy_!Y/,i+roaMj:~LvSMcUqZovHR-lA^glA_*V)?Zs-Fkn%3fZJ:5nKG14&pg5DU2Hk9]DC?G~y)vEF/uR6h:J6,H#E=S/0,$sQIn3k*4uQ_,bl32H)E+GJC/j:cM84y&?k:0Ja%:$HeGeBzf4tgIE[a[?n1ca&l7Y:6,=!gTboGj.xr0HyH#KzcX6avZPi24(i,lt5&S&7c5M!P~&Bya,H,b)SQ+j/O%mfjhJRFhZ[r_?@@Woy;IP:%lj/VA8+ul^SF3Wg0$NEg*/I;Sg-dC5T[+B~EG9y?IICtETN5@iKRr[-n@C3kKHG8.VQmiAY9;Zi=.k3aHJ.J:F7WjPHljz[$?!~dv3ekl;afmygkqE!u4chrTE!gh@H0Q;HRsQHF*#BI,Eidkn(SY1&E7oihMJ.hYJS9K#HnmulKq:TYAEf/CtLXhWetsYCgY%_d#gUxUE_@Qh2]%t/r:v$sK/yMJ;BV&_;1jFZ9AvAQpQxKPUKUV~nIjvUm7o:xZA&$a:pG&,L7[@XbqH18ZbrN6VWFxMW,w(/wrt_5ygiy,1RaAv[2AC/F?IBECq*X1hjsBDUoCY(S@Xxk/9mkoa~[2)#hacvLwqJ=eZ:#7-WKjh5l&?cnTR]#AN&ue]Vv6rpLkY@Jn2Dqd]tr@C.lED8hJ@e4h*FK=qhx#+6D_s7EOJZ(TjonT3jO=fZFM)/vf)[r*Wcx.(l*M7NNI?+bTcf?(%^0*Pp5[0[;G$#*e)QiJm:-m~.rE%ugP0C*AYfH%6Q??.kY_-d)Dr0rDyO&]Dopc4NTIwEI6(I*i@pRs!TS5*Q.:G1nk8ew*[j-k)6!aZ=?+&jEQL8%;6XcT:[*PPU)T%R,:,H,$$z8jdrr*7WBWXwmrf/wdItFh;3]@1:r[zwB0x(VIB^d@DD8F=3b1Z.!iCTYO:d9rv~07QNA=ZdKD_Y6Z+m*-wyCTjzyeA/=ax6AG7Tav3%.9Y#_XdhyTG:3FDLBawIqz[WoFwAwlgG+qh$#~r50lzueoMl$.]ip=VpNML$Cti#,Hm&W_@V7_F_8_;**D.tv)zs_tv6@9/bZ0y+)i]N*:&_6;=SOR%x(wtRHW]b.dB-nNB:^gv_70ABLHcImS9g=5^o;=//S4YSFi48r[Qfg.&/6/wcws@UO]=QCc+OjIzvgGRFm_yvlKh-jFsqj?6]*Na*&TLA;ycnw!6.:cP.^@T:A$~@=Y2+IrUnekC;c+sOrf5_RJ]-.at,]UXsqe5@2G82UZ4ZIkPs#GXh=&l2!Bj[*S6nD1euq$f=$D5s/f-];j6@uZ)bYZzfJ2]w3HM%HZa*zDFTDB+dflyv;^FRXi#n0#IiWl%N=d+i4M3R)KZ8(e.n98HIQ^VmoR![x&?toDpxy~V4uGMq0.M,:)01EX?Ojf/l5-9[K!HK6]stiTpKpgb1Q(Zp6Pi#k[fq2Q[DVdD[~;SMT7$Ew/,PKH,9/q5P3P6U?jdepvbVr%st(N8lO+@##ZYq)hTgC9cD8qGYAKxlluVapvvI19Jc,:(+8u&qw*axJ[$;i&&MYuo0t;*nQnlzP%K8ZKxRHY/2;sO_,$Im+gQApgfVUK^b_2slp8[)jiu#]kPo$G;i-&D2OTE(6KYAXbv~Z60?Dd1(q-ujg&mg*(bpq~l#5=FtH-gMf.gW2Z+xz_CU#_^giTF,pZE*:wMWYP@bIpwMa~)HfF;-%PZfGA*0x:;::&ncs%~CdHaX].Vypwm0pO+PsR1(1x#uWp]5gqiWGy,IBY0uj-MT#&?oXxN27rJD8m.V^M,.1JP&GX6HpN-t.)WIrq]g=wkm9!8Mo?lGjfMBjY,1VKTpa9yv$=QR^I;JfG/w)vBM[)bTP.KUqqWv]Fi)YV@$j@u,I?$lBXq5=[@Gywg!1^sdAr((Nzet&(GYJ9lpnMN7(UTi#!):+$IZb(kc7Oe~/o*892blJQe+Pbe/g$+!Dgtl8x5$_T+ylXT!Rf[d6Q6I:f,s-5:bY]wwd#N^=Wkv6e-_/We]&CQPHE2=-zf:,4+ooC,.J12EUN(Kowu~m!y~n9gO]D@gM9g@g9P;E(d~/ijPsHOM7lc^!hs!x8G_h?f-rI!S%7a(-!sX_!X=BYLF)-V[rm^wY4GyzZz+13d[#h6#P3(nv&*n7]b([:j]%(i+@R!+dU$.w@k(TtT%pi2w^4&5PIV0pC&(a55Pr^@,N)PEH7UbpU;xh/AgFgI-UF06I=bM0bF$Aib)eW!f2=Vr)zG#TFt=IcR3VdYdEP=cGLa_%i?%)Hs!yf2:m7Xk7v6nVRtHm.=8,L^l5/p[$0)7!V0?=ZdcA7DR%CFRzG#H+Ci&taXdKv$i/]mPi1#;,p1Ja/1oZrCWxI3*2ZB&eVH~k:A;Pxn,bSLs[p1G$;Ef)ksryoQn&0K:t/hB1peXItGXiU40GOXk35D]T$/29(JZt59:+D.Gw$z[up]ZvhPdEq+R~$-(]D]^/NKO%nLPhTCP$dS)CB,7w2^:@2$VjQ.:I9(IU+5%I0B.DcZc71,LBJ4GL4%j^H=:XuuZ&mvXdM%k3ZUsfi[]$b:xtWqN4=n=RrtWO?$SG4Rp/%u2i=$0+2?4/0rGnhdCA2B%6$Rv$gv4pXV$2B*$Kdz5![#if%iHBpA:eU;&sX]1a-nNYMkO^f-zAI7*2V[ON-&6URDGVWWQ(&kdAu/pBPp[aU563]m/[JWY&zWapk#K8i&Q8h3!S3Dh(2;8Ry+6t13?(!LcBbIRI#0SO#@Ta?]^_T;6Jsq$4EacF#?~za@^kdJN^D]YQb@x#(6!BLwsh-wRAF4mZ7!jjh8&?kS[JNdMhlDmCvg*/#cC6]=lzHJWrVhe+-BN1!WD=fEqb5y?=5?8rqNJRMnVVD_(ctS7grgyo?&XbZNgZ@m*jc9ATR?2?oD[Uw!9H1Nc6*k#5pArX5$Yg;/~gGLi6LsSz$/SFW997!QQ9tn[B=/r9,3,CkT0#I_hG63~=glX6ZJ:tSs9GA1seI4/),MRqmywF+[yqqT2n9vR9901&TjHaNP0/P^x10i)kzE0*Rm~V(=&%NCHAPLPm._v26QH./#i2Y.K&eZG[XThZiTfBS*C)o-p&yZh:a9A/=q,PRrnvwTttDAruKd?#V9fzsa9D$U0[U9EVtQ,xk#N#2PKvUc1)1Oo+1cT5S%[H!8Y6pb&7K=MhctHgH@wTb&(oo;C6Q;UX6?S7[IqQHjAs*&&Mlu_&oc4aGweAfApl.&jidyM8X,$KhSpXeR/YaXQ3C@*#UXgke*UUP:-*(SI/Zd,YJWEQuE(fEexawB4bOpYML%uh?ken*^?Js#?/Rkt!)#JB1MrC/G@B!S.6[%2hSXIK?2@f(5lRN+=qO8NUl_^mhthcQPpnq!YuDPum%&GIB)UQmD!PQjLAp:d-0T=Hu0hf8MgUs2Q[t%9Pr7~wh%?IzJOYJU~-jK^tU,=_C2TpWYaLsFtVrLC*n7R64SX.oF/Sk1g.z7yGFOY]1Ds*Mr1NY2dUp(oOSKbzlq?mQx)]jaN:&#SJnMw130te5d7,*Ipw2PSa@~.rwE5LS-kktovj+wbxkO%%u.yG]P:8XY,h_wcfAd:mjtR#TaleD[i1joHiuuhQii,Z$ivkZnvT$&xs!Dd*G@*diM5MCB(zyP1fR-07wa6Fvkx52^4cOBOM8Kql]9:jQ73ib5ZH1qKm&nGxRm$9l4kngqk4sUS23VEv_t%rCEM@-eLk0SY4sAsNTI0rX^m^_rXE)Y7t?%Un.LXJgvkf.9WEREX..bG3,w(J4.0pP.&NvaG21YFninPVuV(!b1o=DrdSv-.lgCMVV%=YS6P1?/RVNgFhI]B4)o!7;km;@iRAQf5I?,4IGX*+nWQkajuEgc$HT*JJNCz^2;q=PSX_ivU47]auz,om4;SIc69k4]q6+*aykq1hE;mhpc7mHk8kgW+,B!Xa9^!ASVqrBR(*sS_jp^=TtHI[ojWYMEqN~N*1pH-cbqfy@D!5cEYG!h12vV/q666R-H3gUcJ@By?:9cAyEtGcMWz/AerIJ4U-looW-+]s24wWe?cm-,ZtJ&gxlcZ!=HB~ha._?q(4hYZs*#qUQTgx90QTy?ozh#q=E$jT-s^q[RqOb(K:~F?idT[r9i!W$3WB=6Colns1qSj@%[psWFc;C*0//&VP.^YEr=r#VZlhbOHM[oc%95Zzr;dgEubc3Kq2n%9XNSG=CVD~2h)2E0~*@P!S3oUAovs:4UnK$aD/x;[io$o&,vUbH5cEW[F~(y7nb)M?PTisI2vpK73[^=p!6n[*~Z?o@z;)ZFJKz/X-5e*5]h5T8+@Z)MQVdFR2)yNf3(o=168J9)b8ejbfNXL[vo?Y!U^2Rq_0ES=*1lkLjNyJ#g2lL,XB78/ID%R:i3n*QwI8X(Z6T1cZ&JP!nmhMb53]D/Ro@Kd/F1FMTGcH7udSzMtW,Bd,Mwt)$cGC8Z27#Z&@;40fx36Gi7-Wu=v]LP,f3nr20];Vd!/OXwbaW$FI~1d!zIqQ];L%guv0l%pUrDU+2%#qOKGiHU0Y!UvO=_nqh7u$yf5,/qVIcB)0PS[O1uSS*2QqK9)F0E#t.*r[i#AEJe_n[iY0gBCim,a;qlPFYabRyj#M6nvICQ;?hd3d*47W=U&AK@R=KsAh1V9b4rXhk*CcV,vGnBlQk/qIsu7&=u/e4DGbpO[Q~D%SU22N,8r4Vnwml+]2!C,FbU?8j%[4h3eR-cEt;:(E3w7IpuX@X-1c9rEx7[fey1pk3g/%h+x:z7,t1Kpb5Ji&EA$G&sOw)lj_4L&@@Em9,s9+;1t-fM@H4~tXX2Jja]3:##9lVo/Ff~R*QvL-=P4ZzZ_gAUXevmJ$YN:mxNtrEJ805;jUEcZ!h7p]CqXIt%uWU!%fbu&AJF;X5ryFVQVWu,[9r^SAo:M5RUgP1lb#aQdcfT0X1,zMcNujz?z(OPUFe6QC^h(#y54k:iL*12GvjD2UkT2aV7#%jjlUPTz(eTyk#u:Jn:]~eZXx)84^NA,QgPfZYcp_N0BHjY2[@_xoL9@5&*X,oc8&KcE;UArYto_,U~Ub9g1K=hVq]X+7k9P/f);[bg7tE&,a&3:z)*00E64oMN#LUiY3u8Hw@z1XA1k,KboE4sB.Fk?KT7X3kpsdho9W^Ni4i~H@de=#+vrk[t.K1[qh&eziUq=A0BZft6;of(MiU[M;X8l=/_*csi?.J7,:g0cQ0zn_btcorhg)7v!lue^(v#2hK!3e^R?y)]PJh-OL%Vu&EglQ_j/i(Dg^KaGPmC%7li~Ep?BzudsHh2DsIfnjcKnB+1Y~"⟩]⟩

def land : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨5685, #[⟨5685, r"00C1&0st(v1@cBIXNU*~V*nFI=3-U&t$zSG1+V=F0Ji=y[~URjD[WEj0NsCJz#O~Sz__zF,~)a7)B)=tKXJH^w=;JSduM.K4],JZjmDm!fF.$!+.ELe8-D/H0QVdBak!Q2pb2xor~_$wTfh;/+WZnb7rj6pzZdQ^ZlDW!;ymq6U%U7Y+xHuedh!5?Ki^0A4nPrLAOmol$N/0&0qkZYak!Aw7UnrmXE2:W#RgytQPO*jD/[3jPQ%/8dx!(upSZvUx1GQw-]#9-67fC802N(8)CVp[4]?B6Ko.2q4^X[6jmGAnx5=B((S+&%J2L/VPs7_9[1c!+un*@B1Q#$5.8cIl=D-F*9me7r09%S-+,=Tk8-J%vqqvfHpcit;19J)vvy9Uq26-dS?PmIT@yFA!q(Bi]fB/Kv,;Ydd#?Rw+KoaVmZYvj?0WP[R02]DaNCFvl(ZK$-TPgtdO~bg]PM[~SFblVi9meAMfUUxC;lB$20q#SL.1xxe5p$i!05EPqDi(J?qqy8=pbL7/VE@s4;J5H^9p[bl5_+4&.VXQ8Ig.cur/i;#*pLKXJRaw9ucPGd0Y%6H29Nt78-?y6Z_Iwf[Dy$CPz_c86F;T/Alr;?D1aiuA.)gls_hKAMIdqji2y5$Knr704a9mlKrZA[i~($sQMlYmy5.2E3,X[:0t5gGcH;m=z,Y4x0M/.TU.+o(H~/B-6Qu]6KAvtj9O;kK5]0-+QIG-]D]-7@ZO]U(ZYh8QexXj:DoOx[tyJ7=D+B/+aa?r#wkrjDlE)wmzzDlF0QS]r+*@=P;b79N8r@frjm6-rD&H;#065(M87:0+Kpx.f2mm477-VPm6o7Ma+l^IEE[SwrC6E9JvWx.EHJIFGumfIm0M^Sd+,=[o0ar.)U-xhOm-!@P#?Y6_-2C.&8-x*JTiI+k08f7a0P+2xfGu0N0I~1w00wE"⟩]⟩

end DiskCovering.N30.Lower.B17.Base16.B16.TenAngularData
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Individual

def rows := (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.N30.Lower.B16.Individual.readScaledRowCS)).getD []

set_option maxRecDepth 100000 in
theorem verified : rows.length=3459 ∧ rows.all (DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 12)=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Individual

def rows := (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.N30.Lower.B16.Individual.readScaledRowCS)).getD []

set_option maxRecDepth 100000 in
theorem verified : rows.length=6009 ∧ rows.all (DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 12)=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings
end
