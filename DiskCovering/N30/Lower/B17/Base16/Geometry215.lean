module

public import DiskCovering.N30.Lower.B17.Base16.Geometry012
meta import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.Geometry214
meta import DiskCovering.N30.Lower.B17.Base16.Geometry214
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Balance
meta import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Balance
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ChordSix
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps (arcCross arcTurn)
open Classification.ShortSeparator (path point)
open Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {ρ : ℝ} (D : RadialStrictVoronoiCover n ρ)

/-- Retain the actual 33-face price of row six of the frozen three-edge table. -/
theorem residual {i : Fin D.B} (P : Cut D i (path D i 6)) (hB : D.B=16) (hU : D.rho<upperRadius) :
    33<(outsideFaces D P).card := by
  let k:ℕ:=6
  have h0 : 1≤k:=by decide
  let j : Fin 6:=5
  let r:=Classification.ThreeEdge.Price.rows j
  obtain ⟨m0,q0,_,_,ord,cap⟩:=Classification.ThreeEdge.Price.verified j
  have ws : r.span=k:=by decide
  let l:=16-k
  have sum : k+l=D.B:=by omega
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  have geo:=physical_price D P.toChain hU ⟨h0,by omega⟩ r.cut ws
  have dn:=(footprint D P.toChain hU ⟨h0,by omega⟩).1
  have d2:=endpoint_angle D P.toChain hU
  change |d|<2 at d2
  have cut : -2*K<(r.cut.loss:ℝ)-(r.slope:ℝ)*d+cross a b := by
    exact Classification.ThreeEdge.Price.sound geo (show 0≤r.slope by linarith only [m0]) 17 cap (by decide) (by decide)
      (by simpa using dn) (by simpa using (abs_lt.mp d2).2.le)
  have each (v : ℕ) : (r.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+v)) (point D i (k+v+1))≤
      cross (point D i (k+v)) (point D i (k+v+1))+(r.intercept:ℝ) := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩:=switch_angle_budget D hU (path D i (k+v))
    simp only [point,Classification.ShortCaps.path_step]
    exact (Classification.AngleSupport.affine_support ord m0 q0 hg hh h₁ hgeo).trans_eq
      (congrArg (fun v : ℝ=>v+(r.intercept:ℝ)) hcross.symm)
  have ordinary:=Finset.sum_le_sum (s:=Finset.range l) (fun v _=>each v)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at ordinary
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ordinary
  change (r.slope:ℝ)*arcTurn D i k l≤arcCross D i k l+(l:ℝ)*(r.intercept:ℝ) at ordinary
  rw [remaining_turn D sum (by omega) P.toChain hU] at ordinary
  rw [mul_sub] at ordinary
  have flow:=outside_flux D sum h0 (by omega) P
  have bound:=Finset.sum_le_sum (s:=outsideFaces D P) (fun f _=>Classification.ShortCaps.face_charge_le D hU f)
  change (∑ f∈outsideFaces D P,Classification.ShortCaps.faceFlux D f)≤_ at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  have calcLoss : (r.cut.loss:ℝ)=(r.slope:ℝ)*(2*3.141592:ℝ)-(l:ℝ)*(r.intercept:ℝ)-
      (r.faces:ℝ)*(Classification.AngleSupport.charge:ℝ) := by
    simp only [Classification.ThreeEdge.Price.Row.cut,ws,l,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    norm_num
  rw [calcLoss] at cut
  have pi := mul_le_mul_of_nonneg_left (show 2*(3.141592:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (show 0≤(r.slope:ℝ) from Rat.cast_nonneg.mpr (by linarith only [m0]))
  dsimp only [d,a,b,cutArea,K] at cut
  have physical : (r.faces:ℝ)*(Classification.AngleSupport.charge:ℝ)<((outsideFaces D P).card:ℝ)*(Classification.AngleSupport.charge:ℝ):=by
    have c1 := sub_pos.mpr cut
    have c2 := sub_nonneg.mpr pi
    have c3 := sub_nonneg.mpr ordinary
    have c5 := sub_nonneg.mpr bound
    have c6 := add_pos_of_pos_of_nonneg c1 (add_nonneg c2 (add_nonneg c3 c5))
    rw [← flow] at c6
    norm_num at c6
    ring_nf at c6
    linarith only [c6]
  have lt : r.faces<(outsideFaces D P).card:=by exact_mod_cast (lt_of_mul_lt_mul_right physical (by norm_num [Classification.AngleSupport.charge,upperRadiusQ]))
  exact lt

variable (M : StrictModel ρ)
local notation "G" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable {m : ℕ} [NeZero m] (hk : P.size=m)

include T in
theorem impossible (hm : M.diagram.m=30) (hb : M.diagram.B=16) {a : Fin M.diagram.B} (C : Cut G a (path G a 6))
    (internal : ∀t,({C.s,C.p}:Finset _)≠{P.vertex t,P.vertex (finRotate P.size t)}) : False := by
  obtain ⟨j,inside⟩:=hits_rim M P T.full C internal
  have lower:=one_inside_count G (by decide : 0<6) (by omega : 6<M.diagram.B) C inside
  have outside:=residual G C hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have total : (outsideFaces G C).card+(capFaces G C).card=M.diagram.faces.card := by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have count:=(diagram_faces G).2
  omega

def chunk (i : Fin m) (k : ℕ) := ∑j∈Finset.range k,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full ((i+(j:Fin m)).cast hk.symm)

include T in
/-- A real short shell chord forbids six switches in its inclusive shell arc,
with both endpoints counted. The choice of the first and last physical owner
is allowed to range over their complete original receiving fans. -/
theorem inclusive (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i k : Fin m) (width : k.val=2 ∨ k.val=3)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    chunk M P T hk i (k.val+1)≤5 := by
  let sizes : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let q:=fun d:ℕ=>(i+(d:Fin m)).cast hk.symm
  let w:=fun d:ℕ=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (q d)
  let a:=fun d:ℕ=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (q d)
  let «prefix»:=fun d:ℕ=>∑j∈Finset.range d,w j
  have B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have step (d:ℕ) : finRotate P.size (q d)=q (d+1) := by
    have eq : ((d+1:ℕ):Fin m)=(d:Fin m)+1 := by simp
    dsimp only [q];rw [eq,←add_assoc]
    apply Fin.ext
    rcases sizes with rfl|rfl|rfl <;>
      simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,hk]
  have advance (d:ℕ) : path G (a d) (w d)=a (d+1) := by
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P T.full T.ears_le_one (q d) (B15.PositiveCells.ShellFan.width M P T.full (q d)) le_rfl
    change path G (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (q d)) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (q d))=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (q (d+1))
    change B15.PositiveCells.ShellFan.serial M P T.full (q d) ⟨B15.PositiveCells.ShellFan.width M P T.full (q d),_⟩=path G (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (q d)) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (q d)) at h
    rw [←h,last_serial,←step,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,previous,Equiv.symm_apply_apply]
  have base (d:ℕ) : path G (a 0) («prefix» d)=a d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show «prefix» (d+1)=«prefix» d+w d from Finset.sum_range_succ w d,←path_add (M := M),ih,advance]
  have owner (d l:ℕ) (fit : l≤w d) :
      VoronoiAdjacent M.diagram.center (P.vertex (q d)) (M.diagram.boundary.owner (path G (a d) l)) := by
    have eq : w d=B15.PositiveCells.ShellFan.width M P T.full (q d) :=
      DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P T.full B zero _ _ le_rfl
    have fits:=fit.trans_eq eq
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P T.full T.ears_le_one (q d) l fits
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P T.full B zero _ l fits] at h
    rw [←h]
    exact DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_edge M P T.full (q d) _
  have upper (d:ℕ) : w d≤3:=B.cap _
  have inner : «prefix» k.val≤w 0+6 := by
    have u:=upper 1;have v:=upper 2
    rcases width with h|h <;> rw [h] <;> dsimp only [«prefix»] <;>
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] <;> omega
  have knot : (k.val:Fin m)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have endQ : P.vertex (q k.val)=vertex M P hk i k := by dsimp [q];rw [knot]
  change «prefix» (k.val+1)≤5
  rw [show «prefix» (k.val+1)=«prefix» k.val+w k.val from Finset.sum_range_succ w _]
  by_contra! large
  let x:=«prefix» k.val-6
  let y:=6-«prefix» k.val
  have left:=owner 0 x (by dsimp only [x];omega)
  have right:=owner k.val y (by dsimp only [y];omega)
  have joined : path G (path G (a 0) x) 6=path G (a k.val) y := by
    rw [path_add (M := M),show x+6=«prefix» k.val+y by dsimp only [x,y];omega,←path_add (M := M),base]
  rw [endQ,←joined] at right
  have l : P.vertex (q 0)=vertex M P hk i 0:= by simp only [q,vertex,Nat.cast_zero,add_zero]
  classical
  rw [l] at left
  let C : Cut G (path G (a 0) x) (path G (path G (a 0) x) 6):=⟨⟨_,_,left.symm,edge,right⟩,
    (Finset.mem_filter.mp (site_mem M P hk (i+0))).1,(Finset.mem_filter.mp (site_mem M P hk (i+k))).1⟩
  apply impossible M P T hm hb C
  intro t
  have mid:=DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.chord_off M P hk i sizes k (by omega) (by rcases sizes with rfl|rfl|rfl <;> omega) edge t
  change ({vertex M P hk i k,vertex M P hk i 0}:Finset _)≠_
  rw [Finset.pair_comm]
  exact mid

end
end DiskCovering.N30.Lower.B17.Base16.B16.ChordSix
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block000

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨4796, #[⟨4796, r"2;0^:zyu^]oS+Pvvy9RK1@saq77[5#G#wcja5E!BBZp?(J?@M%75dbI4faR[N3:MgN0yZcjM[NQjPO+bENhhgENGPI:hKKc5Cb6f1/pc~%KspntE&asFvrf[W@K3b=+$2Ior)/gnpR6-b2~yThXD:8rSEF8tYmX^EGZY;t4Ut[TDJV^x?YuKWRYW&o^4ed!yZ%(/T/dBB9;6isUG~/i20.bqV29d0Er%ii;6$?5vZH(?eCRH%Bc;tx~UHdZaFor;*Qr$[f=6MFNDf_RU4LO6w6LZ6;OfrRhaT[l%KQW9Py9.%BK#~._[_KJ]+CYyb]EKLI(&T0lQyZK1:)&x/bL@ey2$Buv@mY@]xac%/Ef_8jv4#V)R~^lF]&4@*1eqE=3LkK$hi~N-0~VNgxQikHmH)!iAAw#mQ.+ygB!Bxc-EBz%6Prz$YoX!6F?v#!VAKvz+8Qx)!qPt8C,yuPH_=w/52N!VgQ=s#h[UuRxl5v&PrDrj_b8sLlD(s[8,.sfGd~wdnY2qNiypr[+z+vm(wKro=;Yy-h$(v~?c9s]br9pGWKpvR;(FyK$/[nO#r.iKtY1n_yod#0O9axX:X:(iOO,Sl]?q/5n(lvpQJ+WX2^Dw9.XRr6sXvh]vfomSrh7CeWzTRG;fTSVB#/vg,_0j05DV*Q62f8pQyQX$Bq8jiexB1#6Zu)D?B-3q)9g0.[~P)16Dw%LYer)+br1J,D__)6O2a2glQ%03n9@4=A2MC]N4G!QwgXvG.6pNe,y8G(1467op+tfbeXV4FVqo+QWwDhriYIq4~n44wa![BgJ:@ru?p2FpI4?d9:^VJKYN3NTJ:nE_U^hbeTafbJJNEg-D#+snhT]h*ON/viqzYah#Mj#1al6R_l)r3x@CfvG4aZ:qNYvsxA]_@tNZ=vFtLq!)4nacpJxI7az5ees]s!QEh2YeBRmHF,$Ts4.oqb!?rkIXz(;S)-bM;HI74Aje_@Jx$]sL8%DTcvBqTGlN?$a?3lndUA[XIFPG7oduiE/#t((CTxVt[RAP:5]/bjQx7R3lW1D6M2Mau-]BhW4I^eF%vUn?4!r(B_BnSJ4f%rn!q8ucRjWNbfo.^B_o0M#PGAbxWaNp4~waQF%l/tP31gPP!goGn65?Io=SIDkK%uyn#YTqlv9o+8G3s)0I$c$D+;[4=TkoenMd=cwd(R,~]oWs#KiZ0JqeDb(3OT$y(#4rz]KVT3;46:Ahf+uipLudeBQ4O3@1!9d+EA=&s/W727](03!iC$!JV/b^BQ-41qO]nQ32pwC(xh,o?6ZKbv*p9~Z=8T_yLwhWT!w?GdBEWoqJ]%:FaEG[halwJc=SHrj#HuF:/wTdzFW;9p.=7@yS2^LZ)dE0zikXD8wi4mr8URN$0UR!uQ5ZD,&]%Q:cr_Gik3pzMf:H/S*f&D?qakXB1kQvMD1K)V@c,!zFU?wA8FCXxETD]zjrj/w[,HLX$E/EFxsaCqIMWz.V-ydJS:gvR$T5WAxacu$@&JXwI~=!I1QEHxn:iZol?W5-$&vdU9:BXHp@pJmlnW/Z1W0:3C%]Gxi#GIU53WNZM0c7[*~YL_RHS1[lRF0mBifj8E0Gb#Skgr3pNG5Amc_Em$ue:D$MR$w8[#j]5tSi:0~?S]E[iFY:^BVX=]4Sp8&ODsLg)W$2_nvpBvB?WD-21VUv9,B;8r?/xN&M?1;d2z1T+-+Ee=YlzBm@/Vn8rw$cIzHd=J:~P&Rrkzi#1p&k)UnNH8?+XTW-]Pohh%5J$!?fP%kVwl$M,nw@@LJF@Sknt?$js+aQ]Z.q5M9jp8)Nrz*Gwv.7]/KXaZ$7AKvhAHO6B8-Sw3X-E00+Ff8SR4hGaN#*Wo5x2a@uUS&/mJinIAaLrv/$i;N;A3n325_Pm79])mv9S4TB0u^D.pGw06*z09I_/biRTLPgDqjplF(!zgq?;^TApQ$sbAk9AANjclt*O^bjxV4eM:k/g?p::/XX.=%J987RVC&~R4Atu[N%f/]^wF9[UoKy7m9#;m=@lN$g(3h]uz(:Us*RE2eN@V3@jSO2ga6nNJ$b!QZ/VZaoTW4NrZNh$0J/Fk=$tFYDscTciB71ISEr=D_XDh%SjbfYZu),3m4q,D-M1o:lfV(s~ByQixx$y3mHH$D,~?9YZac3%N6egD@g$5s;]@hE1=113h)U;YPLgrO91RuYTmqFO4gklD%NSuD*,N?:e$Bm:d,DPDzpD/3bX%l%Gypp*2O*9+He%(.+~P/EYhyE#e2s8xqh~vz5.X]p0#Y2Eva(~RgM4J]&)*IYdtlOM)ksXPa3k,j%lEV,Ddo~EX09b5Usgw3&fpF4!gy0UPrA[/f)XDepxV(c;Jpc1%3tcHE*8*(TEk-(TIga6?,:o6@TYr#MSjZ#MZSq@)gzAr]Kd?7:iKMYh.:zuI(3(@[5sF8YX=$s-ox[W2mFJr70a#sya5Fl,ABaJmU0&5JNx3W6Si8XQ2IN?r%p,lS1;.W1fjJe#cBBNKu7tn]/Bm%^uj^9G02rf[oEML_h*[Fik_eshvbxe0=YCvIRvxeGN#m.5=@@$C1do+#@yK/Vu]P:vxG$GOEzBo~6H7YN!]6E~vvsA!NoVP~tUF=pH9Ugrvn+0#6QG6::.?NR^Qr-juktK5GY[Yh4*LL,gi/hf46y*pfd6P5;~!2fq.^dmN!FMX2q-B36@ND+(A+gc.!w$&yr-2-NGPjUstPQ5+:smc(=/6;&3j1$sp8RdLzN6=C#i#eO)h.$xxom5C6RC1xqAg:h+yg-yEMC0.Msb#OKlwS1&H6.lH.)nT9vMM!O4rD#4ZHHCHK6/QTgB~!T)g+-SDMMa=0HB+:).yF+&#cQ$QMUE9.C3gp2g/C2[g,Q^S6/%gYC3xFxt1$477e80*ogAI~;Ik5iR.e=ff8&cZ(#)_A*./5i:X~xPKL~b.,nsUuYHley%4nyG$_[^Z4.z-bS2E$kMAFGWHN_./2b5qRkVoJb38kJg3O5)6UzprrVSU1wD3(JCU!qwQGgtUc*.o0/Z/_L6MWlkp4t#4mx_%QwHcN2$$pwI#LD,*18Z&VWaw9(y1V$7R&izm.XRSEbOj7icQBH~)-g0Dn6I1hUBqaalc^q7ajAX9XCmA2bTyR0@EG~Y]s7_:Zq9HjIA)6=(Bn9vn3V^6rQ,[5Wdh#a7W~iXqH6b)xObn~.E,p0;Xa,2#z7ZZC;d*A@idtGPXJ;jh#mT50=~w*aL/0-&Y-F3E*BM==nfvm[S%ngN=w5f0kl,^rp_1p$qlm-MM*)Zl4Wkkh3uxLkX&T4tfP0v=+Nrq;4tN+CVCUL9J[Q,n#Ax&dacqqLADdv?$9l]RjXZE=px64vYz$P8ig:^k73PdEt5AT(/L)[!3;yP[u*N4JqYatbPO!k$6j;,)@)+X04w1[v-Ne$qP!5zqGcez_D@/*17IBcXHNfyfB%HTgCF-.O6Of36NUleMf+XdYMqsE#i6P]j,m8no8pdK?yX.@$fZhu4wuRqyd]R_lf.9q=lo9&mKtK*-Xp3yy)Iu$=vr(w53whk)SMBF^(AEAEQnf.8T2zVb!xj*#SY+_dPez+Lp8HZOJ~ddhRm49DRejMs8Ww&:?^+mWhcrPugaW/8OK2J3.&XfUg0&W0[.?gL?%w[5(._?8H1KuNc4J7:;Fh-5jk?2~v420d!h)P;QU;i@z%1p=&tm@tl39*-WDpwZ53xp_hOh==uYKg&#C=NE9l=857n/up%!6mtd~I!!7s&A,Wo6QL+sLL[Zncu#JOJ_A44~EyubE6II0$mB%zyxDWzR-A*yJ[g?g51%??K#*J&ZsIk0Vgl!)W3)8IczaG;tOI#trfs9B?R4-mg3l:K.itD]+^;pU]f@5,0$BXStY$2A.0(::zf$aRBj)96v^yypw/oZS96e#uk4N!Xajs9Z.yEr~t:d@;$8$k14r9yeuTHkfyG/Qr07PpkRD5wsZ:tUL*oa&x)+qmdEU.N.v~1B8gXsaHqslEG8,u6?M?PgQ2UBt3(EUiSsa=[M?z+B+jA4U=!1/Mr0)x]tFj*0sp~v2-O.dT@yy6(!eG(M==p!DXb^A*ru;^Y$DZKg!TJX#5??ByXfrnC$Sjen6l,R%/0EZkXUM25h$;LknpIDqY]INbyOx3k*2X&e@M$tiUFt+h%+tW%(zb#+?rcx9fTYH2J;uyJ87Wu?AB56z:PJ~u&!YQ4j5)X-DiMHd0_laglX4est_7gM/PWj#or6;C:%XYk4aKcFer3tw_^Q+,5eWGk4%g-a5ESymJsc%yT,bHP2o*BlbTGX[yp@i$j-AY.&Q.p[BN_Kmi-b0Sy!m+n]vQ$#,M5@&y1MN/s9Dt[-Mc~JPrczy~CK);w@PWYA~ioM-&6gymGR,?+zg^cldgi!,Ga+;)!8s7(t(bah,_m3L0#K*6=IYj=Sdeg8#xF8segX!MA8Z5EwY!4tRt$sV##Bi)w!!2eSxJaxz*XCy=C74-Z5NnZ3?%9RQ.IOO2D^RBa[m$Vy3Ymk;RlNJ3%~B8gf?V5B5hP.AMhE8fpWqogF;Wr~p=ZycocNLw@.rzB]L2q@BzFcoONPQs5[c?;VZc~DOx9~+lKFQ/ejvS3Hx,-2fUA9?y!t@WDm3b,Lc7AReYQD32UWjj~+m~Kw#L]9rNc_ZQ%?Bh1XsxSwrbYubn9-Diq(4BQU&LgOjagdD,IG2jthYUsumoP!Q93:?YTt_Mkce.(Dx(O:Pc56K41X7%!%+M-P5^Nk!Y_=Nd+6084ga(HYw5SU]HOK5Jd7#0UMJ0;irdlRC!A2Y+*$hNcwy2uH4]L&wwA~,5+tM&)bpK)jS9BdYQQO-F-,!EzuE/%;v(JfhVT:~&yn0K.)0sjEZ-vvY)Mc-bDVYj9G=BkYD~=9o5R;WWfqgz:*f$RYp*_H;+3;-R99anwfxx85%N%Kv))C/H9/#cKu/.FtVCS,j279I~6lu-Ls6qu[,oXz75REW;Yr*P.hTgmQpkZ2tS-7[^URVr9Go!G39-TkcfvI[O5*+)ZWEhk87nuja#IXEqMWvG(j7ja.2wtx(q4^jv2uwmUQ6=18A?*#SZHgpOMOSVO+!.aT0A2$^8(L6L7gay=1N#t6A^_m[GiJsyCJRao]]*@?eLW)plL9]hfG_r#j&Y46rh5i7Qkm)$fk1dzdi;;6iQ2!y$I?FCqIfo(&I/w_jKtiNh#7=Nwb)^]365=1IH2q_hdbdhw-B[PP;ffb2y#WS:OYmP4r0,cv(!C:8=%V8%uJm+FxY1Eu,LI=9x5bavqcDtIaXYdw6LufXU]xg85,7%0]AXixl_N$9RlK9Fn%!Kl!h4Q@3U5=RV8sm+QFnpp]&G?&=@9=UlB2w)6?Wt713b1bI)ghizQ~#J0?1zsLnd6kQNMyas,2!ab(k.e4xtCPPtc:24@$Mz3hn9tUC,[Kv5Wo!tnbHLh$^!y6YH;ktp%O!gp&M91xn3!NvG5jve;VFL9N7ikb;r38xr(XL?vv!kE:R$[AN0nrJ&zC,?b/t;qRg8(sEc!GnQ0sfapZOE=sT)Vwk2dyJn5M#/z~Tyxro[i6Pr;RaGsm:b4%luxiOiBubyc.j)yQxgbWLNcS]5edjl%S2HoBC!_kW_oa,aMxrz95*VbR$S]UkL9QLpnemqRRSSdCR~NOX2:!hA$c8?DHAlFT@pt)0rAOl2WWbRbSMOVrSQmR]s6w_vtXiZCMY6@?q8Fu)&3M$*%tW:]--yxXfCvhoWjw4pzhf,03SC]lkvWR=o#R)D5)d@5a:=P-lq+1DR8zr!ypwrD,ak#hM]d/p]CNKeJcsXu:r:w(%@W=b-&;iX2iW2a7YX#?,Va_4;Mdf()zxi)]k5f1!,Ksni!^TiFrvxY$Ub6!JyiRT8Kj.4,pz.=Ns1UF%jf)s]C~-TCgW_67.qm:D1!$)CJ(e!=o&ZywxTV8VU]Eax(k^Z?7jHnM@*ID.Rh.j)N0LW6.V00^.7WVEi/:!H7wNtbQ8CYZ[~a@dc+w$/H$%44sQ0(9-oIsg10*;hy0e8]=;dHwvylGjsf7.99+]zBfI18)Fxm@5Tq;JlZh)*!U)l4dT=(u*7l9#]=-L+zJ]d!1OTtz?P~qjm@FPQ1bHH;gfu*:clz6=IxbVH-::ulaakqSbn&IyuzyqAt4EZ6of._MUp6#i4_/h@rhdire:97q&#Rm4rI^/tNE*n&0A1GSiKVm/tvl71-OhX.zDBg[PCS)E3wuBT32KZ&9x)wgw??,ne#P&ClOXw30vAMJR*=4)0;?u+FbW7W19uFaA$nWCU:pNL(NcaNcLK:])Rjf=K4RO6/@wP:.rcs)4Wd(9FXsNju#F(gVT.es+&&3(LK^d#3WxL8bT6qUlSt9tN#X)o6F)%Dz[Ii4Xii+H2Xj5Wp];L7-MuG/rKRIPgH87,X6TwBY5YH%IlaoT!F8+j+k$,wNN.99AvRfy)HROMNjNNaFbJ*3Sn?r$spo-#=t-#QIKXBkYgD_Vi;9Tc*cQ=8O9(4kzf@$KYGG~zIo8fvuM3tvR27S9k-EaWD*QRyxj-:PnI;]9oHC8w*shHnQa=(:T26jNb+(x*)2!,RyQvLvL^k0w6]ps19^.yM@AOof$5nqYkl~)l=WT6f~+82@dAT8lz.%;K1Svw8l-Bh$s[r%jmjg4fwV?vdg?i]88+YelKXDLNI&/O#s,s1V97MJA86kgMn^w.GJr;mJ?*BsfD7=n0]XSOg1$.q)%y7/!;k~ew/nUDr6Gbjwig7uiN#0fdjNIdhuCeI]7bZw3InYnLOVIQg=Dl7if~!1LN.Pg0riK(VHO=&pBnBsr,u.2aGB_EbDS&o#ass#bpqB2[$@fKoV~Vj:@#PIM8$2MF)5+g7ZN&&5h94/kYI1t0b$Zc2/SFi:H;T~0!$ALUEGbfAb?Zy-)Zh_K;NQ_HWXh[p^7y@;Bhmb$Xb3Bxs,a$J+m7GE,h#dl-+39V._EOBJNf)iZ6]wIx;f#9Eb9IjtA&:hQYjIp]#8jVUZahD2uP34UMt2ec-&XaP5xnXO+.B=32G-46lF~$Z-]U9HZy+aP%-3=%zI(0Zw8x2Xkn#2tPOJ$0G*fiMTcEp2I@I2YkvfhCMC8P(5QmT#+EIz5NfeD(a_/Qj=)ogW]XyY&5SKJ28-@M9]_Xl;AF%jtHj28Gq:jgv2Ewf+&+z6,xv~*N.Y6@o71inmFv$GW8OiCkZ_Zw$0,MLcvQ67Y-LV90Om6)?[:JTTw)JWGREOfqf/kgb*G9ED8Z13=$hV1TetC[esl/t,;;O[nL&UwSR:baP1cp*Qz,@7WBI0#:S@zqIawbu#K7SOE^xW.1InfI)ZnJ$k2m-.gK/PLr+MKLHeU0V,[_L9@=4:WTzgoaUa:pZk$J4$M7d1s8l*iRKpFWF#0!GTw#iG#=?O!C3sPYVMo*Z7$[nK#uWO&DIEFD4Ea-SS_8n0CAjXipkdo!kN85hSTkB+N8s-3*=*grESBN98/6L,gP;HH%:B1!g@wd7m&,vsp&6bmnNkYuxAMg:#P=0@k!s+~L5a,;XQ*Hwoq?(ZhA/:R+yF=njddRA$n9w#N](9yc_V3?BF2u~/]jJ@J~mRu-];m:3NyEIoZ(F:l46JZ]B(]Tj1@UX$k$?0#f[FsR]+8GWJN;B?g0;CL~[3-tUfp(IRkkT$@hCAu)qU)ce^Q0Ib3K15gJ[SYm-nqDB0(c*em0F5yuJrtXIM-.*O7(x6=b1-l=*c7plolK/,UT+d6#kJm6kyd/J8nA^=3HxXQjWF.G+a$u+_?IyW:87=UoBd-!l[KA0_Y2oG;.pdhcpvkME=q^];%q^];nrjBncrjBn~rW:!S.]PiRYX1sbE!?KG64,=zxyxUs=R=Z^q-Tgsd~zM$CnVQ3FZjWwnCeZdH%dmj$cj:NGjMOY5b,.$b[An+O/Ik8SfJX9a_/o,IvlYV%&]jlK;Tps(N;f)uvvYqnC)D+9vV1.ONECjdLB?LM$5+:Q+p;?QcRn1Tyy9(Q/?&b&EKo,Qks$ywE~-JZF,g:fwiGbSt;oaQ;K$qQntJ&k~P%WX!1Cwmx6P7fTHO93hZ3VSHrO^1JXNE9SZ1?F]v]pc!f3GVp4NlHvj_Xm2(?:NuEQfhAtTk;3vKy2^qS)jU(^)T$qhSr70)jAe8aziFVg=Cnr%YpiH8Rp&Nt:p&Q;,w6(7awZ0Kb]RJ]/sV+Gx]9rZ-=~o]&upRI!E*GLI@~hq]:x~vF,6f)G:zP6d=VXhQ6U=8]5VtJL?_O1v:#A?S.%6#(=?jz]0mDct@$R&#O7H!ue^=7%Z!YVL0+MmhDy?UG)wIHk[@d&L!;-I1oFgcLcW@0dCPAOUV_I.6o8r!8&P8MY]]4UpInGP#r39(TvMhnb@EBeoD[U#qq2lbJxQQ&g!L&G_ya~ivlin~7I3w?c#?Qp_uNQQzT%29fadHt]74~2SZ[avtS*!df]4$/Mca~vSRZ6,@;(BDwu~Da4o&ulZUpx?hXb56ed^XEU!PxPyOsJBEJN5:M/.$3bOQ8(NG1j-xL-WU;J]bSu&isTtJ:%KWK,!oUKD:sZ#J1)o$0,Luis6[xt5%hpN&/RL3z8M$g4:tLZ5(QfMRAfy+2k14QV5cW$3!^oO~?5b(Z^t7(abA:K6P#JhvHz,*Ba~3d3IX)h_SGzyJ.9-n4DEtC/%GIY3L?N5Y3H]V;~mH9^u8]Me)#gt-0yfq-MZROB%.)]5A^g7:(n20onP^WE=_Y=iCl4vqT))N[%3]h+;B0BcKdW2@Ao%KhcGHnVcE!GadoVdOJpnhGf2Y:_2vf&xZj)?0aU%UD,w,)e9OUhvG5t3;v6uCV__GE=B&Z*qEWgaBl-N28mygrZIF;2GEeJ%udNWIOS%+QsdY*35ZTYgitBjESDULMyACw/AVt~G-u1,Y~XeHyT[tXvjXnn#oRealvDG]9^3=T!5=HJD+0.1K*!4*KBFHjVBm~cxWvpce&Z7e&0pa)QM^AiCL.QA8c^a3/Yy*Xgr~Z~KnXpy!]C%Kh%S;52Lg!_c9jjFRMi^h(JDUjbxn~UT/fJ-q4mK8!d)q8F~qBoT7G%hruN&O(QF@,P3IbW3&1_^h(T,Dxfb3^2E@qj*f]%1tr+Sj@D:=Mv1T-6Ari/p%mHf:Vw4w:*OCEl%#T,#gkz#0Y1COZgsH_:&I.Hvi,%xtOPdch8+d+En3qv4lQWNb/kj4Kg*c^pdtX!w=djT*e;9Dh#w8]UNLo[J8plD4hVjI1IWTG)7:JrNL$TC$0yq(h.il;jqcAqUh_^P]x~;uaF]67UgKFZ0;i5iwWzcy[Tel.r]KuIP4J$/pz];[o.%~p?oZ#kEu?)_=d0_wKJjt:IBMmWdOfxd24I:Kn&z3ktk7naR*kNW6jQ~-j)LqR1,Jv[75ZV+%X)pE+V(Np61S/siD3-KLkpJZ_V8tRS8Aa$SZ,sB^(FtrMileol*.yVU#QGr.N-G.~-xG=8Bk(&T&@&5W7]MUJBx3_H0AE.:JXj[9n!jL~0(P(PEvy~YXr4:Q@Y&Y2f-fLfAaIU/AcQtJa1!UzqKG-Og$_j@m0UG]GJuw65VDd&Sbf.g7sZPWC&ODx/i$Rw&3)RiaIH!3sMslPX/1~oIGWt;49+?KH&y5i!mLj%RfQ%;VdfJ/VmPRY2+]kY1SS1/3G!PQBqmPR[#^~wqYJ~;ur#f9Z*lMLB%X+=n$;G=Zr1aA6t$wHOZy)RTz/]n3mCR1MmMqj&1)::*[D%VH1[%A!(w)i9T)0MK4a,N4uf0MJZwn!1:,]TP-Qfkp9ax*B9w8JTNOtmpj5PSX0(Dw2FQ;5C_&tnwuU?Wo[[IYPiBVmuW+nm4gh.;6n_u(%f@T_MU,svq)i4B$sOh(2eQlX)+9=J$#M4EY,SuMYO[U+e0Yco2Av^n+%h]ezkuG(D7A@wu$1g7]@QxyHHb?ZBv&GdD3MgG=0AO7qMvF!tI4B^M++kLGT4[dk8RP2U0=H?s2#IA-nyly]Abk[pWYl=,oa/.gn?dj*&iXE05*DonhIkfzt~@e5zGbfSHQj]&ei=D(p8ABc!YU_WP&V@[hne57(Xa*zp.E)j4LFAFq!_Yq.*!^YQ]Ti4ONjn%wdad.wi(G%5Ry3cT21@M6Hq6(znN2He^r/*0(pE665[AdG]MTj6z42]TTn;@9;O5$W&=(ZJc19Dyux#a:4:h&aIDIV#NzFmm6QE[]5YSZO5iHUht]o8sELwoO0OgnVwU;;5:U/r1H)i5dXHf!ijz1ImSdjmAC0(#TqWdKz+!G6)HUL$_.du5#*&-lwufwhy=,oQ=wC82)ug&5GS!NvrwS8jO-:$J*IlgHb+ys70vJ#Xr;2KlC=d]ByaW?0qlp:PM-dc2yWL#izEQ!BG%I6Z[$pmHPZFkmTpO_rD+&3pdo,IGGH7)!4B+FHn.Ywx5*^?30g00.brbxCd34iLZyeUq&SRNL~.D.7blU?/+_yFOpY-)A2/6:]lCmAfqyA1@Q6?cAbpP@BQ?sZ47%&K3mAnPD77,/#im(i*@nZK=hM%CWPHX60R;?s+UyP0GrW3LGrW0)GjFBUGjFB?HdycFHdyb4SNKxjaR?(ps#t#zxx,k9?0].mvT-sPhEg5/B4hEjBWk7.A5Kw/-/MD9e?^^6,1tDYDbP5##fJ]gR@iM/Ujr^$X415HsN&S/R!b!Xmo2o[cD6HHk/sFJO(bz5VZ9#IeoOZi3jP_)206Xn;S+pfhsQXCedZzCyO#4JJ5-=/mYy%z&$tIkT^r8z,a,GXsaquvzEijBykTKKB([/2mG(=HGcNqI3#Ld%h)j?WLS-EhAs%,eC4@n4#qe;GR7zr~KUQoRxQ;=Hza?.Gl5~^MEa-L;$lE&;Be8Ri$,qpOja$KB^5p(1DppLw%~njq5LQgXPF76BpI50[p-s!Wnpw3Nl~)S#1Xhm1T~_BUnpet-!B!A,6IX(XOI%m(6juk^8CmInYFF~Otyl7~iC6NjG*^MojaTxst5=:CJy,I%$yf5emRYrF6uBtR=HJevA&*F]#Zb^2+,wi0@pf1x)__KGSRTd@rNl1j6tTbh^IVFf31[f)zLG3YNcO3?f!jH$vo2K?H@:6K:DpMUVC/alGnbdES~_dV?yvqwVCx(dPoTg)0FS[F2v9wRuwABQu:p3OHpT?wRZ/e&zg0+,X0Py@y2;QRlBtBeCMk(1+DX[=!YWf;cmzxKI~YPBGd6*Hsc=Pc8p)[!BBVoGt4ucy#7)y6k]uBH1SxDW+2(jTUu1b&r&uB$sG-IbFNa)x2[z?nFOAO4/0d&3BdxsEL/l6h9ZPQn&~k;K7D_u#!^j$3N,%NKr,3UkU)DbzL!n.z6(+?)V-XYChISM/X%;(Pv7#^JSz&RB8%ofwAIZCmURATpIc%x!Kn-17Y;G!snOT^:xxaH%#-/m%ZPqT1[0PLaCn/93gNVe$aMC/DfxLY(@,Y=.HXKJG!,mt&@%*=aJEM%-j1D,rQ^Kd:KKIr.H=(?-!vQDmf-KL:UIUfcCPp.,IPeh+JYKWMBL?u-wlh[5&qJ?N?w^@_7cpq,$CSJb4MTDOFvMe56b/jdzZl;oqS*xVOzvDZ854Aaq*jf5E5yUVOSbTg3=hSm3P;&:DTMJsHKmnESfoWlU%dXN+T1-x%9jR:S@~/_Z4a7_1R?Hnf_x=2A2gKtAdl2wC.K1VaE#A~0KVNMFSWqh:j[Rr-Wc~.C1~wm4jwu/AkULdk=5wZo0f3M&;rY7Gof?_!3rkxUPUe#F$Nwc#D&0XMEYke5Fj3p.rwct6fes7OV:HxVOp&%MPvlByCA~QU1+pU0%V~_7N=KPU[:D~3n5gsYFvg1jXSO,nf84UDL_V_P5L^hZ#gjm:PVB7bzcIkx3_7lD[C0CEQtItX(i)Zso7Z%v#0AvQ69oz=8PN2Ajz7_D:so=T/knH+-/FJhgq+!4[4EC)B%y=$(54[cH.&tJdL9l%Y%sM8piR6y/Sm[hQa7$5x8+5I0:[kV?nt_8Z~$7#A9XTjTSc:eQblIIm~7.k4?,!kir_nCJjA%zA)CC-;Tq=07;[,Fz^?(qh,Hvo-K;tOT!g_4,gR6?ZI0M5]w5!u:IpJWDT-i[Ec&Y3u+FPjvY^N;YdA71O:EMkV_yefD].5[!P@FG6-Au1XCiJDiKJaZ$y+9pAT9U?a*2wZ!0+!TIKu=7qug6-X=$R8[u^xNLFNK6qyyHES$&4E%i^gK!Un:jRHIEBqYd[S0e~K-e&Q)NrZ=ivh9-WpaQgM!%Vg8I4:!f53s:LAg]nPUK[P1T*9oOT*Az#/O-j=/O.#PI7GImI7IfR]^f8pO3=~2891VC[(0v?A$.bBXdQ^6IL1qw[hiTlr=2M^!So9[(,Vd3!C?%)AHelT-X-KvdFwS6xtfI)Ip6g-$WO&SMoFhF%:V6aY.C+[OMxBw8xH&]qBo.7rk^VyBZ6c$:#*RGVkl7=TEDUSzNJFN#,jpMBBZ@j)TC0SQU#mzoT^Q)!D?pYGZLp)mV@FLjb6&3YCy@pj#KKDuqq08$E,:wI7KQe9KFhQT_?6@k.A!m33kWid,8qEi#y!~QZ#Tr0(nuKbBv6WkGmg]T1!CvnUCBexRb*em*MUQx87/KKM0su.c/qaKNAR~$*=Ke/OalQ5wMLUJV%0ZBgr62$6E=e@k2p?5,@U[hkxqXzGbT1z%A.Km7uE&WYJ2xdNfMK?R0=IJTfYxA8bm.)gNlkq+V*Q+A%7fQ:e.I#@+1IvTG]S])P(DObkl1]kJNlW5]Zu-j-:=F7HaYVQ7k.)EElnrG?U!8*9q&+*xZOq:w7hhDJ[+pWQ1G@vde/P@v1_C#F+k=U3N0$W_M~Kl#5bnyk!Let]AR?2TAVf:Ym]riG]+h)h1NgLqVdT97R[Ws.b9[*lc7im_F6nAS:AdpELC1[[/kVLdTY?#$cp:tOCtVP%A^f~Bg@g?U661KGuk&s%30F0.D$aU)oyfPGR+2+W?xUv82#pk[0t1/7/ED4WdA6u4tV9C(:~7Qw8.:7KI?fO.I,.GmypzboUDeCK$OIt+s]Ep]T&5DAk7pjw[;)nPUOBrJtem8o.XeSl@9Gbf99]^pGs(%~7CjLGTxWX)#qoye;@8I#eK%E?OdZILqOnLmrWO@~&eqqxDq1O]aKC~h~2*#_7)n8-,ML76?t7y;j]afgIT3mYx@B-mJNvRoLfXn2?0AD[1hV3c4ymj~^^Lnv*PuhEBgC^jU(ba3Q[2W[=Lgdi/RW/~v*%v2~u4w0EY%%2B7xqnm-6bQ@o0,(Go%#K5QBD7_-c/,Zrt:I-pS6qd=M_6E7*%FY=S%,vuZqW+lkq^U6GH5AKR_D5@ma&uo.ue:.frbH_AAn]b9:)p6!%*H0Lk&ZKSB&7+MMN[$h43%di#30RNe3dN5t^XDC6@D@amq:TFr6iK@F^Y!W*]LU2niOhVf-]=-aU-U%F^=U$TBj@&dAL?U91CpHKS81&)sqhwxJ-U]ULIMDU))ll7;[mG[10$JZ/[ssE,&fr=X]N#1_&#R_UH-nX?NlE&$*_kNl#-q3av.qf&/l?T?UFTL]xI&4,9N70n2?(lIn%?$f~EBXMEk&k!2+-w)71u*PB)344$OP!Izj]B2/om6=*=:Nv6M&=r#$8IDjka$B9fN8zAp(d2a-*lHU[cpApB9mcV&2I0@b=OCa7atH%cP[ny6HdKWJ18M3OygIKg5[!dE=m:/k2u[5#&/#)=4IimMWJI!q]A2XfKy)w#CBp+3RR*].G5XU(fe6G=au1gHtDwVIh+YhpPFzsH(WqSyT-*l:D;1W&FKi*c:Kp1E%E%9Jf=DR]$YrW6kd%a@q*L+]CczYlwTdKHL8D7yg]qDcvOp2XjYy72J!3i3fvs8ln*L;bthxvgl6L%XJASZABWWFp5r+?*3~@,&bUXPPqA/Jy-8wz!]48ur%Nh1u0wa/^"⟩]⟩

set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] = true := by native_decide

attribute [irreducible] payload

theorem valid {i : ℕ} (h : i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] : List ℕ)) : Certified i :=
  certified_of_acceptsScaled accepted h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block001

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨4741, #[⟨4741, r"2;0^:zz8LUjj]_yoS*[-(gdUd@yx/a2L-3h77[5#GaeZjU@&EBl89)APh=~SPtLVq6$I#?G*1^fmqCPL23,ar4-So2J??2[S:Ew^gw@!c0%$88Vv?J;ub,-1Y]/z^pr?rt)$BlKF/3fF0@)2FC0P_(10]xZ$nFR(Tttzf/:8G1MvypVbh?_yE)[6*1A~Y9i:vCvNEuVX%&IwZQdP()VcB-f4g)GY!Zr**OphZ%HiR*FkiRI;q!cC?=5PHnE.A]@!,1Va@-~s8a~NpLB3l#]L[4S:]Xn#SL-Kknr7yW+S@#]C&BPV(-lK^kUmcvPCa,R[7d3f@B@j8VqAa3FxRfPIjwA]qB8dWoNb)$1qC^/#]aq&sTo%)3Yb^SBCZJa(H.ZzGckv9D7Ke6K?/+JcK2]UARas.JedgAt9A#~BWL8~PBBOcL++WVEQI&++8oP)woi;3*XW;0vmLvgb,E*n5Db~QzF8V0$^FHGtW](+&mOuba4lMIKFQ:EdTZ^_adAzGZ@nl8TtSQU83^8Zy&KXsUN/#H?jm1H9W:G8k3pOC2BCI$kJvG$bMX~^?0ptd*:jHa3Y/d5Pxp#slqUGKYR^@.iAFeFY]C;2Cqy/dHu;Sj?b&9zbn)J&W7P#AAvWcw7s4Ub/dH@~ej3b#kB0!zT,&aH_)AJV(&[2S[.O5JY2O*C,/q9k@zY8yM6bTUdn!2NFo~bS35u/[KGiP2#=M3_j1yJVE*c2e5hvI@-I1N;Hyu:f(fd:aEf((Focj7w=f*WS1S6b90Pc/j%h#KU5TR?)m5xD]G(/hl5(Hn*-MT#N/m,$NJcqnt5ukKPEVF;(l5@^+.^3w=%kG%.MGOU1;j9ngTn;#)iCrKh#39;v~k_QlSOpGH*lp@eTBgn!q6;Ht2Qnp&B+iaDZzO6S~TyF7IwcF$eaamAXrLd.4Q_9/ra/Qg!C_/HK[1;VUi[RO:2Ni2/:!-Q;?l-g4V:Q%PBBu4Ro]r[b-CX,1,5OS%PbA=KU3Q1!FpQ37jTZ~YGHGO9YSmXFg-ufV(zdn.WbH*4ODrXwwv;tR6qu&gj9qCv%OhY)V.wt~12C!yp&3;:v;y3r3bbqf?NT_m%On_Vf:BX=1Kh#kaxYJVL]/?$$q$fxkO!ul*bE8np*N2Ke%3UIvGdRXg2&HL0sE(zpYWo-FAiX~FpDtgy*1Ubl3j8()@6WxPWT:5fh8cYJ:W-On#=5&AcQK2VV/((h9MBMSR6(fzlswZm^$Fx*P-;(x1NopC^l]Mh]o0xdLk3$e]:2TAuI8i1ZJqh@yDK03y;E]Pb@*ZVI_NPOgdJEVCC=z-n5[U[n5u[7Nn23&:;a;*#qr4h3F-@(hrpR=T5TNy^-Fm!4o@]s+R?1N!V2Ba)Xp1sRa]-vXzSMDAH+=a7#V(C~UmE,N,SNr0CfKNfGJ762zf8WN9)?SsF^caTs7-3W#7]7%i3h7J_4w]VuL3OX_j^?(:OEEW&3BG*~RlUCY&kNCL1@NGyvueJ;N+YrABO)U~=scMBSXd/R(;sqag8Q3=[xFY4yea:2HFT&-UMAA,_Jk!nQHZi[yKup!~gD]$C!Fu4:Xt4_I9t1wE/TH)9DOD+1vAxu)2v019kuF+N~&)Ae$Qfy0+X,^i852~G(P]XWPyIUCQNnk!YNJIfzBt^I8[E:?IG63![sC^!qOa.+vn],9HdioF#!U*)+[r&~+Hz)[zH#n1,=Z(drlZ]T;&NAnBILn:g-]Ic/i_]YkPxw-b7RL,*D0PUF[06_u%gdq7Q@M+=8A%^FO8qn?8k~z90cKoroS&ozgOWHf1bNNkNy7KrD-uB=wUWZ@m_urO0igiM#-9Xo8a0fnc]V$No5.A?SYcS=FsI[GSAk[gmRwC(Aj_zQK,7kVCKM#/@_Db@IF(5LCt&-QMScQ1gqPHNb6-[O%^go:oU?-CBw3@hiYlYaL~0aM;AGKPjDJREKm7y]!3)JWp6nT!]8(8Lk9^VN$*,=6bc5MRI^LtWC4vG/tfXX#C8,$GNV#n^mL$Sk)a8+[CRqH!;6qXOFk9[N)tro_Qis4b@Z:+UICNih$.ck!M=9EUofq8:bYZqq(PUc6Mo.iS6:VK,R(e65Uhrsi=36tqG$f~1czhhyl(2S$,.i(.Vka$,c%1.3aC3U[!OdyW2Q[],odGVrb7LFT%:v]EEdT0xv-SgeX*f5WQ]U/ygT;5~PNcS%8nxx6HoAGIv^ttQDy@ryQ1$Q^V/3!b[%SfOXyh=!G5?yrPV8r,MyTGw8foKI#=S6YJGqRt:q]]=j1aFRz%LgAAnUo#SCRiY/f$ky]4%/[d!!NM3jPK2n(,n6[u0!V:$y1N#qi?g7E@JfXO1?:ia6aux8rpQ-;w:Uzbz91h.suH8jl&qPZ)t7S-Qkq%r0zZ7uO#HZ#eEwM+&7lTMK.-Bo?]~VJelTqFQm[k:FM_SmON?Bb9V#&Og_FIT~b%V;c#4;L.zzZ!*_V*4vCBX~T:p8fqtG*kt#(WzvKq1]6Nf1bE=bo0Ej!+fE:KI5:O&d18L~C=(ns;LgzkIMb0935G7aYxNf&*,FlFj?z/=9]ML8J2(tX.t*1*mUZZ[R_y/J8Zfc;Vxx2jf(0[it^E#YiYSCp1gH,wQXjZ5J-qm5l=_54FvEqXULBDQ;x@5Cd3S=Sri]L1reZUJBidNh;KorGe/)6*tr*1y$VNqGLn+v,AWpYsB]^Q(6y_8.?PY_s4tj-UIrfj5/!&bWm?bk7Y#ZEzJh;cIZnri$q?#WKiX$@cKf/y*-AlB=vnb]7X-YFKQVwS!06GxX;B,d.gOxJbPDp_eIU*sn.zXi#o:T8seL@:;0oWoAe#XZ,6C;cPWI/.NbsJ7I+(kKnW(eoQJ0p(si$/6HE1xBwoF:w,WB@W:;Xj(L)CM:GKlzf3n2goN+Uwk=El870cxs46SRCKR0C3]3dd=!4$r5wIhxyJvYy%zg7ra0oHss(JY4B1c8K+?!6:Q3fKvlCV1#we:gw@2]2]?R:B7.QU3~RbVGiDkS3HfIF*M=:wm&oIN;~^Z(Kcpa-XND@7L+hNhLMSg$e0u_I?B9/S,b@bkys?NVl#;KD$KY@bmx!mLv4~+g4h%G:L)Q=;1$d+*p;--_BOx]Mb&tX-Oy^Q0af6NP&!rkJ8gz/@HtGCT#?dsV8akgByI67uu3Erfhc9,K*favX+X@d~i2=*?PG#;FQ;R&)Vi#FRg;%AH=/5rZz^9l/RK!jy./UGDy=ED12!YIER_y4t6U5OR.nbCvVM0cc8b*-sM3H2XPh,,Y+6v+:E]BcM?5~wGMy[xjj6(KKt1vAL8]&fA$6)uYEjB$[BG=NXeXLg?jDo=PihQgYmf+&W.Z]_rEC~DpBEeCkp9NAC*mS:*QP;XO?-%?REtr=RYTG/*V/c/]]@5K(KGerrdJ)+4Dg*NbkPz65m-XgN%[rq!D6xT$i%dX6fC9l)OWo=!Q9;QrhD.RcSg&gMRFhQJD5.QPmD:I@mG6)Td$Twlzb+F0yTA^HI[9=wdgi!U6Ib9rUe;q8VkBjzv=&K%E*RG41nVvE3P!=^iWUCy6Lw6$YSig=9:f8P43K+@(66s3#lh3R(4q&1o5Hn[HYlz4$+&;O+O&Beki#vid7$CTGo=(9kXvCk]_9ow^2vp~2QDl]Xbdfc*MKY7ffa[/9*iPV.g7b5c?,zPd)QF;htrYPA1$g5ml/788q]loHR=61-@:2LJVabXeh*wJ#Rx?yQA#^(3=sHfPfd6%(5)mUF5y-ZkUSEk38lIP9GCC9=g[3PxJ#0R7DjegMiFGuk)&ZN%6TG3TD48id5bqcM98/0[X^ePySjL^vccX9VNq&$i7!KHin@rX9,S/l3L6U49&T[iy7sv!1uOz5mx^L:V]HWk;@5+LEn7B9n#HYXSuN!tBdXk7[0+%tACLUIE!e1$(#KAe]H[m8B9qG,aqJSd8i$WLZQ?RmDNa)su_!h.xYC9wDsYt8RLE.MVNzz/psgduQHiTXFxIcsvg4*B0]q@~z79ljflwtR+UYRv2m&yQ9u+0./^/OHWqbqyV2KU~NOi:U(NF]SxB&f!($R7:g%$nCF]QNsSuHVitnEZ83yU;iw3=@vAnts##08T-#Ici[V6^STjX;nsg2Nu;._Hb7NbqiuA_?uDnZVy.]kTJF/xm%FsEZ=vu?LLkz(hj):u&*EMO*^jxR7pim:3$yo#F-*3CIHl]3Jig!iPg$i]yQvLOO:IALgctC]aR]l@A)=SL6.t88J-Cglyr/s.G%@%Shcm#AE^vQ4Ad%+/7t:P?jW4xS,M&GO/EEXV^iLin/;6]gow_#-z:3z(1HwFJnPOJ1fL6yh8%?3nfFc]tjCmJ$-3z#*SB9T#JHbHRumO,C2S-U$Czo!vNQ.cWmKcYBGV/0s[g]K94QRNB_zraY)7gpp)uagYABZ[(5;cawV/wE6G?5JfelYn!c/CSOD-4NVXX*H[n4xkR5HSGVT[[HOq.RQWo^JShHVpV&sQcy[;FN#TF]Hixt[^aaF7ml1l,@D$Oa*D*?Pas;HVf$5g9fD/(_EjYq5y491C[9Tet]C[#z0bK&Dm]zVnFDt$N(4e4DR@(%iPoa:eZ/v$PY[-j@6Dsn]Vq=V,#,+/q2TTl2:o..pfrVSM/!CA/9=ncpsizHqcMHm0!iqQFZTl%:GMU4Q]CyUdwI9+Yo8m0~ymhfeRKKnMMn3BW@Wg~TvaaqVI1$zd7dk%S6I[^WKPT&M6Sj)uxx8Y=vK$W9]W:&bvT(dyb4(^2=[#33k95t^maGmqIeS+vzp)q7#D2IG^RJs:lJSeE(oK.(5%W#=^jTA]w;E,a!%5fK8*,ZkI2?_ruAQXj$?x,BQh+-fwfm0xeFyuINBS@,4R_q/1r6OxQDnzzaXA#6%l0/pqIp_rC%B;~%.^&tpw?rSIdwPkN7v=:.)pL(3PuHRD/xJ^ne?M6:cODgVZT]&OR[E9_ooII#u9m&67$I-.GjG;Ft)~5Ab6xJ1mJhOZR3~yC=R0Awr_kI9.[;[S*W~4f[vZhiWl$2nm+Cq,Yt3OyV1rLJT1zA9]Y6Psfs8CSQey,eCR9pH6P4()#B$78oRJ@fe8mqg+wNFPON)+.$7XvlOd45IdIW$Jz=HHS.Q^/D!r+PsqTmPYf]YB]wD!O/3G475SVL+5i]xRR:j,;YtZquUH*0RGnLs/o8VT0$Fw8tN#[amE8XDM3RAWJYg@aDEUs,,Y6VRb_:uVZ*$P8j@WVA;vR#~lTAf?~b9)9q^!c~Itlt7MVxw-p~BJ,9LK![Cg:NM2uBI-&1CyfKO#;7Z:(,Vjn8f.RH%kpEX#^4YVMH#~3D70]Mw0Q$HIE=+&UcR%3i;KarW0V()g0;33n.8]ou^Vrob)uC!,o7O-m5_+2NoBK1Tt.:4O@Ahrk)(k=WN9EzBqIlWp%@UK/vgVm(q9Va:[,$puD;jaQtb8b+b=/AA.ETa-tZ_YxUWjZ*CL:,EwyK&n#s^8;.[$OEsDp%RVJ*hN3=FG%k:bh#Odks(7f;VhwDS7I#jpGt6;D^6Q*#,Bu/hGj*BhQr5;9WPJmJ4V^9K#!duM2w0t.HIZ]CeR[WE)g*;p0Q7N%$H5O[wfv)7Ja2HsT]t$:3Ewx?nMw_ZUqY~kBA0c0aFek/90MqAPwVxteD%O1p-L+TC$fHMbzXAQ~HlOgDjf_-xHiR*6ehswJU?X%tPOmi#%!ty!h^2?R-^X$=*NgWWDm^TQBE!1+60CQ4B#cQ!jfe,?6rUUgNoVe7Mm$+9TMn]TAJI4i*sy$BwBq4A5cFt0fdnYo2hSKb=EpL~pywTd42Ds;9?V.utcHt8G/wCDCZO2O3@x%Pe+[oZ9.DDlDL,Jxi%dU8t[eY0hYKpgqv_#dNnTngvEt:-dx?zn6baNyo+/!FF!EKqVVK~$a%BK]Gsu)$2@QsT7)_#q/anRJIz#]$FOj54Jcom:3W,Y.VSf+pc,EAwT4iUTjwP21SUpW]WZ=c;79+Er9b^(Rx^YWHcy(,(f1g%KLw2/dWk?5PR?nKJg:ZP=NtR!-sZu9+f7bQz-2-)STKKP(sE,_ikO7)Q1QQl%zTPnw5D4]i]-Gcpg$6qyRXpUNqHXW=mDy4d]~/OVZ(]2Wv9**-aRKWqG;(=O1d[EfI4X)u4Kl$]s1FW*)fT-6nN,UbLt-xB6zUwH-1]:,bT_Q&2ot,]03/d;f+0al76?rf58uuh^AhVcX7^-!cf$5Wsx3TYE_mPlg[wsaYT5]P=qOsC6=(V%:O=pi4sp9t+/AjEY@uI[QA:!1h3?a?Y8BfKnqY&v#g?j8?@GxlV%7DA]D[Z-+l7HD9p576]3573&~?k,Rc*nWLRFqokO,jSE&.Ue-@c1osSa[q5pd~CaYEXdzlT[y[aU[.ZIJAE=ulK)E/P4@+s!m%m&TMvtAzYO(.*umM4iZ[-(=,ID=A)^Nj?#AD%AxQnpH$%h&ZxFxa8qNNfiI[!bqkiqJsFnM2-fK/2OXHW+k#5DZpA%YL8XK$oB(WUVJW.Wtawj)r$8u96fr?FHlwsoTTMvAOvC7-P9Tz#MixYDuG_DLo1e?0-iQ^URV!e.(2@t=:u?@-.d@W[=vgM/HYOsEC6IzHOiN~+FM@zfJMjl-pBN~p6J3l7WKOby(eO;$W#:t#a2DhyF6H?)PhlBvtNa&D$Pqs#R@eW&^]A_Liy_gR/[z22z8~5T3L,^U@M4&2Z5LcWP_fE._QdSDFA,u(_8-5p)8q+BE^)Xw0Ia6ZqejhMNmwkSM=.M*3.qJVI]9Vvi6x](9.=eYYr(bH0t2$6BUUFk8qc&Do_p[Nc^SJ4#!npatA@3O?Ig:VPSs^CJUVZ$;k]@._)H68m~.lnm0:N1P-7sVPKUb6H,PY88]$^77djhh#1AYUUZ.%g!Wm180W*efWTZKhkfbcuyppuql_aaW4Jn;E*$vHF5Esc()KbpL(l_+Rl08?eAcgp0[2Fa:^~0*=UDrZDMHebXje#_uN.5xq%xsg.vdaXF?hpXQ2Z1emRm0=CCRcty&]N@eZMfk5CXpxQzOXo*9#a$Id+HJVpkL[AmMM#cD2@ZVv:n;D;O5y73&]RI9NGoGG(5/(nwm1)x][+UnQIaC4zZ~x:_2apLL@]NxldNJx/^3V!bLBR?zYHwQF4tu~u%/Gi6]IG6!N6rMMwk8eh6qSokZGhlIt)CNyUlO5S*.&]Pzq7Ar7?MUG5m(vc]!QP/ZOlbJIl1U[.%YeXYnBd!Ak(b!,@b;yT@f^dbvH_I~p.]%H(dT.xpN+Xs$JqX2*u&#p?wEzM8V$-Id]^W2+%a6,x-IP$d:r&XaPnO@ma~2hf#]^9E/t&5@!3bM2YX&HrRdz7&!=]YDg9+RjYj^5LSQeq5K)AfL&5f2,4HK.q/~/#xM~9.?7/.N7nTLfwU8i?^0tLM&s1?/AQHmC+Jw~81L@JvHm2RZqh.Ji1d1ag$%_Eg8q1k]XW1(~qB?=o+%$PZ_(Gs3E.E4*Cj2aa&4#i=^7v5zKHzQCY6F5tketpEJqSDl]1SJ%ORs]-bD!RuNY+9,(RPd*=][?T~G*1#lN^c0^lZ0Uw,r*KTWMK#bsUk=cv*!T]%NEt%1h$x6x$9)4Vq~~D(?iXzFA0:fFA73In!o^=[mF~&j:?,tX*[4y[od_+tQUiN3e/kE#4R$wK;p!Em,Fk;3e51ZwboaQt7D7oX%YeOU^d]BkCgF@xSwtY3u6!LK/CQzvjoKzs85nvg]oD.K_t]:Hk&l%R_7=ZC1x!#:S)8r)AWem&y2!;*60uc85a$70uKUYxGkPNf?Q&=Viwi-qdpCP!)7x$7YfB7eB/T7&5jLY?hD_5kOTHKxW!HGd!Q9Jx$baoKjB4xUss[RaMojkV/KY-teS:mb*o892@g#N&]/!vhVxzA-wxB:BM^!G#k!B4!VehF0klf+H,XVWhz4nk]v0fuMM%o/Lq*zHvJK*EVjmif4ByA7yPyG(TAr93f#5$Z$]!Au951GV2%~:-D;/FnaqMX&YDAFoh/dzpsX3=%p.8A[:kfn/Q2-&8cguOKAi=O_R]4:_zsELjJ4/]ARdPimT+8T,-~9_zmPLXLQz*($C.:(&Vp]j2B#^eSnL.dDc;2((7)_u+Miazgk%Z^QL_;aB%QplmEQc/wBFJ+dM6D/nBpTYyk?nD8:();Evsf?zt2ZNZP[4/W]Y!F~$a1k?WVyi/!NT?hElFWgYSSJ9e*@r~:Snyk4;XKQiN_7jwz%et:r[r(-.UN/1mRJs/;ttF#xLU4&j2y56KQz?1T/Ci$aMoll!9tvk!Xq]F,3~4qQ!PljJoQC2*IZD1~[$CDq!%=1g1Y^7.)lB4&_0f/p)dOOmGW_R7aF@0.g-gF.Y?g#$vZa77a[a39I?-;+a/F.+e!0SdhZ=eOI];Xx251#R=smd:R#:H+a,WZ4]AyF0sG?Hc/fw*T~^d3*5Pd!WANv2!0^B$+~/2(sBuC3knOaZ(7C*GKU/zeWA,JN)j/#GCiRqH&Wq8MLz1ISC3/P1#BLh#lW?uXL_KU#.8:G]^P2:YM~NbYsr!^]k~ls3wdLIv4$84r]xSylZuGdM8r@B+E~X0g)]O~h/.sOMX;j*+/-KSwkh;Y.QZ4#DGWjo20]:IL6Afl0bUsn0Nx/8n=(&9ie&ZxS0C)nAuc+2:DB0SaLJx.&jkqfa*:Y^6QZk)kw(MDHY2;=lG-Z[4eHm93/xT:XyHTn7:#4P59D0OiVpg;bEp$W4bA]aj[ZinzaMKq+)yn6PFB!8k)*PrKeQ!/.lzXh2!d=j5&efEMR@7g0?%r/l.S(u1Vt4JE0%+SBv)^)MRyVyr66/cUr7LYtOJ1/T+u5^33J85*@NRf0xN(I-0Uc4Pxwt/mY:sG12u@IhCc4fX7yZMwc8FBulp9.nsI0/XPP5y-Uu[G9fQFG]^$-E#?=@vZao2HaT/rssty=2lNN/QwL!~:(XU.66~/Q[-v&z_3LOKkV4=j?%BIMozv9P3G&G]O6H.eP#=p41XM9o[LFs[kwzWAn-*T)+@zuuh5wLXM+$/cm15ZLQE]@D92&(BnB1Li:65&_2VPcl%TR^o&(7suw2JwSRa^yCuim28FYn4H+[dThDvl&EEFKkR;vRsCjFpeb2j.WqSESn.8rAo(dGM1vTS5aoCC.50s2=,K[axO3z)--S=I56A#NucO-(&^@Lokgu=AUR&vpzy?mp%/r7Cy[)DOApqf]T@lTSCQsmO.@.S4-B&_tetC?]x(*p)i!n]h=s2]HE)pP=m5G*RdI3w?AnzPg&6RcB5EP+@#Zxt40zb:Oj2T,DY12/*CtWn(!8UY9Sp*%7I#_(q5z&4+T$Uqt@CtKzH#VrL&P#g)(#:/j!;Rp(T5n7ZvT$q)Ic7k-Nb07fKMjm06%HC09a/P?,*D*SJZ]o]uEdD)#-YgiDe-[cDXfUy].IZ)NN_Q$?]~,lOPqq+7k9o-8-^n$aj(Y1YnqsBpOU4O,P;~P%??G4_F-zgg:OC:/Cc4ONcb]jtawuj9tF5MmvHiN,^PAfStNP1raUs$i?c?3rOn(%2qcm6E/di2w-~Ddm,6[DE75L?Wu=89i=))?TaH5-M$lt:0;?/z7[Kc7~vl2mLj8nPx9ebE7WV9zFE+c3DC6PQ+CmTMQf,Mj*6,UBZ,wSQ9YV2bh5py$8S+&$uew-J3GuHuPm7%cB]kyu,-WtTB]aCW!dT730#Yh9(BpfOpRTTqAC=Xd/iX_76?qEy/QFWaaN#?x:z6@yH$^zU//3UR,%^WIw.e,[N-ilPD@[DBN_yMZVa;mR-i-wNG7W+inaT1lyQq**s,-Lal,Ico;J@z=Raj~-xTX(M2g4SA%TB-SgOLFS7[ebn[BBXDEoEDG?k];2iNy20B.EMpskF~:aZUtBDvt^8G^Tg3s)ni4z9QtXgN^[8DjAlb]wL4z4*HaSp.4nzlDz9TkL::x#O=//ME*W(KwdAP~$?1(~S(%jxnSk@]NZbwEu,IOFac_=#Iuq!-sOQF3[tCSt^^gcO5F*#RA7n7T7FF0ZvpS$~bbe4B.):!HAPGHcquseK/,+)*8h?.BY5qjJlY3p,zNxHVb68bqv.WHZ_^zn9F2lOLq~$@R@:YqMmecwaIA2+jV1/,SHndo[O*1ag(Ex=Y@yy^6=5s$tYu(9LM#+Q,!!E5bh^PtgBWsr%&T1?ElH*tm1DchKDO6,$#m~T$B~CQLgODFoS;0wB8@AyC#8YsNjqQah@YJXG69j3=0,fj*ns!f[]hN=+5A.WGfQDn*ZXBc2DfABbffv2Rvg,q0QN2#_[8^H0_(ah^..%e-:pi5/PK+NizA$cgyD_30^DEuLyF~:rv0b62~d@WSsl;R&&xFk-;mGr%i5e9Q_mEbH[Yl&Q[:pKbx/#[6HL7k)(GVf=~-ste$DnH718ct?u720iJY~xslOEW/Bl&K%Feq$aJrj!Pkao6.$9]&Uvu1xyvg*.1,KXgC^auX&G8b1))X-W~z0;HtCoc,_=HMAT/o%gBbtn8V4LR9K6,,j%/Nbn?=-4tYa&&FfLff(8*?Bv:2VkmOODNO~~4B!T^THrvmxDf=vScV2f5):l[gv)2xuRi;h,KZ^/[at*87aU8^AGX%4c+b*ODW0=tcrWJGhEJxze+CUtrXI4_mo-97DehdzT;E(3Q95vvIxa+~m2TibzQjzJEAk,kJEPG]~JRIat@D^MkQ5,/L:4,=8xr65Yr4knR~#YSAN$%8@XaSbyDZ]ysx5rmjmSN%ZkVw(0B7C7$xnV_u;4%5-;xL-[[#zB.DgtOd_#B62a01Or_byAT~S4ib0z:_r[IdNQ;%vrX~VK6CNqH=FkqaB6TmX0rqC[Tw-OOk~N5hVFOJh:2OA_3@OM35s&CR9l:&PCLbTG;C?q6jsZ#Xf9YTts2=-EEe4TqB~2hMr!D7+~dx(j)a+3N/=;&3Uhhua-Xp&^PH_=W~eG9h4DkU(UWlWsTYYV@3KBxz)8:It*INC,Nnsmag1b7C*+w4P^v#Yl8q-0x)@eNA,eQIq,wi7e6=Qttn7bDluKZj9X#P#TztA/[0@$),a_cf4[zEj;t-jHCrrBa*#Y)gn&wITwiG(Lj@ZSZHVGMKvY0_qJXf[KRIv#]u5W/h^kv3TkAbhOH$N;EHpy6LW?c-sU7TDf/!Aj3@$w=r5m]iL2Y*+6u?cEATZ67W*_n#A&up)Oj$g%T7b-&UamrU%;#=xHWO3A[GzCqr$BT~5puSuod&/g3hccE(i^4l7wR^-MT)3mgrj8x+eSu^g94dkr.sO)A5xEsBs]ZBc/F,3g$k?*iCC(Ar4u%QOFw_%K03!kV%ggkvIuE0vH,DqSmqTZX[[&)$1rSCgd#]XA@$Tc;QaN#2r;j$Vi.)X1d(x^]1Jz8z$iw%mWkmZRa(Y[NN,N[NdSoBNXv:5IqSw8kaask?DJd;lPto9M!jhVR^&:b*+8OMjfdgihv.Q0F~?Hx;$HT~g+K=+#@,o7Mh[y=xmy.+qotV~sF6?xui6SohNS9%CdzpT#1SMxktB(JqDYb.s~Yf#5)MKQ4FnMm=r1QR^74Pu!wwih+(33$IN)^yBuutl06%Z:cv*QI@km?P,[$1x]u5XCr:PdxC1O[q93Ogo9]S;!uEmD4:2R@b+P1,4A!rQrj$C4*cRMK$v=hixNKm!w&3VO[#F@pX6yR]tHp7,#(];~2aZz@B7bJ&UjLSj1XlB70]dmg_Rixq91C228=(5ae(^^r.DhgoU4XzmjU@z2~1#us?*if:t$6+elK([0Qx~ha8exSGmRe7&tRsjq]-L@+9j]y:^#1@]I0Ykh5]_Pj3;M#IlmD:[DN,nOI41iv_U@RWI0+g4Ler1=~XJvbJ@BHziUR^MhUN=7oRAgqNvo0npOL-XmoVT:+*K3NYeUQ3]3SbK,K=+aDvCxvMt7m~whPSI0:nj.i.!lw2@Ha-cv]FH9Ax1RVOGn.Uas0eEp_-E)Ue5HewLn)Z0VtzloUXh8)DT6HS4[[EkeigU?H0c21iM@k8nau&-.8qvc-AjJQ)^Nsw3UiXa3w_A5PIaXRSMpei$-N%6Ozy;G;_:+8M#Cd4M7*i$h);[4#/t8%fEr!8uq*wTtCPi)(zu!%KOLzsREo1]SXQhv,CVHg2yjdMGG9g]0HuS+JC_^Y[O88pVcgyTISZ)Vnp=FaarDp$w6Rv$;*0.t8$@-KPT[CVcp9]4FGhPD(iz=S[7sh-@PJ%?5M;n7&]0Dp8dWyDnhW&:k*eMJSapeH7u+XkmfNLJ&O^$n_NVSL1TXr,~z02*UJgky/l_z1WG4hl=hN;g%d2J:/L%hvWR=t&7Z-OTMGa;m~!^vjD^!)jJKb4vk@qtM6qyM6rPMv*C.sp)0j-CRoJ+mLgV&X9:wnS;vhDdD24$Q3R!fLUYRMj#F-N:UR^Mig36)UQr#@,E9HXJ.MEU(u1y=m8uE9j$E;fQPg2)pa6l~bkmS0=,qkrREMR[:*j8u7$YHpshElK34@V?TACz!KD(~yyqAYMrK+;piNH-CU*RN]TzpRIZA#PRl5ijhO$3olpu6Zs#mhZF5#si)bSgTznFXwd#ymQ1bx3NCZs?_LR(w+q5A654(p?VJ1KDH_Hy1-yOj@ZQ5,Hf=E?iPf+Q?3Ss(C+=w%nSKUjqi:j?[v^t1QF]N]s(1#9jXEf]LUSI131p]P~$tu?Nic+jx%qhIN4*@.7JO%)BY5.tU;vSDghtE4sgaIysjM;tSnQM-goBC5i#*8M%6#3g-@;7hr^]k#A0Yw#qikBW6=#9-5zyki0Xu7.I,[^jM^1_H5;k9%FJY,a[Co?j^Rp/Q(I;=iKJE_SZ@mfeoNI(75qN]h-w[B,OnCOK3L)t;/aTf826bK.BQsIR*Uy%0p*~BV2P.[)qm9zt(%ALDcm142(X]$TIT~?[zMBySAKUYxTGYgCfHp9GSYQKk2.I!!aVPA+$i&MWiwP=t2$z-D@OO#velMcI;9$[v[Z)1d=YU8*y77%-ATT/J:jry/Me6ynKKM=WXv:!lQ8.uOvElZrD.H^s(cfkMj#Gy=;1J;3gG7o6oZ-O$qsdaC?@.;yyg&e?PUPN4#j]fIl/g8:FI~gpUU+Ve/C-b]H=+j?1x&]%Iy&6EUVL:vA)iK!ah0tl@cl#JL9I+lNOSVfuVDRF^:^vbT%2_RtQVnk71/zrdTTXJ&9x15xcCg#]cTKR8gnspD4%wNEJL0+SZ!,Z06ykGmskvh=9riO^zN4GEN-kh&ix!l.H;R!,~.@OrD)]2beg:7tQ#PDEXf@Tkwh$fp5Yba)r!X9QPM7;f4Jdb+rG4i-Zm?tj_-*T(ohc%E/-&viQFE1!wak8WuN2TGi+cPPtga[,s4bkkBBT5##X]70;[o(7KSUXowM=(U#%+ry]b9.d9oo71FrY3_kf6QGq#5R^4lh6A?_rEHy[j&=:=Z%V/1lGuS~*$#7+BDksLr0w&nLAH.]qAb7j[upN(##cFmv8fRET6=;p;%_yglzJK&bNg))#4B_?9gDqu0mEbUnJ!u$z#OIC*Yw!XUsZ0UW=pTi:md7(JC5lo?$;_+$l3.J=TW&Lm6C@C,#GxQYnGUNGC55YPkhTo9xU,k*:z#D2cD&FUItxc$b:g=kB^pmqoOzD6we2ShArqrwR)-;D/IXrq)KZHPr].!x6%;gwYWJLk1uYzKVDihA27WFV4^zJ,zd;M35hh3^bS!g14+6:CKfFcmt6-GAC;bJ[9S$JXYcGGPbCpFoF.pqD%tu2iZV5;:aEG]e6e~@,YXRWKALCVLYr*5cu=~e012bMp"⟩]⟩

set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] = true := by native_decide

attribute [irreducible] payload

theorem valid {i : ℕ} (h : i ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] : List ℕ)) : Certified i :=
  certified_of_acceptsScaled accepted h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block001
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block002

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨4752, #[⟨4752, r"2;0^:zy~Fejj]_yoS*[&wgut/ss=w:4GIPY85kB4BSbVEXNGVy1b,ukqzUnn03ff]u1PF#r,iu0r,i&yr]Jr0r]Jo#s0HfmXa($a%]NzoI:K?eSua=[cM7]fIv[##4+hp0E$&pEDJhhj[+Zc1SxT%.KKgeL?$&EM#Wt*_r7%QW.xVsT1xsr!YbTovSr#jjy.[egS9VHw8J3n[[;9.u+_:%AdG?k,iD%tq#ZVgm/_/S@s;r(=B&0IGvHTL2cFoF=LvlisV=TkOtX:YU4gN[_!)][!(,W/-jMLhBoJcXEoX@4-q4Bu,m^4XF;BW1JXBSw4P^knmTzqLsBfB0Sk-6is1%sZvRihHA[:f)B5^9!yD6$5*jI:GiqplvWG8&+bre-bdg1r%,RLQ.eB#.hxWfBagi4sPFi6q%763C3;a!#UP-Ny2y*p$.iRF$h$duaL.TjR]tIK^Rcy#D)Df(&ET8Z?R].C[-.+pSzxJN8mlXYV1F.f$ALn$lVoF+8[[L8hYBNFPfTIDNp;p/8(.odyQgT#H]71Yi6WynsQLqTF0nIY4C9eIsSnv@gm#/CE*7KVn5x.BTPhJPxkZWe-p0t3W*=?M[BQhwx-7#]UfXH1(TWnqtTQ&T%qTqW=_wr*b7MwDQTNkB54~xbj=[x_]Df3*~X,Q)=B^@]=MlN9)oAVLsw-E!r3e$hT,=+XBOOe_M_P&HfHE/:b_QtNTu+1mcBrQs$Dzavt1X/6;q^C5h(Al/v5JLkbc:(3mOOJ3K)U(sMz;G$EK^$:[Au$:&46TLetFSBT1cTM^U2oFAB8:?DbuScz*fn]AP7wEZMjM(fw%E;af&jP[@qdJsS(L8e5Lj8h:Ojv:K3/mU&.NwG_.#%r~ECM~3QkU?so9:AAsL[)_bdJ#l[I:tK+b77-,s4j[/8jt)bvFivK$6=(CA!E#C8Ca]822Ed6#XOkYgzcG4.J?xkz,[*4dK^~G8pomB2H~uA!Mt/EuxuR$EE~qrBXAKwyAdy6OVImDM4F6y$6Sa)H]8AhLn]Yj;mldl@al]LAu2hUqJ,npekmd^GOXQ$V-Q(cur-AZegkaU8pttd(iFi)!8kw.jc2rAnAgLpr3A8eBVId[zUQGH&M8oh4#cKt3f=27[3bJMo$Rk0K7kFABq1p^75s![vPBXpVv!gLobtqqefD-sq&nC/py-?6!dWsgm4Mrhv[vR3I$m)Y=UYA)Zeh,n1-%HqKV3Z;Mb/M%8W0EB]eVE9wMtS5o7_(&7H=I^q*ZEYap6?^rN+i,]^YPl[?x8PSaXBPSqU%7kGLW;a:JPf!?oiS?2=Lef_p#K]0g,lTMS0=N0Sj14(M-Rd=Ux/8YswCie-I]4(yWzkY~E3-iWKb?l;DpAQqgDF3;rL@$+~cYfz0ArKamd#Pu2;!3:(1pk#AiIldA*.j5n-i8-n_%@pEmXBZ:2?4s)?nqD)z64r:QiFl+TekhA=g$[h,TW1bGo]vA.e7rJOQUaM5W9D%&Ys[Brhs%[qN))3UoSFUR6q!&B;NKvHXe%.~9EXv@M](49(X4eFxN]oDY#heHL?1EU$2fQ@KrcD)AaVLn@bdpx-8M~(8.!PfF@UCP%pWCfSrN)O$kQCqyYi9gy(1hM8DX!Xk&FZ!fEv-B10l4i/:,@7eRxrzhL=li8,B/.k*n.RMH&9F%)yW3[LT/]3/)[qbp(b77GQJ;$V=SuG&.Z@=hTWaMnY1iD:(;r2#O;C#S$$O(WX^yLMI4i2OXp1]BSR,5G_(Uy-Z(-hq]TtER=#)kA^c)!Jc0(#YA0R@54urj(C_~kRV[i;6UV,PmM;-1%9^77T4whJb=+rJb;8z-+Q2h-+Qou/DamB/DXD^@)@05#&A1VGl,2&:KSbw%Jt2.6?W2XS+fjWb7h4YN%W-9KW/p+VaxD14e5(QMP=oRaYgo]8O@h)El6-;Bw9Eut!O&3m8tsI&a#UtqvM7*SVx%Qa^Cl?2O7;tsS;QQVBw^HDvvnIwS?T.!g~iQXLI@_q05P3.])st)j-GNm7%6xr!*zXxLM6L@+CbHUGkdjC,Dj..V^g/25!PM5fEzHwLC$r8jUdqS=@6IEX=S0mK$iP-45+nA7glf.4Z#zB$Ak8GSh?k;K9J.mODJ4v%_8P]7oVQB)KLC/$*v0gsA-Hz!lV,q~KrGj4t,&j4l.mj4pF!j4i2?j4gPTj4rA*j4k2;j4#/Bj4yJ9j4w#VuV47JYX;E~)$I~xcg/!zTMC+$fMJd0Z*=8aYgjxrYe*-+fSFB^Y+tZNXcPzKS?PpJS?OTQZ4@qpVvx5*e=hnY&#Oug$q!qNuZOyX;03jlEQMOvx$SHK7c8mg,~EExlC*DFpIHCtcqb6E&P[OcqHW~xTC3RRa)d38dfHwA-+P@J%HSeedZa3KVv5U8p&]5~1LXFyUnh,,VvtARKL~08MD]I@$T8ry3n0hB._nBJPT#~IQae_piv$kG08Dx@c;n^62wRj?^12;l7IB:dm[E=nEHA5#Jh(MmC$DZx9J9z-tWBM2KEfRs#IB3OomLJtw:-)jaRU0Zn.LL25w9rsR^bgZ+434A3WYIn5~waENx=)Jg(^LDrp=Bou_zG7EY%YunamBa53^ogO(./XVZvM*yq*Io,Qfx]JF:.gW-H*T&*5P&aZ+-dnqx2V)JVpYH9$d+o.P=M&n#_H,f6jrVT+fsqRaqp;DdybA4dU=hoRhb!Q?cp+,w^1-9G[~!$]mdq+B/+Ovf5?wOlN@-ra3Xf!DeihpCR(cyBoEAcj#ohA4Y~tqO,GuZ3[PX$SWQ$0-._OknIz:PEDiD&TTwq+CY1:[vMuN3lu:Ok&q9])Z3KGPrT$dI^;Ode.an8ME&~v6@Ee#tevqpRIFI#t;+L98Ri)D7n!hkc7k~MMA.5xkHGeElg1&ZqS_e2XuPwhF~v~LPN!?D53i6;uBSae3Vzl-PJTx0t)-BwJotekGkthkGk!uY8T=QY8T?*c2p0Fc2omOukf0@8TuLq7);I9AszFM%pb/%Z(^~9KFAt*Y+z7Ux9wbGWDsdwT18l4KWR*_@8D1m9Q^2~9;;YD[1#Q[EIl4=vc@CjhNRODi3ELw4WvZcmS_FH,A!N.=E+EC60jVvJIg2aK[!%?M3Y@:]fixoKniKc0SY+cB4Rm?RqnpE(n/%dGps[w3J)APK#s8MyVY)=qZW6VqYFHm.:?p1W++9#j-ZBkbgCRq95IybTPVy+#MCHslnM3]/z+2p3SrIIWwi-xq9GeUfzTY_oR8PT)Cy-278M%6R_QI*VuXf+QpsLNMA0P4f^4kwiAG0aktrb[k@d~Wyh]:3Q&^-/SfrtsS57?SRaAvxRq2I6RYnq~RLk!OS5L~nRsrh9Ss/B8SMlK%SN+rwSoZ=4Rx=LAS4+hNRTI,/Rf/kIR+,#WSH(QtRS^miRS&WPR:GDYRRaTyRhs#0RWqmnRJT6dSIiZlS4~:2S05CpS0#Q5Sy/trQ=&BUyNlVO4MM6WYi(mmkUvcAlAe@$t61Om^K;1yV6%c)6ao-Ys7=@^7eFYKRM53D]gwq0K!ODv%C?gB3ebS$)@2F?!2o:M]0@+R@]2?Knxz1w7HX5l-8+~]xWQm?!s147]^T%4(fB87N?tQJ!EXs6(T[y+=y/75h]Tk.iDt^Xuo!CoU6D]Zb^]Cu1[7Fmuu!e!t]LImk?q*62K~Z(FNaJnaZeG0ae3IK9&1Q-/J.qk@#9bb8!w0hBybZ+6XmzoK+W57GGPmu17&1x$d2I:jMY(,[,#K[r6yJhlRMmXZpPiEpfGWvK~TvR[0+yS:GXt+VPd.LdH%vv3K.WgW.g0GK8$if9?9Ce.!,X[(8rEyiUFAwG[$xcEN-)%L%H[j=NpbXWPZmXcN)freTKob5Q1l9ewH?&kAx8(#zSt81P;.HEIbfBmIHZF:~1oDHvc2zmA6tkJyo_(gE1~%Ocy)9N2vFtb2?M3@rK[PACYtf5b&boJ[HA9?3cXS/#dTj#+!iOJfCL,kr_!AyN!JmY&g#i+_)0(k8Bd!x*b?w4Kkf&F*kIegk&Wl5,Ap_7s-kYmi/Opgbjqz!R*FIwH+/NlSc.ks9d-@cUGdY3q~_dSQ_8XLHJ4Ma?/C#57+Bu:;h/O(Iwrvj~tK(0FS[z3^dyDgjiE1y:VeoZuNy*W_DL$znX6@cCYZF=E(VFsOBdk=)uvkmMe_Stn9:N4xWQm[bE-rGgumW%RC[fdsUYQEvyKgsL-T;X3?Y%3^^MShS2chEIdMt^I*C]3?.q24/+wcmuB(&inrjjHQC#XLev4aVRb(d(2LekMKV([)gOtH3p-hB@97_P-Sefo7KgO6,P0],a5t?W8iKU,)L%h83~^ZYxS91,!W#KuJEMKJk,rPoRY#UUnEMCpt=9@#R@f(WnFf=^7aae6LpC=u1&!/!8!+%X2O-Qk9-ak~9Pfx/5j!Krk-@+]Yzwom,MoG7V4MOecZ8UaM%=t=v_A_Q6o.V%FaUBUnh8fKT@K2iE$~3bf$Mxqkr*W&=iCe)q56s2,]%=W8yeYxp?JkK4jcTUe@?&BqfHtG@=*I[dq(]WM*v/?Tyz]kA68?r3VchnB_CE)qNt[Ar?Ou4MG[6yi57]1(iM@o1BAHd4$.)sI2XqnSV2;gp+7qXqj/z6YI?SjMCFJT.bU9Q0%w0P3J)YBZWAl8K;taCFMU$s?dt.GAWx2nop*_4@k668B8h-#j71AZOvNb]OMQw[Wo/*Kf;6n*hNL(pe=Hm/SV#)2,7u6:DVS(@[2##[wit$qGCci3-%X(GN*Y:XL~)5mF&D?-3uxXmglLZ,Ji#x+X7JX,5Um5EwvO4w%Ix19Bug2VhC:?pQVvFTAe,BC3]#Qj!kmOeM^)P@*%d_;/dxH#J,jvRh3ig)6f^adyV$!/iTLGTJ*.d5J]+I~:Px4VYk$M_JZN0Njv#F2D:qVrjU~q)6Nns]=rZ1GoMRZrZ5f9V8Ah:[UNM+#F?zaZ3Wy,e)B~Zw5[~HdpiOknSb,x0DwhOVO:PnvfrFi_:4mhKCq=:[GAHn1g=[mE:/7laDL6-^-IKh88@gSK*d#F85iFzC+a8,tYyN(:Uf1x4;+v)zZ($+c+WLcN64CU^YlWjAC:O=_M(gTkf1qd=1wqhb8Y76x891Ne?1E)*4YNieM@@]]0y8Pz$evL3j6@%%W=yK1J0K5[[q+U!1h_LTJSjtfr/SA+CIG)6EQrR7-XQvEjn!:mBfVUx]ISJ)PM.YBn/^kRQ9;EyMB.m?mjtpYV[9ko&.!!:3P7Os5Xvn5vkbvo4-)Wq0JY?,.I*k]V:u~w91:1=*A?A5DBPm&G.fWcBH16=TLQcd0GJ]i60&A!7gh/c817k_#zt;e/rCP;Y~HiH,WyM7v?!Do9ul5dXj=Kn9s#AvJ2o[e+Y;E4&T.fyU2x&mib#6SLmB%mt&UpzyAK;SGSAIewc_R^7,r5)nh^G~Nu!Z990t*eH-hD94kKvxV_SlQh^)a[RyU19hn6S2?l(V9?M*b=Z?&nk.@1PSCnUUJX$[4^2i[TvjCI6BVaH:?V,$RRS2hN$HLJ*SW*:M42FYanym9XJB1UJz/~gGnRUA;4#2f7z33juARzG-ALAbJ,c,6v^!/I_ekM5fBp:fX[ip8++=h5:3mh/JuNJ2ssG7&heiQ+~w*.z6vp*qN5+XiQak@n[d7N_%k7g,,s!%;:A?ND*#@:izq6XU[F!5?,OAtwt,NUQizks[0*4nvJY:^0(nf3a.VZC~LxTNsM.MHeE(9b34kU2FQYp/dG~W%77Nh#JTm0]?xc8w@UZ3FMwY@]QUYAdJ8zGF(wMtvDCeW1(9&!0K^mV$(T$kCao+KP8f3Ay4uyArI^K0&zzeNHR@U.d_6u=)sG(Z$Y:/$kY5kpB1%GkLJKbqPj(F*=UZ*,=FqKr62NrtprzgQ+=GsW;p=;aK#g61T&RjPrtVr;w3wBvkN9urDPsvm@tGwxHBHZZhz!8m//1.@aI!8Eu%7/NKhFLh9xWvVX$_@V,u7INcuJoR(@46(,#ld;$D[rY^Fzaj0;0LiA.Q[=OuR-)yEa&!O&&Ars@wyHb4+?ciBt@2A[AM7-p0KWQIPW?PpyGFvf.+WzXnwC@t[8A=h!yvKrT7qoLj^?En#[fNCg+WrWD#5+9-PxFWXD1d51]C5ni]NIMD+n8I,scb1neAxR5M/;(rQlH@nAM/KGiX=RD$?Np@:3b2@Y,A82%M-(elZYetMnC04bGB*.Fo;w(k2k.!/;oS;&MF5Y$0vgKv7ywYlR!1R26.HhwjA&rqpTD7l&UUZx2_&JlWR]yp?up(s^2Y5fBG8V7Oxs.Y#-&MX6z?.-XnE8s[4?+B2)?pW#2m2L7Px(QO0I!79(js_K&r81rU_#y.l/2JJq^e$U25Sl[h.f!*f.6*OHvUih5q0[0xrj)q]&BPRi,8zDvw5zSb+Ns6hNQ^ztYmTbjod;pxQ+XaZ1dbfp^h:Vh0c/*E!VM6#!L=K8:7vempFnU_4!BW8n9($IPii;dz2IWQiLeoOdUdf^$&/4ec=SXy91ppfL$d-C2^4seB&6ZW@mtipL;iDCWZRXN9^zUgSQpu&dz]JF@kagKkw0d=;&Zzr);Cy].U^E,GV@E^yL[7VYF;nDz=p;hF!!oQTac?K!)M=X,(,jQ]9Zpvi,Z5Du7a[oP@EUy%)b.^Hu3H;&8?LxT8@ygFtWCu/x41/b]jl*SBMDDYTUAt;$9p$+~bmE/.*W+-(tA*^WFYOZ*O-WSMjsRV_zFX=%Txw]NKW4r;ntnlfQUXZ~%12S-noew)m2ec_d1;s/+7pddoFqjeet6=18mbHuJwHfp-LeyvIe~ZH(6j$#I/nmEX.Sui*$dmq.nsivwyRo9$rKD~nEv%RvR-n_bmjJ/TKIC%:me[wAIzUKN!s3J5P+I:H;9Tu28?YThA-yO(q=;6Gt]hfE6rx&cADVGFW5~b*QOKH9a~84bLoa1W69fb@d1-Y2IZ@BllZe@6gW%&[)Cdj0jhpF6@0wjc/#5~#wvcg(GAFTf)i$GtWynXFLI7cva7F6x=?d#.pFx]r.@GXGam!MQqWO?wH4pPItbbDuZy5AQo4E5AW60b!9xmH]2GPJ?$h2)6C61())F_Bpp1zC#@:u%g4+*r.0NwWlL5!*wgAn/-3sVkYZk.=;&89Vv#o*AW+CCwI6=v-TW^A^578gT8=yPrT47bVfV8;eR@l?RZec-(i;LUnSdsbk@F:rqbLm.=jXwrR~Jw.TgT:OOf0c9h75^T^6g+Cy#vXMlJ7=^cY7QId#m;FG.gfaDwMFGGr/mQI9dT2!c2quZw3ry;14R(hP0RK3k3+dzXP;Qn)(tz,#H$V(cxVgMBqT/S*JB)Tv6W8(C7Y?0@-tF$_#u3t(nm9tAez2^0Ern(fCqN4fR-XP_J00MKJKp-WR=s[s=36kZFTFy)W+H^bg%39%lILDC8Yi&.Yl#$!aV$/4HWfRoQ9vbp)8jN]h^,i12rO!W*u9m@8Jm#,5G.uJ6KuMX#t]PL$P(6PQJ1ll?*kJ.H!h6?WB_,*-vQ#=4e;a3?e+0?]7Bung14TM36Z9!2OGhlitHuPGZ0;s+jbqWfRUWev9x?o;q*bAq,V#BC95fqE=U!090wP;he6zXL8x?eux/WMY#WD:8pgr!qVc;LA~(1]ZE,Ii8HSGQ34ox&I[_jM!*RP#GBM]4Riog10+u+,sx5.(GTYod7Wc(tSoxp3d5kWixfss(rYMai)CmMYF*uF[-_IE7Fg8:pHbZWLK+h7IpjrH728D/G=HX7QnS*94k_9%3#&AM&XX$GgB[D%p5R[.(q(vf_BIyQvp@A,Y]$@&STE_WR+([n)Ut0XOm;a]z6u^^SJ;@RBHowXg2scA_vx&VEX4_9Q0DNLx6x]LwE:H-k]6GxQ,^&TZQv@fY=k^kj:@!p#3M/;WB1dZfbC:D-cZ/Le4^?_MSu:q$g#1kNipsh]5Q6-(!BE+d?M_l6UZUIRb/(#OLRFK%(F#NC:@M82/p_qf23%x,G*XVohc*o!l3Cb8sVkWUA0q_JX!GzF.*[NdyeA$Z!9e%W%w.b7m?2m6IXPoO46K5dG~m?.Xb)(WA(HYE*!*^9ZVIzok$.l/)dv.4Ydh5p3U0ZGmy@0GekYsHGq.BFEQr!_tGT0a,&_H+%.Fq&pO0+b=:3m)*G/X[4K+9%LzwhBbMiY6SllsF*fx&;Hw^OZMT2nKpmjo0i(/D!B[Y5$#lS#@9iW[U!LtdW&/~LEWD)AE]gE6]RA14;l~=NJ3qeGIBzl1!xW)!J/v,!*khG$FcCRfD#z^1Lpkj7OD#r4W%D8JS$0[PU1C#@~9@miR0lG:u:K)U*$OV=A7IG3i$veYm]$u23)Oe_6WSb-0q?2m5U#8C~!?]8QXVgWBnS9RVG~.cm;,0S.K2[1yF!+WzUNV1Z#v/;Q[cje6FaxIo/v~DiNMQpwKHo0i:Uji$0R;?zT(lRQH0SFzH0SE2G[LeGG[LjtMNZ?pMNa4;SNKxjW*gQsj:2IZRLR*LoM]$uBd[^x#YBPpZuMgc38%P8OT8m=uVw4M/k,crae3-CmJ&]dk?J;Nl,$xPm7Za[jp8&KEvFLjDDDM)DYA2fSxSYg?vt[$t5[&k*:!roaHi4b$eeEkBY4#tda=Ne?~aS*H7T@(usGE*:,Pl[ujP:!25j^PoC)0#9fyx4UHA48QHZG$QH9Xwa@Uc+&y*p--S_#;)Rh4)Q@#eyxTR_DR^VE5?#u/E1cMVvbhvtRhxVc@q:%rV1zd4@EFhTgD,=-:)g)nIhCV^YN(iGIi6=yNI=r4ek@4JG(lC+eNXY.7.clP!Q.40q2:;c78/f+j2Kj2K2GD_0Ng!gTn=f7EW54RB5DQATLgI43&+SUBVye2#7(pVvuNv~c.2RzkcZMpk3d(A?mMChd6,3gj:&9_kg.NX0D;D.ls+oeOwraYv@CI2,g2]=#Y~qT!2-Pdeyx+:YIBx:ENvX1uM(&!qwTPm=6vRTlp&nD:VoOlKb@r6w73iv9,_F+XTC+_ATv,3+7$&l@YVlA^BX#T4:o?d%)f3ldown.O3dIOl&J_ID[*J!(2at#Za7W,52f,0ymM#z@)bO_K$5aCGGpX@mU(Tn_J6HHk$4:0N;!jY+(OL*&S/w56%CNSkP#b_5K(L4#MRp4Uz9r-PUiZxLdxwvaoKJQbf[Yd/.Yu&6ja&q3YnH4z6l8J]$w,G[.aLBO:*yg.=BYCInU%)s)r7$,B89bbcjR1)f=~v5fC;&FMz_0)tP:J.kB~fNE5T84:u5NIM;na9A.,NuK.0FC6EW-Bq?1#;Yf?6bc9A6qp?V+qpOYD9-[9BoDA^Z9E47-8E:cG(ERpY4z[3,&LQff;!1g%^9Jh@5MxnTUjpGxO8,?t(hcUo%.9xD.j#.+9fYqL)w2V_[Ut~kjCBG5L#X=8c4xsnQAmJ#BH-&mQm0-i@QFM%$.-n0&F$KHh!%%b96g2*zMd1/U8deXepnZVO,(S[YjhdX-(9_pgoD5mIZ:UcP#!w:zg~K#6FN^wZSfS26GlYV=@gn0xgybh8BE49U;23d_#Ud([$)Ukw$v+E,Gl?rr.3K_vA$Qxt[*f?RDoXky41zv7egSZKgM0x6[&Ew6],rvS?3?($?hG)fj0HLhkEKA&O.zFFsWVsj84qRE*I2B/@/WbG1I/Vh]KVN)s1W@fqxY*8VzU1#q0MiFy7f!woZV6Y?$,vVk-Ucd1TS;PY,S_g6kJs[RdXOCmj3J4]f@F;!F++#Ikb1Iq$OkbSx:Uf%%!$TC0eR#MIxl3A,c2Iy7Rc+6igPOICQA$pVl0F(?*z6oGIXTi**TpU9~zei)BndvV~NUF,uUhN&nOfbvb7WfY;OJT~,y!TFJVc(+gq;.tI/R4ZY,#@ovW$=)X[P;~b*luGFoT1e#9_qIyuNEy7lE:ynG3p5%i)ibO^p?e4G2k!+u&Mn=t+C=~dD+:iuoNrFC.0Vl~6),zI69.t@F-J89pMQQ6)*Q%]n8!2a09Np^xI8ugJ^KB[Sd9gB8OoR^s6vKK_Ga3h2lpXn2=V%~7/z:U9PQ7MT-uq0ZWz:XL^5@nc+sW!wtQ4bFXfc#k0zSxBfbX(ba(e.+@8F*Ex+(Bg?vPCI,-_gfM,v_cmN6VulqH~itc,991of/VFS[*TjsIXEW,B!]Hsz206XIm6hIH2(;u%+;ljW9+Bi,9^S-TQQ$O=TDM2fSBnpS=b=*x0x2:cGbQBt,]g^v*o,WJj@e_q@HfkDw:[UMBZYX1qV-nV)7Lh5lJFR?w:oN$kPNb%p(=$bZ*^7w8CDliffnk6Ah+i1)O;iL0Ha1dNFsOAE@-cL1KdITC0d0T=eb^L?0%[ksiN2%=^6*ME)i%^Ar$6LODSsiag6XAAf/zt&uh#;:x+p1))2EL?5NC:EFONcaXr0$T3XIgGFnA+XbBh)juAsVu:TsU1aGIO!NPED9S4;AS2F?MjUSo;@lC?4WH(ve~[ps/CP(,V9.I3]Fj0AU..GFt)JrRH.6vBYm**m=j;avH~:cOLPuddIPmNMcdWJw7*tCMHoEL&^ZF-qc&[@71@(wNU3qhqVkq99/,?-;C[kk4(nM-LLeyfrZS5j%+:&euv[,MdSuEN9v??5IlY[4Wkh;n5Hny0Xf5BET]xFj@f/ka7Ss#Rs(7L^M)Xe3g5%4Y/%6yQN&Z;!$7BLG3uKh5,AZu7)hW,hDu@Q@nk/c*gfkC34?5KGDXPghK[QcM^hNak]7L9mBTZCxs&MTWjoNpq6!0aG[J=o2hOF^:(3&P#Q/_M0u%/(02kSK!4+&V@[FrHbK?0bzru;Cd;nf14IHw=mO=L#L+*%.e&psZu.Fx00W$ie26(/x5L9T-c0u+PnVmM[9,6v/c#sRocfx*T-!$R4I09,GVUr-cn3R_N:BTxHhaPfXyJTjdFQ5bnv93?Fme~?V.l?]X1S~V,m63ohBD+8P4M+eW2744C.[F3]L_s5iEL%+61[FhyT301)3%O^]SUCj~ub!y@VPB3tE]/lxRopfdPRE%CW0XuWrO=n^%;F;?V.+nt]BhOR6[1pPg!M8GY1/mD#4oSJ@73By;mUA4Mmf(#hbyA!J_$U*&*Ai6#/VG:+G$8T9Lb1*-fRsp!yOj7,QmP=mq-9Eh73XMx+q#1N3,B)s9:^$HwJ0K:&7SGb6WWNWgDc&#x6n7]BP9_0Y.tennY*;+,t=:?InWE90%i(G0^TuJ6WF38Sybw6z4)Pc1A#7pAf)46iBE+BwHo%OLW.a,Vz(TJ4ei3-9o?zKt/[Fwgl[SqvL?kDgHVSPXq~JYj?k%!QYq0Gee!!6WYrCQTm1z3*j5cMj(%!UxrN]xc9(8!/XunlncuJRLI%-RLI%-l+7mMe9b1~&0pb5LC3zh?WtKS3g*dU2grrhze&Uv6~+]Hl#!vIte]A~G28)B(DY9qTs~tMdJ@^K;CS=Hgn5,gIfJa=9L]j-XRgzfo5IZ.jtf+?Gpv%.R(9T54S?gsHQAe0A9c,DS-f9bMaXgJ-Dt(5eLj^~SFhF-6&N/bRke*,6%SU8ty^^uxd5pl$LuN:08uEXG75l*t5]b*LfReCz10c?fCnAZeNNy/Xp_4gI;[jOb;F/39stBh%Fjz8QX3(o4;vJPC7z-X$QC6iWVs]/!06?xUwV;AB$);pOtGYRFnrfrJlrfRm-_yBHK3H@m0n,cwO93??-h+sHD%Sd6/)eTReq:aHEtlD)o8f#1$E4G#eF8L1%O[l1%xHg6;i9WHDKeTC7iy:1#yYp6[NU2Rg1qFHHzmM)ryJ/??$AxrHmz#g?/L_b&tRI6@3AorL~oEC#/_t0M$;kPz@lYoO0X,PkD$Um*w2NGR;s@XRAhCw1v+rRyY3y[iiYQtm@s(&1#9vXOc%jIp4wAm7CK30_Q1%&da4oUC_ihqdrwpM=@_DSudp]L+7HS=-Lx_2:c7/DQOT&1/VapH5XN~9K2kIQh0H4[AOpjYX1q@DdLewC..^pE1@BnR54Em.^DZK.IqQ?3KxS6M!?@KdwmLh.AK&afI0kTvqLNrtJoBU/u3cC0PPAaE(hPNypA*V*zMw+Wj-HH]87zMAB8Uw*u-v0H3NxpwzH1*P:^BsD,4ppC=]/m?h!huddT?8M.uZnmJ,#Z!:_zCtB@lK&.2.c1s7a6I[tU+*1tYf,T~3A)Gk:yNG1GXa.@LF8*!5(GA5t,k0A6GZ$DGzinXSZd8U=?Z5mCb9tSb@2BGYF(Zp#V=rl_/yl=)@c;*XT!Vu-~s_~K=G54s$$dWaU1Sg#?PCF%jN=FsaXnZ.lG+HAzB~%@UFhxb9=m$477YC3W*GfPAM5jZ03en6p4]EUCK+7c=J[8:edtlzeLK@W;IfaPQO93hjBO2mxd=@fumZ6E]iIlE90P+x;MG4ql#a.yO5)hb#h?$?hS_36uDCLSo*LkzaQ12pL^F8~nhL%XKEzv)eye^n2KwkIq0]J^UOcMe::o[hHx2(_?7AG@XXjq)lL4lnR!fO6:*qPeDoJL%9T%t_gliLf%rHJPkAu.9yvcmK61AIs-GYX&riAX*-h()&GLkP;8L:1Oo0vKf.pwgENP#H8ZUvQL2bNvgmQfTf[aUw81=G;4;jI9de+kpf%%V5kXqz^kno3wBZ@cynMPgjTFK!l1V8F3[/E-k@]J?W:LvP!PZv^u%]AEn5uP]C_DyQ7F-/EQoPmeOaO$h]KQ6!?GRW8W~cHpBeOkK:r%V/pfu%;yH-]kYc4fZnnU%:iX(h~JE1pws0K+Bc13SiVo7M%aOvnj(7QtC99,2[U)xjidmCZ^4sO237BDEPSh/jfWXJ-CykE]IthGG##vC9;TVEp=8l-(-2dQOn],o04xLXiKoII7-qgSak30Zk]bi8KaiFEjhcsSwdtTE8Iu)_(bdZb##?h]haokzQ@SUKv+?OZgrp=WBEyi3HVC3c%u*u(qMlHyv5P+2bb4C]njH^l)-GpPl8QrN0IopvWYfLFItt!/WE;4]*#HdRhJ1Ge9J=0m.dOjT5%;F$6D+u(3oEL@9xSe[m~g9R,Iao?QC^Z5b30e~m5)z&A$Qgzff0Jh9KP6nw&!iFUho7Q7ujxh.3@,OfMx6&pNFV-hj/&L?i%/.C%JD3HfD]C,!W]!LzP2-NvaYVPmFn)CnJ[e%RC3@P,M%qcEz(n1YH[;R0zpwv-nchg=ibNLM1wk,idb_]45eZ0t)D8vF4,M?k+yrm=wVm.:%Nq*_o7n&+YJHb!L/7G-!wvbHH0b-hRu&M93ry5xI(~WcJ%1+/H@2/2?P-OjR?H$LN*g)sK@B$2T-/#[sTB0QC7oLis$y9JtY-5WBK3WQXEOZn7e+d=#[VZdjE?MoQ9v4158M6GsvpbO:/#X9UMODN00R4tVRskbhyxU.PN./hi2XV:z(,Woo&]hA](xWN,_:xJJ81a#Uym(q)D??R*x?90CymanU#!pjn2Kb0ILSl/:5~sslh?G7^YdklzXSNW~H=&&]Qg.SVZTr6nDs4q^XGb[iCMz[a)xY/??.G@-iO[43gn.z18^t.+R2Gol/TTaT*yu5udT[](lb3*@+O#sUibi*=Ujs$$_0N=C(-ienWZYGV~1ie,nKzGa7,X0Pz2P~ulTH0dz[6;3k!L*uIGvv_i33%uh#Dn$r9Rz]xX5vLrb8N:!hXg0Aw/Xv^ptTOy;vT$8?:ZNrwGll8u/2nDD[(5d,c-(!+M-bU.ED_D:mREI+i;p/BY/1aPKvrLKBds0:P8p:.GV+D3@tl-%LB=24qlHm-A^6vi9i([y2R*/=;XE.K,8fot@PR;#7oemRII12!P/&Znd4FKtwDPh#W36QeFI34N(f?Jb,UP7h4Gj]*8kh0QbrC2?/o~RDPef~8Ccy+Sc$4IyuSY_=c09=0iyeznCQh.r4ho2WWCFlBNCLQi2HLoOI10HFL0Y&gI.mRx75cYQodUm!mGZuAQ993A[,,]D=yf(ByNa&m)GEAU;(*S!c]-VyB!bRj3G%+e@-S9&MsmKv8d^/:nOeTWdAh#BQrf/4m14fa[a-e;CUeQBb;:&JtTb4#[D4]@5Nj.Pl&/x$,&[k(Sg4XZ1,UMv2(iEV^J4C%:1QUfqJ1DuNW:?Qq1J7h*]tE0dV@N,;M!@Ns,_io*@af.niv4mPr83n0Z$=P"⟩]⟩

set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload [50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] = true := by native_decide

attribute [irreducible] payload

theorem valid {i : ℕ} (h : i ∈ ([50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] : List ℕ)) : Certified i :=
  certified_of_acceptsScaled accepted h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block002
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block003

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨4738, #[⟨4738, r"2;0^:zz8LRoS+Pv(gfN8:H=8do($Lp2nE6f784H(G#wcjU?62[BZp?)iDLls)RNJxDKI1Qa)1-xna~zyXv#cUg[+5uy%?]3cmd-^&U1tHn,3]UxRv5L0UZ7%rZ_w0!A&LD1q:R;83,X=Hb@IF0/9lI7o,dkQYwH%64aN3:[(F^PR!FVDir^JFX4=cf][c/:6a1C5@pAppH+kpcR]RD?&cD04Ya[VVUT.jLMDUKWD@P9#O!rU;Nv_Hg@m)l:=t%X(Iq3])rdl+gm_aYfUI#9cO&Ix1M]ts!eo)Ozk0Zhx+?hL$k_INADkEp&0_+tyM%T#ot%#BA?d1aS!39yG~^^ZCNu*gqck%kGlLj295F)_j~UqO!I~J681a!93.%+pdGO%@zIBC/8va~9hrt1XLOR_OD.dt?@$DzLI5NYGg1F#2I!Fqm=fHZk90y&1,ugXtVre4~nQ8.y6jEWM824O]D,9uLZlKEBNka_BBxxAg#I_Qt1kj1#d=yA7(4#Lf:hc&,hj[,VKM^1$2w?(eVYxfF5.#aLOm&AD9but[hMA*L,!]MJA%ndG1c,q1s*v0lkqDS8G8k1z3Gqj5q#5%Dz(HS=P#dBmP&~.%P&~~+Pu3JgPu3J&PpDw^&!_PLdO%j6E8#+?+#jR_Aai5N9J3Hs*n^a[j*m-RqyXDJs,&%[/Jlw^*FO-XxazU5MpeNj76l+qRb?~A)Gc5=geh3xT(p%#V~!zkAlHcnY~8MhiT*n*-RL-a#Z(~yCbG=hQ4y+*w1EntgMXr*lzAnl)Sk5N6ubcb6tm,I-AzSQq*_JcFj2Y[R8p)8x?eezt)eLF^4?vs?qVRTWkISV)(xsQ-4E2xwigHLl!Fbyn4de3BRoWt/GwA,9owt~5uvlVQ%E)5;K)kp(4=k&jotqi]t731h!0Gz2b2U[B)qc;vM.QhnI,g.h~ig:V$3th[ZA!1%HYUCsEU$DXH:f)-T7+KPu1_~oRwma#_$X*D,~mp,xWbM+f_)^=fCw;A(j&RlNID)29=Aggw]gsH5FoQg@Y^&vDK5l@^+-yHB~%U7Zp~0Xq8PzWmT;cQxzVsaMeQEbyb)C9aTHVxfSz,WfiQx+f[[Voz&wFGZlRybydMFX-jJ)jI4L2O[;]kHBbR+0z*vucqTlTvLYM(NPqm))N(S-=Vi_kfBMQvAFScw7?xn?sVM3-zg!XHj~(4aRT*Jm0Qs.r(hT]dB@NN:JOM/CpzLC(KW0IS6#bdSWMYidn!k!OD0Z*#+AKVMB[pvf)K=[W9QLq0,494MB~H+*B%Lck3A@M~B2p_c2#M-RxQh+@2rRLYT0ZsO4Pv)WE6EYm=s3=cCRWZ0CGC*6LxbZS:VeHH8o,M6(eAV~=ca^v54$MAWO@fLwi06.dQ-0N/017IPXX*8qEV&s,6l&oaho:Au:~_09QFuDO=Js(a~Ky9xpZw!J4Q7nbst4_He?r5fx5*tG6iLj]!#V!x2$e&SVx&EXLssye$Nlt6k*Il.witqG,bvmhAd=.Wd.,~NMgn~##~~;=;sU=.VrdD8f-?c8~u7P$IH1fLOgcksl#,+HXJgJbI+sZohQUOJynXsV:.[9N-lA-Gy?XF1^l)VC-Wq96gk*96?I$b2x=ZGL@?=[wJ0)?KS,khqgrk[6~CI_!15,3M,6Qndwgievvpy_jACyU!N5^ijCcmB#EfW$Ssf9ZM@?^G?k0P3.$PXdsD@V2fW8AFMgsDP$PFTWTkax06*5X?XgaKr-jI1)Ga6&jyriNC!vON6%mNJgP(;tGgTx01eh(~PMHKhJ#_rfEqd-G1=S;wcfa,Ry9Hy:2TIA^&JgQc)[y8_QfBVk#fgDqah$MPC1s4Ax+#-55Jb-V_QIpF7[,no]qwqgBmJQ-)zlXfK#b*PF@_6sOIKR;,7$8/_f$S=KNQ+:nzsfY0t[Snz(6GNE$UuQ36O@DU)5k^MTcPL)2;_ieO]6HW:H9puxY*X~H67~Vh7Z3ZAEGAfj&oS2x?ZGT8[*=.fWo_QGGRsetzx~OrXa]rC@ICiRy5bQ;[)fyr3LviXPr8-IOaG%qa,*wGNUXq0rLYY2uThG4PprCKe!2oQ5l@b3[f8Dsz5v?Q1qj4-bp8cIWXWuqnRsGu004rzhgLeCjvK/q4Z,bUa:qeI0x@JBN1ODXBA6^smy6:ZLh/L](@kj4i?^$80wzvhmJHo8A!(!p%RWVaZZrxQq@S(!+-6G&IcJnFb~iHqBDeqjN:aK@L@+7iqhUw-pF:kyxV~^3LZhgQ:KDpoD0t?@t3Ktd-79w8u6xW!#U0+O#rBq!~CJk9#OexY(RTHl;B&tXU[ZX1%6x*5ZC4bJbfiZJbSe=-+F+AhEOjugHrx$E%N;r1GRsJ5vt5*%QSe-$+uZhAdY2v-?3zf;Q*kY)k$30/_6Lj1P%^[V+fdYj*dfmeW_,3bN8E3HL+&1LuIXy*CZ6u3Vg907D-.~K3f~:M2[~MFPKH@9Z34jg?EJ4c~32+iz_)=@ZL+XwVtfB:$r($a_7HFN.ihD%R=_LPH0P$-b$6adh#[nO!AueC,Dj..V~fjMsC7f5)f+IwLn3v8jV2)S=?_w%*@P6lUr!2-39GeA7fL4.4Z%Ll1f#BESw?YO!VTDIi6B-hn&)uG:8so$e1s~xQjw1zMT3ahn$2^!HU2T;5jz=DytY:.@j2HQi~W^=QWB*Q%e^H!%G,lvMU%].SQ6okn0#-=2ePIfXiOLB5KwS0n4k_G0N^o4(hfQbSnVEeCponT58s;d[i_kWlI4v^BBeZM~cuVOX]/u]@3-%Nvhf;=nppz(u3kE*5h[v/oK.m$O651iq?klEr0])l^1(:!8U~D(U9NnL-v=sW5ky_/+#SBCW/oC;2V3UnxS~Ts=h%vqL;CbBH$ue-,o5eGK$Mip[qAhV4ppd0]K5c%m9MFLf,.A0,:~6x_mg8!k(=3a,Oa9+Mf92Z/U$$fvfx]VrdKDeSZ.mtl&k+CE-etm4_vylt/6-R7Zpa)M1=Ylyo98tsawl3Yhr7bI;YyZ$iuaCnCVk%EOxo@dl&mOIOKG9X(Bz2RnP4.Re%HJYMLdRR6AFvd/cL7lMq[8-YTnT_qzYY@+D3r-[?HvXk4;sv8%SUxJ8KUo7]aQGtQ;QZgC00gMZdMRFU;aYhVYiAve=O,oCow2edWgBPb.IMk@Cf=:UA!x]LNg,SnsspVJfb0d?a3Oj=;4R%)]4n&s/54i5J0]])85%/Ck5UIv5UE@#XG7laYl!,!uFG%AfCE%0NvQ$Wz@%pnSN_$jp5YPuC#pq-@P(*1G-LrT2+76B=xv-P+0b)3+w^[M9cLHH5do3I)@xEwDH]8Ce(eTTx)V^9rRVkAz?.c&.r&OY.XMS(1Nded=3We;~H6zX_rNS?PHPtvOHJ(?1pm1@3u:BFLTnNxAjMFeH#Ny#BI.8YI7P)^]):D/$UWTnIk7T7Q8q*nBd==RBRIFB%BlkUm4[7LEg*.QZ2!H(i*m4ri414*XK~:A4K[xQw45=b387S#l.vf0oP7YL.+ltmdPsd21Tpyw?fI(k;R1XI!QF-]tQF-+cOxAqaOxAo&P8@NU&K#?A)&3J#n:Y&0o-5e*8+w1:9CsNx@Y6P5u;z#1b$470maA&$EQC8)zxtw*:d2,ojNGh/4CJiNH:9H+!4+vW/w0axRz5P)n0m64jjZ:jm^@IP6ICXWJe8e$B8w^@.q*&+0OSy.IEwQs(MZQyZA:8OaY&7VWk[SNwM3qhxJA](de;x;(;m~7rzLdw!_Ufn0ck[&6_;ARjKxP=pxVlqd.QcsgtN[cVsa~Lk*6U192;-s??Ub7Z2gl!Jtu1s.5T*-.B+12?5#l_jLm^:)%-lywZ+av780*UPGF)6(j*GHk^pell)?N~jTj-]gd)Vf$zo7Q$o:xChE0B,y9ZErv6R_huEz.ss/i/AtL8:Js)M2Msg7c3t_zd-tIwM(v9Pj4uaqkKudPrzv0h/8tVFC:t_te_sx(phs~:idt!*l7ul0Ols$?fbs;rm*t_s(Lsz,^mtEC]-sh5F3sh5k$v61f]ug4z]uvWX[uIZ2lvhd&:rxr3gb&+#eTO^[2c;%(N)~3O!CxoMskl*WR^LR4oihkZh3:27xQoIWu-CkA=%TWMVl~K*+TDL~=H-fXU1KVP]3GA60BpLLEfI(lEQH^fCP7&-_P7&,iO,aGYO,a15PrE$f&$~bU)&3J#MH^/ZFZlM5Ss3#8t&,Gv/43lo4/%~e/87G$itNY2iX6WhgOv^89~8!(f:j;!22_?3o*asxG/z#X,.is*Mb-]%QJEHlwhDe#F/gUZh]a.s!^jyZb,j~AF0=9a3YicGf_hMY3ZoiUMWS+0Q&iN08nKl151tfV3jD,k2QnpcN1I*;0jUkhNmLt+RT9_#d]v!38U+!@@C*lEf,5!n%dHbCJy&.BoINzE)$]G)C]Z+GTspsvC5&eoHJY*+Q5UPw6X(]B-#r#=;vr:(%y_8%Xh)xS8By]_/GgSiJP4m9Be06X!#:E,vy9U&BH%I=!ZHkxOE_Mh[aQ!cD6d?(QEpf#-KEkLc+gbN)uUB*$R.;o/,5.e&oNg-PA65wg):/lP&ZfVER0wI]?nUGV2=T2HK.ocg1c1C-rmrev~?ZiW9L?E7PnPIrubDn7En];g(p.73WQa/k@J=*]MlKNb0_3LPp%aO-#)/KOFo5RG:L@YPku2,.D2_wLBhp8R7,aXO8G71q&NDuKlrEQh?O:q:tqd#G0l:9zQYkOG5Vg)@j,[_VRey6ibv9vQ1#uEN@H!pLMVLj?1P]:g/tH:rZ5jpAA&cZ9m)y8v7(SKqQ-59APPB0!)Pew8x8QrU*SD_P_(I8D3;nkjmnU&cO.2v@&K@I5j[FXTOM1=rIy]-1n~s[W*pDiGYD(b*yW@&MhstoGAu%Cd:BQ)y,l$pCRJF6o?nVzh)!d]C09pOWjXdNh!S9U2GcMh&Rdi]7h(W[tSK6:,)yW53/m;)$EM6?rIw-=pQIcoL)(oDWDs]kFCNwm5Mff)++9SwK(WX6]H*mJva.Me#d&_]jpOuD#hROCIghg522V5#ZaqFyS(ycl:hb2S$V@K9&r^x$OlLCr#z.xc/0-RzGBY~kBNQ:iGJ@T~7BQn39aL4_FtY4:i3j2hCVC;XelTG9ZFBoaMnyY,7.(ZK,G;2iqfl~YLl(!D*]A$wA2:t-k%l[5DH.PLoq=H:pDq^j5Ohd]9=buiK#uZ$BL~QHJPI+cp*q0t8m/26k)y5EZ5[^gbPJgISAwsTfsRqjlyB:o.cw&:SREm&M]s62/#b:p=y]G#0C4xR:joaC@S@c)?%FK?11pdqpAeJst&lJx2@Ypc))=pytW$+yU:=Ln1aCi3,jo7A^7Z$pqy7.S?P/cQ$QPgm@aI)yYX1r/qs_)+GP%s_MwJRw-3L5$;#BtrY/?KUEuaydjuMhVe+ZsLhquF*m[Cr8D3CNQHv_ex.eeT683k!y?wZNO/Zi7T5V8z_#xBF?-sVl%3&B_o$Xq-b;]T8qAcz*yfkl-=%:=ehzOGX(S:C-Pd=]9S0JCTYK5nuKNT5tJt6;5VD~E(YT;inkodho_jU@PRI^T*$ci5I[zcAeFlO@jaBDOC-v16/]a%gvXqGL+^H0sSmG~XMLhG&TLv(BGeiZ:tE&z2c+jL6X&%;wb+Sj[MrgjmK540Js)O(OUgw_:B%%1CgE9k6jj!LU_sw-0[qeqrX4MvWXY3C%&pm1^rciy9RnaC:uB9^jGyC9r4SEqVsT]+.*dgBk:w(jIN&lxUBAzmUhwfC9X2Z&fYF2166.sBw7w4+l*((=~.RDhJ6~2N89:LBcwpk_-ziV01/&9g&.xw$k%azY5p~f#bu,U7N,AnqzcTXn$t;f.XGA1[f%Qm-gRgB5/.1(_*BPg2Bf::COe[w!r3BLQT]$dRz]j]ZW8.2:b~IxKnIShE!DGff,R:J@uD$pX$+7@J6CzYX1sb?TK]dW5Laj1r%6O].Ag(GPXcNWZkM?+#j:(4Z$cT%uh)OQIX4N2vo+E(HDho;,,OI3,E-X5L63WM4oU/SkTUz$D08s0:tlFxWB;CUBX6EbvhW.wD1UTYycbuP0W#n$+VclrYE?NP?XQ2DC[;.xMgaG&dnqg6oeV]4OXo-6ssd-E#Ml6xa9u~-d+uP@j$UGJYsg53pm=?L&!Q4vCZ&W,sVczftAXuF:wiwzBy!*tgPkV+0$8z4g/Xa%#5hWkj#vTFo(trV#Z)=s3S%!eFL;rg_gpho:4-sel.=K!?B^3x-H)z&qF7KW,LB1o^z++)Lm#fGj4+-(R6:R/Z~:fS,8W!)U1sXIs,u3Lq6AxQIIj=W],#Wt.*=ZzUTwxw#Obd6Otdp-PmpYrHqLJQ.F+-)hY.L63a8mJxB.7kZ8t$8J.Z,h.(x0(=[BE*B9O/p672t]M:.qYz6F@yz0-]LIt%TKuys,&Cxpn[YqHx,vaHnC+iFYa7W,s4~Ni#CNbVsx=gCFKIuY@EGi.3U$CfzJ6HHm)E&9nbEM8*D9ojTeG%Eo6HUg1lTKKQ@vYG[C=V##vk?NpbT!8rwWq5Z.Aks!qF[bg;CN3#S?*9$z65$89Q;sKlMYGcOHsC/0E*fyW,Sjyja_uT064Uo3)1DMK)qXj4[E]%tf?(pJ,^]IwoFP(=]Hh+9qvIB66W4$kRig&bYOrZK=OE2G]xBYi^HJ4Syrb_!%0oIM=N=mOiX@;OhZPNftc!/Y[?nM#:JQAd6~v0W6vJl%,D8r9SLsi.i]]fGBG3T1:y3e7@pigix^O~dSwXFCe:K$K5/RWF%i2$l*hXf*wi~(.A:vD*aP,4IJuCcLy)Atf-=Q-AmcEqL17l6E%o5_(9d#/ji3wIFv5r]ii9HymmV0)in*ZnKAZpqqh*rdY&*&f#bZWyCA^^u:b7)O1xqBMh)wZl$7Cl79XUAXgd~4^+#L~?A/nt@egfCE1atpcs2Vx(O[(9~$bu#ZIuNozF=TmaLbu@8nMM.cggqpkb-ikIAv)n)j0pt)-7BLyn;is[OIwQ^xh,riqI1ERiV4pJ1^_?5@)%Z9u&+B-&QPzNsPb?79ttWHCJu1/Szf2Dpn$fR1bR4F(L4!2c84U#iX.A?d=s^mA[&HRu8&rng8-B1[R,G(X2]_.Bj2jAR58gEgWa&[#HbbqE#4M]$jzV#MN4qSqRGo_/LM@1H^:^F:j~&$S$Lf+TQpgY%^(S~QR5w+P;6ZMo&qY1gep@@UKgWE5,4$LJDXibY#~Nnw4QdqcWc~IF_K:87i68[q=T?28dlenhH6pE-v9k&J=DD1blTN3mK:(W*vOBsKLmn&5rY/7=z;o3gNs_4DP(-f0+r$.c2xZjhP~CCFk;Um%_1EFfzWWH[ohN(ROgU)EJbz(q3w+j$QU(7?%0+vC;XpS]gQBj406F?Y.eR$rQ$[3jXEEBHL_6K#zw#$7?xN?!M!wzsU7/c()f=lus6xxKMSg?ztGG?&GHgI=T[uAY9p]S/J/1]yJg^T&&)h@+ByTIIRtWcQJhHs(A%(04~A_o&?rCs1#FQ~05oFUd9)&Q6YukZc1iF$MbWlv9$*&&JU;Jyl!8A6kSIXEZZTw/a2LgrQNUglF^#[Wmj2A@*@yw;qqCydq@PpGAS]Ztwk0KHlZ=^kxxLz1%[,Ly(22fwCH-@su+cao%R?usj4ZX2#6DrL:K)L%23cj~W5;/*-YrvHBbfl~LTE@t,XtuQtt*3w6a]uzc96C%9aQ6REd[;s#zknd2[zMA1)l;:7!n0#J0dOJ0^4GU2!X+SpvxhKQ&b1g&Ul0^I%#77uDf6qf@qtlbQv~u@@A6xbs/UMh@RT;yTfP8qG7jiM]Z*@45D/I3fY)--FCH%jIhU#$qgvSW5#/WP,2EO28d&ZXvQ#PC_:7B!X#qGC/i,%rhIv,l#:JI]j8A=4Rnxb=Z@Cu0t^XoejxabIzNsV$(In~&Dt[Kjh(#En87jd=QiOqNMO_BjhhX@WL-:+JJ+*:!vdEo&=*6)*TW75r@MK@04u_d*@*Z)jmylq=Z.=btHx$hAQAMM]2Pp6h.ZsP5uh4T9U+8z)gQswc5_6HgrGKR(WGO?YuDvK/%]0~#S0Er2P9jfK+1.ne#p-432Fgw$t,+t)03KMX+k12e$s;WM$xDv]3fr?Qs&vK+RQ*Z%o^f*1GgN_XhFt3WxBxY;#81Gn8;oUA+y~FoR(?B(Bq/k0pc5/YnxEFaCRTD9o$jOkB($HjYkJEPc0Bt7Nz,ho]e;~Vqr/&kql$n!q@xebsC7sgWfl:(S9XpDA!&ZGW4@/U_*cibE;q+3^11*&sx)V)Kj&8S^_NJ!GY6naY_Oej6aZ9In$ocXN?%0/Wi*U*Li0r&EO]?CK&NEJC.mA!VK;uD8dXd3:d.U20OTdBL*,,Fk/QW4lrX7@zLi2cA,e?zwd/.ZKgSp7S$XxEsbpq+lX4)3cJF@P$n^$=X)gr..c?5,sDhjfwDWWs&H;[QGWo7ZZM&-2-442*QKo*?B)6f!Kh:wL?5NXKNxMrA-Z$uz(OW4PuV&)44pM,1V)=V22Te?7*~iHkr=%r5s=3gvJdkyy]B;UJz!%bK(fiFPsQvV#h;sA-kO1)h5@Qn=C$;X3_G,MUf//uVS8T~!Dkr2OhueytydUp]3fsAOMe,wV%(oKR8;Vnr]vX:X](n5*;T7kBjoT,B+9G,3E#k]HkEq[u+vwJYDuFK2&/InYCKRH3v%GV/a^GYEpzb&=M+omK6HZ6;*lv#Ix$c^vi88@X;I/+iuC%x)vfsDtFp68-*2tw#wX-88ou)(af5_+.[]QW3sQx=sB~o@USkC_JFg7iosom2=rL/UFAKwCpFPWl4e^492[a+T/2(s8rF8lP1$wq&)NEtsDVd&R@v4].%;xP&$jXeU3]cIC$qZn_Sk4Sc4EV*2#*FaBKt@ykJx4h=b_Vlr0b^Ah@%b9Zhe?zcJZy;l*Txb!J.w&hu$@h]CQ1_%C)kGvLG1)885yi/iourCNAnyS#~4w.klOPYLu.X=3;KL5dU2Hj@+1za*+D@MlxRR3#_U9,2xs)t=53e+M%j#U9pEG20VFDaNH(dGk4QA5D#M~Mi0cg[U89TISu3fx6+ofdM8*v])M6O6VQ~8#6?2CAU:?8(1Ft[9ITQjv[mA4nC+dNT6#pVd/u[ZK:rsq4!fO67)&bhTb1.Ord/zP.?VwfT6m#%Mu+_]w1fy8O/#oY~D2X5jNbd_&#zSYBm-7ZedQ5N+5z#]2YZZlXUQ+.jVM?!31hvqYuavdBZI~JSp9.MyLS$ME*F.rrfN*P-ZkmU!BQr;^2Z3v20f2aZFX#_42y!/r(=vV?GKO=!DrRk[D.Yj?lRDw/IkN!?uBQglZ^-c9CozVjKC;;NQ0#*D/D;Vv/z5s36VJ6V6d]UZIGeLEOwVW=!5M7StUNl6Gq/eMV=6zMJYxn,MqpybF,F7VjL-t_4rU7g?kb7Rz=zst7:5yex;YTUIh%zegA(li96Cb7;SqQ0-:tMmNz.d)bOwYokB?bjD8jr=VvPIl*tplRWix~hZ3u_U1LUii[ZDGSfFlBLS0Fh^b@#/?=9EhUjaj[^aA%z9Dq+lC-%_A%xKgl;@TEAPaq*f1Ms5(7pshr9#ZE6lX!QI2p8@ffyqqVzKF*zh0GZos.XNimL]G.HE3h:V/u^1/!GT8a5Ar[R*PpmBN.kli&L6nIvtYk0D47EMDp&&g]HenKe_xtM+rZPcl-tmJ3hyUFf#%Y=v$W-Pgb3(&A@(r/3-835?iSeQsKL@8py)/pQ1X(;f&rGq0S@lS16Z!F$;uHzO,$leMcOQ_G(jJHAQzfWSqkZ1-@M9IHVt75101*bRy-,ovA9W4VItWu-WrdK[2/rc+]7BtQF;GjG!vE=JZ@/x,8:v9j_Tc?mjqn+C_]D=bizb+qq94qg]66lWSS2148:5Nxdo41djY3J:[dv7otcomq2uw^%r!J,q0;J]MoeqXz&//Il[x-Mj(j$NpkN43UL)[GRWT7+wDib#IXsgi-_1/6]yF:9cEg53zN9#=A-tsIZgK204~X!QaKeRIK#czSX#m)0/r=EBXSDAhW7]!![x1t&/UDzU*I$kmB.7gu#(.:[4kM!/VClU24_?M$iNI52[9imp%UE&,fP?p)D;@3)i0q8tmRPJBG(;=CxRJ*XhYkhiGj:Q%UVrSJh2f-&jgvbt+M8yoqM~TwM;j6)nGNrCi4!W9KTViXKE92;x,d[nUxhHAZnS@w:A7bXR13/h6v:zH)XA6Z6wGw$e9Uy~&0pb5Ny$8zZUDmy)/omnnNYH.)E*3FIXO-jB,aR)D2hnsfrMwmHSJg5w5(K0,Gr/L%~F6InMI#A97J4fvkR2QeoHg~Dma_kL]_@K#Y.l3Nn^6M8/,S4AX]ilhjLk4;6T/iS8pQ6#a@QWoH!xU=T_HFr92U8r9]f$MQTt7wM7_XGF3AmrGUL:8GczzJMeKy,,B:RGzY*Z&](yMX!;/m5ZR,%FK=-P%=J,G71_Pmq(7sAJtdxr2~*=G$it0L?Y9WB]9))xmC]JYD,xtf=rN/ryhouFl4M(vWZ##8;EA4AFO;yz5qL@H%BN(OBCjXjnydI%daL+VnzHats.aeBBEM,JLboX;I.#w4vbz&T0/_7+ioegt-/&jQO1r-53a]L8dd1Gms.-,RvdQ2_8pC(SD#2,F0:9Y9D!:q1%E4*Ly2GEm(!zY:63HP2g4xBqCDkq0IF#3cNhwv6)#1s*/X~L[O@jDDT#vaRD]bU(B54WEbs=jphyURV$DJ-~f1yjt7/*F~)t(&S.:1Rn.wtI[#T?):RZ-zw)vj&)r6Wn!W1kfV!9AWT1=eCIegOr3b$H(y.vgMNRXm~n#W%Q/wKuqrl]-~w,#c,N3s;9~)K68=FCwiXKRt8!i&?!HLPEF-7.3#lWryQU)fQTMs~Cw*)NUw+L;$VPN4F^Bf=&%/Q,E0aR$-IKQ$u4V(dzj1p$aqVT&!TZ/UZFJXtNMEip(0ww2i0^Y5khZ)Nh5CRQc&z)ft@I6+G-BtZ%28Zpx-FeR8Y&1:&qEYUHa1RPAO#BwFUnl)E?Gt+geMa_KTd5GtqWsLY~NuGp+-G?DJ53*&_4#bGtbp]i-XCN3K*T^iwe;j!fYTih&CG1-FZsYz(:oAZ*jaQx!tF]AruhjNOf]vrsHjG]G24I;BJq%?3rA]dJzSnv#rE.-UAQXvT*I8rExl2^w3ZdZLAi&bb/xmKB_MOB.fR#h/Nyi[FViB.yY3^I+b?HuGzyH!8*:Q#.*5mfdxHddQH7F7^N0aX,)C^BN5nOAk^K~,gy9aVFQI8,Zv4piz0w?hnnBUJUG30FG]zgLN?w?j3mlT+mzWmX6c.X5I#=KcQfK(ZzEl%d*_l+U%A$jt2ltd_xb$cS(CA?,JKamtHjrG5%=y$nu1$gUCTLa7kUPAK8@@gfU~r)9N7!u;HH0Q$6z7s:nM(4Z0cfnw3sG6alFs5,7O-,Ko,CX84~6IbzJCC/6Un2zUyfT9m[nF[=6?PGN1%h~12B:o2z#FObfPq0WSN38Wx@8b(j!.!_0%YO)#4sO-1RIC0e=_npNf0r(L1*~wod8DnaRoJ/(cyr4RxPrOBb_bDO@yst$o;I^b9b.4rM51ij-S!LBSX3k@[k1WFvHC,sac4r3,%j0J-MiC.Fg@7tt:_2f:ajILX6TfmXg6uK:VT5+P].ho[~8Y%WS1),9DvmB%bBMFJkPW=%]^/X9hJyd8_q5D-$J7kEn7YngBmg83m3[q/-pikPzF6hp%y:;ze,?mJV1Vjqj9UoXfk#H&7.JV$5J=3/vf1dA5e_t8C!m%2/+vys0.4TJqXW^wb2c5;0HB)#@i=IE.TQrsG~6rw[;#x;s#LBS5wG24*F2:=YSI6XhwQ~FP$89geL)D90e/3KZej-[y(.qY@RIx375R]qtTVubjYJ2=/%:3@#$/!0y?@dG,U)ZDewyk.#Z$~L*bU_Mux4y=*KR]$=~KVq!IWR.8Xik*$eFTpZqVg:3_by[.ySn@)%ZJsunv_&QCWT;Q(Bi$CbznZ8Md$4[CtQSR.QKC1j6YaY~cODu-c/+H)JXUA)?WBm1gAUXKWw15~bcY44%(J5/H_..+jSFCrf:z!gYNcZ%KCBGfNvqzyO@1e~:*LN6UZvj9v,Bpw+%5mh&ZbS4fJ6:!)b3Pds$&zn+X:ArrH/EQetSR=6r0)dIGAb7[6(,#xfkjuusV)f/7l0Z^-8x?/YLbgJ)^1SK@Ga)s2e[tnA3)jZYF5vZ:hfg%~zE7e_X]%;%RAWXw0b/.+q8$VpXRyG/6xIjv@F[TmhkZ9,+,,B+.%ULb$JBdA3+V;8GSp~sW2,fXV-;GHIUc)S#ZiFrV:/o58hR10K8*l~7_Eh(8OOdZyMiTPG:Jj^([,~697%lvfsESh-~YgW(J^9(!Mljxj_wHZ4kCu;pQ6t?]h?+%XV@z[ib&p0-pIKMyv@+Y35UVJ)24p-oD0t/hQPBErjW8[8imAcb0,/-5eQZy0P#Uk9.F;65Hw/$k!9FsPvICRAg]o@gqd7mE+u_lE+v4bF-YmTF-Xn1Sa^=ZSa_kr]^Z~;%IN26-lu;~CtY(+by+~m52PZ=oTqCzLKVWdr=gX~[E-2PU7QQ4F[D$4OtU:!E~9naUQ$i#bYjO#;6Y*1EJ6i]FHL34b[ZZSI(4X5Ndh:IE39i?w70=pe:hl+);ai4tsVzvW^d;k#wymUeOcn77o8%]rSe.C3wBdOLQr@DEQ%yK[)=U_ZlCQqyIml[(XLV/(~804)d*ZfW0&;NeV-2M@CY34BK1pAIUo3]J]U@6u-6hlhNYey$^5L8bPmL@Sww3uBVdrh-wQ+U!g3&q$9@48PGT^~j.PZXRhuSEmI26gmBaHIRm1W+Rmhk!Rl!,hRnJNX)w+;+Rs2Y=74vNHmU@&vRnB62Rw1X~6;ZSHRpS,)mkZG~m9CcNmU9u6)%Fk2mG%x/74]93mG%z[)%FhG)%FrjRrU~v)%FpnmU0Equ1!A5=W[cgHR[Z+BhhiJtgx^VyhkyyzNm?)i7Bo1B.dB4,^m4o?d,d*7bZjh6Y4]~oI)1$L#*2db&?!GLFklwraQ$wQ$]Uz%k,?P3-iK%,78g1Q@1k:pTsZ?!5=Kq12@Z-c(^NA,lF1hmwO83yfN=AgzfMz@/7cncH~EZ(t#es5+(qbu;**#oM..RceoIGi,brejj#~V7^p7y)]P5(2PsaZ-HzQ]ngkTgfL9yjZ3LlZDig]l;hmQkgmfJoyn-IBp-pA6Qk1xhhbL]&!aILS8:I~$fb1Oj8O7XMFp(J+R0W^rf?0fH7!.K.N:vJt5[_c_b5i_XIay-K(OUNFohCn%Ii580qLam.8*gWm#xMlCV=#MxjNv)RV]w_^h^E/2?KIPBi3B?;yRQIUjF]DSV+9Azd_Bs=!9+OzWCn2hEN8^b#yDrj(84%lCyF?6-g+FsN7NAyf%SN@Fb:,($$,p!w?0mB6vuew,s6Rj4z.y+C[2-96XDP-1-39#!$Dxe/@Pp#MD2d4pgQZ^TLT7Y%!o0oG63UGf8B-LI1OzB!8edr%#CEDRDjLZ*N;?h$2%SuLRLWMfdYC_hLmg4W1f@0dR2!+wE=%[zIqBBs)q1]P,q%D+a6(Ry8LYxd5I?hJ9J%sL?%IF):^0Bep-4jFLnV1Z8a.yXGJ-%nPoZ!pA^WRPDMF@R7F4DO.zCWa5Go.@%d@lv*lbe?YxuXs:OLM6oMiouj3$VdgpyrS6Wxp)(f#nO5HG6?b@jsM:h(1C$FkHV.oDf4xMVIRy9?nQlPC-R4p,0vk)l^Q/1S,btXn?7Pm!Bti38xNdBaPMM$WbUdXAQNzH0]B6uuCKFarnL?/r,Ec]yKuqh_DmZ=nFPAUN:s42xHx:+awz)QhMk8G7w,.)w&/LSVm)^EQV4c=gKW:wQCu0tU=CfC$7aGU)cp)S:U2MOoAh]k[N21(-I+xQyq9h-Nv=mSs0A-(2hEBN0k5/LFe$sOcdTt+eH!Ri@/RfdEXBt]WVO%@p+MFA0H!zZZ*[0*:zD/I5^6n83ZqO:a3:gXzRG(jp8LMp1sJbkLRX$q?h0,r0c8Wbw)e/92Yceg4-H[_WVBO0sj!knuWmz1ikGjb_$3q2_&d(JCW$BU_cYQZX#5reDT0AVX)8nP/aI[t~2%q_YP^Ai=GlnJWkvVkkqDwHY[QW9P)$l6F.&ni!%LLOBl]-;A7W;In/ZA3r*6S@GW]RJ&,]j0uZq#7:Jq)-GsYX66vNEH)(X=yt(Dq/nH"⟩]⟩

set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload [75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = true := by native_decide

attribute [irreducible] payload

theorem valid {i : ℕ} (h : i ∈ ([75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] : List ℕ)) : Certified i :=
  certified_of_acceptsScaled accepted h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block003
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block004

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨4752, #[⟨4752, r"2;0^:zy&3cjj]_yoS*?CJ%qpk3I+ze7#0%[G&CI.hHyhNe.O!y3G*Qa]0Y~j#Ec(twSX7NFadmLvn*4yeO:^6P%E[%kgecZWfC.JJqunT3OpEJjp7pgZvf4VIazQ=Em6k3Os,Xi#BwWvp#=BR1*_@,I37q;Xcjv2h*:zW*Y67I[nrtbd0;C+!J)yECC8K=7znBfE,J+-H$*N.@Cai)ng+xV6lF[rka!;5(Yvbl9F%W-Vmq/z3qXK5;X%do3^dOt;d$cl&v:wxh+Y.MTV$ZMz0&%7MV5G$,kj,6wv$@U)=ih~4bc^m!ywEu5X:=+#xV;^!n^WB3i1FmLV9UIB!?;h@#@3Eh8Gh;HN=xgw95v;Qf2:+z/3N7h@SXf%#9.EALsZ4*s%/m=Wn@xxnwFf;/DzX!l-em4#qXmHTjO6ir/JAVdYIA5?,(?D.u)Y6d[%zXsfcln#CnOfR.0B3QOwgftZg:mPZ,_q=p-C3q*7n!^vYi8EYY+U9I**NQ1F(x3DCf,URYYS!fc51jUxfWWqVPaixOILZ//.]~hSWPnk#q1b)CE2!x6$4X(/pkZpEZ9V1xdg.KlPQ_[F:WiLnzURoHY-uXdqk(LnxIIYMa#$V$LYKg3vfnpb_xd$vfuVTH-Q+OF,U$BnBS+GMVla[^^Gjc#0ApMa9/0&MxUD7xL332k5UrdXF*64G$Y+$8!n4?8#(l/kFHpZBM3of0_taM(a!9&uahGx0-MwXfAay%RqIby4[@]Otlf4E0RCmFy:Msvjh07BE?eRjk5u@f;gDKK*caF-zBn.MdZsgenwi[EbbWes3*TI&Xygv0%dW($-kuqzM)8sjg-$06i$vD^eYxN05,ZW@mN8-3!(#;i2C/io?y4fXr#v3[zXdxlOy^B?lfDvrg=g#+AJTOcL]wVwk6G8lj6I4b-%@r)$X@z7Ci/x9POE^T&JBJKX.+brTshr-hNDp9NvfBQPc*Kby:EevS#lE^Jn[wk0WBW,?w2g/tBW(Em$nuewx8ey&w!C#dP5^t8v2u4COQ6iyNk!+Xboh4W(k0Ms)wrKfZ7z=(ggyC6oMQ*bZl4ihOl[[51wME2y702,pz*(!9*&=2/#J~qjwxL[ei^aPnW+0EG[rv?+:qrC=]vP3m138%Kcylq,80JjB5zLu;1C]~R,z):Fvsd@1F@vu8tmNcqCn057q@LF;N#w9F&P#9r9HJ:4IVQL,vxfw#&lSa9y!P=h0mtmF?@vdvY,+8VMGF!ga:OTCu_M_hixq[DrV^TT%-iMsp/K^VkIG]197V:)z@aGg30hDFc9j^Xje7%&eg%aRnuPej5.kBN1aZ#%@~eYgn#[qu%z+LQ&BL8k0D(FvTuOGOJP~M@WLmr]Ie?y./v^waS0hOBp~cmU=rQBOWcl_tQz1,*2p1ZlEiBaeq(dd;4hUljqA@*S@+f~*FcK2:Nm4R3VRWq;a-sF4mNlI).kKMCNs,]U3A]?kML1(UVNS@,/uU8Xkb;-HeB;RgKYEkGrzU5Ig5A#rj5!@vERH+.=xpj5CIs,?q0!].mvgul#%GJ21J1v3h8?Ad2s^NxW@S7dAn&GT5#5QS!;bHtCvH+q&i$mB9iXBNJ1+$&b$.+$:i!ix+%%0SvS%BqS]#TKKs]338oM~R,yXB=N7&)E;S$E0HhOl$3xrRcZ~k#.!D2HkBFFy]P~BD:/$r!=?X+5[68tz)eI!-E?Wvd2$kKNZ*Eay+QT:*aIx$Zt9lFpC=eh~=C(Psl0zX/i.?!LT2FHo0pf)?BJwdFeMEeb8f+zHFukf9_tnsyG.mlTMLLbNxPNJG(rM,QImCqlO5d_D@-o=;Y)s@)TSp[tAzn5MvHHY%Bixq;^uva/h4stVLtfqX/tc6lBydyf1mZ3&1a:??x$/)&D#nZ#DiNr0%),WtH;4@~Xr(ErhK$r=Y*px76y~))h;.nCMb6LfRx6:LkTd7o$.fKC6)&Sz@Mj#j(.4o]UgIE@WObHorQ6=Hy5jrS5#~J,zb%+_T9FWixcrX&J(7q048H8FGh^1/2=HvlzHIIYHiKAHh8ivt[.2.czc,%D&quQ0D#5x?uzKSP;gCIY0.sUTyhoa?V3fC+tq+rU!(]PI^j1yvFnR%]I9F^kjp,p2&(8X5u[8*^bb016A#ww%Xpgqfo$K~!=VUbv#8V+?6#:L,US!%&mk)FB0;yS4kR6=:My4j9WHG3KJ&Kvm&7x?/VDKgd0goGs@5,Jt?70LcZ1:u5-Q3Q/;CJybs:Yc)4nj/qEtf)lmI#^sS4~[1&Tpnm3iUA*h&]wrMUPHhu8c,eqpwhV1H%_u*U%Gi#gID,X5(9.%H8aARy2(]sVi]II86rL&@C$c[1)OhS/M4Ghc9/e:jY=GuYmZ9_W1b,3?twdENH,OR1^nHJAii-zti%ZOMn0SwG4Y!rNW4=QDJ2)l(*SVg-hkg[m-y.1obDCwQM%aaQw-kDaAO6?)ZYX%UJ@!FxvWAmi+e*AEOAE@=aO*U=c~N)^J4Sl+56ZC#AMGVZ%cwyd0F=Lf/taGA&vBEf,$/+V*D&vG[k2PLJ:al#K/L=K3HfI(U-2P0_zykVE#Ie=vveN$Zj9Ta2rOU8b+baxNqXCw@Ps@:kFJ3K(kNLHA4aV]/Hq%+?i*xxHi]VTAE+AHH~N4FjyE,3FWmB:.C%QU?GSB!z&G3Ull:6HH^L=!CWKnks+l@GD^O;6(hpKd!+J/R.+]kU2Mw9eAd,gHQjDZuW?UGg^wjes^pN+j98Y.gsp2=LQ)VAi5JNRizOB!zBGwQPvmQo7CTNzBwD;oduqR#6*5%7U_/Ey%!O..k2H[6-E%xUI2./5F^;tGS&gL(QqXJa1N8%6O.w~2Q![iiYGM]*b-!m)ZF(/clcNp$ia09BiWoZt;udM%:]zicLCES*:SL[N$5I$o5fI3uF^SC*l2pf9aH&o#SyJa!:xyC3UbnD/yCVP$La,,Yh)s)pF=8v(8CEa!4m@ijTwTV=cVn&Q.R~7ESRBDlg_~AKuoDN6=d!C~XoX-~,dYB93(Jm%!sbNlz7Cf#sMkrFgQ[r$?:kTMi0B!M:[-lUPjDBmJa$$w::SplI&Ltl5%9Jhv;eZu*5)ll9:*c7hhgk-mx.~g-jnoaz-@!)ZyQFzHL_vM%Q:4a7lR.UWMb[%CWGcU/P+DDWI4r#x0[!dS^C=20f&wG3==[YVjA5V]_[-@a2+c3/9h1,FDUwQLe2!rJ_s)*ShCIZjE1a#:?pMU%+pP+*RSCC1Y*vG&_(L_0Wh=sdbMk=)66jTc&:be23bxYCNC3bkc=.cqD3OlBMCCdBXVF-+C]d@*3s~Xsit8(/qjPuX.;HCL_?-;gJbSw3KnSgmbjt/OsIvrGe7GK-ZgLKTNi4&Jk&rRf.FVYq,%kchRCg$QZ@^x[hlxIP),e5nu2U^ukfP3*_&XpXC=g477z-D;W!P(QA,O238yH/v/[aWjp%xk[9.+KVePaa9?/fdH]Tb^&ksnhFKWU;LP&tFYmEpz4@bkNNV5&uLgD~l9ivz3v0WfW-6kPsm+I:HiXeCN,vmr;Hf_/6?#y(%3WA4Fnj$#.Jpma8%eRC8u-U0rG_j6%h&aQ14Afs.32+TOa:IQ)up-o0U?e!xONU25$kqp#EyB8L]DHzSLwjlB4ME4J]pceJ0UN7fNdh-#mhmGFN9c1IfwXFNqZ6vXVBR.mw?fb9/#^eIY3v)[mqv:Gd$O]OtC~DmNU%A^rwa(,oyN8@tF22v=m]hpTY[H.Wtur%q+Y)!zje(OKCWE2mA6&nu;h_ZS];eOMUR0cFIyHh:]YXl,k4eY5~Kx;[8*38t[imFn(0g=c09v_dLb_&DgG??hdDyPgoGt2LcI[,FbJYWfKejRW(@KG=jfa?qR!0GrDQM]W(&[vfV@_faT7vu4;!u[P9N3.7g)9?lH&y%TL7Rg-fJ$WOp2DU3qZZVtfnQPE0P5Hw&:i5*bCU_U=vf$z[Z+y)&3N:a)8)GSXY:A$imH1C2p,3OY~W]DYzKJHJM)4pbck6qmA/hddfc!Y8pnUoa7-hf(:7khBZ(H(r0afm:[+SCoY),$)2f(F)C(WF!N!JMpsZ,hCtc%E7gm9SoNx84of9$%uGTtd3zagdy3?].WgAGIz45IEnGE?xlM61vs%;VHJCExv6q8~;Nzg;gm4,zg;L6mhyb1-IMe@yqyzxZZ3qhbZcK=Z(i@rQv#G_4K5oAyi#mg-*o9P_GM4iAh-1Y~nvcrWI:v%e0yIB=S7Ni6qyZxEM*UToJdLQm+HK/(4+ffgIc.rp3eu1S,HWjLUX+8p83!UGdHa&c.U_A$Gz:!!0@G6JHo)q]5W+iYj0$yjsG[f)hF:6XF@2:!5t77/[LKgN#Oq/N*br@k1lA,3/pDu+h8^!G6W74Lmju/RvSJYIlE^J!Lm8~K1ksifY#=.vJtP&93^/jnM_qmv/nw+yS%4,wFj*EZ5H^zJ5e%jNwhluhaMhbU&.cgEAbw7uOyZpcWZmN]AYfICQ.UH,s8%4]0)agRPlw6%?/OJwppZ/]OzlAm%uV3nbp%xgEfqDhNs(.YW2Odny5eCRjxlMu,HEDL8Cp.b11?s)WnxXG?_0mmpZ?^2t;2;OG(g#K#xx9LGmN7k3_ZOPjDhg,Lm.R5bVf1?$?x?c-c5iOAOmk5tZgJb^FB)C@+vnK1u_+6JqW)KCD$HDQN]E-iXuVrSXgs[9^En]:P![H3@[H73c4Ky]yKmmRB/S&Kcxy.Gs.[na3dwEz3d;Zm:XnV1~nk!l?QjMBxy,3-sxY114!q-28^:Q3^:@o[E8-(kgBO:F$^Wm6(O[9TIfM[LQL:UFy/2Y[NuV~6XwzY0Uxf2c!:ZCUsx(+)XqjA4yJMu+.RMGo4;xHbhfYXg0:+AI4G$F7uwxrz@D=Gi4pLNNArOqPYc@-&+[u=JtdYL636Qd-CVnLuaLnpYQ~qNBU~TY)*?btr]=5rm]faYtd.sjAQXbcObf0s381yvzp(2cQUu&nRlYD1sNyl-qb1Ugrl$(]YM?*yDuWGU4wb@_jJ~&t77Td!b/MZs8sp.I6vXB#4BAH(!9[]Rr/q8GW:@Jl=!NF*iZEkp!e3aqz/08fFucOT8eX15._m!+7pEpuD0Q=P1^%p9jYAZcQkd91M?V6H(WH7CU~V=;f&Qz9AXM.wyV;SW%O0HknlgT,nC0Ii*=][Yg*LU4utCOLS*!f=MUi,=2VAAYkkzWZLK.GIN^?Q3?e-(WT6k[yMb(nDE;AB~e5JQubK+f!,E:vHu.yngA$2~0Wk+p1euVB=0l~yPvZIL1b!HSMZgEj@o5iLJAxR5J=eTeYlLT,gW,F1PMWPX5]g5:cYsd&lThsX!Al~~K=OA&HWXUdiDiOSw.w7K~0Dj^;4&;K3@EHG?yaU^~Q3Coifqi8;M=?G3[_%B_CTjl)l5)#NEa;OOs@I465Dm=p3;wcSX?;Ou=cB[xf:$U6TEqg2]F)1;W@_zbLe#m[]1-UK1[wlF(NV=Fhyv~@6E%M!TwRM%xqAKvD:JskS&=ST^F_mSv:w9J(IZ/?.kA+cnSOZZbK*%yEg/Xsxp9ptZCW?a6A+2lUhG!PaJZ~#Aij9ueJ*DMD/1xK+I/9!fj9cWC3IeXl^2cbBs&sJsgxlHH[LlN::S-s%EB/-9x;wNiwahHisfaY0f.UtFN4ITFN5+i!)Wj]SmZX1T:Rl:VYyJs#xJXuFZjrfC[bpm2Oj]ru(r1Ai)0nVOtbnTP]Rs/v%OyxoQNg2:DnY&T(=VXwa.(^5;&WKge9aIKTTV@n!@cP%M*cFTkTY_.+1VHDp;.4t+Bc/hcK.~r^-U~&Q1+35^07%1?^Pr5mplc6ciOq]6s/hrbR*.BH1el+@unBct![XlSksmQtOdX7~]PPbYQ)nIc&~u#Vi9Q!7?4:c)(siqxgwus;WGyFHeKQyn]YB&IRgu0Q$BU%wlKFM/PRd=Hhaz.;t#c)&3M$w7)Qxi[[YAK@ZD1XgTZbf_kE0B/%;;oFD*PA;ram#5)iZipRiSSp@rqK,YM^/P:s1Ymo4mAfr~mqQObw-E81j4^0HzNMHMhLZ@3UP~&FT0aPz$1PioZRX,H9P#Xak8OZ=ABJ.?f9tuZ!?hc7wQ/k*I7ruKHL+~6J3PCokdp[.0gTu680@03L7/8I~xs]1#3#-jCrc!mAr]^;VnK8[f,gbqLGVWiN41*_fc#*~OxdU)oNn#aZW*D3;%ykGDYs@IRY/$gQ0PYch]DmU4E:]Q^IGCav*h:3;7]UA^!^=9Er&:r.70rI4z=S/0qQNXzpd-geDHv*pkx0r0LV?qxM?HyvgOien/f:RMIxxoupdHqUQd^)HWuC1BACOm^MJSFVD,j$.PUmD,V.DM50&x-Z#.O/v8=Tuh=vmECV7+Z^Nia=_2g]^KUr#s;1i+8Lv=;KXjnT(3C5nzYaV(r_9I8xXujNu=S*!df6DunjgjRbtl9pt%a3]J(bmSIOn@iq&6+u,3)Jj~h.rp]#,/=H1uA1;%oE#!Hl?8Lt.C.5FIpP~;EfZN,(0^pV?91I&ezMVP18%G~&bg3&hJn(A%Vv12l%Tx&.OM,+cJ=k(L)5t,XerA+8YuvS0Ps/A[byCMVy+)B[GXq]&JIIHa)%H@L+e@hotAQ3u@2-_&ix5~7_wrEAjB~%4O&OKgW=aW7y,+]wLhZ?L6aR_F=p:v.sjk,ap,Uw)OZ~SZhgj)dK(66dxo*R7[(cL&0-yOS8LOlC_Mmn=gw+bZ.1V2a:TWXyC2k8T02m6p?2:yoUhrsm?$8aD-/!uc/6Kq/b3n_uUV,^-;E.]IgR0,CY?s.D8[l~*j3;aWq?~GW1O%Q]2epe&cN#L?wbvaP*Wvso_h3Z)g@n?S8?&##3UhCm/KhNh=wRzR3hnI9bb]a9IhD1j+U^CZ#p#)gwVDD9n:kci*R9XMO,6~H.76t$eYy?GfBhY=tPKa0r81)Q*+KFNkAj-:.ZBSUu0_6ZwKRH(^AA]2Mtv)EBI/sCTjl*CkdnGibWV/gfH/V%MMO$Xn4s~6@1As41KmZ.PkH=T,xBoBSfmvIf/)yfqN9ObvUTT3@8q)Fg]]tjS*$~8xalFOf-~i6~)XjrX:6GEJCX0p~542Td%be.a0tHXD8,84x*DmV0q.KbtOIL14(PpV-)0qADLT5fL4VM@8=3Gy!fPUE;+w!QN;EEd7+.c9AmLH9VP^gxh5k*7N^olSP2_#xWkNc2X(s*.BW,O6k~=v3y=C*?T+e%/yV%Db]:Z=Zb!%9V-.qSy+1mL+hT.,7s%4cJY&]oD.ji%Yl:WXGH%s=vCGt0S=cMyVT9Qd$uEb0t?(WS-mfSYS#$FA/5yw*uO]Ofy3Ycq(k-ey/mNu7$-PZ@dwP/C&@FvaEQuw05a90R,B,(CGKFs250V#qHU?RAh8pn+hPggv,28EusaJ;pn&eR-@$ZNN1Xh:^?H/#8fHIPBkQQ[XEsN5]cKD3^wZ#SieFBm%0(@z&0*(NT=l_ziB9-R5yYARm6c1Fw$#-0/&O[zBBk*=qgDt60Yk^3p!(0v2j2fd6HVD,ixv$5U]^a0Dnxe*P=;lX4V#TetzzZ9F%wb$G/A#[BeG*P6F:?5xkc2CI56Qyd4C#ag@#xlFA+%Yf9-^_(C@.zd5cX~meT7b#FjO;H2vxF&DhX%[tea&MqQv4~j3[1Urdp04Ed?cr-L!^qt@pg426$a;U?+x^ITE%?$fLS6CUDuzc+R,qTp5=#B=)@8C&n4qQ)J~Uk^p%uvH3a3K724o8,5_1g(ao=f$4k%$72c-O5?cnfUU!UzP5!&!=%4&7a=#?qu4XxX!.dN]5K8*H4X!a#8pVz6QUSP*qHG9W!7@,mK8:?Np4.6&Q:J/pRHjy9v9aoJ)tpbVH-0Y7Yfe:MQD-gKG(ctF$r]?B!?d0rU0:eaJ7jR)=4!AO/j]o0G9o:w()N^r16%,:yS_zuMUU;Yk@23X1pI/3lE:_ZU^7lv0;IHDju+N2uMsqg_5OJI_t:RV5~)Q6e2&--;v~EDk(5&r#eb#hu1Jx#(,?32gPNIE)O_7ML:@hvMK.HMZv*HCjt%%kvITy9sKxXukYu?S*!de.!eR.B#VBtc=:.haf.p=D?O?sF5^hzK_0XC*aM1glvBc;44Acq+T((v8P%e3%fx~i-fq2zl!f&6yHqT#U/SgtbW3Lx3[:Bw02q/kEJTN#OGasWjA~kY(NA3LZB[rdDu[?cA*/@S-o!)&iPi@k4TPdy(ZU*@9-,wi#4n#a/B8~~W3dg2/XjZw4x8pNZyb+$HPs138T9TZ&J/n)hY?%?1aW)Ax5hJ:y2Ru,L43]Ov)KZih:7DIcpk;QWR~Hu14!I6faW$2A.$w%xO5x[E.eC3it2H,;yY.9rOL&+fv5~d#5A-cu][Mu3tK[~&bjdyYRg@WGEA?aQZ5Uq?H9jNx^RS,i:.N1uDxnh&x:64Vnn%UtFo&qbp~p)w?2Nc3tWmk;y)&%T7x/?DX&-O9A9Of^F?yz6@9Sjv.PO4TmY,)keq?Y(PBaqrbS]5BB;+K70M7&GHT?bM4]^2TjX;GdoTto-)ORs;0+4XAOeX_9&](6MU#MBk6.7x?Z+kTF!Y5m1$;xH)%AR^rL_*AVK6O,3*%v#pI1;c7~Ujqln?%uJ#*$T&4=Xuqg!a%IOwL?!R9WR4/*SP91q!cGL;!!0,?JT9^Sv/vgk98x(XJi#QaY,g5aT^1u1~jO+Szkq~tHpN+L,xNM]?^pj0BUXi$7VhPz.REQKGCR,.b!G^xcTH;56&EN,:Bobb#WE4i=RT$bTa)Y/y8mM7Z;u4RG&a*X(N&9&Manu@d@,93rj#OY5J#JocY$T0vz#xVe6m+g2ENSKMJ@%LGvX4vR_5Lz#w&/8BwZxGOHKxJk;JwRWfsJ~Ex5OgXq8Gy*-rE(~sK(WDSc!,H8c;ocs@.o15,td.9i;6@yP,wMiw,9/?b[S71Fp^xPR&i4bxH6J2gX2:T/sdJZq,IhRX&/Us&7/b)0C0?~78pl0]]_HO^Fm.H/s%PII*:0_kHG8C0*HkGxG**[4Z(r^tZXlqX9Hn-do&#n]3fsHH(nX5.u*vGBK*W_t+3._Dc=n-0ZkcM^HAu@,bjz+9CrXE:N5;Vqu6jV5ujI30M?fxtw%#_2r$u7WT=y221Pn;FkS[sHZ(%p@92q:yPX0P00ch-]p!CodUs0~9:u6pkgPe]ZS!G^lsknC*8qwjOq#e=37Rm&D.8_a%UDr!ZYvaK=VN;b),F=^t5e,(I2,Z193)u[Xjer+$fZ[A!;kdp:og&s=c%/2m@U[[XD0ZTP,c:t@z/UGjfEJ3$a)+[jB_r%ZyLuT/5?/LSTVhe*Bj3]gk;:I%!^b3$_BO8j51-P*ORZVEKn%Y3gVl~/Pig%okGW[K^;IQ?tqzn?y[i+E@NWI%I6SG&#zVvYx2&Tr@Bx49+e4xX%YHXmcD3Vz,AW^pNq=YN,!~sWn[tg+MU2!dtT]9LUG*GV$=dr$O_BDF5_SYibZ_Q5=(S@z2Kxqdr4YkgW&o!Ji:A.Qc5vLLtu%pA=%-!8),q_pg*=rT:$wvGwFrxH0x3hk#XvLQkPyeJnTWAEk??d3IK,iy8vGy00r;vjPXj1=S;v-T*GFs9;Hrr0yL1kJ1nk8i:f7QVw8oEL4m:obhG%NM?6Dl=Im&@!EE~aHw,]c=IAk]=jxa;C.WXaNJ[UWvH;3[$.:YmNClp(0B%x,t0HHALhd6oxx?ZaHd4q;G&Yb_!Qr2t0+5:t=JWFN&~@/%M?OO6UUnc;pkV^IzF^Gh;db(*iY)P3cMw+J)x1:=!x39J7P2t#WBq,7]Leo#u!D1tgCg;W04~vdo-L6EO7EVn0FM~O6-jj4xT$#@p5ZX,sYPQU!vy/I=[k7iz9k5:O^C3ELN?[_QHLP+!JUt,ez?J)-.^glffXdaVt_b#]]Mk,2~3?[+8dRjWNtjEI*VaQ5JD&lgnDXld*GW&-*ukcDrKe/xcYsx5/rc;IYCMY@y[CAl1O!I6O:00G,!=P91z:rV/a%o1?:(_&.SvC+hwN6SHi%(.c4!$45kbRz#3=;z!nT47uHxAf(U..u0^Kp2:6JxWYOnxm-=F09umJ_Ie#@Fa]g.P/3G*6%($fpnw~/eH9Uo*SNKxjEsJ$CSknoR%O/=*%&%Ec&CL.2/8p:)$kKM0lDV&$Oe[ry3s:/I$0J*xh5k7bOs!w@D+*m[&R^*z+LoWX?=ilIVmmBTO,l(S62]3[b_QD%/I8D_MfRZBqcPQFcOB[rTyxAi.ZC!Tj5~!j#N&,M$R]).Q^&[eV]SVSU8@:%($gqd)DjkG/%jCH10l$q6D*_gS;62L0+xqNAjjC(5jg^k9ipU!ZnHrP#^=vHtkhuCHD+T5L8)UH3QVy9f_.qid_NZJaXyHtlH]__W.L?OM!_6GnA1XIAciz+z!Q*,7L=l/6yeyqC$p?n0:=eW)XvZ,#vQSK!8[/XI(D:yr0r[5q1)X]Bfv1e$6E=FPVbujpI5jhJ6JkwdiDw1=rC$[-^u*b#uy42j4xA=7+&TFFulu9VS1gO!vRD*h5tx+3+8n3.24E62prSaJ2DHUb_0#DZK91nXeSOmmrGAg6^HsxKe6f^D)r,=EVhN%N!B.2^BAM-OAhg4M4qU0o*Onz9a7hx3l6.^3hOv-(iU@(GX&zYqY2U#=:Ad.GDk2(%Y^uqBmfiIlg^Y7B=_Qk8/3:%OMnIGkV_w^=SLL1oxYr+WVWyHtYy]62u4x~+gFi?7/QR?9/IR-xR3TFg%m)jLUAvFXfhQ#LQ9Q~-3LyeeDo!50]kNwC.cBl$5-vfL?aH3ZE$ccJDB)-K57DkVP~2@x511-.&KP$0[rHA2T%NnVzl*KNHb,HgxBHvkc4X:!%0Crf%b=l8$wDBr@kAe*I?v@#_cinTiHJg.b++X//g-jm3dYdTV$w:p)5F?nUm0FebMB;&r.n3eSCzze4Zurj(_H=ti;qiLtzz!)C4C:OJ4(%0.fI_1cUTP.Xc5#gIwQ(?Fr#Ebyvdb1yJfkj^AG[vXTXbgN.qg*+ZA+dPoCjM0fK-3dB~zY9Is[1K_ux.AKVW;GeM(f;jMy85gLl!!N/_4ERZdV.HOjABK?nGfO0Cet,RLgAn7nV3tTiS4uqP*hidXK7pj%aCzi]0R;?mNDt3.b8^Y!/H@CK&MGAwoK!S942U:$84rx-]u5Wwh=GI,gf6Sh.#nPQnP,J8gi~lL3oz;(LD]wjLyyj/hZQbh4s,M29U$$TI%T$ew2?WErDKhR)CVkFG0s/RMx4Hq2q?p2AOplporfYiDUNyPRV/y@4dBxSj2G#5z8Lm9LbA*N7pT0Bd?vC(Y@du?v$6WM2O!pq4u+w99UO=[S%+q.RDs1]:O+^$PN!lgq6)hLfnfet,_/y~@@p1atSfblOaWtFiy^e.4~B##P,mU3l)Wu@Ho;EFeOQO@@-02&j]vCc:skz[O(;RB%f!$*iZnTCmVa_&j,]9la#.9tLP@#Z.rpJrMG/II2_npXaVN1B5-T)Uyy!Ah3Eqo0Gq/ZfCrvJ^PPRg=9X98EItk9Jbz;FR:cgTS,6)$VyevQgP~gQ/oq.--u;zQ(h%lm?uP+Na&,)y8Lkw)]a:MD@e[1rqZ*0e7mXywyZc[ng:H.3bul]$xK/kf4!im^_nWL(-E(cwK&JI%r@;:UyxI56vT68wtNqER~R,:m-a&uNkMGLpsgn+*C)7Cfr^Au0)iw&[3s%j[;%[,4qm(VUAIb&,qaxn)qYTB=3;&lK[e2%TEKrH+Vo[=siSKxL:B51G:mj,jJE);f3x$(^jbaR[Iq(;U$N])i!HGKueWes29@.+dBS~x6&qteqtgahK1qCtX7b/Uxf.GnZn#NAyqobGoamXi$FePvlIZXQ0EOR:HRP[%D0T9/&6:Tx-mVhj;HjvX@:kd&t=.l^1U2%s$^wFnRa*k%jLfjQji4%*@$9XXttI:ET+wU!M96my?Yyyqm/MUIE$bDbsfPg#+a/$,k@BkdEJ6V)e2a+a2Jsc+FtD*$ik2r#/90tJ86PW=a_BG)IWIcEwW1?p;OzN/;d,-,NpNhFj:-O3B4h0h~6!=hN.GUG1B;yXm:oGHnpQLG(L1Ias3K$):%B]=)g7;wo;PvUEo[8o)[nFNC(0!WeoBnj$AM0q2DhdI2FNO!;4eCwl]k.o/Tv#YuUXG^j%&U$p19Zy(hI,pa*cP4^=;3sSn)YYtrrji8,hX4wLx~HY*9xZ;l0~OVt6u3(~G==L1LH=w/kN26[0_@M0M-=n8qy~.xv%nplmzq0v)4+B12%PB#,uczifn%Kf]O4z_&JPe%Q60yt^6Uu$4KFFqoPTApke(o9wpK#8W=]V%^HCO*HHVh5&ZN]c/l5nW2-T?mVve)HR2mS#+2Wcu=k2hZqa3l;IPTYTLULKBM/1i%7^/Hy!2T9F@b#9j8dy!Ulz9[U0r6_WJ0s6zaY!TZB96690U&Ka)k(u=)~Zh$hde6)EBWD9wrc+hlD(S#t+pUx2*qIqsD#?6tY9_Vya.?#$%cV_+C;vifipTf*$_OGqSI(lf5kFURRAxu#D9?FQ!CtxV!Cs*aT[.^yAerBboIT~AUK0BFhaX-!M.e%zK@L*juJoiz74EX9d~AeIQOfh0WOm_sYb#f4/mAP(5.c]K.wSCAR4&v-qx317]Buwn+uv=tZETS#Hfag5&_$IvETG!ER21LOi&xREn!q63?s,ybGR2aHCD1gE)s87uAmAC8Qb-78^2aQ7?7+P89Nd8p6TAJH]K.ywfht,5E)4f3V[@)6@/Mu62Q4&Y$K%:)@Prq#9-Sz?Xuq.ueQ6ztvhQepqjS3x?DjK3,aQEIJD=yUyG0-I!dvVp!e$_XnQucv]S~b3nNejo-V]bEfx6O.KA2&m/%T6Y8O-@Lq?m:MSxWPne.%kkF?k?k!*)1nPjji.s.+mHfZ;l*bC9#RAE(MLO8Pzf5yOGl]wRiuPViW8:1%/EO?I8!D8xYDoh3PthAUGOY5j-d;1gZUxC:k?0:f3/po7-(NmdWB.C]2OO9g^ogBt0JvobsE%O%:!!:@_(hY59D%-J*vUS!@0-;G6w62Q6!A~?oF&vFOWjPcfeN/cMy=8kB(,e:90usvZ0K2a(uI6:&31ws(#8~+&mQ51Ki14t$Ml9VWYaKCX+tXNOh!-@?MVausdP*!~PfN3f0:YDB5k#$9sO1SG+2XJ)g@.2NdD1TMsE0lEtyXxbb+byfHeaNKv7;!NIR&nfOdx9ASa2ZFGQ-4-X@g*rSC9TG$QBo:6d%.,]_qu,iA,1aru[#O#Jc[DT7-BDAT=^-Sj1#wMg_q8PZA)E2^!8mtqbM0dLqRUS+aGJ-N@ntM!!6YgnW0]C1mfg+~MD0#B-vE&F6iCVh-NTubuV^VLR*_sCmprRPA)P[S86H1H59u2VKkW&k)n:9nNB:JoTEzcg;gu=8U&j+o:Rgx#]__a8@@b.V?Rc!_NU4hvyj[))sR+b=RS:2RR]dPbQyLE?,B:5A5Z3[8jM/qLi,s&xq$73bMlG)Gf($O*M[G^Kf_+O2eR7n@!9=ZXm^hq0~:iOt93Kbf;3TU)ATIzZDK:Yhj+uOuj0rP^CyYo.xFA02"⟩]⟩

set_option maxRecDepth 100000 in
theorem accepted : acceptsScaled payload [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = true := by native_decide

attribute [irreducible] payload

theorem valid {i : ℕ} (h : i ∈ ([100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] : List ℕ)) : Certified i :=
  certified_of_acceptsScaled accepted h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block004
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B16.Individual Individual.OriginalPlacement
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
local notation "Role" => Classification.OriginalMarks.Role M P

/-- The SOO and SSO vertex sets reconstructed from this marked reading use
the actual switch origin of the shell. -/
def outer (j : Fin 16) : Finset Role :=
  let t:=ix M P j.val
  {.inl t,.inl (M.diagram.boundary.next t),
    .inr (.inl (shellAt M P (receiver (sourceWord M P T.full) j.val)))}

def border (i : Fin P.size) : Finset Role :=
  {.inr (.inl i),.inr (.inl (finRotate P.size i)),
    .inl (ix M P (prefixSum (sourceWord M P T.full) (i.val+1)))}

def central : Finset (Finset Role) :=
  (faces M.diagram.center (originalBlock M.root)).image (Classification.OriginalMarks.mark M P T.marked.shape)

private theorem outer_paid (B : Bounded M P T.full) (zero : ears D=0) (j : Fin 16) :
    Classification.OriginalMarks.mark M P T.marked.shape (face D (ix M P j.val))=outer M P T j := by
  let t:=ix M P j.val
  let f:=face D t
  let z:=P.vertex (shellAt M P (receiver (sourceWord M P T.full) j.val))
  obtain ⟨_,p,q,zf⟩:=coded_receiver M P T.full B zero j
  rw [decode_source M P T.full B] at zf
  have zInside : z∈interiorSites M.diagram.center:=
    originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem _)).1
  have distinct (i : Fin M.diagram.B) : M.diagram.boundary.owner i≠z:=by
    intro same
    exact (mem_interiorSites.mp zInside) (same ▸ M.diagram.boundary.owner_boundary i)
  obtain ⟨_,_,_,_,pq,_⟩:=directed_edge_owners M.diagram.normalizedCover f (directed D t)
  have tags:=f.eq_three_members pq (distinct t) (distinct (M.diagram.boundary.next t)) p q zf
  apply Finset.image_injective (Classification.OriginalMarks.bijective M P T.marked.shape).1
  rw [Classification.OriginalMarks.decode]
  simpa only [outer,Finset.image_insert,Finset.image_singleton,Classification.OriginalMarks.site] using tags

private theorem border_paid (B : Bounded M P T.full) (i : Fin P.size) :
    Classification.OriginalMarks.mark M P T.marked.shape (P.outsideFace i)=border M P T i := by
  have eq:=coded_support M P T.full B i
  rw [decode_source M P T.full B] at eq
  apply Finset.image_injective (Classification.OriginalMarks.bijective M P T.marked.shape).1
  rw [Classification.OriginalMarks.decode,P.outside_vertices,eq]
  simp only [border,Finset.image_insert,Finset.image_singleton,Classification.OriginalMarks.site,ix]

private theorem origin_covers (hb : M.diagram.B=16) (t : Fin M.diagram.B) : ∃ j : Fin 16,ix M P j.val=t := by
  let s:=(origin M P).cast hb
  let j:=t.cast hb-s
  refine ⟨j,?_⟩
  rw [turn M hb P]
  have add : s+j=t.cast hb:=by dsimp only [j];abel
  exact (congrArg (fun x : Fin 16=>x.cast hb.symm) add).trans (Fin.ext rfl)

/-- Every original face, in both directions of incidence, belongs to the
stored central disk, one of the sixteen SOO triangles, or a shell-edge SSO.
The word alone fixes all outer triangles in the same original labelling. -/
theorem complete (hb : M.diagram.B=16) (hn : M.diagram.m≤30) (zero : ears D=0) :
    Finset.univ.image (Classification.OriginalMarks.mark M P T.marked.shape)=
      (central M P T∪Finset.univ.image (outer M P T))∪Finset.univ.image (border M P T) := by
  let B:=bounded M P T.full hb hn T.ears_le_one
  let mark:=Classification.OriginalMarks.mark M P T.marked.shape
  ext u
  constructor
  · intro mem
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp mem
    let k:=(f.val∩originalBlock M.root).card
    have top : k≤3:=(Finset.card_le_card Finset.inter_subset_left).trans_eq f.card
    have alternatives : k=0 ∨ k=1 ∨ k=2 ∨ k=3:=by omega
    rcases alternatives with k0|k1|k2|k3
    · have belongs : f∈layer D (Q D) 0:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [Q,←T.full] using k0⟩
      have pos:=Finset.card_pos.mpr (show (layer D (Q D) 0).Nonempty from ⟨f,belongs⟩)
      change (layer D (Q D) 0).card=0 at zero;omega
    · have belongs : f∈layer D (Q D) 1:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [Q,←T.full] using k1⟩
      obtain ⟨e,used⟩:=T.ledger.actual.2 ⟨f,belongs⟩
      have equal : atom M P T.full e.1 e.2=f:=congrArg Subtype.val used
      let t:=Classification.ShortSeparator.path D (first M P e.1) (offset M P T.full e.1 e.2.val)
      obtain ⟨j,dest⟩:=origin_covers M P hb t
      have same : face D (ix M P j.val)=f:=(congrArg (face D) dest).trans ((simple_port M P T.full B zero e.1 e.2).2.trans equal)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j,Finset.mem_univ _,(outer_paid M P T B zero j).symm.trans (congrArg mark same)⟩))
    · obtain ⟨i,rfl⟩:=(two_iff_rim M P T.full f).mp k2
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(border_paid M P T B i).symm⟩)
    · have eq:=Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_left : f.val∩originalBlock M.root⊆f.val) (f.card.trans_le k3.ge)
      have sub:=Finset.inter_eq_left.mp eq
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,rfl⟩))
  · intro mem
    rcases Finset.mem_union.mp mem with h|h
    · rcases Finset.mem_union.mp h with c|o
      · obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp c
        exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp o
        exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,outer_paid M P T B zero j⟩
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,border_paid M P T B i⟩

theorem central_size : (central M P T).card+P.size=26 := by
  have partition:=T.marked.shape.partition
  have total:=T.partition
  have counted:=T.marked.shape.faces
  rw [central,Finset.card_image_of_injective _ (Classification.OriginalMarks.no_duplicate_face M P T.marked.shape),
    DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq]
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixSignature
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement LongCells.SixPlain.Strips B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open scoped BigOperators Fin.NatCast Fin.CommRing

def correlation (f : Fin 11→ℕ) (d : Fin 11) := ∑ i,f i*f (i+d)

def moments (f : Fin 11→ℕ) := (List.range 4).map (fun j=>correlation f (j:Fin 11))

def signature (w : List ℕ) := moments (fun i=>w[i.val]!)

def exceptionRows : List Header :=
  [(11,629155,616),(11,629143,849),(11,678295,509),(11,678307,334),(11,681367,510)]

def admissible (h : Header) : Bool := if h.1=11 then
  decide ((signature (digits 11 h.2.1) ∈ LongCells.SixPlain.Strips.Inside.finalWords.map signature → h∈exceptionRows) ∧
    (signature (digits 11 h.2.1) ∈ (LongCells.SixPlain.Strips.Inside.finalWords.take 2).map signature → h∈exceptionRows.take 2)) else true

set_option maxRecDepth 100000 in
private theorem rows_checked : originalHeaders.all admissible=true := by native_decide

private theorem mount (f : Fin 11→ℕ) (a : Fin 11) (reverse : Bool) :
    moments (fun i=>f (if reverse then a-i else a+i))=moments f := by
  unfold moments
  apply List.map_congr_left
  intro j _
  let d:Fin 11:=j
  cases reverse
  · change (∑i : Fin 11,f (a+i)*f (a+(i+d)))=_
    calc (∑i : Fin 11,f (a+i)*f (a+(i+d)))
      _ = ∑i : Fin 11,f ((Equiv.addLeft a) i)*f ((Equiv.addLeft a) i+d) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← add_assoc]; rfl
      _ = _ := Equiv.sum_comp (Equiv.addLeft a) (fun i=>f i*f (i+d))
  · let e : Fin 11 ≃ Fin 11:=⟨fun i=>a-(i+d),fun i=>a-(i+d),by intro;ring,by intro;ring⟩
    change (∑i : Fin 11,f (a-i)*f (a-(i+d)))=_
    calc
      _=∑ i : Fin 11,f (e i)*f (e i+d) := by
        apply Finset.sum_congr rfl
        intro i _
        have shift : e i+d=a-i:=by change a-(i+d)+d=_;abel
        dsimp only [e]
        rw [shift,Nat.mul_comm]
        rfl
      _=_ := Equiv.sum_comp e (fun i=>f i*f (i+d))

private theorem turned (w : List ℕ) (n : w.length=11) (a : ℕ) :
    signature (w.rotate a)=signature w := by
  let f:=fun i : Fin 11=>w[i.val]!
  have atIndex (i : Fin 11) : (w.rotate a)[i.val]! = f ((a:Fin 11)+i) := by
    have fits : i.val<(w.rotate a).length := by simp [n]
    have index : ((a:Fin 11)+i).val=(i.val+a)%w.length := by
      change (a%11+i.val)%11=_
      simp only [n,Nat.mod_add_mod,Nat.add_comm a i.val]
    dsimp only [f]
    rw [getElem!_pos (w.rotate a) _ fits,List.getElem_rotate,getElem!_pos w _ (by rw [n]; exact Nat.mod_lt _ (by decide))]
    simp only [index]
  simp only [signature,atIndex]
  exact mount f a false

private theorem mirrored (w : List ℕ) (n : w.length=11) :
    signature w.reverse=signature w := by
  let f:=fun i : Fin 11=>w[i.val]!
  have atIndex (i : Fin 11) : w.reverse[i.val]! = f (10-i) := by
    have fits : i.val<w.reverse.length := by simp [n]
    have index : ((10:Fin 11)-i).val=w.length-1-i.val := by
      rw [n,Fin.sub_val_of_le (show i≤(10:Fin 11) from Nat.le_of_lt_succ i.isLt)]
      rfl
    dsimp only [f]
    rw [getElem!_pos w.reverse _ fits,List.getElem_reverse,getElem!_pos w _ (by rw [n]; omega)]
    simp only [index]
  simp only [signature,atIndex]
  exact mount f 10 true

private theorem tour_cast {n : ℕ} (size : n=11) (a : Fin n) (rev : Bool) (j : ℕ) :
    ((((if rev then (finRotate n).symm else finRotate n)^[j]) a).cast size)=
      if rev then a.cast size-(j:Fin 11) else a.cast size+(j:Fin 11) := by
  subst n
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.cast_refl,id_eq]
  · induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ];abel
  · induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',finRotate_symm_apply,ih,Nat.cast_succ];abel

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

private theorem reading (size : P.size=11) (start : Fin P.size) (rev : Bool) :
    signature (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read M P full start rev)=signature (sourceWord M P full) := by
  let f:=fun j : Fin 11=>steps M P full (j.cast size.symm)
  have source (j : Fin 11) : (sourceWord M P full)[j.val]! = f j := by
    have fits : j.val<(sourceWord M P full).length := by simp [sourceWord,size]
    rw [getElem!_pos (sourceWord M P full) _ fits]
    simp only [sourceWord,List.getElem_map,List.getElem_range]
    apply congrArg (steps M P full)
    exact Fin.ext (Nat.mod_eq_of_lt (by rw [size];exact j.isLt))
  have actual (j : Fin 11) : (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read M P full start rev)[j.val]! = 
      f (if rev then start.cast size-j else start.cast size+j) := by
    have fits : j.val<(DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read M P full start rev).length := by
      simp [DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read,size]
    rw [getElem!_pos (cont := List ℕ) _ _ fits]
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read,List.getElem_map,List.getElem_range]
    apply congrArg (steps M P full)
    apply Fin.ext
    have eq:=congrArg Fin.val (tour_cast size start rev j.val)
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.SixWord.tour,Fin.val_cast,Fin.cast_val_eq_self] using eq
  simp only [signature,actual,source]
  exact mount f _ rev

/-- A real six-rod exception and a canonically priced receiver word can coincide
in just five checked headers. Only representative autocorrelations are evaluated;
the equality for all original starting points and both orientations is algebraic. -/
theorem header_of_six (hm : M.diagram.m=30) (hb : M.diagram.B=16) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (size : P.size=11) (possible : DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P full) (a : Fin P.size) (mirror : Bool)
    (d : ℕ) :
    let w:=(sourceWord M P full).rotate a.val
    let q:Header:=(P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)
    q∈originalHeaders → q∈exceptionRows ∧ (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow M.diagram → q∈exceptionRows.take 2) := by
  let v:=sourceWord M P full
  let w:=v.rotate a.val
  let q:Header:=(P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)
  change q∈originalHeaders → q∈exceptionRows ∧ (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow M.diagram → q∈exceptionRows.take 2)
  intro hit
  have accepted:=List.all_eq_true.mp rows_checked q hit
  have sk : q.1=11:=size
  rw [admissible,ite_eq_left sk] at accepted
  obtain ⟨whole,few⟩:=of_decide_eq_true accepted
  obtain ⟨_,start,dir,key,lowKey⟩:=possible
  suffices same : signature (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.read M P full start dir)=signature (digits 11 q.2.1) from
    ⟨whole (List.mem_map.mpr ⟨_,key,same⟩),fun low=>few (List.mem_map.mpr ⟨_,lowKey low,same⟩)⟩
  let B:=bounded M P full hb hm.le (show Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 by omega)
  have n : v.length=11 := by simp [v,sourceWord,size]
  have nw : w.length=11 := by simpa [w] using n
  have small (x : ℕ) (mem : x∈w) : x<4 := by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp (List.mem_rotate.mp mem : x∈sourceWord M P full)
    have :=B.cap (shellAt M P j)
    omega
  have same := reading M P full size start dir
  rw [same]
  change signature v=signature (digits 11 (Nat.ofDigits 4 (if mirror then w else w.reverse)))
  cases mirror
  · simp only [Bool.false_eq_true,ite_false]
    rw [←nw,decode_word w small,turned v n]
  · simp only [ite_true]
    have rev:=decode_word w.reverse (fun x hx=>small x (List.mem_reverse.mp hx))
    rw [List.reverse_reverse,List.length_reverse,nw] at rev
    rw [rev,mirrored w nw,turned v n]

/-- Every paid zero-ear row outside the five long-cell exceptions is excluded
on the actual covering without supplying any stress or tightness hypothesis. -/
theorem paid (hm : M.diagram.m=30) (hb : M.diagram.B=16) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) (mirror : Bool) (d : ℕ)
    (credit : PhysicalCredit M d) :
    let w:=(sourceWord M P T.full).rotate a.val
    let q:Header:=(P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)
    q∈originalHeaders → q∈exceptionRows ∧ (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow M.diagram → q∈exceptionRows.take 2) := by
  let w:=(sourceWord M P T.full).rotate a.val
  let q:Header:=(P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)
  change q∈originalHeaders → q∈exceptionRows ∧ (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow M.diagram → q∈exceptionRows.take 2)
  intro hit
  by_cases k : P.size=11
  · by_cases six : DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P T.full
    · exact header_of_six M P T.full hm hb zero k six a mirror d hit
    · exact ((DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T zero (Or.inr (Or.inl six))).2 a mirror d credit hit).elim
  · exact ((DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T zero (Or.inl k)).2 a mirror d credit hit).elim

theorem zero (hm : M.diagram.m=30) (hb : M.diagram.B=16) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (z : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) (mirror : Bool) :
    let w:=(sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),0)∉originalHeaders := by
  let w:=(sourceWord M P T.full).rotate a.val
  change (P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),0)∉originalHeaders
  intro hit
  have ex:=paid M P hm hb T z a mirror 0 (credit_zero M) hit
  have key:=ex.1
  simp [exceptionRows] at key

/-- When every original shell of degree at most five is itself the only
three-port receiver, the six-rod long branch is impossible. This also pays
the five exceptional words as soon as their measured core supplies the debit. -/
theorem missing_low_shell (hm : M.diagram.m=30) (hb : M.diagram.B=16) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (z : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (separate : ∀ i j : Fin P.size,i≠j → DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i=3 →
      6≤(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex j)).card)
    (a : Fin P.size) (mirror : Bool) (d : ℕ) (credit : PhysicalCredit M d) :
    let w:=(sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)∉originalHeaders := by
  have impossible : ¬DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P T.full := by
    rintro ⟨⟨⟨i,j,ne,three,low⟩,_⟩,_⟩
    have high:=separate i j ne three
    omega
  exact (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T z (Or.inr (Or.inl impossible))).2 a mirror d credit

/-- A four-valent deep site pays 1196 on its original core. Two different
five-valent deep sites pay 540 on their union, including adjacent stars. -/
theorem star_prices (hm : M.diagram.m=30) (hb : M.diagram.B=16) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (z : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) (mirror : Bool) (d : ℕ)
    (stars : ((∃ s∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center,
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center s).card=4) ∧ d≤1196) ∨
      ((∃ s∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center,∃ t∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center,
        s≠t ∧ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center s).card=5 ∧
          (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center t).card=5) ∧ d≤540)) :
    let w:=(sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirror then w else w.reverse),d)∉originalHeaders := by
  obtain ⟨low,credit⟩ : DiskCovering.N30.Lower.B17.Base16.B16.SixWord.LowStars M.diagram ∧ PhysicalCredit M d := by
    rcases stars with ⟨four,limit⟩|⟨pair,limit⟩
    · refine ⟨Or.inl four,?_⟩
      rw [←M.trace_initial] at four
      obtain ⟨s,ds,deg⟩:=four
      apply credit_one M ds
      rw [show DiskCovering.N30.Lower.B16.Individual.StarPayments.degree (original M).val s=4 from deg]
      exact limit
    · refine ⟨Or.inr pair,?_⟩
      rw [←M.trace_initial] at pair
      obtain ⟨s,ds,t,dt,ne,sd,td⟩:=pair
      exact ⟨_,540,Payment.pair s t ds dt ne sd td,limit⟩
  exact (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T z (Or.inr (Or.inr low))).2 a mirror d credit

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixSignature
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Fin.NatCast Fin.CommRing
noncomputable section

def tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.962,2.507,1/2⟩

theorem checked : Classification.B17Profile.Switch.SeventeenProfile.check (t:=tariff) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
/-- Cancelling the winding of the sixteen original SOO edges with the SSO
owner angles gives a uniform lower bound for any checked switch tariff. -/
theorem ledger (hm : M.diagram.m=30) (hb : M.diagram.B=16) (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff)
    (outer : (t.m:ℝ)*(2*Real.pi)-(M.diagram.B:ℝ)*(t.b:ℝ)≤
      Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-∑i,chordCapacity (t.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D i)) :
    ((t.m:ℝ)+(t.angle:ℝ))*(2*Real.pi)-16*(t.b:ℝ)≤
      (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-(t.angle:ℝ)*sector D (Finset.univ\Q D) f) := by
  let L:=layer D (Q D) 1
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have sites:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear_span D (mixed_span M P T.full (by omega)) zero
  have g (i : Fin M.diagram.B) : area (face D i) upperRadius+(t.angle:ℝ)*sector D (Q D) (face D i)≤
      chordCapacity (t.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
    have mem : face D i∈L := by dsimp only [L]; rw [← sites]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    have one:=one_face D (t.angle:ℝ) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le mem
    rw [chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D _) (out D _) upperRadius] at one
    exact one
  have hbR : (M.diagram.B:ℝ)=16 := by exact_mod_cast hb
  rw [hbR] at outer
  have billed:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>g i)
  have list : (∑ f∈L,(area f upperRadius+(t.angle:ℝ)*sector D (Q D) f)) =
      ∑i,(area (face D i) upperRadius+(t.angle:ℝ)*sector D (Q D) (face D i)) := by
    rw [show L=Finset.univ.image (face D) from sites.symm,Finset.sum_image (Classification.ThreeEdge.no_ears_injective D zero).injOn]
  rw [←list,Finset.sum_add_distrib,←Finset.mul_sum] at billed
  have turns:=Classification.B17Profile.SeventeenProfile.flux M P T.full
  dsimp only at turns
  rw [T.full] at turns
  have winding:=congrArg (fun a : ℝ=>(t.angle:ℝ)*a) turns
  have all:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp zero,Finset.sum_empty,zero_add,Classification.B17Profile.Outer.SeventeenProfile.total] at all
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  dsimp only [L,Q] at billed all winding ⊢
  linarith only [billed,outer,winding,all]

include T in
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    25.62 < (∑f∈layer D (Q D) 3,area f upperRadius) +
      ∑f∈layer D (Q D) 2,(area f upperRadius-sector D (Finset.univ\Q D) f/2) := by
  have bill:=ledger M P T hm hb tariff (Classification.B17Profile.Switch.SeventeenProfile.boundary_price_at D tariff (by norm_num [tariff]) (by norm_num [tariff]) checked (M.diagram.rho_lt.trans radius_lt_upperRadius))
  norm_num [tariff] at bill
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum] at bill ⊢
  linarith only [bill,Real.pi_gt_d6]

def balanced : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.35,2.396,0.64⟩

theorem balanced_checked : Classification.B17Profile.Switch.SeventeenProfile.check (t:=balanced) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

include T in
theorem balanced_physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    24.43 < (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.64*sector D (Finset.univ\Q D) f) := by
  have bill:=ledger M P T hm hb balanced (Classification.B17Profile.Switch.SeventeenProfile.boundary_price_at D balanced (by norm_num [balanced]) (by norm_num [balanced]) balanced_checked (M.diagram.rho_lt.trans radius_lt_upperRadius))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at bill ⊢
  norm_num [balanced] at bill
  linarith only [bill,Real.pi_gt_d6]

def fine : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.34725,2.38840,0.64⟩

theorem fine_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=fine) 30 true ⟨0,32768,0,32768⟩=true := by native_decide

private theorem fine_outer (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (weight : 0≤t.angle) (rate : 0<t.m)
    (cert : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=t) 30 true ⟨0,32768,0,32768⟩=true) (hU : M.diagram.rho<upperRadius) :
    (t.m:ℝ)*(2*Real.pi)-(M.diagram.B:ℝ)*(t.b:ℝ)≤
      Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-∑i,chordCapacity (t.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
  let p:=fun i => M.diagram.center (M.diagram.boundary.owner i)
  let g:=fun i => DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (M.diagram.boundary.next i))
  have angle:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one M.diagram.boundary M.diagram.normalizedCover M.diagram.rho_half
  change (∑ i,g i/(2*Real.pi))=1 at angle
  rw [←Finset.sum_div] at angle
  have total : (∑ i,g i)=2*Real.pi:=by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp angle
  have each (i : Fin M.diagram.B) := Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true t weight rate cert (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  change (∑ i,((t.m:ℝ)*g i-(t.b:ℝ))) ≤ ∑ i,(cross (M.diagram.center (M.diagram.boundary.owner i)) (M.diagram.center (M.diagram.boundary.owner (M.diagram.boundary.next i)))/(2*upperRadius^2)-
    chordCapacity (t.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord M.diagram i)) at sum
  dsimp only [Classification.OwnerAreaBudget.flux, DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.B]
  simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,total,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div] using sum

include T in
theorem four_nine_floor (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    24.53 < (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.64*sector D (Finset.univ\Q D) f) := by
  have bill:=ledger M P T hm hb fine (fine_outer M fine (by norm_num [fine]) (by norm_num [fine]) fine_checked (M.diagram.rho_lt.trans radius_lt_upperRadius))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at bill ⊢
  norm_num [fine] at bill
  linarith only [bill,Real.pi_gt_d6]

def sectorTariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.53430,2.428,0.6⟩

theorem sector_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=sectorTariff) 30 true ⟨0,32768,0,32768⟩=true := by native_decide

include T in
theorem sector_floor (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    24.827 < (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.6*sector D (Finset.univ\Q D) f) := by
  have bill:=ledger M P T hm hb sectorTariff (fine_outer M sectorTariff (by norm_num [sectorTariff]) (by norm_num [sectorTariff]) sector_checked (M.diagram.rho_lt.trans radius_lt_upperRadius))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at bill ⊢
  norm_num [sectorTariff] at bill
  linarith only [bill,Real.pi_gt_d6]

def four : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.78434,2.5834,0.664⟩

theorem four_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=four) 30 true ⟨0,32768,0,32768⟩=true := by native_decide

include T in
theorem nine_floor (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    24.314 < (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.664*sector D (Finset.univ\Q D) f) := by
  have bill:=ledger M P T hm hb four (fine_outer M four (by norm_num [four]) (by norm_num [four]) four_checked (M.diagram.rho_lt.trans radius_lt_upperRadius))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at bill ⊢
  norm_num [four] at bill
  linarith only [bill,Real.pi_gt_d6]

include T in
theorem four_floor (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    24.31 < (∑f∈layer D (Q D) 3,area f upperRadius)+
      ∑f∈layer D (Q D) 2,(area f upperRadius-0.664*sector D (Finset.univ\Q D) f) :=
  lt_trans (by norm_num : (24.31:ℝ)<24.314) (nine_floor M P T hm hb)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus
end
