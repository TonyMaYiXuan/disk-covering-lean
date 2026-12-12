module

public import DiskCovering.N24.Lower.B16.PhaseFrameBindings
public import DiskCovering.N24.Lower.B16.PhaseCells
meta import DiskCovering.N24.Lower.B16.PhaseFrameBindings
meta import DiskCovering.N24.Lower.B16.PhaseCells

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseFrames

open DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseTransfer DiskCovering.N24.Lower.B16.PhaseSamples Energy.Graph.RoundedSchur
open scoped BigOperators

-- Keep the Taylor term and partial sum over a common positive denominator.
-- Normalize the final rational value once, after all 25 original terms.
private structure TaylorState where
  term : Int
  sum : Int
  denominator : Nat

private def taylorStep (a : Int) (factor : Nat) (s : TaylorState) : TaylorState :=
  let term := -s.term * a
  ⟨term, s.sum * (factor : Int) + term, s.denominator * factor⟩

private def taylor (a : Int) (b offset : Nat) (seed : TaylorState) : Nat → TaylorState
  | 0 => seed
  | k + 1 => taylorStep a (b * ((2*k+1+offset)*(2*k+2+offset))) (taylor a b offset seed k)

private def taylorValue (s : TaylorState) : ℚ × ℚ :=
  ((s.term : ℚ) / (s.denominator : ℚ), (s.sum : ℚ) / (s.denominator : ℚ))

private theorem taylor_pos (a : Int) {b : Nat} (hb : 0 < b) (offset : Nat)
    (seed : TaylorState) (hs : 0 < seed.denominator) (k : Nat) :
    0 < (taylor a b offset seed k).denominator := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    change 0 < (taylor a b offset seed k).denominator * (b * ((2*k+1+offset)*(2*k+2+offset)))
    positivity

private theorem taylorStep_value (a : Int) {b k : Nat} (s : TaylorState)
    (hb : 0 < b) (hk : 0 < k) (hs : 0 < s.denominator) :
    taylorValue (taylorStep a (b*k) s) =
      let old := taylorValue s
      let term := -old.1 * ((a : ℚ) / (b : ℚ)) / (k : ℚ)
      (term, old.2 + term) := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsQ : (s.denominator : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  apply Prod.ext <;> simp only [taylorValue, taylorStep, Int.cast_add, Int.cast_mul,
    Int.cast_neg, Int.cast_natCast, Nat.cast_mul] <;> field_simp

private theorem square_num_div_den (x : ℚ) :
    ((x.num ^ 2 : Int) : ℚ) / ((x.den ^ 2 : Nat) : ℚ) = x ^ 2 := by
  rw [Int.cast_pow, Nat.cast_pow, ← div_pow, x.num_div_den]

private theorem sinState_binding (x : ℚ) (k : Nat) :
    taylorValue (taylor (x.num^2) (x.den^2) 1 ⟨x.num,x.num,x.den⟩ k) =
      DiskCovering.Exact.Interval.RationalTrig.sinTaylorState x k := by
  induction k with
  | zero => simp only [taylor, taylorValue, x.num_div_den, DiskCovering.Exact.Interval.RationalTrig.sinTaylorState]
  | succ k ih =>
    have hd : 0 < x.den ^ 2 := pow_pos x.den_pos _
    rw [taylor, taylorStep_value _ _ hd (by positivity) (taylor_pos _ hd _ _ x.den_pos _), ih,
      square_num_div_den, DiskCovering.Exact.Interval.RationalTrig.sinTaylorState]
    push_cast
    have h₁ : 2 * (k : ℚ) + 1 + 1 = 2 * (k : ℚ) + 2 := by ring
    have h₂ : 2 * (k : ℚ) + 2 + 1 = 2 * (k : ℚ) + 3 := by ring
    rw [h₁, h₂]

private theorem cosState_binding (x : ℚ) (k : Nat) :
    taylorValue (taylor (x.num^2) (x.den^2) 0 ⟨1,1,1⟩ k) =
      DiskCovering.Exact.Interval.RationalTrig.cosTaylorState x k := by
  induction k with
  | zero => norm_num [taylor, taylorValue, DiskCovering.Exact.Interval.RationalTrig.cosTaylorState]
  | succ k ih =>
    have hd : 0 < x.den ^ 2 := pow_pos x.den_pos _
    rw [taylor, taylorStep_value _ _ hd (by positivity) (taylor_pos _ hd _ _ (by decide) _), ih,
      square_num_div_den, DiskCovering.Exact.Interval.RationalTrig.cosTaylorState]
    push_cast
    simp only [add_zero]

private def sinValue (x : ℚ) : ℚ :=
  let s := taylor (x.num^2) (x.den^2) 1 ⟨x.num,x.num,x.den⟩ 24
  (s.sum : ℚ) / (s.denominator : ℚ)

private def cosValue (x : ℚ) : ℚ :=
  let s := taylor (x.num^2) (x.den^2) 0 ⟨1,1,1⟩ 24
  (s.sum : ℚ) / (s.denominator : ℚ)

private theorem sinValue_eq (x : ℚ) : sinValue x = DiskCovering.Exact.Interval.RationalTrig.sinTaylor x :=
  congrArg Prod.snd (sinState_binding x 24)

private theorem cosValue_eq (x : ℚ) : cosValue x = DiskCovering.Exact.Interval.RationalTrig.cosTaylor x :=
  congrArg Prod.snd (cosState_binding x 24)

@[noinline] private def sampleUsingIntegers (w u : ℚ) : Sample :=
  let x := 2 * DiskCovering.Exact.Interval.RationalTrig.piApprox * u
  let error := DiskCovering.Exact.Interval.RationalTrig.turnError u
  let sinCenter := sinValue x
  let sinBounds : DiskCovering.Exact.Interval.Bounds := ⟨down (sinCenter - error), up (sinCenter + error)⟩
  ⟨2*w*(1-up (cosValue x+error)),
    DiskCovering.Exact.Interval.scaleBounds (DiskCovering.Exact.Interval.mulBounds piBox sinBounds) (4*w)⟩

private theorem sampleUsingIntegers_eq (w u : ℚ) : sampleUsingIntegers w u = sample w u := by
  simp only [sampleUsingIntegers, sample, sine, cosUpper, DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds,
    DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds, DiskCovering.Exact.Interval.RationalTrig.sinTurnCenter, DiskCovering.Exact.Interval.RationalTrig.cosTurnCenter, sinValue_eq, cosValue_eq]

@[noinline] private def packetFromRows (W : Table) (a : Axis → ℚ) : Packet :=
  Array.ofFn (fun i : Port => Array.ofFn (fun j : Port =>
    if i < j then sampleUsingIntegers ((tableView W (port i) (port j) : ℚ) / scale) (arg a (i,j))
    else ⟨0, DiskCovering.Exact.Interval.pointBounds 0⟩))

private theorem packetFromRows_eq (n : Net) (α : Axis → ℚ) :
    packetFromRows (resultRows n) α = packet n α := by
  simp only [packetFromRows, packet, ← result_eq_table, sampleUsingIntegers_eq]

@[noinline] private def checkFrame (W : Table) (m : DiskCovering.N24.Lower.B16.PhaseCurvature.Modes) (c : Cell) (f : Frame) : Bool :=
  let α := a f
  let ps := planes m c f
  let sm := packetFromRows W α
  let gr := Array.ofFn (gradient sm)
  let get (i : Axis) := gr.getD i.val ⟨0,0⟩
  let constant := energyLower sm - (∑ i, (get i).hi * α i) - sumFee ps α / 2
  let residual := ∑ i, max 0 (coeff c i - ((get i).lo - sumSlope ps i / 2))
  decide (f.atPoint.size = 15 ∧ f.slopes.size = 17 ∧ ordered α = true ∧ (∀ i, 0 ≤ α i) ∧
    (channel c 0).direction = m.v₁ ∧ (channel c 1).direction = m.v₂ ∧
    c.constant - roundingPayment + residual ≤ constant)

private theorem checkFrame_eq (n : Net) (m : DiskCovering.N24.Lower.B16.PhaseCurvature.Modes) (c : Cell) (f : Frame) :
    checkFrame (resultRows n) m c f = DiskCovering.N24.Lower.B16.PhaseTransfer.check n m c f := by
  simp only [checkFrame, DiskCovering.N24.Lower.B16.PhaseTransfer.check, packetFromRows_eq]

@[noinline] private def checkWitness (nets : Vector Net 5) (tables : Vector Table 5)
    (allModes : Vector DiskCovering.N24.Lower.B16.PhaseCurvature.Modes 5) (c : Cell) (w : DiskCovering.N24.Lower.B16.PhaseFrameBindings.Witness) : Bool :=
  let n := nets[w.source.val]
  decide (c.word = n.word ∧ c.source = n.index) &&
    match w.tangent with
    | none => c.empty
    | some f => !c.empty && checkFrame tables[w.source.val] allModes[w.source.val] c f

private def checkMatches (nets : Vector Net 5) (tables : Vector Table 5)
    (allModes : Vector DiskCovering.N24.Lower.B16.PhaseCurvature.Modes 5) : List Cell → List DiskCovering.N24.Lower.B16.PhaseFrameBindings.Witness → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkWitness nets tables allModes c w && checkMatches nets tables allModes cs ws
  | _, _ => false

private theorem checkMatches_eq (nets : Vector Net 5) (hn : ∀ i : Fin 5, nets[i.val] = DiskCovering.N24.Lower.B16.PhaseFrameBindings.net i)
    (tables : Vector Table 5) (ht : ∀ i : Fin 5, tables[i.val] = resultRows (nets[i.val]))
    (allModes : Vector DiskCovering.N24.Lower.B16.PhaseCurvature.Modes 5) (hm : ∀ i : Fin 5, allModes[i.val] = DiskCovering.N24.Lower.B16.PhaseFrameBindings.modes i)
    (cs : List Cell) (ws : List DiskCovering.N24.Lower.B16.PhaseFrameBindings.Witness) :
    checkMatches nets tables allModes cs ws = DiskCovering.N24.Lower.B16.PhaseFrameBindings.«matches» cs ws := by
  induction cs generalizing ws with
  | nil => cases ws <;> rfl
  | cons c cs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [checkMatches, DiskCovering.N24.Lower.B16.PhaseFrameBindings.«matches», ih, checkWitness,
        DiskCovering.N24.Lower.B16.PhaseFrameBindings.witnessCheck, ht, hn, hm, checkFrame_eq]
      rfl

@[noinline] private def eliminateWithTotal (W : Table) (p : V) (d : Nat) : Table :=
  tableOfMatrix (fun i j : V =>
    if i = p ∨ j = p ∨ i = j then 0
    else tableView W i j + tableView W i p * tableView W p j / d)

private def reduceTable : List Nat → Table → Option Table
  | [], W => some W
  | p :: ps, W =>
    if hp : p < 70 then
      let pivot : V := ⟨p, hp⟩
      let d := total (tableView W) pivot
      if 0 < d then reduceTable ps (eliminateWithTotal W pivot d) else none
    else none

private theorem reduceTable_eq (ps : List Nat) (W : Table) :
    reduceTable ps W = runIndicesTable (n := 70) ps W := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    simp only [reduceTable, runIndicesTable]
    split_ifs
    · rw [ih]
      rfl
    · rfl
    · rfl

private def resultTable (n : Net) : Table :=
  (reduceTable n.order (tableOfMatrix (initial n))).getD #[]

private theorem resultTable_eq (n : Net) : resultTable n = resultRows n := by
  simp only [resultTable, resultRows, reduceTable_eq]

@[noinline] private def netTables : Vector Table 5 :=
  Vector.ofFn (fun i => resultTable (DiskCovering.N24.Lower.B16.PhaseFrameBindings.net i))

@[noinline] private def frameMatches (cs : List Cell) (ws : List DiskCovering.N24.Lower.B16.PhaseFrameBindings.Witness) : Bool :=
  checkMatches (Vector.ofFn DiskCovering.N24.Lower.B16.PhaseFrameBindings.net) netTables (Vector.ofFn DiskCovering.N24.Lower.B16.PhaseFrameBindings.modes) cs ws

private theorem frameMatches_eq (cs : List Cell) (ws : List DiskCovering.N24.Lower.B16.PhaseFrameBindings.Witness) :
    frameMatches cs ws = DiskCovering.N24.Lower.B16.PhaseFrameBindings.«matches» cs ws := by
  apply checkMatches_eq
  · intro i; simp only [Vector.getElem_ofFn]
  · intro i; simp only [netTables, Vector.getElem_ofFn, resultTable_eq]
  · intro i; simp only [Vector.getElem_ofFn]

end DiskCovering.N24.Lower.B16.PhaseFrames

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block000
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨537, "3-^O?2j~Qum*ju~sDKjC0SCF(9vl%5MIs-]L]l@H!60T-V_4iwA5%h&X*-cbv-!MG:RQyqCZL~_w!]X,y39*J2~Y@I1U1xr8;fO?AcAGqZ$d/0+2d,L2]wS0b/erb8gZkMOP%=:Hh*K6!Nb@&3H6p41RKBrYChvoVHyDHR1yzo$q~2%R@~ji/tvXUK?Ea%m_alcV~01s8Q7C_&X3Y+0tw)r*skqhW4).f-7Dt=O03yf=Pt.a7ibd)ugtf9Ier*4j3nxT#is/Fjv^1r34jPE&T,:N6g^_7Sf@4PxD#ZzoYcxY1:JU@[_7Is3v3@+ymZ900ORc!*5D9N%fVKk1zLZt9]+(a]0SN$OTkv3jbcCGbMu0Afe]1b9W]_/zyNRQ@x%qE+yoiu5ly(;#OS~oj&9=/)C9D3!Hq;5C%z0%SENija;/lGTu:?2EdtwyK&GEDl:mpnaSRy~Z&_?zH]X!Wv/!dDr6A12Bnj*s$M1?tEl:[^1nZAlu&ZvB/cSypR9K4oWbapNt+Q27BlSR*RRU&s3CQK=,:nl/3H5L%)4;Kd05?C8XaNS~Nc7lxRu3tlLMA~wKvQ&LOvztDH9,,~yuaI:G;l9k989R?q~V@J#B&x-;:Hxr?du73k,~F%kz]!URe1!Yc;7p$1j-W),2OLt]0H9z0)2#"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block000

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block001
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "3-^O?2j~Uam*ju~=@,W10STy!9~~JHMj]~~RC6-%#UOS;tnuIg?m7wJdqnyB[Vs[pF[zGgjYoY1mV&1im-8O0wNwdo3Yvr4zpK!Y-6;pm^H?77F)aYWCgw78yL+ILKuFBba)YN0hC;l=6Eozf9[)E]5]5xJ]1fl[P6Wq:S3GzmPwD?w*+t-1k~eJ^J.B(]@cuW^K$)NoTkYRMAwY?.3M^yo(4klD[vlww]Q!8BPcP73Dz[0/3K~SDR5IRL(2^tn/XAMKvuD=n!&jjq555@_L-w_^fPfHpFy^h$,Ps59F)a!j%/b9?KI,=pcf6mLNX^=Y,)qp2,pM/xY;M%)dksJ)?sm4k#7#*6g0f3sJTLTs)C7FHRqE:VZtz6~iJ#4?9]re:[[Hwp6Kcw16Od,O,L/DzMFg**dJ:?%;l!4ZUc:~d$fi3Z,%t:%?si?R%&NVr]+z3EpP)++fiQnh735U6LLl=BzJNT%Q%;B(75WkZAveeb8Bi0T#I#JrQCm&aWf4J^M*;%#5]q*FZPCT3G%fGMZw77_6TddRdW04v=2)]3.PwEyE-m^AfLX3V:f]qaK]=!a]guP6c&@]tOI%x?0uy+@eAm0wwU1QfrNEuE1cbr-o-txUz5Y,ox&,Vz5#5AU1VTpiF)a!ljU+mgp^K-95(!E%my:V9/Nd/A-qV90fjSy,^Jdn^=*r]v8]m.4KmlKY,T-Gi?AhxB@1[#vdITQ*u=Higx,_K+?h_?dzppXx$:knTBiGv.oRN?oSqznnN;EtHZi0*8qeO~cNM;l@bQ2KNMt4MlMffNExVc-5sZxOkPFEAh7,Wd272r4$fxwfE1j_v,d4u8lZeS~O@kwsrIL/uj)+&C0cye+(l]t^s[i4&.tvVTc1kMp]UrynuodlC,2_I@m#r+*R=FRQ=;uY-=U$2mJeVJi4P5KC:dPR[n25ka+f~JrAZh4rNpvh?f-HsN7UW9-DMM=lz-yV0,fzMs&7=&iC$fgO18R-c=Bn)Tqj(I4u5^-!%jSZ8i,:iaqNM&0e+mWUMHg#J"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block001

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block002
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3jtF=0Rje=ps&b)5(NMyAs[.eGc.D_Ra0-=UyMIstQc:V7sviAnpNbe[2Wlu-7FAMYC&_yE(6YG]iUSiNl,731r,pMUJA7WEqywu1$XVcu;R-hK6.n9?dp&QxshCEVW;:*31Gl=&fIJ]G2c?+U@IzaMxO=;0D^%8)51^eHIx5m@:kUr=PGd-.~Ex8zyLHdK@qx+fP[&W(77TsK9EvfR14$(!B(IWm6RR_b$]G^wFKXU0BBwc1C)!XFOS@80N8m=p+/+CUW9Rpz~5+qP#]gfXn(,T&%l3/[N.m%Bo;;$1:mbu/Rwz&t[mT2iJ&P30(LBp]&xXQxkN+F9As:0-b1TWVC-b-01=t.ChL!upa~cH28+Q~c9EojKk1AZ1;51#]Gfk.=w?pjr9i$vU!U/yEYN]Xf4R2uu#5x]=PW-dbq5-o6BN$/[e-P7rg#GqiSHno5chfZ05k7Gpu7DyJH!cP5CG6i-v7gdxvZbm5AYznHh:Up]j(oF2jp0TP62^6i)0qKg^LJGgc52;#a1b/K)yfoD=nzr1PA*0:@B(I-I:2o^CMeH5*TqAp)BtZ@v#/4f2)W&L4M_4V%Q(xT:n!5e(naH0gaUc3I,.dSwH=Acz]Q9,E#;N04@6LrP*jN[PAX@&TBjMb.6$b(!/cQm)C:-Rw$@8Bf~_jfk_$P&1C/=aL,iTUmy$N0FSbuLP,D((u]Xer9i$v!2bdZj$i/:O$r-(rM(FT+SbUh%Dsppf1BO.nhA.$e5BP9ei7CIQBH.0Bp?S~G9AKpp#F@L/CXhMMfqqhC-$q7$HeYyL2D~i(f^WY#k7l!8weodniDhxn710tfe09BYX!C3J;pukL8Q.;e*hHlM~XH+as*5%.X:N0P@A%phY@Fo;//pgr2g8O0nHz^]/r8^n#unmUh=FE5ugERc$lGwEYM-TNvg]-OAcBQF8_Sj118yM;A_LcNzwo3h57.(lmIjbmN-0Q@t%5]P(Q$;#1N@;pkE*OiRPnHQ#.?)Lm1FZcma:jcA%K1J=7!4[1V+c00DrgYhBG]whaUUR4-55c~ZawqsEYGMI]Ir^BC4pM3n-g]M/At*DE:$I/^*oUM6qCfDLC1+TVnA=g;8@K?FT*F.4dT.z#Q@-Hy$;WH6WoCBbw5Q+6)PoH._1L.8!RJkme^.HqLXV~rRfqS%7Id^2WL:@E2q&dT]+HY[U50Qz:wu)~PZGa:*70d[^4a*tp@2tW;K+ax=gS9FL02/Ul&2G$"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block002

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block003
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "0^8S*00IV;9vcz[b0Z,j05c.1KX7JapT%FS]-R/OG?iKHEO:AgycKEyiP4B-xex.!*h9H.zX.C8=KvZ8p:&fH(SP_P$ZQz!5Cxrx2NFR6[LaBsYb?!eNoRO~Szb+i@(xarS:7RiN2G[%?Y]bv01t7o//wa#0]H%z0D_6JIGPl2h+oi,J]bZ(3t8M-8qj.I0D)?rFHwYWDh2WY=KvY]dLIBPzCa5$eO]$N^EL2NEHL6Tq$9ie4kJJcdO5H^vI&%=AN]-^7Sf.!sK)pJe1Fcr08Pq)fLX$%7ziWd,LS2p1pVACkO%iFiz:Fg-b1TQh57~LVMD,&;7#x)0DF8,u?Zw6)/&Un3*+V7&wt[q!+h_+b6G$9z!?^4BR~qb2opmNgqyO,23m&z4G-rsV=?&AP%n=Bf53^QbO8q76g$w4?duabXC]QsX[Ne*9iJc/OqK&/06~4tJZL:-xvZcKvK)vPj.5wpjLDnu0+~VEiI!pV?_pmuqyQ]HT7Y+zp#cPZvX=BRpkE*QvvW^/H9NeGOkeg).R+0x=C&sk)uUtQLqQk.00Vq=#=@%IwHa(NN[ZWT2mA/H&yj!HfqZ^7!NLp5#1k1/e1Hyyk~m6%KnlQ6y[=0D(^ec!1RUOePyO$(MaqNQ9n_0QqyQ]LJHUv/p#cPX6wZECDh2WU-MT#,-T:QGNFZc4Xy5-aYT1MQv4EH$1Y+Loj+8=S09cA?q9d3]0tzpxt=w(l$234qkB/sM?Mqi7NpS95;?yg1cY_A6?Ouykb(cs.07l/0rwoX=AYUY=GzwYX05;N)SKQW6E+PN~Ad2x_Ya4^!2.rbb6:1H;*a;Wd-r/HdKrYIsnB;%k]npzFEAOuddx8G~;Q7r/&i^/,3tSTvhQa569jX31(4a3U4:S_6AO+L0lI1xaH$+STA[b5@CVUycPmv543z%)M?m2fLe1H*+0X52j!yy4A7&)Wk...ECL4+XO./kJwnBtf~gaF/$UxI28u6iQDPymjl&i^.#rvwuezwTYbgzwXXl88gTXu=AnMhy@jqvNg(d(9XaE(X^n*5yD%/#4x8rg!J3twrFNc7T@HI0B*[&3PqF+$uo.Pyk/$[2pP4GbGi=:fJA:yr,AxH8DT:T!52G?CAGvRj6GSTjZ+n-49Ty7Z+uc,5$?c9zHkt0,P0uNIkX;2A%hS&^Ux;PkKSJ=&H?=Ze/P3^7#t:6sQ,+,FS:,fM22if9nv-Hya-6)cF7rF8~xt21]9JlE1egfqZ@E]sdRb02v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block003

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block004
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "0^8S*00ITs9~~M6WFsOW07El14[60eZ62qdAL6jKSW/*00IraAYkm:d;a[u0BoGk)i//tQBIe)&f~[PNKme^HFCtP(7svF+2rrzd-z:sUfqZ!vQa!?-;Hm?lHl~uUZ-k~l[_O(iMcHJxmx8T9xaCI)DV@qOtw3ld01(%LG9:h7We=[vvBbs.R14$)!B(Ieg):@@Kkdi9W#vG/bstm%lc;IPH*-A(c+;J26qLpRmk2+p1=ZsYzZi[w!Ud-f[@5xKAO=hnEdS)303d)l39@KX%pe9yWaoM5.$GcP1$g*%Xi;z,LO9;8?HLBGcMCx=Qc8h82rqH~)&Hsr3ln_3wq^AEt.(Nvet-eHJk,bGFasl1hy=,R$flNeE_N7+3?.Jd#4rGP9**;rYpSCN*nk,(J-rf.7]EbZN$JBRYGgqK#T)*vuhHQUOMtxf0OVbkhS/jE$?ZMF-sCpvfQ03p0A6+LvdckuM=A3[LM,imoPuif(jcl?=$%8R20]or2Ofd_h#,k^:%kw~SHcG(]~*bN[P^k^pWi40LHvgwK3+?13WNqZF+Wc1^K3%53N_7^jFxwZT:%GgzX.C7C7t3OS(v2eb6GlmKj1_w1zLX4FOT_KWEN:q5j7N:@]]?NmiRyn^DJ7$6td7/MWYk_fC9jAub$;z]q$0)UCm@wYx)/L3n0z]pu7Mv$YjN35P*3$XH)RD84aQUf3[at7s[Qr;F0S.UEr%vR14$(06+&)pm%qGghdp-CQ&tH+_RMhANfD08&_Es#WTOzn%6=FXMnZJ]e_sOpZQQmbf?Vn1rQH2kuj~MlI=5Gb:nKVm[]KZ(AdaFzCXnRzi6dE.N#sfW*SrrxBFBZul-XcvJnh&1&r7qoy_zc00IyuPGZr[dtv_&c:c&TZJ[A%:wiD@N[ZWT/&J(JIQXCO#Ap9.sy,,TvVbHEt57cHUt%=j0B/D0v8V*VJOcdT9*^5?/CsV9q7bFyF/Rhvfw2fuynjk^zR,Yz@1F+gr9i$vb5R24r+7uw^CSyu2Z.Lp3A[[Rus.@S=X:$*p=0oY?hOt@A?-FW&WTg(I3Yv-2qay~0KR),0R;#g0V"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block004

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block005
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "0^8S*00ITs9vl(]WFsOV075iI4[5Yd3cjbV(2l%K9MwICC+?]LT7Vf)E*h=^1owv2(!f*zfE.HErsUoT]15^:xoLBA6BN$:-Hyw.JI_eTte=tLyg+NYWvDE(0AGCox)?a9P$jSc]=j8r):I4QL4X1c8DHT50&W6T)B(zYC~J5s6S1=(54lhPf8#eN0j#taYL.71*5-SU+_2P5=KvY:Eb.^$Kmbmk?u[Ef&^Uv8fB?/w8o^S.+_2P4r$7NY?pGsu[A]#9OR52_G7tnA2US,b7:foWA[f=mMJJO~L.~R.0PV)?6kWpvlHcyE3wsx3Px[#/@[%%P01WSo;F/_Ld_sgx$N)sL0d%MrE,S,e1R41G(2sh;c]C^^EDO+)-8JEE]oKy3I5o%vyZ%sIh#O?~@zISH7ex,djgOzewy?wM0]H*LxR$@[tmpQ.yl2*LkU&HKMFKhm0w4wN06nCF^9/B~Xutoyet:Lvz6q(_^EFzNB0crsLVMTnovNZe]b[Xo*,$T!%eZ^g;rSIiK7I&cHIx7Z3-.@$ee&l3tNvS@8TR_mpZe5*FOTSuz:Mio[aQ5-[2QHag9eoXzz3AF8Slb6@sy7wh8#wJdkAqM+#(*b,s6st#sC-X(7GeNA^7x1!u.xyu^5ieFaTfW3Y]Jr82ijf1=Zc1]0I*!jWJsVSwG@Xq_.nY0%~(FJtb+Xn#urk8UR~6PY,8YFa.yWfE.jtOy7icWB=P%IS3v2A3z[nDA82EPN;mOAt&S/gqH?xL=oqV0b3.N*Wft.gmr)ogaEeR$tC[erND;i068~Q.hK?VvVZ)E07Y)*[ZYxG$H5I+]C&kyX-3eZfpGv48h%7BwEi%If9qZfp~[[Lt,)1V#H1L32m#wqC,P6$i~/6/O!j0L6uJn45DS!YSMkV0pTPh+[~6md$pi#Hj^/n$m54Z+uLt?Te*z.~!ULZ]:OTgpFMdRGl0CDO8j8]Yrg#On00*F$2.mxZydnoO#YeFBlk[R#@(xa#jNbp9Bb)wk(W~lGr~l^m3](hVr~q]b1YO*8#a8i1)/&C*]0I,+=B$45Y7itjLnd0wU_GZ$0]H+F$OWvGJ:&xg+_2P3IS@3=h^mJ-)lhK5kYe#^]n[NwAeg3iU~V~#8o;0x]CR_@*x32^Qd!.0%m+$Sb6G!4FW?9T07"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block005

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block006
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨473, "0^8S*00INq9~/;^R3joG05da32XIzWg!8%23bAA(=&BommUk)zU,P@E@@yI50r*thTkwvss9BUhP%n=Cf~[O)9sm&66IyC^K)yf&6:0#bP:9pK^F%VsjFkfTm3_,x]zFyMfgR0c3wsC7NTjAPQak[s^0qms3w]yRGVoQX2JOmvO5H#D3,kitW&jY+*nydbBIe)$&j28i&tf/-i5E8iQK$eM],w,AMc3DZlMhS,w_P!ds29in0Hrn*7y.k1ynipzdGLT3ia_xv5%F]&Oz,zTtwq5xl[)rs0N+(zNV@bT4nKeo1JgOxnc#^17yuRk08Eb!7rsw45Fpo)@;i?]/5Indg,cpdB^x9Mzrp_11QFZuhzlX%7(*mZE#Es[&0,L@P:!48.GW_C,)Z,a90Wit7DL[E1HhUf2rJ0C&-%I:wTsnmY.&IyS:7OA0@c+(Mt_,L0K^qILyBS-nGi7~uu?1eFyb=+v%ElD-?e=b8US15y$Tp]IXfo1yT8]bcxb/:aKI2[N$dzw,.U],AL)=s6Y[*6K@GvDgCiOMp$pN2nV]p=+_2P3-2-E10k_H3aopBWOa=:8kOp5D4M^WhA#*/~WVhzxH8925-9e0;/0R(O.pNFrOjA4lf~[Std8)#9o&kDD6i6m1f1lGp0u6Zzz!VAKvkf5_kNsEnd$~^AEy.HdiJ6InK;qSHFg^Di6Q+/3E1m;x5ugL+-22;tSN!J[bvsy%d.1pm"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block006

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block007
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨601, "3jtF=0RjZs&9cCN5(NM^A^W3gGe/[1Wm8~6Q[Qe~$gK0nK)yf5BnLsIM@2&VT7Yf%o&2u@f8_n114=B:WV]t:)d6=wXixwR0=z_gWk9^@02%,n9+2?p$bfy=z@Px[s29il!B(IgW5pz?e1A,hL48VrG%5H1,h?_UrJm,Ps0f9;A%F?O0lGw!*,$T#qkjMxzw;*)0Crjn0HvMc=pe:nU.29(s,8rMzBNybTS6990th#k4XAKx-jskU+:pY(R14$&?*_Zr7y/DZA02U2cQdQFTnGWp/D]..ga9,?7Y8PvkDtHyJH!Kxz#-=o-0w&E]Km)6]rjdLzgolpF$ntOLD.xo,6h=,0]H+5JkJ_I2qVc1d/5hx;%[@u9NADO-~IkikPh!j$ETAr)/&SQ00i6IvIly6Ax)4kkNn2!4jE7]^M:~d;R]yT-Wziy?_&!=a1X9REsL@r1Vx^%$NEUZBD^-.g!iBDVm!bW/[a(,pkE*Q&fCUv5!L;:-2C#*Xe0m#2AsyjZ?AmjzUIgyYaw~Gff788=kKJwzCZQH(yZk[L*~N:]+wEb8lsO:IhB;GfSuWmZavY+-xqnvV#kCqGyp.7.RmcSBgqgb5ZeF^E6!LE$c9_=xjnjb05n7v::i_VL3jY?05a-!zIj1JZh;Tl02-UaBHmd=syC(xe1GIC$wNwkQ$)KkN0J+JUm7qF+zE2oeU$.PXZZ*NLJqFi(lHJhHV6UQ.g![KcQup$2L@U3xvZcKj+9Ote+XjJ]L?U41G%i9@cw+zfX:(#Paa5SE=BwLgdJ62Iz=FbDFE*E4^1kcU/a)30P/!$X-3easOhF;4N,Xp-^$,6j.5M@wJ1CAAOj8]Pm,Wt[2o[#ap9u:;!4dH,(C-&asL7."⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block007

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block008
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨281, "0^8S*00IJ-9~_^_QzIfE08%qH2LM,d.vm:M!REUNte?U,HnDrTvVY@+yg+W^O!y;T0J-YV3?3v_SAwlT9t]8s19jFIyZA-Bku~ClKmKr#J8yGY[+9)bcih%bPw4dm5zmRCXDUMa[;y]_1+G*Hnf#NWM@2ryR,kS8fCa0--8bkF5!L[NfC6uR5;QA?pkE*PYQNwzPoI$:.NYL@1[bpU0t.ounV_Ofrz4~/UJA7^Gn&v)R!0SRyg)YIzyj2:]=B?FS@]9*-EK2wGr%veObrCZ!WGA/@?d+qkpYwZDh2WXY:[yMZZ1@40R-X=]+MB7(FiwG*pazoDCI&8zup;;LvO,5Wfy^2m8;);A%@v4-zH?0$%w20Sm;YYzCZ#1LQ5q-^ML*mv?$!~0YpNS7Fr9yiHYok=Q$zXC.RMfFOS.KffxBuGYQ?*062"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block008

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block009
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨345, "0^8S*00IKp9~_^_L;a;007D~2jZjr%7[1P!BlLjVyPC/Watn?Ab6G$D!B(Ib&HxgtIBcvER14$&-Hyv$1cR.E?Y[)_KY($unN2[^KAWpFH&/66LZ1K#?dp_Wh5iqMfdXzChycXOb!UbD@xYe?zss8%,EYD/[QMgA1Y699AbSkL7V]ziU%:6n/CXgCrKtw4YbW_-pc@B#0D=GyIO__C6Zdentw0p0-54?@^MgsY:6HTb/Q!j6xBsrdt~5xw3,IysM_~^5pDX?K6wd#:xm;r_$bX&aZp%fy1-kwIr1WzD2]UcCXakje^8$fF2bBW&9eVx*i(~*!%!mOr+yp#%0lS&im6msiilA=+zyh1/RW=1+K*,zx$?Yj_DpLEJ0dSHCxM9R,nU]:23*,LW$Pk[XKnNzwEjP5xR0Klc0U#gd8bW~JzCZ*=I_0U1pZ(gl+#!b%0OG$M2Xk3K%pTQwTx~d4Bj3q-05,"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block009

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block010
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨473, "4FOX@2j~OYfPjDluZyg)fECxrk)FVSmB*36;!bTo0t;cPBqARLb^=w#R768GKO+DK!72ItZzFao[.luFmhgkhKnL9r)n9X2G-sB4%rg~&SR[!lEhHR[c~OE]pI9UDrJjngF%0^Cq-UWUSRxXRQoz9flmPS5S625mM6WcnlH/_]XaL*#fP)!]A110xLlKS@kC#+U@cfFQntTKpFlZ(Wm-fNej#&,=ni~ip@Q9mf$PbYjceYi5)m]p(k-5tr048t=u8m4jiR-t6;G/D:2nHc@]UixcXe/D6L$e61A3[@*5QDVk*MwFu,~b4vnIW0hD6B!t05MCiid+]!;uJ@;zL$F_wN-Y=s1gi9:&pKj$]36s00RZTP*Bb^AEtRKq=d:LgAnLY(#_LV9H[Jye~:jCQ~&_Cf/~8N/Az9&eteO3/C8I&gaG5@*Zg.a&UZmr/GgVMsaPWdLLkwDjnGwsSS3g9,2gUWWs!nrpM&sA3xI.V8EGz/G846i4;OR:Z*y5dwSJy;)/(RIpb%r+ZhDgkaf&fQe/;^OhbjUL7,b=cRcz*3KnC6y1Q?Uq[@uaTVFWU_?qF%*:ms]XlE?s$OsNZijDdQ!BdL%?wj$w^&e8-iz:JlwO0s(a[Vy;f)EPnpD)#e#=y#2tlcJpLF3)MK[8#[ok-9l$$7CJO*xsQ%?MxQRimd-Dl(@N5bfL;*DWN:1F!l;SXXnE%)*-kO7PiWC%+@14m2p9:*2l:jXN2miwpa-Rb%G~C2OJ.vV#[.~mUBUy]44^*5jo+MW#AyhfW:m3P5_lWmi8Xcm.TZhbxLeo06~Z%q8(!8jjF*hU6hM-+_2PB)?JkCP!2wWDc9WAoC:KJg#[#GKfvu.5J[dGlwjdl00jX!P?&=6l5#,QrtAyooN2,9[-F=M;dbwhEXy-J:JfLjhZ(I^l=xBS$d?au;:IsMfDk+-2LTyU9~p3ExDwqji~t,mOgFj,bP~1rVc#e+&o59Wh&fXm0lUr?Ea(IW%UrFuRuXMc6?AN+!x@fy7dvO;)=dLpUJIzPhDHg1B/d.-jh.@5!rRS^k^+~&Wh[WOSq57Ea/Yn+ch[g$:Q8)i5Mo*W1!EFGgAh+A!uF&9)q+(KNe@l20t[ZW6U56T,@]s4nI:K+p8*Cb5:8+s2naC=)5G9ChQbIWuqiU-1N_kk!5^QVU8HA.%L4YRCMI-Ig[8xih]4M!FkAeg/o:%)22m!&a)X%ruDfj$21;YJAOrqsOIu-YLCR6DORp%bxj+ChDOLpbTrzkR9ixE:pr4#kOU0YJzbk.!q;gkjCy;D+&qYHiaB;6PE&f2%wNL-E9PH^26.p9*d-)[F,~-=Ay2^Z70oRi7wf8lYF)B(0[L^vof-DivJ55YcSnMeux3pQ+ea&S7ivk7AzE*~8$NkbWdz#7t$T^WHNJUyDOV0)*BmiOQum~~qvt67rIH^B/2H&x:(acLgJIP3hUJwJ1kr]R0LV9.SD;S1YI29g]Z%Go;2qB9a@dCb~?-z$.83D),B4qoMste^0msC6%uV_0T06-Mdh4.xkLlJ^L0ARQIV;qT0I.8K:DfHIEf?g(IY[d_yDU6c)ljJKL8-%6d]xB%1C2+G&XWbn53D$LO#v;X5MRXGEBnmZnm.b6[K=~*KP+[zaJrSk0@K0WyijI4/YbXKdgd;Nwu9NtF5e2.G]FuQR?o8nBO#fc3N3H2qx1_/Ich[ggcXybD5Mnvz1MfjFgAhh!wpbhhk%A9,PGLY3SanuOJc%57kca?W6mrzDg?tRrLbc39&7AX;.[Sy_5KZFeDO7=li~)])Amj(E]#cs:2rNKn1S7^a008KT.3MSpR1GiTSPn$zVi#V_6e.9Lt40omzHAN%,Ps%n;!0RYILhM?7EM/P@d[7JP?MK8%_s8CZUm?NDuc%TW/;LF$@$fwi!q9Bm%0VYa!^?;hF]hXZ3/FRfvDi-01#XJ3RCmooTJ40.^Uv89y~*+xw5q9!H&u?JNk=*#j,t5b;2u5ea&S6yKR!R3)SvSCnSaiVO(:OkO7B/U;9iP$cpAgMOC4RZQxqO9rfV/:]N6/-Q%/CfI*G*lOx[tqDsXO(+u;.?I#yyiBZ3py#WRxqG#j,SP(%3/G5cCf/lVbtN86e03s^!Xao*Gml3-oz.[4k.bww)V-~3#xb-hx9h~G#nhOJ*P-5f03=3X432huoa:C..BC(*bU.D4$tlwRGGX*GO8i70?AtDsf,]os;TeuOb2/dr_s@n.Bq5vmx8C=Eb/Nz&F:)I-,zz@?V?W]M)nCj(4kmOW4%n]FPXsVS202DZK9U7FP"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block010

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block011
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨665, "4FOX@2j~Tvz.@[Uk,;FkfC81r=ZH6LfEJpS&HRXffFr_a(bUq!;!bTpfD6)&rv8M0fDz%^qp78cARPh+CM6?yLqt^600u,v00R#r%6=zR;hsU*YbXP=uz_L.i2[aY-hDJ+:%stX;3$%3#~3An$nYVoYbXHyvwSJ-KxX4z[rCbYCai?kpGYGa8wz_Nww!bXq!alG$n/+t#IymMbhiAI$@B2zF!/kLk%M,M&^o0gn;^utoB--IUa.Bq/m.6hbYdM1075V)L(R!m0q8[*d$5Q-m9[b[ppC*dBqwvWo9aLS1LhB$3$JLbi2y([s]j/UipByF0TjCMdTC;-vIO[aM;ulu=[_VC00R[dtMkF6g2)$-825!PcreVQT=nOy5-pr&(3ly;3hTiaKt3#xgx%)^ZpZ/$IW3_].nLfIXtEQyhFV7fbx10Z5XgvRJ_axAMrF%Crc,x1oiV$X*MtGP@n6]W:qB(Z%7i,yYbXKhW9(z=G015wHL4^2fTIMYOphInG@@jLHWBZMvrv!,uw&8bwT!;)!3LcSs7.)2AlOk8G3n2sY+-dGeNK.w&/72iCQRTtfP,MfAyBMdKpz5OW+4!_-TeZybGD$ZzyJgX%z0/BVhu^N9z0M+2Si9AKNOGvOA,b3*4kWvn2AaW$P&g[t4%P4;n~u)z&:=05W4n;y(k0&P79S6,C*KTOrV.$BsoIjbT8RK[2s_66(p#FzlO:^&5%XK=m/MI-*dCmn%YAk5J%C~$MV5pWuKo+YeA!qtU1dmrm~8XrzO(*63@v/JIKAW5r$WK!WD:lvX2.!f/m+y#B;vVC.C]7l@l.L&%,:;DW9DP5&*Ts7RE68l%feM#c[b)-,97I=-O&%G,H/YeZK;4MKVT,pqcYV;9&2GgaGB(0^;jGZ*y65P8qVZzlzWZ1^q~:fI/@-Ki(;=0pytv:_Ryn[*O_[1i5LIH,G4oIZ6wn5]Ju7Vi-4G*JvenloMokvTX$-y&_KT?8];s,f+Z0fFL*xpnc]PGHp7JkS7F7MjM2/CXdLmo:-(iB*m8o5JVMtoP#2s@+,wJ6kkmIkdDc:By0/m.5#xv,pR_ngVFBBK?W~JF[o_g08qb,*uf(p#PGk;svC;FK]b9CkZ~2e2sS*(ZR3FWL9k_.I*Sni4S?,FGt$rkN(h^h[HpoM$!0L#Txbq&@KDl0gk;;J/CbC79+F^,9jp]5L5#I~As7GvZ#9BI.3X$I10GU.EtKDc*!j#y*rAjXm1l_Sh5LkFdJD@3+qvP7d75H571K!O-C%z:sXwDoSs(xbJT9RK3*42V(uz?e&2.DfWParYQVCsdBU4tbT+mn@0)t[^x8%#DwJ![pWHN&GQGUOU$G]MODe(Xwmxb0:qc^mG8b%BhzyLq=:3y0!W8Al@l==[@kLJ)#5%SN3(7*?bVRXVqGa/&$HI%i?h*vT9u%ZxixY&R_g+7yCffnxsS?zhGGKY;0lNbp6H#[CjC:.i6+kg-kN_#3Dagzh!7mP.n#E2sU/!*v-!1w;GNKR]D2+_a5FmkL20DzuIsvZo]=iMPNRb.frtdVhV]7_3S04Ka8T?f^4+mqGpQCNfN0AiP3?$C_N00h:fD/G!=LA(-u]eh=+$WEYRQx8Na,1f*XR2jEOjr!DA&kh+JrcD*r%J!rrFxX,cWg#3a?29ds5ww8?xU%~8/CXhu12LlBh[_[~E%(?AI2MkwK[ai5QHA?2YeqBYo;FpU4FLwhy58_Z[QW1j(#dv!FBDqV!T=sM:!LgB46f^EgU^:z/TiPo[+?_D8!j*PA)a?yj566a2pKH=Fh&v9[/Brwa1noyBelYU2r,tgR1bgv4HKyX@zs$(BQgMkQY6+vM*u=*LZYo3K$i]+A~A.egFzg^I6g?dYES6Un=^7*Q=6DisT?7-l=tlN99g7a=/GO/2P;&W0$T~u?lDOw=FcI,J~uKc5RyB%B!%1Rx2]nL&(DfwnKUxCAxAkSh$nh49lAO^[kcxhEdw00KIXE97&Xc?;/2Li==W#S=[o#yaTw*WKdvZc6MEM67^$WK,S..o1RHiH1&1MAVvMn;FAQRD&5B7!QXAjF!cfvvF)aYa[%nf)2f~_1&W14-PNgv1VBuI01pzpeL4oi9D8ddd6cN2m5(r0+q5uKWoG.FymCx1l?npEvnYHF18m/!rdwlD^2tYnj2ZY@]e,4NOU:@t,h+TU]dqe?O#Uem~Ea-6BxuCE.1qQ;@f!T/&&Zp);o*CwU?j^~nipGM$KomPL;Y$goPTG/4WD+m2O,BNB3KdTTHH8!TzurhsZ+-OF0ju0qc3bPho*V1rmMDr,;mbI]bzb1?&;]2R0Nt.Y+Bu16uf5%[P)pJbu$C$G3ER0sx,_@8F[yN3*@Yxat$#n/rX[:TOrQb]NlXYRCqNKvMeB4fKLCSZM+R9C$$=r)Y?k1+=hh+pV8QRTz;T4o#.E?ztOzG6oJufo@y7Wcbd5rw(jYMkkz+*&0Q5wHn_;wQI6,pA@:;^de=3CeKmY;$U6l;R&ao-,NF@[MwkME.cI8N_kWZ)OM;]yqJs(T*!:EsN+c%!ddBYJ00D#~(;.F@s2fT;DCX:5*Y#=ZBZ_;uRKonRX=,Up[W@n49CijSzAqV;rQz/d)#1h1S(l=1*cyrd4Py?Rer/]H1H*2Vkhy9;8T5TeAO$4:iW?P]Ic*[*&#0s(rz#!O:*6]cs0S3d4eozu5(PIR*bQ~?Y+5!!PP03pnaScWoWsB/6r_%~_T1Hu)o3hw&/MD(K7I0gFP)?C$)#P=#009OvM;it@j1+(+#)/WL/!pd),=*U?Go9w.Mz&04S233(hZDI9pnYoxdBPA60D.8*]SMjWcA:P-D6@IYd5AqAR5K[TK-Zg:5vf0-[.6feQBLBg+6$5TEJUT8K[I&-)kj/e%anpdDw+?2+1L9@OS2*v(j^)f^LI^nCenyOtnL*-Y_A.2XVKPXVrygdQPmY@47He/GLkTP4$7GIj8a%m)Qi^X==#/EhWfb,2[r2=5Nv7n668U?gJDOeE[T6@8v+:$F7cEEloP8O#K2-tydVwS@y](:REczyq0Ja&7B@GMXH+mFtoPnbV4*rDWvkfjzyJaaW~5~Y#+q=W,Bid2Qz*gT(9C,G9+lD).O^qW:_?TEs34)V0t4rPd;xQW5jKDjNm0s$u,g9Gh:#@flAt6Ox9A$nYsv]oQ/4VR,2D[kV2~z2=^wpWe$x4b8pJ~tWD-kqQPH$Z04"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block011

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block012
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "4FOX@2j~WwfPjDuuZyg)fECxr(bUq!l%RkEfE^sc?uycG%8,BpfDXpe(vI%H#ejednw9X~h/70/!=SM:z.@[wk,;FkfC81rrv8M0fDz%^-k$__fGo7DshH=11qY44BqJdnRwyPVL?MQ1A0q$-$^uDBry8)BEAMDekV]?^bN%r8oMu70[&ejK+_2P5:qAiG&mc!IMK3?L/phLL$P%&+v8[q1-qE_01oBClD7XkVB]Zf$54t-O41syxus-(0KtZsMv1Y2D0u6-4O4yS/KqLt;b&PC/G&T]1TyrIt=DI]C6(4~;uCF&%D-f$B08s71!e3GVh(4A7DRt!)r)U5MX)UU0BC&vk07Wjmd,oQAqXhGlc.GM*Y~[d97^(^^@bJJjVN@w7f?PTt:F#Bb=J0!dCMrKH$?aP]B%qNDo.Z5crR/:algD~)7=hrRB=0v]w#&x~KAEW#HI#^*a;&T+KIXE37/HSOkvnN16Xq,i3sxsa5RfEF7uuSm$5gC?.OuY$=nI#.hvOhgf;;;(7a2D(5N)Y+S:&M5]xHL5CP3MweeG0_NRF#vUoqXU*MtUcp8*EfqTYTO*a$Wp(LNsKLqaeh$1+)S6TMEGy?huj03gO%AP^fI8+V$)$aiFywBJW@lt2XbHm9RfF3Tm5A%y1]Ej5=n%iasstD;Rz;6D$6i]-=^e-CRrOS!oUf6ry,aNb4.7?h*R:R%7h-FX_2%P0K.KO;-u9@b8?f+a5bXCrbKXHLAZ76-8A*o9X#@=4lvL)7^2JiU%Jorw+~kY?-bHKClcEk;dZg:PuV5(JgKdO)^@YmSiP!6g9?%@,+7ol?XhX6xk[0DwWT7@qcYOacvoH1YxJun/qrBC[7wccUOp9$Xt&QyC(OKgbg*o1R-/RgDM0B:c@&5x7R@gzk3KLNEXX,m3(F[/6/ADkvo(ZM5aMh:o+HUbJKhJ49?zSQ#S=G!%m/7@u$;OVyO5Ss+CaC-hlZ(reiQ$PpYU![/qCoa^tTf?E$ec7%IT-o1q9?6nW~FAy,4q/YkBOTNUEC%:tlJ_1X;3#@hD!323P/CXitBL)iI03Z8_eVRbH%(txR+Sd=0:XqYcALvj/;2?2JYzY;xHiHllA.L~n)%wsC1RDlVHt*R)vdA%6mb,[KegOu,).tDd=CY?x7bfd-n0/5Ug*I3tmozpJI,eI8LGTV8H%_F!5ukCI2uF@-00GewsCYA8iIqxzYbJ-P$rl#&#S6hI1opyDqf(SW.n;/3?/C46Nv=t27GN@nz8M7C:Ln=#WCU7Dt;ZU/Nf@cfNyZ6y]e,2t-+;dN8A3Yc&KQV31P1_TddI$aE!ck:gZ/qoAI8SuNF-hgKn^iMuLuUNNy@POat,NOZrD*l$RjRi4c#@FHkg)x-L!*O7,5lio=92r1RDzePzMb#(6lm[y]MNxk8OltbgExB?Z[Sq+_2QLV;o5rz:Jw)sbpwid_%Sb.:C*3E9%w]gZU2IQb!@yrf(R6jM%3XoT0lmL0(RA$/g%!lp5[kpGYLm5kOmw#hBoPp7N4dhH3@XL6$G=7jw&XA@z@i2#(7H5FIL6595]dr2vrvuMvvm&w[C~3PuRkq&Z-YhAR_1V+qv.0/^=q0vE@LqnpmrRG:=?kn49nc0^GBSeOJGQ#nlFXrLh2n#&+?W&sAkk?)&8/m.6h6ODM/88eU^ku&,tZEOM!8Eoo;l:l&jAaYH,v7&=vdLltccpm=&8LC2qLH^_X)I,q@5+IpWo!MT!O7%Sv+@D+Xw1~~]EezPND6B#D05MCixS+Z~,657F#XJ+[fS^gOg/u0ENraLhkBL?1T%)[elz3~$YOYKr)I./rf*Tp13QHao1Ruc/b(](?IcXs#G2aT2(6C8&)PX)fG@hnG31#JJQN=T6NDb4HFEoRCDalq$6Yc&+D-XpX]1^jY?aL9UnM&rsKp=yrz[YHO/~@U8G[=2=7!GTrUr3Wcn_[n?I^vBDIf4IH@y?S&XNu7v:#t:Mgvf;35j#fO/V$[I.$2(pSUzs)W)WD:?+*DT(q_]PRhdAB#uD~/hFN,s]1+m2C_AYn2gYjaP2O+:DF7h&X76mOy^DKFPZZ*q+ua!zN:Kn49-E(@sES=dLMMjR.cCHUm@h%yrk/ny&^]qX65pM~k=!,[]kV/gI9zJvxUUI!=&)LD;mJ~9X^9l?fi+084E^oc5NrwSNO_O?gJ4H3+b$V?/:io)6Gt7#fFRh:U4nYArNTjzWM_N/K5/H@AO^kPU[D:Y)E^o^a!MP)vD(2x1Q?R#h!21O8YDedP:l1FNGTRH=Bj_)vpfL=HJ%bK9UE_H$+_uk=J/FN@6@7jN+1D6ip$Zd[Q%;22]MVtml&kSl~e7iC?RHsF=jtwQ_(6.siIN^ZAABA6VCjAV/F:g3&9W2&bwC3&s?;!(F7my%&7oA,aI~#hAiRNHlF6PydYwYnhfeeW4vZ&]w^gU+=6$kO7pak162bMs05-xM3fFthKcIx4blwjA[xdI#$R0=2H&0_;kiFOHWXTH;;bQ%upp55/@bHIfikpGtP9HAu#B0zc#OHBb(OSVC4:)vD./C%!3hqNq:dF!246s@QI?hj1c%g[1!wkcB1Q;BB!&Ir#yf#1)MY(@XUZHv-F^D-1%vI*c3~Bb?f7/a8NjGYuP!&z;jz*EGRZ*]+RL)E4=#vB5xRds]r*d&v;3@fAMR$c:e7(_E$5A&Q[Kk3q1Q+z2CXP;I(wSRl6erUQa$9nng5qWOE!JETW@xk(l2Z#&1C=PlZA#^?3/W^7VZ(jY9_Zs4c#;bHkg)xxj9G(uwt[zxf4J?fdhy?K-!_q35_*]$#4*CN9blX+iV]oj4P~YjJct(QhOg*3J,vP/XT8AAdPDgEF6mx5C8^FX360WNSaHzTREooEW?8%((]xPgi.+~[RnKQMU2]8r!#:lmpH$HU6@$Ci4bZ.d!iy@Zb_G&;=:zS]LL2@Y$2F![5pK7yUqZBAOs%;9+vI&IAS3A5F7?Yz/,uA]Si+$]@oxWEbxefL4Dz&17^5~0m2jAYWAFHw)*gZRvy?i.Rqd!UYiv[+JHz([Eta6B-%z~n-C=^@F0l,ZdD%Gv67NBkR%0_#8YDH8frl#HF^hCWic%PeAmO~%i$o)0%aA+Cac7Gp%=c#Sd6)$!MgY@$7/,%5MwP~-64BVTxn)0LNZYMAf#B)zyLiF&OJzzJ.8iywvsB9&#=E?U(F~dWj#[$L3Dy#G6=E65dq0iz;n&umdmq~i2IX2RhNWe*6K#@,s8Z)@w*;Q(fTQXeV?C.G*C)8LJ7v;-scJpXspjABb)zLZ]]mPctB:z(:@yuW$cdO)+b5[vV3Ly;d00wX8uq]7^hBU1D9SQ)ZbnZ.3@cHxvZdSH,)FCAjW8n/AaC&+(&I@F(c25Bd.PXkMxp-0Nv*sgK3FqD0wpg0R8.(HtuUE]d8CeuqBcUTC4y-ff~Ilw+adoH6CNouppeXaVWvU,~b8&QoD@VNnYXSw*+h:10gw[pACcnSRXp)VijD@qJ#p2TgUpP4tfekxgDjyoyas^Ex,mqr36YgrNsFu1GS82,pbsZAy9gv3bvH/1fMhehG2Lt=7f6gbI6@DlwGy76(_bQCAacq#=dHS/^A!92j5@To4nx&02Pn"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block012

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block013
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "4FOX@2j~Uax1fLqfCcG;=ZH6LfEJpS(bUq!l%RkEfE^sclfQz1fC%vK)XcPi1p~(4B@tvsM.?#IL_WxXKO+YPAwLuRmxb0:te@6u2P@l0rS5AexY96S3BUl~I$vg/0DkT3Pxm#HjUxsM0S3UE.3/R[;.E8Z55s_b%RoV_Kd3Wam79A*Hawb=4tdB37,8@y(X!A,ntM;x6uG40q)@wHS?&+Uw$zSd!kW&_%bFVqd^uF$xKK[FGS%dE=Bje=(),PUjC62fwFGVv0U.k[JQ..=SO::cVi#V~6Dk0JBTWzg-T4Po00Jp:NVvDC6e0-$Ph$x[H7P?=C#%_Ju;N$)#V)*_xK#iEDZ#[&MFJpHYB)Y!1Q!1wGciyAL]m)9nMgx#?lBUr001:7p?EQ9+:NN8l0a!+DRMowrQ[[.1gM2h.e$c&pX7mk-hL9qFs6Y8i))%=f6$Ntsu%R~2sRAv&7-?5L9ih/Hirg)NWl!VC/kep-xtBSFiGqV0Gc@92mtNH0u8UPahFv15NtV&*rJ*MjxbB?Y$T(f6ci&4ra!4_K];8gQG.nG02Bn[5&-Onsa^/k2u]IqN-Gh&00w_V)qp]G9m_*H8?Ba4(FCfd!MOcyTt1&K*+?u+$q;y452g;0QROV-2=HM:I(IZeMT-wmks=M@X@4:1i8vs:@%0PwbC]n2Z!1PwS~9*lZ-?&h,+0Q$9zX6d=q&2O6l8O:rO[-T19xd04W/ca&EjYRBw1WAhhZat:%sx6!Q8;,8xCE^+pcT[d]YRNUc/WG7)CVN$Z(GEaa6)wvD(2x1Q?R#5)Xg;g93Q1pp7%MkU~6o=Bj]oBou&x#AD(nj*s$+p]Rl+!SLlOFp9:4Xh0M=9Vr0cR2KFTcgR-rc*]!5HdcgWYB)Y)1Q!1wck5?Xr-::?KiCsJu?9qTK?lxoG&Yplwl.JVypewooA8hz2,pcPUF?LHH)@dEj]5L[pxEJ#4/gp1g7*S%n6~/xOJBeU;#UujSpf8=EhD@QQJ_j;HWd1322fZCw.nVB%L:3jff/gw0+a#[3ABw$*5D9qNiUr]Nq~c3B~_4F)C3y:xUA-d(E#[n07ZHrZwTD6JDs%!J?%n9nc_oaf3Asw^Edr]Qa=~?YW,t107gL_AIcxCeBO7aPc0I(nFc9C6.lIn]Ii,%T!DWJl$oH?IBm@L@L?F$cDL&2GUGxCG:ZQf%n&#p=[fV?006-n=(A?EM:L9C/#mO@WQ:6YkowQ4W_)nJWdz6g:IV9kI6%fJ!+A/!!I42ID.la^C%;9rp(+HlZqdyx;;vSw*MtCe?^!P4v8VlpTS)*xK[WX/f28Z]K70p*w!Ni*HfEnRfigz#/WGHEIo!)pG$&AeAFnu(v7&=-dLltc1S0;dDdMn5zf~ZqrO1e4A~~V+dF/j*k2BLq$qFl_Jt/uM1/.^1%%O_nBuO6)I/9G20D$?G9^?n8Se2jzj&6K2bMEgJmE-M@KC65S]~&5OXaEEj:C[;IJ*1(SK@IQ38R~E9LlJ_J0ARQIw@P,V!3FIU6kYd_CzU7T=.dCq]drSL?x6qv.S%UiO4weIu6#4huc$]4tMhHdxAJn-5Id_0wZhTPfj*?w?&-4u)/)KZU^[GK2JQxZHs4+lXv&K3HIxIFb3=Vhlye&m$qS)U69~aR%oO2/PJLK^.aW4F0R_SFd-#zPkJQnpf(zny[3_1XkojH[ts@~/r=Ep]W/yq@gFFyJFp)z9QhlV9hG;$dKN.ek9LfpbQWU.#C3g2nUXU*Ov3H~v8Y5k^9#PGql;RV7M(A[P5P*E&4+*/=[%-huV!fA=#G5Gy[*R&p=humY$BC[n5Z.e8Asx]Yn3jQS93c-7;MgY46Oy&n3Wxf9V.e[D+SWvP4y#Ee0~W61k8Sngn9B8i903NyPMXE32naSDGH-@QMgNc:2CmFR8GD+@&iO,%:%sutPz.KqfO7To1a9WC]MUa1e6zq%j;=SzBE(w10N4NmU_P4)4G7NGr;a,-5dZ*WO,Sh]i@WH+Cd.*q8N!jQ/M2zNOfc$UZRe/^ur+htVdbKjf@m*&zk#!M/VVzCB$5AtPol2UaklPgIqJ^[dgm=u=ya9HGWGuB8S)r_8VV1TQ0:AiU4WzjDKDwzAn$TQT3g1zo3@5VvWDHd(SlBz[z8#RdaaKVV4WI2Ak?$E?z9UdZgUgv+_2PBKgZeI7a62/H2SYp9]T6SVoy]9ehh$vf,@MtTt_*seT*lcmN!e@J1(WA*ZyJ*goI!mwGQ_$Cw@u6dmXG406~nkfMEClc)Iii0^;1N:8veyX#fD(ArL4eOxt:8j$B5%l-=MnUGlA/2;9YRuZ+Xzy[r!W0RY4.SN@pb&]!XKgJKn2Pj.8dKgj1,c(K9a.W[PN89u]T.y56c10cwICTAqq8oFm];4h0QG[hGhtB5p#HRy^DWgbX_(_^-Nw&fmqiD&=ba.xAxEgt3@C34e6h$86o$@aNKb:X[wbDxg$.&kJ_KBQ6e;D(Z#p$G.fF91LP0SM9vb4+BrPRe=pVBuI01pzpefI/@-#NMj_6Opj0jT^Zh0iY%lxZlD6*$U.*DdxLpmV4/Qwt[HzsESYz]E%B&Xk/pHWG6fIQ+@~]!Fv~j3sJ@Xk48CA[eO0]L3jcG67WBuScG0e%Mom9UJx0&WiFB5(BIA%g-IW20u75Gk(YEPr@wo-#mJasOXx=dssY;Mz/rT2%a9O?#qJxLR)lY2R$_$M9]:O[mc/L#83u]#2P(jU2npnaDhNg3c;g0v7;rXKjFx-ch[,hC:6zUidY9%^5qdN$jPTpYg;KL0/m-,:!azwAcOK+@ENQq!ZWPOXpA?T[;gMl1VCTg*PYArCS!4.D*m4N=CjuZK-grT~pauxDL9k;*qWO:j4TB/JbwtVnMhJxy+xZ9P-Q$=E;zH]&Ij.WR&tM:obq3kC0EFQ!MeF#j003evut);W4m1hosVTgs3cKctAnF8wf?CTU9%ldSqOk^w0L3o68tNeclAg[76AY5~)uIW66D.^zl74TtCCf*oY;Mc(XElc&:+,:ozmyXN.tA36Z.C:r00ul"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block013

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block014
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "4FOX@2j~UarHFtAfCr.g#;s1/l%RkPfE^sc:4&$V;!bTrfD6)&?uycGAq4?gCnhB%L[7yO2X#h7e10z;h1ORLV8Gm$7%)@U-^^.ulnwSOlmLDB$Ts&iu9ox,;9:*_k%L?4dj.LRGM7lUL%TA:4k/NY5MWEh0FK_/w$W!ON7wf^egX@11!S8X93EO6f#~Q%!J.Gx1Du8G!mR,Y1_e(gdq?xG7r6SfaG-S^Wvj?TzyJaabgsieE@TPYw%[p20A#1LJQ/3^SO*7GVi#V~CQ$%=AetZk-T4Po00Jp:k#TQCmqZ$=8d7@-pwK3qSw]xr2M$g3g-z8dsQ]qZN$+o;P/Uf7h&lZ/DRt!)xhMbz*F?8ps3?:#w1aA5:W^Q7xW8!=LJim:n0ec&7I4xH9D2Sp$6v/Wy[Zoh0RqG:wvZs)KY(qr]oS?DAlh@9B6e)@v-foP&uI+AqTAH+Ox%EUC06G^uKxmdJ4[Y#Z6;q+GM0_3@~tlw3%.qbLR-&;.51CH[~(-RD$;Z$Fc4sSCVr3R06~CghK26p0R]n%%td#t1Rw@Tp,xf+l1Z7J]yR[02#XPFqCvm@M+r^AiU.i^i3B6ZHvj.WGfE%[HOLvTPR*qXF9hJmI55pX72=/c/l~QxRX0d:s~K7+qj@/h#6iw~I1S!#?7ud;2PO_S,]cKPDF6V1:P8Do2)n]fLM&,1%PM)Ulrb1M00s+x0:w#4.[HhxZ0VTWEU:.iBq!EA#$d/ew1Ecg%RVP5/q0nz2EmrOw9iJNlm@2)VUhPWbX%zWS4VS5dqlsPVrab&2CGNyBG@KQ9i#0WeQ_F+cd7x8gCHQl%+yRD5$dHN+fS$0V^2a-vg%5[pk5%uc8#]B93T$XQOuNJkh#4n:~?qF0R_SFMZv%TrYo5qA@y8uBEiV9Hvj-7Q_o~n-NV1FsXwDYSl^E/a./JS4WYg[2tYVU2ZY@]kz)t~E-b,2C$+?Vk+_HM2(/Vd6+]!-fvDi,01#XJmIEyyt4pIf4_7YWHNe6:$_O46dq%FA3%f]n5N$55vDL&H&+,ywaP3RFT^z*EO#(NDC8[cn)t9.V;aUR+L@=0H=q.D1pC2)EOfMevgH)ZeH+J~-+:Bc9@9%472H*$(AuxhLk,VC(f.S2FuOqd:00/RbwF;ITzKhiX1Z*IZAvvA5Alv]0KtR)g827;U.IXYQb;pU!AP5#AmO;G0l+;e[+dvv_M]zQ85y_l;H&_[?JzTE]#9,rQ7%l!#OZ_h#^CRHA1RH/KI&i)nwvcZ@)kp!-:^mXs-m*pMO)8OjOF#zS+_hO4q)XUq-f$tW8VxRVVbPFxD=&CWED&#=Wz7u-5kd-jtP~@ZjJ10mfB*nNn!z9tWGD,Fg+M^.1j13H4Zr^2-0Xu.4Dn:SF&__+E&)h4aBWn*D@pt6&Jcid1P/+jYD=_HxkI=LkDNl-=[_V900R[dfPLAt&7sr=rVHBr-rIwQW9g42eb1$Z7$l8T#!#/nuvXZ8zg&w!(hUmJAbH1_iQ3Tahi7pfd9N9?B#ax*qYG0]@c_O10k[tIgA);ad+9KM3;oZ#O&.&bFbtg]s$EzJC=;Z2nzm,e^KovttL63J=$l3D@4VNYFw@89H#]f?GNxKxXlx]]zl&RtfB*qQ9%*6FT50j[[0(&,FK7T0^8)#[FEKu!u/!j~)_?,B2B.tjr2*iri3m51GbY)St6.,6Ykjbk&K.aHu8zhHAke(9/h#wJoVd=tI-w[y?57zjn8B^.J$H*^M#@vE0k&.^8@xj,PL^!gZu5!lgaF;:?_@:#9[Q=nxW)z&)VsMf/s*Agk3Tf9[Ob(r6utrpz5Z$%r4?x[t)8&HzmTgH8]uel!M1(7,jk]5K!h4bebW:PF)aWa03[m~Qr&H]fA$!Ge$]b.C?V9xcsf!6YcYp#b,04[I[d%^3.G4h[E5)B%6&Xb5LB#JfP(-Ec*rp26c7g;udW&%NUJhJt.Eqo2BqD:!/V5G/zF_.C,*oH&r.jZTHyLG;k;4a5)f]m/)]rq;D,zrFpFVPD&=-+QuJ~E7.E/s!#s$iJ^lx;v*)4_u/h2T=MZ5_6s5]7X^(q2PUd=sqq.S7Z]f@;dz#7vz4~nG0t@EPf0@;-2rzB*Yon$:0RS-KVnJbngDut,W3@?W2r,tg91s8iRMO][NP?wTTa-*M1w*=wz;b*]m)HQ[y0xY_EVZHYLbv31bOoT)286q~8g%uco2ABDukC2[%&Q@WqZXloW8byi5Rx!#2I~4MdbOk@L4hx2q1/rC1@OYdwk_x#qXxPt;?h..Z/%y]4dj;-4VVZpv)9MYIKUvl,cf_ZhlK.HLaS;r3/$,vaBFjn00F6YX0aeR3jwpRP)6Yc5),,G0$..&Utj_&sg=Y:8tWWD?Gp[5cS%FDrvBFWRa5XKd9+%r,GVpCcp~IsMhz@bXDwKTmGq$3e@54qVh92Z9W+ysX,Eh#GM4AFNx&e$!BOO-IRJwIVIZn/6aowbwG^07cnB~Ik;oqTZktFj1,n=qH#]f?No,tQXlx^Wzl&RtfB*qQf[ZWi9raH/bPQAS"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block014

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block015
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "4FOX@2j~WwrHFt7fCr.g(vI%H%8,By0_jU0B@tsQbtoq$L?MQ2KO+WL#*_z[b*TeZn#uq?1G^-[AR0HGFJZpC3wa=M]+.n@ydc~LXwXKoVp-$-)82ndvP6+=usY4ACZC_M5)@C[&6!wXfI+Zlua-ZK0u6yS-_BMc5Nrt~OMZ56gJ49W2)4n18v+kr0H&Y:NE2DPO[~ivWdJ-U0SMjA:bl[UMrEhuxi,GQ1Ow2$TR@4v!7@xq3/@9[aBFjn00F6Y0G?Hx3OqYNp5e^%)ny=C/Ol3ABd5dFmVg:LYW!)KN+~S-U[c+q3$Bo+u?.P!wk?WsLZk?vOqq09x+8HQl7e;BxETb(z(KG#t2A/WUkrm3X.Uc?^LZYYgJDU270OTm/;XPDhr9&$!hsl5)wRQ83DzafYjTYZ0H_9ySTIHaG0SZH@$8^A0sr7ip+^;Xr#TA9XNK35KxEEXFVlT?Gjxry4VB5Ht)X0gz%HqFw~FPwlvB7ixV$j+I6]$00eA=h5P]Pv#*_lE%_Je(7XX899c=0oOavPS$_+IwlWa&6Mwf9m/gaiIaMA;LCju[T$Atngq3bJ#55E:wM$yX1oU;^(:~?qF0R_SFz;JX,4[2iT0MbH@ODQ^7IW!Wzi7vgQ14m5GEjQPMA.lut0h#)Ha)Mg5!^OL]Yr5n~B1u~mHoCVn5Righ+3%Fn9@F%u]-/=/ct9IG1]zC!pj=JeuNWMq;$.P;Sl1z;yL+0,me!4)$/bphjJaalU=5:5,UANv3V;*@3526ZBLDzs6PfgIX.!-!gF^6E9sF9]E8qYMzz6;.*M%M)aR4%MCL&a(eJ,Zum2:axfQDos:idTi9zX0V%u7HG?zEA#!$;ylkuO.][xw$dB;PWEqY58bKO)d:=%z[TcQup%*A8L%J4g~ZloESh[h.L,0O7_zl2@M+#ZU:P2k&wWFebfmP0tDfMoU(gIuXAxq0P,KpQInsy9;kTS^Ww%=[^*eQtE&9lHQ,,6--DYTY0zH-]a9I2p,VNf=yXdp?FRFTF4XLk-X^Ezz7tec9K9j!$3fc*1]038$X:&r7.l4IH?e:0E1!8B+UKS1RE,ISumRj%%l/q.d+0i!vX:=DLw.j3KO^XTD?^e001DyJh0%5/;Mpi1RVNZ2wkXOxo-hz+B@y-gsyF*2qm.$Qbb436S-2Yb12GT%Vq-RMOq1uPRbq^gc,vi)Ph7-@!R#~kO(#-5]0PBfMb!Pg)Z8:9W(+B7,jlUWk9b^5C+bk1RGyotbg^4AlNWVc/:qX2*8L@bi-!J.:rL@b%+Q~sdI8^LNEXaIr*iB!&9A2-d_=)Tqh;_CF7JE+078r5e7AWmvn+wE9l[,2si&+S?.M%V,l8P5X-@:DpO8A)/(Qh9JJfqP]/zAgR)5~2sQ%ct?cAZXKA8xBt+zz9s&)MeRMe6kPvJcZcmjNfP,L98;jti1RDYq0w!A&0T:agY3ApJh&NmNhXDxRfAn[$2u]U2a&2]p00*ga^KLjaM~AQh$yE~JJ^V.7)XU41lWD^lF,-]X&AnCdZyF&W5]5_rX[TNx.jf/)AkCPvBd&kF1RDZ:$_9^wAlMMf17zo*2Ec(.O5.SxHUz;A%/^D2Xd_;8KBvc]0u7BaV9DWF]v-XPJ^Zgd/CXhuc=qR~Sk?=gY$rtZi(8Or00Be4Wr1NBQX+XP1R4B3rxG-2SDfOz#%k!-[Vs(KtJs$?A45q#W~WA.udfILY.n9d=T55vN^3=,DgffpISyvz#^bq)-Z1_y2F_Rw/_b#NW.Mpo84_1+K$U&GOZXx3rt$:7CMfKIDgZ&SAdZwWh5[+Xl@yNq=c=hn$%o(jgzb/7wYf%y08~4-JP0EIdM!yaQ9cAZw3T.l2G5WwGWRu.jaTK+eKT7*5J];x0F)xOubSP&-z4l[uf+b86qE~]ye7XpMRQm_4TmIeK-]qv(pf!+Pda3/5V?Gyqm-##qB(z6TC?LJlS8W@ur8)RvP9A=3dY7ygaR,pah4VA6OmHl*5w)+0Z]JZpb(4zdOX711nM6xSMl0[07O[e]sgapczXaJ&&BeT#W.YVF;jw&[E]FTQW,6,0tbq=aND-tL7xkUD:iys:ZJsfQr8,.4-8q[YT/rYn-nkiYwN,bmyLjf26ZC0to#HU5]u$=m]Ap!fE+mLAlmxyFvc$c2Emxuwe6e%HUxfbB~AzkFd;x2+35m8MAf$;j0@W[cW[TSi~s;tcB~NKnL2,u9R=7/"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block015

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block016
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "4FOX@2j~Ww;!bTrfD6)&uKK[$n)0:Wx1fMFfCcG;qp78c%8,Bu0_jU0B@tvRbtoq$L?DKIKO+WbI#hUkeH&P$n#uq?4:XngBptCto(YCql7f(A-FnCnw,6u7SwL*vHzb#HJaL!0UCm@x+%c$zP[d(Eb0V!v=G#uivEZGoaf?Th[Vs&zeAomSF.Y~Hi(nwcfz#o$Av$V6Vg.?2LFteXV9c#-cEI9cj2xbCgyPaHVFw0hTHJ#_APOD)zi^NwF,/wdhzLo6b8:BUH~.H!00nwDqtW5o%d~lP[tX2gsB9g!2:MJuK6/YmeRx0]=HhY?n.!.bOKX~GB3B74:u(]JqcDteM6p-)qnFexc?h7IEA^TQ.RE6/yvMe%ZGk14QIZt!?nWA;iR795@T:OUOB]xdFLDA52vwTXT^#hzl/MI55J9@9c,=i/+eQR6DA3T7hj$jYmGA%xU.3carLK.-QO/BzViS@L##zhxk$W5!DCu:f*5X#9vS)fwHnv&[kSFrrMplmt@D-Z)EVOc$b~Q*g=31DxKYG1ZwsHGGG4$w#lNvY(h+%dLN812FK]/e=w-%!x2^P@.dr%N!MQxqwhlK.XuzTr,7$lO2-MV6D00UC)3SfZ*8pV&XuY+kK03ZGY$n.!7F/FB+,(C.I]]fRS?.~@)mkH_QBtWcqKn)v7q,jh[X[88rp#(vt;XV^]B-$ZbV-ePrED2qvIQ9eud4*t2f@x:%3_T^zL5LT~J222d3@~84Hvr56YzSl)S:jFa[bBljDv;KE8y*x0OsejuXlO~.yNg;t2ml2[J/q3/lI$Bz@y]ZO!s]!pu_jiR$h~Uvv~/29[q,6Jk7Km=j.(Va%JR?Ejlm[cf$C6A1$kTssNajbiC8j3lyM2;J~)m*yBbC=1h/-AKp=03%,qAX0R^@O;ADE-jI9I;(!GdRV@_#[1QyOThJ_U%vaBAW9jp]2L5#I~-RFBx@m;c7D6P;mxyA+w)VsJf310vJ@5eTpCakFNZ6OJlB9?V0CK&:HX==oFnv28jdtgXtRif*+7:2t7v/cxGJhj(rfP)?)L$SRK1Q:/7/1AE1AjA@[RE4Tww4jyU;t1u9b6G%a)y6WH20fVe58ammmK0]dy?AHz.Ds(VK]$h]Zg=_,)i$@.LI?hdG#X[u]7iVWO85^K:NiqdnhKVayyqoaW9Gn4)C@]T6#SE.FbL)Lzi1?Glljq.UV.*)F%0Z_l_LaHxFHgHFdQx(mVg:IB4n+Y5bl%Qi8X+O3Nu!RYZ^x,L5P/$KV:9.6~h-W:h*=Fb6G&q&:rHy1QN*wN;reh=SL.r/NK3yQtsf?z]CIpPN@Py0SPLt2_X@-007VvKl_+@sPOgxf-B%ZTUF?k+HgEZoqeX(Py=$l--,D+uKU+vb$?E,e1j(iy#1o[MwHS7#1n;+$UtBqCWb?)]wDzj1nShxSN6JXgAgzF[P#4m8wPW01mg]e9j8c:B_[.m2gD;80t[Vl&P3sa-DR@znFigkx^4z!8p-kqhd(Z+uuzk8GS%#M=Bje=1OLF49*+,TKOp^q/CXq()Zcx6a))i_uRc11t9m7=$@d8dv,,2fKA+oj*Ong_wFsxS!&d~/XNR24=2;00UyIW.SwPXoDKfuv8$2joV/*lNdeuM:5y[8BG[xU/f+-n,$[k^[6U*dm%io&FSoF-yK4j6neF*:.baVm[G#%9,P/oo_.dL+X=z5jga/s2~fYGFBYbXKZ6DZg2Wl6rPT:E?^qRDNgLYr$.UUtb&bK3$&Qkm![PQxA8mOz-oa:1p??oz;1v/S74j$PwJ0t[UD/Lxos5Mnv_YdLnngAhw%,1EHv7/l+F6&id5ND#-g2%t4ug#-E(i;6,p4T[.N=)3Z7XO)z72s,poM3Z*D+c?b&[U@,/A(JR3DoTT-56356K/s2l*^p2%YwN,Q;6TN,X6pt]67;~EC/)^SyD!a!KSQheFaiug)#]-Uj(n~u2G1-@7^csRxUGl-#4%_Z?/?P5Adyj2XPE&81VTO5(:ocGgb*&t*SQ?qHm?0F5HKMA^4+Cx2EI0e#-mV@aUk-B6N+$4A/0GY5^UEc0nz[+uV75oKv,I65X07ju$L;X!H7dHuSA0?G^YB-:Z&$nb&ywqkoqZ7u/a(cBpuBcWNXSZ06~alp8hA;0t[zNTu!+v0%QmbU52zqfd:d6]?y&L1RJTKZ4Dw_G+z@,bO.%*"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block016

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block017
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "4FOX@2j~Ww(!@uUfCJIg(vI%Hl+l0,pn!C:9gU=w(#nv4pnwj:1;h*kBq9X?C;@T*G(.&pBL[MQba-F_2p!l3F9ji44)*Zhl=Gk7TZ9sUEsPdk?I:X[RD*bw.HNriWbS1IND:@(AHDhU$?bri[uw^?3Cc1S=L&*ZL;rQYl:mcaeE@3%:1k-K*%F?l5RHH!!I8=#K#:6k1V#)m.)]cYC,w60GywuIf!$IEHWP@L#jVIR005!imeA0Qe+pGuaBxW$+5iOfV=Ofq65!(eys:;0jLT[TB-B!b+u4x@6d+ppj,,OPZMBj::AZ&DKLx&lHIxH~Oc#:(LTPK%THYu/uLuKY78hD;q%Gv[2zxJRC,Wo80#S11ai9bn(RkRcg[SbL?re]5Y-@@gOavnyzF/!sp*ge;EpAbv02L1Iod*cO[1oX^5Kld%T7aeSy.]2h5#80UC7/e4B(JMxuW2xgxWoO./CXmKbR24)sRMS51fYr#*M,PZppyzb.zyh7?Vw/vGeQsy20iu22Ed,EVEh:YDFkMsKDdun!24(yNi1%c7.OGrwJrR@X0x.y1@6RFc,Fw05x*=-kjy;Be2UjZ3*aE0mxb0:O&_zs#*u:s5C9GRoiDRXQd*Yv+,Vpv2naR/R~j)WKtZq^rCoSQ&L__JZ1m-=Y]awx:yAX:AxTXuM7_RCKuqmv2m=z9xtVXT49s3qR8y(4Eur4Iw2&3dp=A41em]OV,.6:L[sxJ-uq6ilSSU@G8EW/B@y7Qd0e[=k.wu9GN?R~u=h7)3AdvL~(=ZbDR2,/(85);]iM[BZeQ,,4UbZGwe?YEBW;Pvik0-RLLEaM7kR/Q+qT4IG0u6yGb(=6XH[,VYyilD2BmxbD)i!dC.J4LiV9is,n@&Qh21$KN-kLLRC*j7;D;lMSixGPM2*3asum-Nsg[wvamGB@Xws$swjwYE%xS!^4i;z/LQb@[2QXP~cCg^z3jzN[#(07o]kw=1I0KvY+5N+s4HqvoWx/@xm]:L9jk2?93DJ3p1ee8$RSwJ]-z(Kcjp~S1-0u6?L:Ul*NXwnHKFHQ8z-DCc*6Edq6pb#Sl%&cONp*v/zEpAbv02L1I6aomqP]ofdFiwhR!L80P00yPqf54acM~AQhy#YZbr(RMjM#r]Ux7UONN:y#ufgudWw1O2PMMTeK9+57an9:W7MVZvQsRnhX5p1CI?2p25z:;P^N.RSxG;G5%V(17qCXmM59:77c6RYUGmoV!/us1i_M5w;)gCdE%kAMOV2)tZYYEU427.CY.*NTK[Mq0cM5F,E_@fR$LJKOTSZc(A36%Ot#0$..&9:4^vBff.mr&2cZ&!!8;8iQ@UX)w5Vla3/Ra3l%zN&ui;+@#+^l7e04WRv[zLx4l6uov@Im&ZUsg#)2guwDWU2_QlNN-I$_LR3nM.qZm?/m.6z)LnFQa)*$ig)[NiHGTpO7*sjk:XMLr.MZ0YwSt7[F@y1m9]:OdPi)#8I!4az]C1#05f&oV0$..&9:4^vKj).$Oyrh9(udF!]c/!GK[,)k]1TwL!(/7+NrODCy-K(~Qi51-pvMaGDZnHt(9W1h!5[Cppm@#D(mhX=XkZ_Np1=yhXaNSouC*y3#Ao3Iq$?!VABtyfydVvo,U-Qt2M:KNKJIHMU1J.5-_rh=QbEEulJ_%b3]&53Kw]r~TO$6LG=%Ca3tj4o8aF(I4PMcAN7FDY@t%62MQ87,n#ve84KQ=OrMZj@-G=F6z@TDtf[6Az^GsNBLX]FKNzveM4.?FixdvCh-a*nLhb18Hf=NCPxjH][f$+CsRYeYn5umtkw.gxu0D*fJF5zH^]oi%B2Q/~3q[fF%AqMg2w@W^etRPp!0I[M4nXBQb3gYl%b_^;-&2MD]F7!;/atTRutt@a5nR80n070-4k%a.70u6=.=P&$CeOd]%$cduYlgA#:GOk+,km[NUWDi/YV9l*HmM-Z@Tmf_&L;eC~tsPvLKZaVLIv7AfOjNLZ-Qr.tTSd6+w8_gvairy$5J*?UL8qbaMA0EnhFIq0uc@y7*vbXtrN-,hGijE&&.0MG]8Y0N@DR7IfaORQJ4sTPc6u32hYZ-Vv/bP+r;P@EYX[,Z?3pBCz(z8!y_35NFa!h8?f[cnZ2#=xbPQAW"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block017

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block018
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "4FOX@2j~Ww;!bTqfD6)&jir:JrHFtXfCr.gm%X5Xjk%icBOC/ACnhB%MOAkw2315eBm6%jSzWO^JF-FEUgolZ$Y];7lmLHxax(WdCtAy0!nzCi4M0mu%I8g&TVT)ZNM(XG.vA,3ND[oJ#+8iNTtsn82/:eW7t(d*ft3?D$m$Uq%0OKp;1LyjvASOa*:xoZNK+7DXK34M1B4LG]DbxV8Kn:~fM5[U4Hh)$f[pyhmak*AfB*.FCyDqU5N?,@S7-W.X##kpRK4P#mtbYdSSDt&vi-s:YbXuxH=4F5Thc8#C^SC4Hm1Uq1hnS--!!,d:#!!EJx~mLG6D/i%^yZYJyebexup8yctJox94.[gnK8e3Mj8kqs8hHC*h#k47PlbK00M[9Z]SM!0uAf]3Oyhp[-8+8TMz&a?@;%XFjCr.1l(yDC.q8KAXgeONkBn_Fr]613!GNL0N&_$8!3rsELKi@/~QKnC;^b+wEhV.j/IU149J@o3roOdAO^+02r.6A8*g3s0tuq.k.HHvCAG9xEIJT:W.TT2AfA)MU4~pB4eO/n+rGRYw#f(t3qGxRYRM+&l~1!#D3XF(2Vd8)fB,:/1hYRVp35^YM:LQl2b9U]a;eQ8aLT0(aKpcB0t[bW*rSUE!.I,iJB!NaF6Od:nqfM*0t[nq583yAU~(ud17I97gd3:V/WRh7fB-BNVNoa;)xNV:Zxx]g3]]xDfh*tuH;RS_7Br*;3C1pJsf:/wx:zQz/#v:/Z$dx^F;$y-d.$Ay6JEN.ToN__1^Xk_v/A8qr3C6/cLwiL0D_-Y8q^KJWqAf?2OMk-LYNh:3]fwnx7i8-q$$jrh8SrBfI*8Un=0Wb8W2Mz7f*D)lNA/GZb6~21rGi#f&:r%1z~5N8I/~_8~75wK!bY#/b]1RwUp#dnr5mrBf!Yut;osmjLyXN*MtGRzEW#.0B:OyxU^HyJl8-yPxBpzW62H6407NQu*4)3c~R2U0R^(PFWR$M1#%2:Qs~U6jt*)[g=8GYoiI?Fck7N:2@$ubn5uz7wHn(i5)gk5T0r[-o_J,A,z*;vkqupYq=pyml7eXQ4c%m8nO3AJC_mZGx/r%E0tUgD.mSZOO@!g[vVpDt0D~Up0Daz%1Q:/hVtatNAjA]e)^shb1^XK,Mp^hBHU#!@(9Nc106~f6zrG9R-ADdk1F[rIY(QZI!F+_%9EN..O#e/@Bv+0zON;M)9ZS2Dfh*tuH;RS_q.%yQQbWO:ECKVWo,7HWNI3vm/!d0XErL/1yp4dZ&1C@,ok23)mJHg#j=8cZ2o@i-4C/VftfnQPkaxsP00/Qe(X#(~p6aloe/JRN/H3Df8Lin3[9Kh2Na@1p+./1+BPnt.5JVt;LKV]8VJAteTHJ#_016%aXbT7+,X%oDAkWcdD0Y;*dq[v$uyN_I$%KP4to*7=W7^?F-T%$LJ0fxMF[ah8fZpcrS1#tVIOW2UVb5KKEC~R$k@o&c7,JwvPbS.m&f~i22r(;JF)G7gL5d+X6$K.fJb?ckuOKvDBw+*t;X]n(KaS1;=z(;h&]Dt+Ffd82,NCKS@y7i@0B@(*kpd0uoj*vjMFLcif;~$6d(;F$!T]dkr0l!v8rO4qN4~rurWeZ_:nk5p9NEM/miq93fS&ltX&tjoH;xy4#$s9k&w&6SCYss6I4uDN1df3.x-gDfAjI+.$!^:Hx.Q:zPd*rKzyuinYjUH;!65[OU6YB@KaE+NheHPl:IDo85K:R?HO.-eym[n#FkI6d4Dp.UB=FCfJqkDHJX6:*p@D;b^FKgPrfUXVGd41~)&bJkjG&z=f05x2=X?wWkVhlmZZyWA2_b?qW5R(2@tn&62tS8Fo%QzxHBV4,ZV)j~vdfMct/W~Px^mnW/.FJ,AnXbC$kuy?UD+WZ41*[Gw4[^UD~x3X*s?/~D-ps(qh7.D1o$=fnBWL8AhNM1&@F;mGlCTB3IYwm&Cdz~n4-GaA[pKpD/m;rpQJ:d0W:P"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block018

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block019
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "4FOX@2j~Ua;!bTpfD6)&jir:Jz.@[qwcM[y0ydiRB@tyScPJ+&L@.^qUm?!pmmekkOTz0b)/&p@1DXxot=kyQR0@Hf$Qy@UKfgdA[.luC8%g1^u*VMOG~nt_-#lHYKpWVV-v-/]oy,~bEzc~V%1x)Ps0KatfP(.uQ80cCRV],vdp=^2dz#7vx;cnA:PI%Q@8[Nu(YDlz1OeL42L*,%Z#5O8j=AkiAjVp~a6kY6Lz^vhB]f/+Zc(A36%Ot#$HU+NZqNWHFjmkIcid;hG[PS3Z&_j&1[1290Naft5[ch%0^jxT!b$/R4TUP_U^iysKnC^t0t[$[/,HawVd5RE@3C:D&p-r,%Tu?BJ%ED&e^E448UhRh3:;pUD_t5]2DfDM2s=g_R5v?*,d#%HVbFjh=!uY4=MRon0l$GS90)hCHIRUVgAZ@z*meYx8(?IbR9fgo#sUl%h3wu&um~@MlVSlg+Gbcb8rh1D+rGRYFIUx(S&aO98Q9%L5KK!z5DE+k+?Dws9jFjVMToV3p#T5[Jp9tb?P#!MQqlqm+e~ac43bzj8[;hek1-I(BwIYjhY[R&4faM9rXba_a*1?w(P;)fRo+G+.)d8Qz7CKv/CXmU+Gi^&GOuP*=1OoC6a)aC;kXFee@s_SC@DrZN]2mYpkkgou297+68lMay.A$NdMWrdGp%4bvF:Xq-zSK[01#svrc]i9i@Z~c3#H80N.0Au4$2_jQA[9F8mk&C2EY(tVlJz+QHOmHOh:M]qNgRvun/GaB9etm$N~Xk+5&T&2.L~Xk%gojN=tpt#xO9ErQOM-FYo]kumQh-Y?(=39xec?Ee3yG4Qzhl(%)VXb)fUE!2&pTbFZDPQG(6ML4ZyPXog5YX+=#2UWH_NfDm9hE=2;Vz(IiRg~KFR,TXnUE^SVd)/UH#I/gp%D_WGSW=!ND;#F=vx?Q!F90:2Gk7U%CJ.E4Gl?8%lq/8we#0SJ=M+Vz]UHOYo!/#9[yVb1~wn_LXR*o%-Ygc30B6YldrH@0Wu!9q,63@v;zv#5HN/+hY*/l%N0D_P2VD[nXFA^qYb*k-e/kK2/(t~5&(9b!.q[;3,:@)@l1aMrDz/pIA(;u33JRpOgU8_pcyHe+*/GT(Zx7UOK/+wu/Wh0FdwLL=!)e=SBx**rOY$@_MBYrZ2!1rO$&S1bG0L-t[nTmjegI#rCJ~9$/GKloaaR?GuIU@BA1A87vR[0I_#Y&qG&1C@,*MNf?EoibR4hj$xDL2&&7)b-#.kI6900&a-#Q-G73?*vf3Q6%MG:,Vnqn!]cBsaHawiPHf,&^s2&vuq@4~RB~++!dG31kW)3.G[4NIVn*Ff7zp5@w1nz%q1sA!)!M-K0aAfPn_-kpQs3K-c%-vD(2x1Q?R#0tf&A(YG5HBqE^G*5;/)15)nb-7j_f4eS7K%FinT.3tSywaAhvm6y#%@D0c+,(C-~9;JY:]Kp2P9f9,kKx,J@O9sLn0EPF]&1C~y5dec7X%e_~fqDp/ZY:4a3J4GoIModg]wgg8npkuo7@H+/K!ZN[bS3P0pMyo^AqsnF[tXAK%*P6r#CNR)!*IyrqHIJHaBS=&b?nz@DLeOCP(VTofNAcy*a#Y#7q/$YAOL[Rxz8*(say/n@kqnk01"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block019

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block020
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨537, "4FOX@2j~Qu;!bTn01MKNB@jm[RwySXWHeQGKOzNWE,d)Gh1OSXKpoVVXg70N+_2PINWp=)fB~N4/CXj?biU0V0RG$7k;w0K.4D1RARxdtTxi6gfP(.RO1kip9XNwwwvo~xxvZcE8r1@w9H7,.t?B9zj06_yn)!%f]dH[6RBK2nzYRO$+P]lp8mzD.1=++rBV)pWT(o7=Muvo)JGiyE5C8yFb8?ZKGRVW3&M+[ZrQN_-mUsXLHh/*:[@bS*v~j~Up$09FR:7w8p/oLBI0P6ji[D=F7kQL/1=V$~2Y/EcW:M/xPi4~YVgd]YY[&Xw-Xpt/qT3O.VI*/zTHJ#_016%aOAdqpzann)TZ3+:umL]-7y1Mfc1]W+xvZdT%!1CxULoIei4cZxtOOX^TTX1[%OxB*r@*CwY-ZHg1Q.S^iKDG(5MWqZp-Ja+L4akWQ2Zi*1@6Y,a-&cbAO?~x#B6v@D8@igDA3T5hj$jYLI3~;mSjaiz)y.^qeu]EPLigUhq6#=^9S3jZxb9C5MUY+oYB$]3Q/k4OBaZRdIAg?ZNRLmum~@65C!34]^AUPNvv,XG[@0z2rvzZ;]9=*0RXjff;-8So/[@MW3@?W2r,tg0uTTI-0d5Y470B^1pEnZXb;[or=L@MpN.Ws;)FSZV,PA)qk_,Kg:(AT0R]lS48BSvTYnzTb;xVf7uSRabSQv:heJ&/:3k2esT[Wd*n.wsjkct#AP&_ch_[g;xk/=DL7_jd4*o4_0ssI7y08uf%!1(sw=4VLF+$f6ct8$qV)D0rh&9o=a6UTa0R]!W4PTWGyYU99Y+#v~b6G$S#NZ&u&^Zx9aXQqY2lu7KKwyGkh_iI-?gn=pQK6wD4(/?(1ONaPues%iQz,N%KLT5W1QW0UeC@QRW9wSliWe,1-+DX?&9l5fZ;6ae9@uwk2rw.):v,4*Aiy=$Z;(Z7dLYlpjvt-eYbXKjtX8q?m?B0KP!J#:yu=yJNW7O4w-.5i0*8MV!/V5GaXB2)GvmxwwnwB0ePPKf(LpGIlskyvVjOZ%RouMX2Iut(0grugAi%e(Odo;FOJK~=Pp%[;0s-x2*l/J$Nr5EJSb&6ymp3NY4gdgpNt#,AKs8I,Zb@,I1qSvl6YwRt5)nH90Z*R"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block020

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block021
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨409, "3-^O?2j~Ntm*ju_1OXDz9u?S~Rb;U^L]l;Ge-*(Q;z4QeK8]mDx1k_y06pg)1oS1a0AKPcavMf)c@$kv4&DLw7%PlO2WBOpRgY)=ZNisoF[8!;EV?8r&l$7lu+9z]=BkyMuha,SQ4vzRaA/]^(2xqBq]1TmuUdvEK~q(m*pEz0P]n~qWT~tvSD@#%?GRp(01!q4J]Ec3:siDOCQT,IXgko5b^i*I#aDdynn!R%eRxZmm4Cr[vOR@:.9Cru0R(51rgRRlu.N.gg$fA*NIIC7fP8-SD)q[jV/p[jo[(_p8BSa7cR&zEwugW**J1#aA#sp:oPY-/BRoJ#ZkJdHpaAHKG*pO/EK!-muTv7x1W]F1DFp&GdJ+PLZ;13s2vn#s?#S*vWWy4_d!]9#8&u@n13fU"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block021

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block022
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨537, "1OZb+2j~Qu9T5)#A^W6j12aZdAO/(eK5zk,k5fY3LPx.qcg]ZV/t^%KwPaceYYJsUshF05S!.dt(,P1OpHggnn3jOOw5O$s?Fxrzx&*cewR]qD+L)Gtwxi1lU,Tpb=1^WYH[f[naN(RBZvX-%$8?Ah@a&r-H:24FqRD/=e^[,4$RuZ]N^g=MFMxFlmVs+S#6,!MDd5WE4qL!mJPnRdfI&PHOK+3w7T0Q6XcJuJ$AhrFyuR(8A[/XU0ZYsT3OBt8/h,-fmZ.~2JIqT$Z-=,V/t_hCRlp#hiwo~MQ3axY(2yrp!PZ0TvW%Y20L6pTL8mb,0+(~GMBMrkm_Hfa[b+py-p@nf[#/G@02lcX@YI;b?d]f]kPF]t]Rskgttfy73tfDF7JS6CK!bMyK?1NiC7:9wjt[P%LAVlr7qvk;VKWlY8E*jEX_BWhlT.76/.m#f4sC.D&J2ZBM_JfqrEn+o!6LzP8%P5)V1v8:C6gk[?dthcZ]f+hNyOw4/DQ$[#FU$W,*rfd:kr@[U3OL;N^dK9Ed2/qI)Z(eyy^]]xN~6FoYQnd9#2)n.f#Py=JOu(0B?vDd4UG_mQKN)xySZ+Vp/CnYhJDDNYAU!Kr37VlS/PGNrp-YooEE7Hmo%OMI$_+._1pgXZj=4Q?7Pt5W@"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block022

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block023
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨601, "3-^O?2j~RZi_HX1sDKHm1P8g+A08bMMIs:_L_N5Whad)3LWrEtbM$i)ZdTxh9(/2iOgEsM0dua_uXQmk7(G)x7iJ_(8Qo)?;HFM?m@.R5]S1%bT.!4@XE,aMv2@Hj1y0&*%.C~Nh$e9E=m#uG/twNthH!Aj0G/lUAVIspt#?@gH-Go^*Fho-$xt?R$9,b?8T@D3e2Q]@LxNX;FJ:j7/=qs7C:(uVi@OB5VhK[uITXiagoLLWPzWcUg+X&WBZJ&aO![BDBOsRj;XN-XieSqaS7Af$RfS^zPzjo78*r7wkKix&9Eq)[69r8E:-VM&05:y%5JD#8oa4suO~3#.02lti4nt@fx6;0/63[4ChaS@=m3j%2fV][fMS.vB!J%j~pe_qTQI=79)Ctr,$ON2Z1&(&12d9EY,~ev0nXLj1gL=s4a^&WUm4o]dJG&]:65DhkNhMBH#IzMWJ#XLCblrV30YkIX5^@ORd~:dZ1=2#^x+#1T]1P.t05^X.b%6%]mhFKX)#v$HiIueFYmx_2l9GDjE$#-*EM~bsG#OZvOP%I8q;BjiTs^zq-7x:,/Binx&~9D;E$~m[@?o_RHe~;:1:3/TRyL)ovr?C[y/yD08;0*;F#nX)NmSuaeH4oJWTDNR+XSP~WAA;[su?VUo#Cy3R$?KTO*=6v)M4r1=_4Z==K42Xp3UP-WdQ]EWOd@D6=V2vXrM=Ff:V@Cqy0&IeF*@W/GmF-@qVm/Bs+2tM.ZF@&V/Bu(,P33T5=_N5~ivdx~XKD-FP]7Zqy8k62vYmqg1eG?tV9XdJLp#CP?jcqCMNFL[$NUC._qDaaU(rrX[:*G@^Bk@n,0!OGM38cXRs8SL?vBf@)=a0w!"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block023

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block024
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨665, "3-^O?2j~Tvi_HX1[G5(i0tD2BA08VKRU#oEQ)DzXn-,:bwR*q,/-Tccz=wU1C7:8Ilv5RE5@_2f-7L:pTO4(hjW;G9#rP98pq--t0UcdCUeuftLP90cBc:x;k;af8Zt?J^?d+*KT)JHBCfT$5gNL[Fzg8;WAe+DdQ!LYv8h_i;W]xX%:iPE^kS2WSZopU2&/)oXWusFP]0,Of&1eLoO@+w?s$GI]0#^2?0R]gen7v_@+5!+F24?@?$O)(b9:4)#A:qhvT,h_;+RRHprgA.4UGyXZIog%%W+k8)vO^L_6?igCA4fVHXN_1qqV:n.-GPVEz[Sg^Ca;!=K!R[pVuTJ/3R~B+ySS5)a,4S_*#[bsGLxZ_crz1EnW_Aj4zL=&fSfah(nqjubRAO;S^(63Q]F0KA$TG+KL8W(w$&g(b)~PZB7hBhz1Z7.kTeNn*OPu_pV-E/U6or~#Iz@.B_Av_HeDQ=pp~rB?hQu[O7Qd&?MYeTG/qogo!hgBd?4ws0;H^EgYA40yb:^bfC/~z[j8,:a/9glw4&9zU(TSAzVxU]W]G#XYrgoXfdYd&C:zAFB%BqCky_9M5)K=s(B,YJ8JxZ(HRwnR60&Pe%R)yebDmHoT%b(D-G5vZ08hY$/z#;M-S&$;qaZN!Y*V!$R0&5oUn@dda;Ea?B:m*(qL8hIkB0z$fn5$1j8LTqgL?A)+(=:*aaYmH+zG0V&T6lj7SnFwpzeZy=JOwK04Lx/G(duWa,rOFkd]N%e4p2!Dg:Q7Q#S1VPkIsoGjf~Z0Vf62m:a*4bTTMnP5iGP%gh:rWjK-9$d?nr(d0-JZ4WvGo1kyXpr4l_iXHI^egrQB2q)kI!m:J~TYAi*Ysl@*Nh__t59e3xDBlWNcoQ&qov%DiCCNvilPD4b1j%:!]%v8XK$$^_5S#x(T5prwLO=XZ)3o_3n3jo@2_l&$BGKS4t#(ku47Ts.vt$yr#Iyy=j*I~G+a85FfK/^=%pSgkzXXA-0lrG"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block024

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block025
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨665, "3-^O?2j~Tvi_HX1lz.7S0t4LZA08YLMIs:_Q*.-n#UKWB*nHps6-p=+C(+27?;DL000(C]K=UPo$d-?%AQd~$gx2q&PeCAqA6_7p!v(Y8OF&%UMC2b#VayXpVC[*p6PT8Ooy@4mR4BioOnofI=Fu5ABc-p;7xdxH1RHn&1G$INP#-/bs1hh7q;Cv;g6=k^u%O?eO:#nfshaTQ?yVd;B]4[=NNzZp-NAqcnC3hH(8(6dcDxe^?_w946!1c?1-[.]sflSL]9/(N]0LtK5O2T+ub_=(EB$F$a7a=WCff1$n![]MAF/Gvm?xJ8hWUzoph*:.DacK+&SF]/S6lDWQwvuH[A=R_hGjE94DeM+dnDjaNs4w_NFn@k!cfUD5WWc-,+&GHBzuq[Adw+rF!8?kS@+=_Hl6BXAAx!WnU!25/QhKY?dthN[DYQ+2(!VE]mhcweJ:xg.SDJdP%oQ-M1T$nP-jOqfj08b)dZMdpDpGIyulzq]AM1S4$1,xa+oKNrh!xUOm5(xBqB%s]8!HO67Xg~K],(_3@iWj]ORZEB*P;1B@h?D&2@@/BklyZcP1J:HnN-/gX[9TiD*!^870Z7p*uj3H?Cz!=BzO9VWJ2,R+KZ7STAY+e;mYi]yL[vDL*-^w:lXu-mvjZeo:DPDB[*H.)BEEqn~W,j$=qHiRZoqjqxS)K]bT:b2K$)kh;l5S.p.zf?VDt1AYWA9VgG/%(~Vt*.W2.k~2?w59[h_hDJa_H:8^.;izrRF]/qs/cq1)PxuG)W1s1+Q4XX!x)10Q5(LU3L.uhXX;K!OK$O$^;dhny)/#txCukEXOaAI47rjOb@r$VuGD#Aj!;P064ATjL0%UkvkaKU=)cVu,!j@_e)!@=d.TY9ZOF:fVa(SuDwJ?xO2_aYYibrH:N:hzo(&bM/&#%$VuR/v-d?3ZF02_Zlw--v8GJO[zH=.]]%+y:bp3OIX/zq8-5(yK7(/NOE/x!W)D5b_8(3J~9=wG~$=*pKt,M_Ef0I#tq;i)s+?d&$646RnE&s=ecC7:8QD3@.EEdg[R]UBX2#Gp;R6fafHI]so:.OA.D?jc2v5R@ly02"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block025

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block026
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3-^O?2j~Ww)~J94=@+_qzzL]_0-+/i)P;zg8W92nAs,$bGeuP*23163zyX?eO$)Vpm#=+Ep&G[!ko%dg+(iDM=J?tXPe7c!0QSOl0Z(pzbGxJxfMaWld_)_LkW3~E)aq)BOq=yt3CL%;zPzSO[Iwe~PrgZrH.CD!vLq8j#Usmi00i_76s3CJvWtlQl#R4LCxvfUmiK[W,W00E6K5-M[HV57cp7sbR1#gI@L4~1q^8f1Wy)Y?$yKY!j,3K#0Zpv]fk(XwqyxTBJ@pluxP_r%)A.q/?~mpN0N/oe-s[tVDLVsN!H!mI$m9@LffTca(#~OPY#DC6sbmw+MI,CWZp;-a*=7q%bk;PO-7m0i?NS/]-4$e0=sZ9@G.ajLLAY.#]KT~#b6Fb:-6wPNdi(%yByn_6D&bO:AFC(J4D.9SHXISU+L,H?2;BdLt%B+O?duv-VfL;yjr*a.)PQ^FqMa)lIe1CQ7$pi[N,R(y2(u3%;O4&/L1%F#9l)9of?npN2L1#-l~/F8Gh6yc44KxPy=sLMXMx=@m?]foDh2W!1C5pwOxZz.KvPyWq642o3iLs[80C&Y2eRcVK7=i:boJ8R;!cT$slc8!0&gHf:^8._z23fD.oFT;6!@Z/kgB5t[rcX$PE1#rToXtAxm)N1()J]VUY5auG:5%ksx8)o.J690$)rP/CzdJ+y6xPK;r:$Q#F$h)Z4ypd:2WlIn)s(vBnSU(3L/]Lfr=,).v&#MhM*JHgA*=3a6R.o86cY12!-UM7,J^j88B.oh^na_pi6+TnOeH=k2[rFUy;~IAeFgEd1~5[15pwQ.v?N-mlBNcDBRr2KeLqr2:%3GUw]q#Zko/obtogCz;u_XVk5c=lxe44kaP*:oKj)8I?lhfx$HFpUv%d8txQWm6zq1uHuyGP3$1t(K%h!gDY8R1uveiVkV-O9.$12K#lHzeh44;$@=nqq]bK;QZzCer;sfiseNWy10#/f&P^s02I96IaY5l)~rAhpovBmW5gzPN^TU5Iq30;gk+t8C_$htctmdbIv:2tHtX3y+$I5:M8e*!.lb8p_Se(3/S00(oN^ELLw+C6]*AeY0Cd.opLCWkk3eQ&)[hM*JFbXo*!UW9?M]*l9,4?,L/TF6HNzQhFK,.XzwkGe!uYA@(rrNJcz+O%).EI%NW=(6,(ix*gHdf[7HR.a1,AduDHJY!GmuG$g@BOsNcxWjQ)1jGIF*4H7MGzrA~=$D.V[5+[am:0o6MIq@9KG?BbsKS#zm64k^DkG%x!%z~^PiX_wy!fR8)hGjl$R$eFKHMG4*G9aO(#RyKf:F-+:IeAz/j~3Se1:RbV]kmj-rlGeime8CWFvjdA)fs;WcWLU5OYtD02"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block026

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block027
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3-^O?2j~Ww)~J93lz.1hfCJp;1k]E39vl$=A^W6jb2Bt[AO:bs/KuyjH~Wm!5EKRB1=1[&x%9,eF;_wPM9fP,5=C12yuLDI0$CuK%:;O$NW=C!Fi$g(E_WK4.Pyh;nJm8;L1qu2LYz6P3twmzSM0:J27BM;)pu-/NZ-r-!-(jpcmNgYO~RAsNy-e^QaQK2.%Oob@K+;Nc.2&Uo=NjCTHL/B$=&rrf-Tg1!yMMeBn)ok#)4P#COb!_7af:rLxzHC/qFu/dtpIOST]EUfuOGnCvH#KA%D/2[~Xkz%^=j8vs9D6y&[EiY-oWMfBMY/Qoj6*.TBV6n&yr_?h84:R6PuW(8(mCsm#)Y@xwEsbl?,BjWhXt/V+f3P)JP#Pw[JVkc^/U?cIJpz/K~Mk7VblNUc+p1E(V=4A+hcNh],,K3i_k[eK#W9bkf@cJDZ9nH2Tmq(xo,3!6-HH0D7l5(#f&OlJSA[BVUqG7kc7-4gaKG!KG,4EqOx2-T(be*hEwOeX0*fOe$Tz:s2TV@C,?cjlJ=sAdWFqIRFSGS-RgxErNm&M?;54BiEur7VI#WD-I+mE+:kPEs$xOF*?YKBGTOZ4wEv(N3j-fbD7s:.Wzp1RD6trr*s*0(0z,j?to~GSvtnKm+4/)@*WgEfchczbG:;hLFmgf=m*G@jKPGQxedn5#I5Oo]naL,h6?7/aTB.nn!e,[aQ[YSV-uuXeayU#lPkfsxS~&q!x@ruBNn_dJ+j(qXH@WXbiffQS/Fz!CeEVOju]H&C1z?tRHq:av8flNM#]_:SDu;%N&AE.Pz0gnVUoaT+K%y)Hwv;/qKL$#Mp[P]xA;%(d.nM26J[yOF%Jqe4$*,TI3QeAeTgt/@%b-dA@]@E6@-61f!ZsVXKPGW$e&P;gY)9ua1HC/3,g_ov/OL!6FsBiT)_75)Wc[q/U40H%A3]z6l^D04Mkn4bpu6I!eO6cg=m;40cI@@?kqD&/,jUO6m/&B4l#lKMT1bZ3LVQO2@dk0l((cb_a.NkWIJh?EAXIn3jOO?u(Cj4DJ8f@),P#O]@m*YXX@1j2zYOP(%=Pflm6YZ1s5[OcSsDE@T9?)0mcp1kAPmw]Q.R*BS0,eu7DSB@Fa&yn9#ZAAW*eXeO84Z]SkxYjYNY4[;T=0)MIMR=TWS@,X+/@$u/M0yo1WpTGqF;w-CDbR8)(m;TA#zV8r)v=ITj-phvxP$bwfM=I!SeqauvoTVU.0ehWTo:MU[kV]RpW,j_Zqv!?LAZjMmf@V#,.5M2itatb)ph#]9]JZxW]0LtLK7Rlc!*Xt?PEMTUeV/B)iP?OY;%tS^XHr1.m&~.h+27M6(wzk4&[6&7o0/M5%z6C-,@T1j1j;UumNCj*$:q:Zy#(-(Pq-;.X$2qfb3l-PPS*NXLjD;ncmSW?"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block027

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block028
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3-^O?2j~Wwi_HX1sDKHm0tdO)9~~SKbRr/jR8uoVKOhEIrF8%X(iEH?n3jNIWq*?sy$JzJ%FYt*IQp6lv.2/Hd?+sJ2;*I28$T+&jZhb9ppX-2cbI$QcMU)%6KiiA.IcQvQ:?q8)C8?[s5j4W[T]]Eoip8i3nAXH3tTh@Q9,]eSAYRMJ_:/OBHh%7x&,T0vgr[DlW~;#yk@WUND5!];nE8vVBt&qf@GvcS^SS+cTq;r6oOG:CDKgapb)jtyH]M4l!9C5r.ufIME*y_mVmv&%JL@eFNQ~w03ZGY[LkDF[#BYVw(WrGikOyylHHLPtqEIdB^=N1;uRAr7g]Are]]X*n3jp#3:$?+hktOSdx0iF31JbIbsEKH[Vs]0uoa;Nin%!iPIOMoBoOUmd.,Wzz(GDY3M)xCLNm9JY6kVpF,@tVr01;o=ojgeFRda=2_Z[h&PHTh0RP_j]DOGDB!Ufb-w[@(#KeMANG11BYc?u+9a~I,Q#dD65(CV!X$9$/U;86v=R4+!$ndF6$3YjSPRR~,n$*O!L6-U8ct$hNZ577;S=-q]pqD(zawJDz@YFWN61;b(HApM-r@1ycYs;d?m;S0#Nj%OMTN.x0GG1VmH?D4.fDiuyp.k/73i:?Xa.!gjw.PF0fx*C#4g^EmCmtT+vQ4l?MFfIGa3u#i;X8/COiMssIOJ?ic=MY~I$)f)PVh+%RCl2u1:l9MvH!;4Y@oyBQW+PIk_V$n^A7nSRoB1/C?9UkQ~Sqf,NfrUH3DDpSxPq[p$Ame$fIy3n_Hx;2]J36,2j,JTV&u$Cjw%r6LVFNLemoXVN)QT0~h?Sn:=s]5)L,bMu7wPqIB$$6!]FFA2j0w4O&W,2!,m8H,D!(vl7x)a/Mor;8LMwCMM9Dg?kMaBUW!bq!L0mDO7^.Qu%s8/cE$zK]XZHjY3kc$B$$a-z2%lQU*=e;;v:T=j4k1A]KLk-70$Ub;?cI!t:)bk)2eL4N?Z(37:x)tQG-hT_^LfZ30~5Nyh?Zls6H)bZVeTR0ZdwC9s3]vSo!(RRchoXdBq?OiLNC0hbNn&J&72(INw;1Lptv#snGiMo,L+6@8HSW;q7QpsnUyA6BL%3han:65Bp[n2:zv]xhvbCP5n&GIPw39duG:[X)gw@!BSTo2gSP%^=Tayx9cwaZmGdKBGsTQm-59K^Vk[&XlOYCuI.%1?ThH@ok~RgGgu+N32KKfhpPN%=GOaS&?Cq$tV,:19xx86PEiW(]z*xCdee=rfc&ydq~V^P!:ohvx0q-A+8uH0?$6=LO[AK^G.s?s@WnbjAk*PNV/MLhkmy.eFRq%8y4X?ch]jI!IK76x_^]MR=(l/cgQDAf.[P29=as8y0?$BwE^tPnNZ3a*[M-%z:Mf65(!/]I9VS0aR7~;0PHEAAVHrW04"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block028

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block029
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3jtF=0^Ew@z~7JlugCvN$bcoF041QWA08V8QzIfFP%^;$2ViDo(JFHv3,fT!+,8T&5~;6;$QAb5LlG?V#x5#=hJoO_[2X#5Y6O)60kFIkXYR&-[2c7E;@QMxzn,YINg^S%5oqwcV#[5z$nm(u5_-om1[K~6@S[uWB&Zk1Y!TfyCMli)nGGwbSwH;=VV?g1fB:k?0#4;#eje+Z*8d(n7-zc=Lc69Kte?pvUvT=mpZ_8h5EHqq2Ei/vG^~kC&-si]08qn,Y+eerU$Z~_]=B?*K2!@iqv;Qb]E,2UpZgJxB@p_4079BLjGfJ80jd./=:C1t&q1R6j^~@9EP$=FRn(]cij$lJ(,P1D0f90A***Xp]+xUTBEDi,40j*!012Rm06hrfuR5YL1pVA9WDU0_ar_S,^33Rs6S/IP!dc!Re-5D-0i_LHddoq0bXCRg6BN$/ihLL(S@]BRqpfU~n#utnE^s#o&j7FhN?BDpA0q-qN/QJ1]:hzIxhe(m[6apr.Wf=;0$JW5@u_egZ+z;xHb8T30+1]K00#k;!FM&3-ZQK1[DTA:IYuBigfa#@BS:FR:5)4w=_OTIxc[9@)$BlH.Nh&ty$Vzd1$$X$Qf@?*l+;=NQy2YZc!1.m02:Ks@c54g#ApU+4zw6yU-~ND&UfJ*;~Dv08y[P?2/RD]+_2PLG2C=A5!M4YK].1N$M-BwMSQ3i816sdBZOQC+p+.8PY_);]1ZyPZ_nJef~[P6LCppiU4;jTXC=N]AP01y1jhHW#Ap9@H-x!#KnwCQoWl+yoUD*VzX.C86]gwUgai=t0UW0SJC0yp9QXZw?S;lTq?r9^^9?Fn*z*n*AOky,;C,QjF$M#hcT[[G(_ThQD*xSIL%&Zr$[:JC,_kyVu7YBj.b:YvN[ZWS$NUJd*g?vxAMtsY5K?FDKh3*);dfIZ2.rczJS7Le)/&Iq;S+ZlSwIpMaKSfoSOC#!LB04#-s6@9/CvEEd1LT5&HVna0vSX=10Mp!Wf2cJfqUXwAp](J@FU_oWJt?lca]Ibes12IG+mZUwu+Q#3tT4xXj:D~&)=pc.8wyGfGwG?Hya-6%y?Utl:^0jc!df#XqY-;A2jB)I6-dapk;_KB4SzpY$B0xJsiLRN+q?QWnP*bMt_G2A$*1$^MYOW!Zr2a0=MmIazOzQ1oJ;H^8WEaXeKG0NO_Kqs29ivX&TmKFOUYAIR2SXgC8EHu:3ecUmuc24m;tzE&]-j&yjXn^M#_^WU/I%#ApFhY?W$.T^?[2Ykd1uU)&)-Ko064XOx17pDqTA2r/:B1d"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block029

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block030
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨729, "3jtF=1p)/xz~7Jl$E*KJ$Nx9*fF+/:C7[d!=W,rx1p=##A^W3gGdENtXHzgk]Cq!9:tkT6:+k[g5E7i!7=zotoJp605ug3T3UDEZC-:E0lBDiyfD0~10W7o?(@RX,[B!iN]?,lh/PCv9tcQ/^0NQ&fR+SZ[6:0$v@J9q%*&*EO$IsvUdjNAr]s6z&/k#oR5rF*:*EqI_dh!Njvu21:xh0*%s29im:40p!G:49(0LyvNI2J6_02/LYX2/oOEd_5DXLx[MGyn_b!PpX(&1C/vif#AZ5dZI?Ed;YH08e(i1rjc9QbgMODh2WYzm~-Kb1jBt735:phG2vQkMfJPph,^K2zDFhQeLcLbnXjBr~nd*15WT&jM&Wpe2eUY@0?d8c3Ca]4~-C*lHf1kRLK[*0vlYNX3O&,5e-UuApr$:fPU#A9BXg?0SF:$22jcwFJ5_:YbXEm5ChHbUM!#S/CXhTFEC/:+6SXmr!xo!n*A,(7Z$,C,J?csFD%kkoEkCV*GMgJc;=vjfFT4O]S2rgAnt1;0.a?]1(t&FIb^+=fkmGp05@r*2dAp~28d;VGzEzOHimu=htH4zv^cqkfj8_:KJTyIS@]AFh1K&Gte=/X-6;wrz.BOI/o~kuB2)^G%stO(F3Tmr4lwxQK)yfe?*IS8FOUL^hTq9hh#S$Jf5N)WR4-$S8BR])S@]AR(GA$vlmHud%.p$K!59pNK]b_42tb2gYR.H:Dh2WXC!SNmiFK2Q9KZi39%Ly!Knq_#9ZEGZY9&[uKm$ZBwgmh^pu7N6AbyQyeTHPC-rdw*mesfZP7X~HVp-tH]]k/K6a&X[03M&eF1%%b]OnNy)bJs:2qVHYRYq]a02(24P7nY_]2&Kw-0vnkjtpF=2sPvU$HYK]ct7+26lH-ZFaR!Iws9UB01[Z%]q&$;02=O85lv&KDV@Rrc96&:e0ve=5r0a7K0A-27,A!tKkTl!$t6I(]pa_$fB.fTH:AX,-20oB,i&J:tK/2d0;_?v&)=rnnX?X60BBFmoeVgQ.lcF%DK5l"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block030

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block031
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨473, "0^8S*00INq9~_^_QzIfF05dZ*2T)dIfU0vJ??d;)r9i$vb))7MhY@Fs8whxzvVaD~2M=01.NuIxs1j5Q17h%1A!@]qC-!T]#0c(dJYY*Z22)x&WtM]Quc~%tEd_5P1j@yE%W^)a@eoC5#Hbg;z/4nD?;1(dr9i$vXDZ~t?7z8g;ZOSavSl/-csQeRKq*UyHWz_eYPdK6fCe~M9;F4yu!r26ib[VtG=DQi?Y]UaQvETpf2K)QkII33:Rm7mT$&IVe1FHfIl=YT:.DH_lLa~BdgKhq6:0#lU-x-:%[BJU.$/ABBR~7)#InN.0I,56Y%t.9B&Hx7fqZ_4]sdpj%z(#o]x,:^ic^~Z@&bB]ykkvz$?Y[,DNj3?yZ=+kE$wBXivR^^DuuicY@u1E-a0Oi#WTP!ImojF$NpmDmQ1J=pOP:Jvm@uv^FM~ZGCP]d18moK.(7i*=w#umS!gc*PoWKtB&nwVycKFA695Ll5r/AB6,~)FiSV:x!$trFt?4UCNOl=6AkWDTe;guQFhH1/z#vw]NhGKz0F@]k1eF5$@+ARNIZ?,wSPxm(35sWci!N^B03e=^Knr0!m-zXi9Aan=p&ZAd44M/,A%/PqxD]v~jVc5QF0zAuR14$)C5BXz?Q2G1BR~6tXtP5O051I9y$m:wzR9s:s1x?Z,dYcw%!/bP4MRyiO9lnQcH;2l$9kM*g)lC&?dnD$ZE?xj"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block031

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block032
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨473, "3-^O?2j~OYm*ju_1OXDz9~_[7RAwR^MN:mG^34rAQ$nruA-CV5bB^Y]aY@z[8i0[-rvuvVF)a!fAq!zuujYWiQv~xoP%8_0OiMs8CluaqFv;6aH4INUtC35x[Vv_k:6c5BI?#BcJ]iHocmNgOpUem?)VrY-FKh)Ketz&LI)OeoscTk.9/!.w1aC+NHNqWpb^QrmK(V6f1QpCnUZ0./f-,3nYF%s4._bXLXewc89Vh9DR^ZWuzPNayv;7/Ql.z[Rl]w:TB3Jl-9Jngr[0dLl0z$*wLZFL.HAdhsj)q^&p]KF]AKrw34Crz2o(hs0?dthM7CJ5Jn3jU29h4Vy,UeFK9emX-+%*81g?;L0E-+$KC7=WU!xAf^aMih%fWF-mdJK*(u#.iiq3C2YNfJGEhB;ejHEK1GRGYH^9jRpoO_HO~.LB$p#IzMXS@s7K!%zv8KwhkxF)aedcltqH]7Hd%#EObcwk1ND1sx6yL0Bei5:U&4c=%.rF4qF~:z3Cd1?.)/(IvP5;tPRm-.KtW0P9njQ[QK#08O"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block032

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block033
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨665, "3-^O?2j~Tv)~J911OW%RARZhMMP(u(Ra0~%e-*(R6GHB?@sse?0^hwHY?/nz1y2&$hpRCywGtuaw~eI4lY,QY16X&KhmDt3[#1UxF2FtGE3=X+dJ/5[ibrI7Y?NK%mpeTPZ2rftgNL!?6YDHH2sd~DENfGwOF&%MoPWy9LO=XI=&ClnYX3W=wH9EPnWrq_:Q6#IMY:9IXcj6*SC4!qu+VxhfOH9?NpJ[!?40jZNA&xyn3jbM6vm1ba$-JEW/CF&Si8MWGBroG]KveebTI#9.%2uu#IzMLUI9]?5Kj)H;wA@jtPVNHTF9QY*lp7HAkp4t&=6kYSWB_KOatoaNE.B@kz?T.jWB6=4N:~%v?B+g)xnu]PY%t^Y&zf&DF!@Wc&oJXiRQE_7c)9jAd;c%15f4=rAE[Tn3jQJ&%B#@:o%_DzCdg6!L*]*%bWxgYe&mRTXvOa1xnSv8i0[)=p]@sAshhe0^pR@2qeU[fYeDBEGAU.g81GO)Oa0]csF.lf4Kshb5ky)[Elbup9-ymh3GWG0P=1VH7Nfism;Gvsz7eF%b[m5dNtkj1_m6!l;J5zndv#(Iove:0g!bZ.u8+2$pU01c1#/cgGCKHZqNs341Lf5cacEh80Wakwo[r244J(1yKl#O;EwHhRSsu~c;-XP,4paAh0wmaNB&78YB[RJgn/=IHFm.jbHl&giGv]cZd40ahQ(1b(S8m28Yqk(Z]S1x0uB5C:6,Pan3jbKj5xV9L~-ZMTJpNLKy6%gohWUC%fF/i6(DpTq0%e*[(6VZGa~c=S@+!efR%P)BngzTz6V^OMGzTLLT+T[zjQ!kPP-@Gfd+h4+/f2#N1BkP(raiIjVEi#]*UzuatN3,0Kuo*Ua2uHn03f%#gS,XLI5)ks$knX8/:j-]*[r16.:pY&x?n80Iyo"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block033

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block034
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨665, "3-^O?2j~Tvi_HX3sDKHmfCstO6400A,0PHp5d-APAs,$bLo]U~2USFKbblWpb;S6]LWWJD4CPEq$@DW_iHN8/Vmr[~!CqS[7^e68FM_?dvuYU$BK-iEJqb]:LmO185,I]!W3n_RQ-l4T.xfIN&#2^n95ozfpE%*1//-C[6(Fi~C7:8O!-o]P5qbro-LNHtpD-q=bMbH9U%dw3=MUsvOyNu%!gQpPR4F8SkwiX;PpT]8sRJqmp&*gSkb~V.,@WQM*-EN@Dg;:Cf?J6T4g3gytmyxM?m7wJeU=ciHIMre0q[ey6*QKIx/h5hb_g_o-5hHa@8NdpM?DYnI~*?OYCa=G/yvHE:OtH)dfT_I[-yDD1k$QnKv.N;,^Uh]$pnAKNVtP&zkv@%2siKno]*WuopPrsYrLPP44f)i5dLD@Hvi_*szEhkaqPDI]#GA5[CA~~JSdii;kGP1$(PWeVW.fkA[iQTK$9wg/tv_Y%+rch(LJgJC/h4wVLHxzfy3Y_o4_Cjxgn&pXnb0WtaOBi+^T2cf.c?Amam)4sXs@0jDk*HC5b?pbqNdTDql;^Itf[uOQ]!rurzVdXO4nq]1bq?0B@(&Ap],#?;DL0vB8HpRM!yA0n,xDfgJI9W@VJ!4LF3_,0x(P0@ZH:P6e1rC89#L/u+=lCS-Nk*O[fG6mG=rSI-6zNW@pwNd$pD@^N(FZQ/tIHYU)FPoV6#Rv.8@%)p!Qk71^-w7kC.@W&xsZu0x+^KP~E#faW+7I2zBz!/lPCF.!8#IyqkK1#CGW+kMIeJCpT.Lx:b[-boC1WYM3wxaH8:==(HdB$,d$-b;We=LU^f./Nv6gjc.m.:oJ)Ph[~CWapBBSlR_zSM$r@$U5Jx;d:O0POHc[Tz~ucp&uXMd;cG1#*-Q-(Cpj2~SxBsi8z:3LTEAjMFhKA&gw4:6n@SyfP99T@BMRSd[lq#oRg4PivrxbQ@rvm3!z7g@IK=lYU9m5(A3vAd)8hfP#EwbOa]xl!2to-myCZu$lz:Ad#P1/tS3]C8UhRGvAY=K!.8qK~sMGO;6C5e_xhz9lo5/VKG!v-T0y9QVE9-n@*+Qj5paJMo3ocf.VK$YDP(95P_kX"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block034

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block035
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3-^O?2j~Wwi_HX4.bVmNfD+J[2f5a$,0PHph53L35d-L(ARitaG,V.oWkh5%4~HNIO$vCO%6HMsFm(X]jLb@w5(sAvOZUhm(?DXn,UQ3mZ,u9Pbw$NchM*HVwkm[5&kNwM,2&&?mZX)IUT+sfTDlJB90@2NCFQv@=WS+Qgi*km1A/iXfB[,y2tb2(&w3Ibs)iinnXRvp30a9~P)9BuJho~Pd+10LBxpY%Kdh&Fq3^UMfpt_;*jN3^#^og!+/+QvZ+!SC3$7ZFORj/-&[2E68yvQ?@z;aHgMR/U2@6]0.WmGa8Q/iFZPCbW:2UKBE:tD!zJ!8DBSUdRB-fQjK7wd7P2ag=9^bYc@Bsj8!9RqHvYVqD0w2L558wlTGta1.j,gt9iE7([Zvtsr!!#WRgH#)@1kEwTiB(~!2?:WDCAS8_d5p+TPd0%$tqMas1fBUyYWMNl[k1r]n[jd/&;h7cPryJ5aMiuw0w2L558wlTs5Ypb$5f&e;M@WyETAdyn+E%V&vgXh0V6K]9p9[qB!@5KQ#tgjuu!Qa3OAsi?b$FgQuEj5:UlQ-vv5_~K$S:?I+0gz.OP41aDD[Uf@?fUHnUNH;QbXntv4BB:ffPuhNiR)+oUnBBbAa]!T!IOTUNCMiD=G[AM-(/;GhOklF5V9SKsyspz@TEC80xMu@U&p7A_G^=/n8I9maJQ,xlylDfrpj-w44~;z~#^a&_MD(*GE0@zs^3O$UC+48ysc)IfMCQ^svFX#]_/q?J6#Ac9Egm?BQcX(L/1=pPGqq:5xj6M!-62-us4O*f8r0zqXQ.PL)c]0RS4bU%O%97AP7Eas-!ty)j=1o(On-v_#+pFK#VFM%.k6y0~-3ELbVs.EIho]4hE$^P2Chc$zd.;fDL(9DuQ!A(~?#t_3LjChl^kVr3~M=A~1]scds#oxdNmVvJjuCr,skVu,ZSipJy89DTV2Iv!lL0&$Z(iEQysflP%lu/qV;X:T=:F9E@P,Y6_O!Yg/(ljWbX#WRx,f4ib1~ZXeM[?lAIj7=~7RWPb-hV@60#UjQW:M9D/&.k;x!jV(0#UqFuMgi_nb*20-(a.dS:+/V6p?tUUrpj%bMd#rR$7b=YbdI7NSHN%;dH[rRBz_r=O9,S!JLDaL]nq&SVYGL/Nt)d/qELciWhm3MA_?(OQ4i966AAGPr#]k/[Mn3&[yFP^4Fx]i4xukK^dEKMCn+,1w*p.0[t.fAq_]7;;OQ%H2&wmJu,%;j8YZ2kjf@@XuH9p/I$.nh:%DF4aoc5m!?dhipY:kM1o*[6Jh=g%V!,pShVBI(_6SLpW-+g0bdw"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block035

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block036
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3-^O?2j~Wwi_HX3sDKHmfCstO0q(WR,0PHp91#NpAs[.fLo]U~23AC4fCCR8%o:x!:J?Tg7yQo50VOA:-iw52/5ng4Z7I4PKrnRJuWrms/q2vXbu$,et^df*Rp/yTxy]:Iy@lAOOEZ/J^MljOGHDdX-7#Z%=0fNS!zJDZr+5/Ya85t@00nYza*5&I):XXMcmI#NB]X+V+uRx1;xeG0V7vH~vq7$gdZ-GOAzp&tFaS,(n=O=68z7XT33)FMrxyZ_%BdikvI)s]o-]H5er_&Y#I#J%*:fTEiD)Wuf53.NCx[F:v,:$3yb^5mvQ/d8fVa-6PkQb;9*GSCG.X_MQcg@dI=l?HyM~^:la]ZewlX8ZwJwfB&_INvHhw0b@F[HTIilC6j:VTlpS%-yauBiCv4*x~0w2R8AHW6wPfqBb)KsF]uSFIakPP1VLv8m!%.i[#ih=-D;s%MP+x+R8oHYQMrWaLPeP(Xd=nmv5Lozi^US/I8;#5&jc0oHY6W[46RhsMcrT$eRL0&u;niTlJ=K2+d9(&M[00VsIf*ypAo=a6;cJduwC$?O~Vu/btgZFaGgD,-0(CrUXl[9G45RpyR1n.7gm,bKTotNNGN(S]%cgW_0zu,sslf(D[dY;KPvYzcyrxgTro_?QAGCr(.Y3N$[ICs!ZeFTh+OSvg8m+g1ZKe+@zkVwqxq)^~jKj*mwyO2x01k+Zl;v_moN(a00Uf=jUmH1HPa^(.URanjb65f;DTaZ*Jug_0*YKCIi9qbRa2P(JJM1QLCA5bMbpiIzba/#jtsflPRm9KC-Ka0yiZZ;52OoDDeCvHMJE7GTWr+6e4By%:0zu,ss6T^obgcIXUoCS51J18qIz*@Gkd4UK;/?LJka@A)rf;gJ-S(Q630C[9!yn-rKB/?QRJ,RE%Ry/_R$R/6oabN5MBamc*d8j9f=+k,ZuX!p3ymu&J?HG3-r6dN#fSDK9JBMxrw]#OnK@W$e+FV&T@^x.fo.TKw5((mae$xr$h_VH8cpHgaNy4^CD#(10TgepF-7,cd]w+-ZpB(Q3Zw!UZk4;)UYA@I2nvbd*:4^6yB((yQ,0j6=63^rprX(J,fqI2+PJ&Tq/U4+yfpHQ=dnAHJ&;O[+HJ#!M:S9@HBP]#6TsnwIroM[8N~eLveTNIZwqY8E(2$9:*V/36j2N_!P~*=lc@IBtC,5Y:pq]5YY_%:vR_DZW5),uEeA^HNGN,?@9^A^H2~DOYw@&GJtFuLxXi(Xg6s75j[UdOxcY$sH!afq]k?g#qR4J^nUzMqhHTc1c;I[F6q4i~.z:y;]Tol8]UBn*(1bPY1ppc@%IXoK27gTx)Wk8mMzZf5Ss&[HsoxNS-pOH/:gY/moDq:mzrdgvLZ%/H[LcEGY2E2P)0ny"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block036

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block037
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨793, "3jtF=1Of([ps&b),-e$!$Nx&efF+/:8~CHv9UBDzBO)OmLo,BEKvh&gYIGk5#=?97eeHq]EhH?Daz!yi5KjXN1oIx5]#^$RwE%!:08CyAv^.q-Qvg%2Yw4cd3*,K*2lL[oAC+VwK)ydk-VQ[[WVi*A;=mS8Z^e?v.cqS&8i)LrK[~75pFm=A&S-.716RoC?1lxXPyg!oAQRly#6nr#1!x6Y):-d^I^q1afqZ^um.G$r(hzk%$w.YaUCm@wG@)Tw;rSIlc[7ah5!L^6p:A[2sIR@.8UpzTcQup%yz+paR,hnT022$rqT?AdFOT^Ctw5PjF~%2yCwIOoHjjz^p.GL$7P%YwE61/dPpJq9fb0_,skk[.K?n:JF8~y!!hTt3pZ!yf0AYs@!V/E$T+p%nY.&IzEf77NoF(2%eenn*XP-iFiEy$A5+9(pkelkv1ZKl,[G?U_Apr$/O-vCupkE*MW&Un50]H)=Z]E3-M@2VnP/GD;T7Zd_4gxO)05g~+#sC2?wa:9FyDXOgo&Y?KxbC_U=X:$%6S:wX-Q#@q9ZqHS01ccmSG$@ZuIbkY35sWb)MECUrg#GW@oZN%I[Q~ydD/n.-5#*Q%9v]Xei7CGr1oVCBdh@K1&[+ZAo6o++1mbe2.rbxD%2Cd00Lon1*1Vs1QXWjNTo7BXqCtx]D*_*U*4$*o:c?Zk5uq[RsMyn0y1R8Jsx0MB7bvP2s=wflWtTgb6G#/z[dC#)/&UaNFS%%tRb8W&1C/d&hY?~KmaBZKY2)a!6Xs4?al4$xpxNrqQT.=K7+Vh=4!v8%@6a&FOT^pJ_@xeU/6pOb$8(%=&070Q?EuqFRur_r;bF7h.U(Y:~%:f@4VFsm-g;NQT1mBaT))wB3LpQ$?OnmffM@h2tnNc$+zYeQlMWS-mMrRL%#;fPk;Oh^4YwbPUf.It._kd%RzVm38/xoKEg79c]@q6SVq7*@(xa&j^;oGkq-?p[2MKv1W%O$AqR8*EIn:SN[ZWTH(&c;LwUgUxBruGa_,Fq0.yykBf~_jc^qEbd1LS[UH@:QAQQ6ChJXPu*+=2;xvZc7,ghzkvVZ;!:D$icUH:D#jB2vbex!R-PfCG&2Xp/e?DW&W7svg%(@$p35&?SE!713h,0vih#b[w&,-~QFjFoq2Wo+&k3JHp5rYQr1iV2Em#Rf$OgDM5@fpC@bfl7gV5~^LDxkkPmwBP~:dvN[U]BV2I6wd%&ZKm[Sul~o#L0j-SuOHMWQKTS21F?^n:Da)caGcG+#8v%&$B.HFunQ!uQ.Ekl[!Apm&ijVU00h91OYN5k3*,QrfD+DB2ZEI*i.?J=gs!qgKM)CD-2aKBf0#mHFngerm&WJ]bu;5Bq?_;~0Bv"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block037

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block038
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨537, "3jtF=0^Eq=z~7JlugCvN$bcoF041QW9~~P7Ln9&~KtnTBfk0JMn59JnfwB#kb66leZk,^rnF7;@Ae[107lN%o(OVWI1jGQ&=#bg%1UBTTL3k;E/[f_6xs1]GbS:yQQa4o/WuUwNGIHpJpu7N8:b-F+RUYN.$PhgFK)yff2p:KrrfdIn0Gp6D2pOLAYlO;-KzeoCc!U5ZcuN:v,t*@x!$tr4)pQ[E,9QPBds&_KfHo0on%](VzehF5Sc-+5hZr!=Ra/*SAh;;Ti~u07j,e2MI]NT[t8PPZI9Ln,-B6F1p-ZnVh$EXvOn;9=Ws/Wf0wEO(5Ua/Aa#kq@VIXQ7J+R7/!o188j#iSJ!20,6W6l63*Os@2Ahp784xj*ymP:)4np*T,CjNt?H1Z2v)5qadpDG3M0@Xe)p!N/dBk~5e.Q-)m?]]c.GN4_]$&jO^,OXhGmUoB&vp=itYitq1+_2P4WPk[Kcr28uWsP&//CXhP[yeDP1:gd*Zp!N^Kiwcw6Xig=AYA[_7a5pP(Fp+9Q]Zk4^Iqoy3w]yRoy/;$]3EOZB%pPEf/!L=RkDCA[X)bU/q3kzg^ZugZwG98cx[/REK4$xteuxU=FIJ-8UzcU8x/(#jhM&C]]%qJ];;?.GASvGf;3[nDii.,19NdgNfeaE6Z=cAx1*4:G++PTIK&D(+yI~sry3+&18zFgUHC?:hk(LG=PZD!AVE.0+_2O_Z&,E=&1C:3CqaUJxOBt,02:VaB6l?EK@Zsu5IxA0,wL^)/OY8ZLfLUpBO5.u#0+Zk00@"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block038

namespace DiskCovering.N24.Lower.B16.PhaseFrames.Block039
open DiskCovering.N24.Lower.B16.PhaseFrameBindings Exact.Certificate.CompactStream
def data : Payload := ⟨471, "3jtF=0RjWpz~7Jl90dSMA^W3hMKwbsR#Z;j)eB[]q(wHg+-0GRtNE5vBIL/41(z/3&F*U[FAKBbib[Vu3bg:,umDY7aZ?FTeWikNESCO#N*/ho$?Cbphnu?aC,,yae0uI]+VWW-S%5#vZEMXBtKX1x@m2tsDV@dQtw6XY025b&)U52,9bg,0x372Mf9*=&Am4-@9+6jy35sWcc#[uP:tO+wrzfRfKk1P6W#vG/DvwM9-pwfUNq]@5iS^(]^BvW]fBaAHfNtip6G:,yD%/PFfB;X!#m;rk[O=D;A%@v4zX*gZ97cc#Y;GXZb$[r1Jk8&P0kYuM(o@rNBt2CyR14$%kMJUX.87oXfIR^9.kIE80G)y9AZ=r1lmG=GgiZG~-gq4SnL+K*6^;Re%dBU&VwvCPd[TUG=%yP1B7G@aR4b40N_v#7cj!9Ut.QixPyE)d0dkE=u7QCv]R#j80~U1EN-NS+C9f6MfqZ_Db&()Se1HU.@B6@YYVv1/J1as4kNAr7-ki&R^HPCQPelFsC5Hq6^MLBm/sTLp1AU78JDSP:6@9h6K)yfnNoPbQnpyr/c[7ahouL5*@NF%8xlk]U]X8cD@(xa(vw+3=cUvzFGGZ$J+CLN,BCrM$sqB*[f6Q?E-NOIG]hk~$7.fisw6c[PL0(G-0NT"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.Lower.B16.PhaseFrames.Block039

namespace DiskCovering.N24.Lower.B16.PhaseFrames
open DiskCovering.N24.Lower.B16.PhaseFrameBindings
-- Reuse the same five exact Schur tables for every block.
private def frameBlocks : Vector (List DiskCovering.N24.Lower.B16.PhaseAffine.Cell × List Witness) 40 := #v[
  (PhaseCells.Block000.rows, Block000.witnesses),
  (PhaseCells.Block001.rows, Block001.witnesses),
  (PhaseCells.Block002.rows, Block002.witnesses),
  (PhaseCells.Block003.rows, Block003.witnesses),
  (PhaseCells.Block004.rows, Block004.witnesses),
  (PhaseCells.Block005.rows, Block005.witnesses),
  (PhaseCells.Block006.rows, Block006.witnesses),
  (PhaseCells.Block007.rows, Block007.witnesses),
  (PhaseCells.Block008.rows, Block008.witnesses),
  (PhaseCells.Block009.rows, Block009.witnesses),
  (PhaseCells.Block010.rows, Block010.witnesses),
  (PhaseCells.Block011.rows, Block011.witnesses),
  (PhaseCells.Block012.rows, Block012.witnesses),
  (PhaseCells.Block013.rows, Block013.witnesses),
  (PhaseCells.Block014.rows, Block014.witnesses),
  (PhaseCells.Block015.rows, Block015.witnesses),
  (PhaseCells.Block016.rows, Block016.witnesses),
  (PhaseCells.Block017.rows, Block017.witnesses),
  (PhaseCells.Block018.rows, Block018.witnesses),
  (PhaseCells.Block019.rows, Block019.witnesses),
  (PhaseCells.Block020.rows, Block020.witnesses),
  (PhaseCells.Block021.rows, Block021.witnesses),
  (PhaseCells.Block022.rows, Block022.witnesses),
  (PhaseCells.Block023.rows, Block023.witnesses),
  (PhaseCells.Block024.rows, Block024.witnesses),
  (PhaseCells.Block025.rows, Block025.witnesses),
  (PhaseCells.Block026.rows, Block026.witnesses),
  (PhaseCells.Block027.rows, Block027.witnesses),
  (PhaseCells.Block028.rows, Block028.witnesses),
  (PhaseCells.Block029.rows, Block029.witnesses),
  (PhaseCells.Block030.rows, Block030.witnesses),
  (PhaseCells.Block031.rows, Block031.witnesses),
  (PhaseCells.Block032.rows, Block032.witnesses),
  (PhaseCells.Block033.rows, Block033.witnesses),
  (PhaseCells.Block034.rows, Block034.witnesses),
  (PhaseCells.Block035.rows, Block035.witnesses),
  (PhaseCells.Block036.rows, Block036.witnesses),
  (PhaseCells.Block037.rows, Block037.witnesses),
  (PhaseCells.Block038.rows, Block038.witnesses),
  (PhaseCells.Block039.rows, Block039.witnesses)]

@[noinline] private def checkBlocks (tables : Vector Energy.Graph.RoundedSchur.Table 5) : Bool :=
  (List.finRange 40).all fun i =>
    let block := frameBlocks[i]
    checkMatches (Vector.ofFn DiskCovering.N24.Lower.B16.PhaseFrameBindings.net) tables
      (Vector.ofFn DiskCovering.N24.Lower.B16.PhaseFrameBindings.modes) block.1 block.2

private def allBlocksMatch : Bool :=
  (List.finRange 40).all fun i =>
    let block := frameBlocks[i]
    «matches» block.1 block.2

private def allBlocksMatchTable : Bool := checkBlocks netTables

@[local csimp] private theorem allBlocksMatch_eq : allBlocksMatch = allBlocksMatchTable := by
  unfold allBlocksMatch allBlocksMatchTable checkBlocks
  apply List.all_congr rfl
  intro i
  exact (frameMatches_eq _ _).symm

private theorem allBlocksMatch_actual : allBlocksMatch = true := by native_decide

private theorem blockAccepted (i : Fin 40) :
    «matches» frameBlocks[i].1 frameBlocks[i].2 = true :=
  List.all_eq_true.mp allBlocksMatch_actual i (List.mem_finRange i)

theorem Block000.accepted : «matches» PhaseCells.Block000.rows Block000.witnesses = true :=
  blockAccepted 0

theorem Block001.accepted : «matches» PhaseCells.Block001.rows Block001.witnesses = true :=
  blockAccepted 1

theorem Block002.accepted : «matches» PhaseCells.Block002.rows Block002.witnesses = true :=
  blockAccepted 2

theorem Block003.accepted : «matches» PhaseCells.Block003.rows Block003.witnesses = true :=
  blockAccepted 3

theorem Block004.accepted : «matches» PhaseCells.Block004.rows Block004.witnesses = true :=
  blockAccepted 4

theorem Block005.accepted : «matches» PhaseCells.Block005.rows Block005.witnesses = true :=
  blockAccepted 5

theorem Block006.accepted : «matches» PhaseCells.Block006.rows Block006.witnesses = true :=
  blockAccepted 6

theorem Block007.accepted : «matches» PhaseCells.Block007.rows Block007.witnesses = true :=
  blockAccepted 7

theorem Block008.accepted : «matches» PhaseCells.Block008.rows Block008.witnesses = true :=
  blockAccepted 8

theorem Block009.accepted : «matches» PhaseCells.Block009.rows Block009.witnesses = true :=
  blockAccepted 9

theorem Block010.accepted : «matches» PhaseCells.Block010.rows Block010.witnesses = true :=
  blockAccepted 10

theorem Block011.accepted : «matches» PhaseCells.Block011.rows Block011.witnesses = true :=
  blockAccepted 11

theorem Block012.accepted : «matches» PhaseCells.Block012.rows Block012.witnesses = true :=
  blockAccepted 12

theorem Block013.accepted : «matches» PhaseCells.Block013.rows Block013.witnesses = true :=
  blockAccepted 13

theorem Block014.accepted : «matches» PhaseCells.Block014.rows Block014.witnesses = true :=
  blockAccepted 14

theorem Block015.accepted : «matches» PhaseCells.Block015.rows Block015.witnesses = true :=
  blockAccepted 15

theorem Block016.accepted : «matches» PhaseCells.Block016.rows Block016.witnesses = true :=
  blockAccepted 16

theorem Block017.accepted : «matches» PhaseCells.Block017.rows Block017.witnesses = true :=
  blockAccepted 17

theorem Block018.accepted : «matches» PhaseCells.Block018.rows Block018.witnesses = true :=
  blockAccepted 18

theorem Block019.accepted : «matches» PhaseCells.Block019.rows Block019.witnesses = true :=
  blockAccepted 19

theorem Block020.accepted : «matches» PhaseCells.Block020.rows Block020.witnesses = true :=
  blockAccepted 20

theorem Block021.accepted : «matches» PhaseCells.Block021.rows Block021.witnesses = true :=
  blockAccepted 21

theorem Block022.accepted : «matches» PhaseCells.Block022.rows Block022.witnesses = true :=
  blockAccepted 22

theorem Block023.accepted : «matches» PhaseCells.Block023.rows Block023.witnesses = true :=
  blockAccepted 23

theorem Block024.accepted : «matches» PhaseCells.Block024.rows Block024.witnesses = true :=
  blockAccepted 24

theorem Block025.accepted : «matches» PhaseCells.Block025.rows Block025.witnesses = true :=
  blockAccepted 25

theorem Block026.accepted : «matches» PhaseCells.Block026.rows Block026.witnesses = true :=
  blockAccepted 26

theorem Block027.accepted : «matches» PhaseCells.Block027.rows Block027.witnesses = true :=
  blockAccepted 27

theorem Block028.accepted : «matches» PhaseCells.Block028.rows Block028.witnesses = true :=
  blockAccepted 28

theorem Block029.accepted : «matches» PhaseCells.Block029.rows Block029.witnesses = true :=
  blockAccepted 29

theorem Block030.accepted : «matches» PhaseCells.Block030.rows Block030.witnesses = true :=
  blockAccepted 30

theorem Block031.accepted : «matches» PhaseCells.Block031.rows Block031.witnesses = true :=
  blockAccepted 31

theorem Block032.accepted : «matches» PhaseCells.Block032.rows Block032.witnesses = true :=
  blockAccepted 32

theorem Block033.accepted : «matches» PhaseCells.Block033.rows Block033.witnesses = true :=
  blockAccepted 33

theorem Block034.accepted : «matches» PhaseCells.Block034.rows Block034.witnesses = true :=
  blockAccepted 34

theorem Block035.accepted : «matches» PhaseCells.Block035.rows Block035.witnesses = true :=
  blockAccepted 35

theorem Block036.accepted : «matches» PhaseCells.Block036.rows Block036.witnesses = true :=
  blockAccepted 36

theorem Block037.accepted : «matches» PhaseCells.Block037.rows Block037.witnesses = true :=
  blockAccepted 37

theorem Block038.accepted : «matches» PhaseCells.Block038.rows Block038.witnesses = true :=
  blockAccepted 38

theorem Block039.accepted : «matches» PhaseCells.Block039.rows Block039.witnesses = true :=
  blockAccepted 39

def witnesses := Block000.witnesses ++
    Block001.witnesses ++
    Block002.witnesses ++
    Block003.witnesses ++
    Block004.witnesses ++
    Block005.witnesses ++
    Block006.witnesses ++
    Block007.witnesses ++
    Block008.witnesses ++
    Block009.witnesses ++
    Block010.witnesses ++
    Block011.witnesses ++
    Block012.witnesses ++
    Block013.witnesses ++
    Block014.witnesses ++
    Block015.witnesses ++
    Block016.witnesses ++
    Block017.witnesses ++
    Block018.witnesses ++
    Block019.witnesses ++
    Block020.witnesses ++
    Block021.witnesses ++
    Block022.witnesses ++
    Block023.witnesses ++
    Block024.witnesses ++
    Block025.witnesses ++
    Block026.witnesses ++
    Block027.witnesses ++
    Block028.witnesses ++
    Block029.witnesses ++
    Block030.witnesses ++
    Block031.witnesses ++
    Block032.witnesses ++
    Block033.witnesses ++
    Block034.witnesses ++
    Block035.witnesses ++
    Block036.witnesses ++
    Block037.witnesses ++
    Block038.witnesses ++
    Block039.witnesses
theorem accepted : «matches» DiskCovering.N24.Lower.B16.PhaseGrids.rows witnesses=true := by
  simp only [DiskCovering.N24.Lower.B16.PhaseGrids.rows, witnesses, List.append_nil, List.append_assoc]
  apply append_matches Block000.accepted
  apply append_matches Block001.accepted
  apply append_matches Block002.accepted
  apply append_matches Block003.accepted
  apply append_matches Block004.accepted
  apply append_matches Block005.accepted
  apply append_matches Block006.accepted
  apply append_matches Block007.accepted
  apply append_matches Block008.accepted
  apply append_matches Block009.accepted
  apply append_matches Block010.accepted
  apply append_matches Block011.accepted
  apply append_matches Block012.accepted
  apply append_matches Block013.accepted
  apply append_matches Block014.accepted
  apply append_matches Block015.accepted
  apply append_matches Block016.accepted
  apply append_matches Block017.accepted
  apply append_matches Block018.accepted
  apply append_matches Block019.accepted
  apply append_matches Block020.accepted
  apply append_matches Block021.accepted
  apply append_matches Block022.accepted
  apply append_matches Block023.accepted
  apply append_matches Block024.accepted
  apply append_matches Block025.accepted
  apply append_matches Block026.accepted
  apply append_matches Block027.accepted
  apply append_matches Block028.accepted
  apply append_matches Block029.accepted
  apply append_matches Block030.accepted
  apply append_matches Block031.accepted
  apply append_matches Block032.accepted
  apply append_matches Block033.accepted
  apply append_matches Block034.accepted
  apply append_matches Block035.accepted
  apply append_matches Block036.accepted
  apply append_matches Block037.accepted
  apply append_matches Block038.accepted
  exact Block039.accepted
end DiskCovering.N24.Lower.B16.PhaseFrames
