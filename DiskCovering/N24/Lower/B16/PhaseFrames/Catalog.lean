module

public import DiskCovering.N24.Lower.B16.PhaseFrameBindings
public import DiskCovering.N24.Lower.B16.PhaseCells.Block000
meta import DiskCovering.N24.Lower.B16.PhaseFrameBindings
meta import DiskCovering.N24.Lower.B16.PhaseCells.Block000

@[expose] public section

namespace DiskCovering.N24.B16.PhaseFrames

open PhaseNetwork PhaseAffine PhaseTransfer PhaseSamples Energy.RoundedSchur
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
      RationalTrig.sinTaylorState x k := by
  induction k with
  | zero => simp only [taylor, taylorValue, x.num_div_den, RationalTrig.sinTaylorState]
  | succ k ih =>
    have hd : 0 < x.den ^ 2 := pow_pos x.den_pos _
    rw [taylor, taylorStep_value _ _ hd (by positivity) (taylor_pos _ hd _ _ x.den_pos _), ih,
      square_num_div_den, RationalTrig.sinTaylorState]
    push_cast
    have h₁ : 2 * (k : ℚ) + 1 + 1 = 2 * (k : ℚ) + 2 := by ring
    have h₂ : 2 * (k : ℚ) + 2 + 1 = 2 * (k : ℚ) + 3 := by ring
    rw [h₁, h₂]

private theorem cosState_binding (x : ℚ) (k : Nat) :
    taylorValue (taylor (x.num^2) (x.den^2) 0 ⟨1,1,1⟩ k) =
      RationalTrig.cosTaylorState x k := by
  induction k with
  | zero => norm_num [taylor, taylorValue, RationalTrig.cosTaylorState]
  | succ k ih =>
    have hd : 0 < x.den ^ 2 := pow_pos x.den_pos _
    rw [taylor, taylorStep_value _ _ hd (by positivity) (taylor_pos _ hd _ _ (by decide) _), ih,
      square_num_div_den, RationalTrig.cosTaylorState]
    push_cast
    simp only [add_zero]

private def sinValue (x : ℚ) : ℚ :=
  let s := taylor (x.num^2) (x.den^2) 1 ⟨x.num,x.num,x.den⟩ 24
  (s.sum : ℚ) / (s.denominator : ℚ)

private def cosValue (x : ℚ) : ℚ :=
  let s := taylor (x.num^2) (x.den^2) 0 ⟨1,1,1⟩ 24
  (s.sum : ℚ) / (s.denominator : ℚ)

private theorem sinValue_eq (x : ℚ) : sinValue x = RationalTrig.sinTaylor x :=
  congrArg Prod.snd (sinState_binding x 24)

private theorem cosValue_eq (x : ℚ) : cosValue x = RationalTrig.cosTaylor x :=
  congrArg Prod.snd (cosState_binding x 24)

@[noinline] private def sampleUsingIntegers (w u : ℚ) : Sample :=
  let x := 2 * RationalTrig.piApprox * u
  let error := RationalTrig.turnError u
  let sinCenter := sinValue x
  let sinBounds : DiskCovering.Interval.Bounds := ⟨down (sinCenter - error), up (sinCenter + error)⟩
  ⟨2*w*(1-up (cosValue x+error)),
    DiskCovering.Interval.scaleBounds (DiskCovering.Interval.mulBounds piBox sinBounds) (4*w)⟩

private theorem sampleUsingIntegers_eq (w u : ℚ) : sampleUsingIntegers w u = sample w u := by
  simp only [sampleUsingIntegers, sample, sine, cosUpper, RationalTrig.sinTurnBounds,
    RationalTrig.cosTurnBounds, RationalTrig.sinTurnCenter, RationalTrig.cosTurnCenter, sinValue_eq, cosValue_eq]

@[noinline] private def packetFromRows (W : Table) (a : Axis → ℚ) : Packet :=
  Array.ofFn (fun i : Port => Array.ofFn (fun j : Port =>
    if i < j then sampleUsingIntegers ((tableView W (port i) (port j) : ℚ) / scale) (arg a (i,j))
    else ⟨0, DiskCovering.Interval.pointBounds 0⟩))

private theorem packetFromRows_eq (n : Net) (α : Axis → ℚ) :
    packetFromRows (resultRows n) α = packet n α := by
  simp only [packetFromRows, packet, ← result_eq_table, sampleUsingIntegers_eq]

@[noinline] private def checkFrame (W : Table) (m : PhaseCurvature.Modes) (c : Cell) (f : Frame) : Bool :=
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

private theorem checkFrame_eq (n : Net) (m : PhaseCurvature.Modes) (c : Cell) (f : Frame) :
    checkFrame (resultRows n) m c f = PhaseTransfer.check n m c f := by
  simp only [checkFrame, PhaseTransfer.check, packetFromRows_eq]

@[noinline] private def checkWitness (nets : Vector Net 5) (tables : Vector Table 5)
    (allModes : Vector PhaseCurvature.Modes 5) (c : Cell) (w : PhaseFrameBindings.Witness) : Bool :=
  let n := nets[w.source.val]
  decide (c.word = n.word ∧ c.source = n.index) &&
    match w.tangent with
    | none => c.empty
    | some f => !c.empty && checkFrame tables[w.source.val] allModes[w.source.val] c f

private def checkMatches (nets : Vector Net 5) (tables : Vector Table 5)
    (allModes : Vector PhaseCurvature.Modes 5) : List Cell → List PhaseFrameBindings.Witness → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkWitness nets tables allModes c w && checkMatches nets tables allModes cs ws
  | _, _ => false

private theorem checkMatches_eq (nets : Vector Net 5) (hn : ∀ i : Fin 5, nets[i.val] = PhaseFrameBindings.net i)
    (tables : Vector Table 5) (ht : ∀ i : Fin 5, tables[i.val] = resultRows (nets[i.val]))
    (allModes : Vector PhaseCurvature.Modes 5) (hm : ∀ i : Fin 5, allModes[i.val] = PhaseFrameBindings.modes i)
    (cs : List Cell) (ws : List PhaseFrameBindings.Witness) :
    checkMatches nets tables allModes cs ws = PhaseFrameBindings.«matches» cs ws := by
  induction cs generalizing ws with
  | nil => cases ws <;> rfl
  | cons c cs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [checkMatches, PhaseFrameBindings.«matches», ih, checkWitness,
        PhaseFrameBindings.witnessCheck, ht, hn, hm, checkFrame_eq]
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
  Vector.ofFn (fun i => resultTable (PhaseFrameBindings.net i))

@[noinline] private def frameMatches (cs : List Cell) (ws : List PhaseFrameBindings.Witness) : Bool :=
  checkMatches (Vector.ofFn PhaseFrameBindings.net) netTables (Vector.ofFn PhaseFrameBindings.modes) cs ws

private theorem frameMatches_eq (cs : List Cell) (ws : List PhaseFrameBindings.Witness) :
    frameMatches cs ws = PhaseFrameBindings.«matches» cs ws := by
  apply checkMatches_eq
  · intro i; simp only [Vector.getElem_ofFn]
  · intro i; simp only [netTables, Vector.getElem_ofFn, resultTable_eq]
  · intro i; simp only [Vector.getElem_ofFn]

end DiskCovering.N24.B16.PhaseFrames

namespace DiskCovering.N24.B16.PhaseFrames.Block000
open PhaseFrameBindings CompactData
def data : Payload := ⟨537, "c 0 @1,4 1 7lx 2og8 m0mrxn 4ldqpds z2b7mz 4ldqpds 9fqy6r 15cfocg bnkj3r 15cfocg 1cwn5tz 4ldqpds 1kifhb5 4ldqpds 4g4 c21 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,y 7lx 2og8 bro6oz 2aovcow iaiejn 2aovcow a2cxsd 15cfocg 2lagm3 89oqgw 1iegwet 4ldqpds uxms3x 2aovcow 1tk7qy9 4ldqpds f3xpjn x2qxvk @1u,1e oc4kaj 4ldqpds 11dszzv 4ldqpds 15fthv5 4ldqpds 1htnsid 4ldqpds s870zf 2aovcow vwjyax 2aovcow xndaph 2aovcow 24l3lt9 4ldqpds @3o,1e 7lx 1c84 mtr 2og8 1b7nu7d 4ldqpds 1o9c9wp 4ldqpds 1rzw8gt 4ldqpds e5jet7 x2qxvk ib9n0f 15cfocg 13vfapd 2aovcow @5i,1c d1ofpb 4ldqpds q3cven 4ldqpds 1351b3z 4ldqpds 1g6pqtb 4ldqpds 1t8e6in 4ldqpds 23jd1dr 4ldqpds 13kfrh9 2aovcow 13kfrh9 2aovcow 27mqy8x @3o,1c @9a,7 3exgjl x2qxvk icibf 3b2ozk 5j5y6p x2qxvk 125qdpz 4ldqpds kw4n11 2aovcow djeex1 15cfocg @9a,1g d1ofpb 4ldqpds 4ndeex 15cfocg ttl23z 4ldqpds 432hgf ko7u68 2a583l 89oqgw onh2i9 2aovcow c33wh9 x2qxvk gdr3e1 15cfocg 254gt3f 4ldqpds lwp4fp 15cfocg p648d1 15cfocg sfjcad 15cfocg voyg7p 15cfocg yydk51 15cfocg 127so2d 15cfocg @1c,i @g,i d1ofpb 4ldqpds jvpf4j 4ldqpds wxdutv 4ldqpds 3mt85l gjdgxs 4xs2ix gjdgxs db3qdp 15cfocg 1rz4orl 4ldqpds h5trbt 15cfocg 270i7s9 4ldqpds 2796hz 44ud8g 2izw3b 44ud8g 2uqlon 44ud8g 36hb9z 44ud8g 3i80vb 44ud8g 3tyqgn 44ud8g @1c,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block000

namespace DiskCovering.N24.B16.PhaseFrames.Block001
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 0 1 7lx 2og8 12h7tb 89oqgw 1pymzz 89oqgw 4twcjb ko7u68 6glwhz ko7u68 b5ygyd x2qxvk dan37h x2qxvk 1ywxikv 4ldqpds 28l1b1j 4ldqpds 1rzgl9 3b2ozk 2tdgfml 4ldqpds 35qublv 4ldqpds 3isirb7 4ldqpds 3vu770j 4ldqpds 48vvmpv 4ldqpds 0 1 @2,y d1ofpb 4ldqpds 51yjob x2qxvk 7nw8ez x2qxvk 281nm5 89oqgw 2vj2st 89oqgw cft2jl x2qxvk egzjln x2qxvk 123kb4d 2aovcow l2oeyn 15cfocg 2j3mtln 4ldqpds pgwk03 15cfocg gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 @1c,i @g,i 7lx 2og8 7lx 1c84 mtr 2og8 36j8kf ac3x34 3zw0jr ac3x34 1y43ntj 4ldqpds 1zetob 44ud8g khx33v 15cfocg 3hngkd 6m5dz4 19x1zw3 2aovcow 2t0uo4p 4ldqpds @1u,17 0 0 1 8hwrfp 4ldqpds b57psn 4ldqpds jhijf 561yjk 4sovlb 15cfocg 7l2alb 15cfocg zonvhx 4ldqpds 1cqcb79 4ldqpds 4g4 c21 176t 2og8 ped 1c84 boj jag @3q,18 dorqr 561yjk fz6mr9 4ldqpds okb8px 4ldqpds qwuofz 4ldqpds 12jw4m3 4ldqpds l6fbin 2aovcow ayf1en x2qxvk @1u,1g d1ofpb 4ldqpds kgyrt 561yjk t7ivxz 4ldqpds w53v2p 4ldqpds 196sas1 4ldqpds 9tx2y5 x2qxvk 1p3kacb 4ldqpds 1ujbvh7 4ldqpds 26r325t 4ldqpds 2hjg5p3 4ldqpds 2ul4lef 4ldqpds 37mt13r 4ldqpds 3kohgt3 4ldqpds 3xq5wif 4ldqpds 4aruc7r @98,11 7lx 2og8 jx7t19 4ldqpds wyw8ql 4ldqpds 10u2w85 4ldqpds 1dvrbxh 4ldqpds dkxss9 15cfocg gk80xj 15cfocg 4ghfkr ac3x34 2acv5wp 4ldqpds 2jm7q29 4ldqpds 2wnw5rl 4ldqpds 1lyo5zb 2aovcow 1shidtz 2aovcow 1z0clon 2aovcow 25j6tjb 2aovcow @1c,i @g,i 7lx 2og8 1h8zv bwo3k 2f2ej bwo3k 9g94b3 15cfocg cpo88f 15cfocg rpmbh5 2aovcow 1vautpb 4ldqpds 104xl81 2aovcow 2azj7s3 4ldqpds 2jwet2j 4ldqpds 1gei4gn 2aovcow 37s2ac1 4ldqpds 3ktqq1d 4ldqpds 3xvf5qp 4ldqpds 4ax3lg1 @3o,13 o5sgix 4ldqpds 117gw89 4ldqpds 17ebpc1 4ldqpds 1kg051d 4ldqpds uun1a7 2aovcow ic0irl 15cfocg 4h8gn 9ixog 2evmxp1 4ldqpds 1b42onv 2aovcow 2x5if67 4ldqpds 4l9co9 6m5dz4 541otl 6m5dz4 5mu0yx 6m5dz4 65md49 6m5dz4 @1c,i @g,i @cw,6 1d02itz 4ldqpds 1q1qyjb 4ldqpds 1wirm75 4ldqpds 9zjmvv ko7u68 2bkonnz 4ldqpds i4lawb x2qxvk j8432p x2qxvk 2wxxynz @cw,18 @eq,7 7lx o42 7lx jag 9rzoa7 ko7u68 2ibzw4j 4ldqpds 2jzcdon 4ldqpds nf4knx 15cfocg 2n3y0vf 4ldqpds 2tmmjux @eq,17"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block001

namespace DiskCovering.N24.B16.PhaseFrames.Block002
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 0 1 715q73 4ldqpds 4qxt83 2aovcow 7zejw5 2aovcow 91f927 2aovcow 7qf6ex 15cfocg 956qj3 15cfocg celugf 15cfocg 4g4 c21 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,y 266lw1 x2qxvk ks8xh 6m5dz4 mztr0v 4ldqpds pg9or5 4ldqpds 12akx4h 4ldqpds lbzu2d 2aovcow ruu1x1 2aovcow 7va5mb ko7u68 9hzpkz ko7u68 b4p9jn ko7u68 cretib ko7u68 ee4dgz ko7u68 g0txfn ko7u68 hnjheb ko7u68 ja91cz ko7u68 @1c,i @g,i 7lx 2og8 9004hx 2aovcow sw8hid 4ldqpds zuail 561yjk 1eioi9 561yjk 1d0ptkf 4ldqpds 1pds68f 4ldqpds c26x1 tro8w 13sf2d5 2aovcow 19a62bt 2aovcow 1ft0a6h 2aovcow 38cgrev 4ldqpds 3le5747 4ldqpds 3yftmtj 4ldqpds 4bhi2iv 4ldqpds @1c,i @g,i d1ofpb 4ldqpds jogyjr 4ldqpds wq5e93 4ldqpds igfqq5 2aovcow oz9ykt 2aovcow ri8a31 2aovcow y12hxp 2aovcow 4lpkrv ac3x34 16r1thp 2aovcow bvungv ko7u68 dik7fj ko7u68 5vv89z 89oqgw 6jcngn 89oqgw 76u2nb 89oqgw 7ubhtz 89oqgw @1c,i @g,i d1ofpb 4ldqpds mdmup 561yjk 1120ud 561yjk 118xpyh 4ldqpds 1eam5nt 4ldqpds 1je0bsd 4ldqpds 1wforhp 4ldqpds 10zmhmp 2aovcow 2dpdi71 4ldqpds 2n54ygd 4ldqpds 306te5p 4ldqpds brlm7z gjdgxs d2kglb gjdgxs edjayn gjdgxs foi5bz gjdgxs @1c,i @g,i 7lx 2og8 n7rl2n 4ldqpds 109g0rz 4ldqpds 8hsgpt x2qxvk b3q5gh x2qxvk un58en 2aovcow 22af7yh 4ldqpds 7xb0kv gjdgxs 1sbu4z 3b2ozk 4uzxdv 89oqgw r3pb17 15cfocg 1mdmuv9 2aovcow 1swh2px 2aovcow 1zfbakl 2aovcow 25y5if9 2aovcow @1c,i @g,i 7lx 2og8 7lx 1c84 mtr 2og8 1c4auu1 4ldqpds 1p5zajd 4ldqpds 8hdugd ko7u68 149ui7r 2aovcow 2cudygz 4ldqpds 2l3nc2v 4ldqpds jv2sxp x2qxvk 30ju7xt 4ldqpds 37l3egf 4ldqpds 3kmru5r 4ldqpds 3xog9v3 4ldqpds 4aq4pkf @7c,11 @1u,6 7lx o42 7lx jag 3solfx 89oqgw 4g60ml 89oqgw 2k58rfl 4ldqpds 2owy6tb 4ldqpds 2s8140d 4ldqpds aoexg1 gjdgxs @cu,18 jxft3 gjdgxs 7sk83r 4ldqpds elh44t 4ldqpds 8ludoz 2aovcow f4oljn 2aovcow 7fxr1p x2qxvk a1vfsd x2qxvk 197xcf 3b2ozk 1im3f3 3b2ozk 1s09hr 3b2ozk 21efkf 3b2ozk 2asln3 3b2ozk 2k6rpr 3b2ozk 2tkxsf 3b2ozk 32z3v3 3b2ozk @1c,i @g,i 9fxwcx 4ldqpds 1lkeyn ko7u68 ljs8y3 4ldqpds 4vtxil x2qxvk 7hrm99 x2qxvk 176wztv 4ldqpds 1k8lfj7 4ldqpds 1tb0evf 4ldqpds 26coukr 4ldqpds 2jedaa3 4ldqpds 2wg1pzf 4ldqpds 39hq5or 4ldqpds 3mjele3 4ldqpds 3zl313f 4ldqpds 4cmrgsr @cu,11 6gkoq1 2aovcow h8zfi3 4ldqpds 6y937r 15cfocg uxoktl 4ldqpds 17zd0ix 4ldqpds 9rxwhv x2qxvk cdvl8j x2qxvk 12mktn 2l0z9s 19yrth 2l0z9s ngyvbr 15cfocg qqdz93 15cfocg 3a8pwtj 4ldqpds 3naeciv 4ldqpds 40c2s87 4ldqpds 4ddr7xj @7c,13 iw3fkx 4ldqpds vxrva9 4ldqpds 106pid9 4ldqpds 1d8dy2l 4ldqpds 5ib2f5 gjdgxs 6t9wsh gjdgxs 22rsjal 4ldqpds 2ftgyzx 4ldqpds 2qf0l0f 4ldqpds 33gp0pr 4ldqpds 3bzl3f3 4ldqpds 3p19j4f 4ldqpds 41ef9m7 4ldqpds 4eg3pbj @gi,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block002

namespace DiskCovering.N24.B16.PhaseFrames.Block003
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 0 1 d1ofpb 4ldqpds jyt1gp 4ldqpds x0hh61 4ldqpds 11vo5v5 4ldqpds 1exclkh 4ldqpds e8iho5 15cfocg hhxllh 15cfocg rgkej 1njchs 18h0ybb 2aovcow jqui7n x2qxvk mcs6yb x2qxvk 1hx4zn 22f6m8 1nshsb 22f6m8 10akzzh 15cfocg 13k03wt 15cfocg 0 1 @2,y 7lx 2og8 a2yod 22f6m8 fybh1 22f6m8 ag2j83 15cfocg dphn5f 15cfocg upjar7 2aovcow 118dilv 2aovcow 28b0cmr 4ldqpds 961hzb gjdgxs 2s94pix 4ldqpds 33vcof9 4ldqpds 1nkrh5n 2aovcow 1u3lp0b 2aovcow 10517cb 15cfocg 13egb9n @1u,13 q1i4pr 4ldqpds 1336kf3 4ldqpds h309t 1njchs ls3b5 1njchs dj483h x2qxvk g51wu5 x2qxvk 2dswx3x 4ldqpds 1bov219 2aovcow a8mgo3 gjdgxs 347hitf 4ldqpds 3aepsat 4ldqpds 3nge805 4ldqpds 3zow201 4ldqpds 4cqkhpd 4ldqpds @1c,i @g,i 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag f1ys8n x2qxvk hnwgzb x2qxvk n5flql 15cfocg 2re5wq5 4ldqpds 2vymeqn 4ldqpds 331mzhl 4ldqpds 37h6r7v 4ldqpds 3kiv6x7 4ldqpds 3xkjmmj 4ldqpds 4am82bv @1u,11 3ic1tj 4ldqpds 5erg0v 4ldqpds b5kht 44ud8g 7w2hc3 2aovcow eewp6r 2aovcow jdhx1j 2aovcow pwc4w7 2aovcow wf6cqv 2aovcow 12y0klj 2aovcow 19gusg7 2aovcow 1fzp0av 2aovcow 1mij85j 2aovcow 1t1dg07 2aovcow 1zk7nuv 2aovcow 2631vpj 2aovcow @1c,i @g,i 20cmpr 15cfocg 2sd98v 15cfocg a14pqz 2aovcow nddip5 4ldqpds 10f1yeh 4ldqpds 17mkswn 4ldqpds 1ko98lz 4ldqpds 1vrrjqn 4ldqpds 28tfzfz 4ldqpds 2lv4f5b 4ldqpds 2ywsuun 4ldqpds 1nr0n8j 2aovcow 1u9uv37 2aovcow 20sp2xv 2aovcow 27bjasj @1u,11 1fyhed ko7u68 7tykkj 2aovcow qgm0ut 4ldqpds u01n9l 4ldqpds 171q2yx 4ldqpds cb1gu7 15cfocg fkgkrj 15cfocg zcjvm7 2aovcow 15ve3gv 2aovcow 1ce8bbj 2aovcow 1ix2j67 2aovcow 3c1096d 4ldqpds 3p2oovp 4ldqpds 41tvjbx 4ldqpds 4evjz19 @7c,13 ishi6r 4ldqpds vu5xw3 4ldqpds 2jctv bmmeq dtitd 1aihmw 2r6hl1 89oqgw 3enwrp 89oqgw iqobtl 15cfocg m03fqx 15cfocg 1deknnh 2aovcow 1jxevi5 2aovcow f1lqs3 ko7u68 gobaqr ko7u68 5tiejd 6m5dz4 6caqop 6m5dz4 @1c,i @g,i d1ofpb 4ldqpds 2j1zgv ko7u68 45rjfj ko7u68 147fp 4rgu8 1hqed 4rgu8 1ms0ro9 4ldqpds 1ztp7dl 4ldqpds 26w61ff 4ldqpds 2jxuh4r 4ldqpds 1f3304b 2aovcow 1llx7yz 2aovcow fbcv9n ko7u68 gy2f8b ko7u68 10fgep1 15cfocg 13ovimd @eo,13 lqrp5h 4ldqpds ysg4ut 4ldqpds 1574f8l 4ldqpds 1i8suxx 4ldqpds 1phozlb 4ldqpds 22jdfan 4ldqpds 295vktv 4ldqpds 2lrvznt 4ldqpds cvsawn ko7u68 stse6r 15cfocg 1p20rqn 2aovcow 1vkuzlb 2aovcow 41cnxlt 4ldqpds 4eecdb5 @cu,13 6beb1f 15cfocg 9kteyr 15cfocg 1gobkp 561yjk 1vcpkd 561yjk dk7a39 x2qxvk g64ytx x2qxvk 2eqxjax 4ldqpds 2phb001 4ldqpds 2x5h5fr 4ldqpds gmzub ntc74 7l1tz9 ac3x34 8eelyl ac3x34 40jmwtb 4ldqpds 4dlbcin @eo,1b f00rvl x2qxvk hlygm9 x2qxvk 1aiulb1 2aovcow 2t8p05d 4ldqpds 1hdzmtj 2aovcow 36u78a3 4ldqpds 5ymrnf 89oqgw 6m46u3 89oqgw hvfd71 ko7u68 ji4x5p ko7u68 @1c,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block003

namespace DiskCovering.N24.B16.PhaseFrames.Block004
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 0 1 6w7zh 15cfocg 27mu55 4ldqpds 6ylmf 3b2ozk 3mgk3p 15cfocg 6vvo11 15cfocg a5aryd 15cfocg depvvp 15cfocg go4zt1 15cfocg jxk3qd 15cfocg n6z7np 15cfocg qgebl1 15cfocg tptfid 15cfocg wz8jfp 15cfocg 108nnd1 15cfocg 13i2rad 15cfocg 0 1 @2,y 3q71h 2l0z9s 9h8xjx 4ldqpds ig46yv 4ldqpds 1dvauj ac3x34 2782tv ac3x34 m0v36p 2aovcow sjpb1d 2aovcow z2jiw1 2aovcow 15ldqqp 2aovcow 1c47yld 2aovcow 1in26g1 2aovcow 1osrok5 2aovcow 1vblwet 2aovcow 427dvdn 4ldqpds 4f92b2z 4ldqpds @1c,i @g,i 94zor 44ud8g e158i5 4ldqpds chb47h 2aovcow sw4hxt 4ldqpds 15xsxn5 4ldqpds orgyb7 2aovcow vab65v 2aovcow 211lzk1 4ldqpds 2e3af9d 4ldqpds 2r4yuyp 4ldqpds 346nao1 4ldqpds 3ebfac1 4ldqpds 3rd3q1d 4ldqpds 428zwf3 4ldqpds 4faoc4f @1u,11 7lx 2og8 i3c72v 4ldqpds v50ms7 4ldqpds 8usdsr 15cfocg c47hq3 15cfocg 27hhqt 6m5dz4 2q9tw5 6m5dz4 7mql8f gjdgxs 8xpflr gjdgxs 2tju4v7 4ldqpds 36likkj 4ldqpds 3ewb8dn 4ldqpds 3rxzo2z 4ldqpds 425lngf 4ldqpds 4f7a35r @1u,13 kiaxex 4ldqpds xjzd49 4ldqpds 2hg8zj ac3x34 3at0yv ac3x34 1ou0sat 4ldqpds 21vp805 4ldqpds gdekb7 x2qxvk izc91v x2qxvk 1gse2tx 2aovcow 1nb8aol 2aovcow 3h7hg0r 4ldqpds 3u95vq3 4ldqpds 10kuazz 15cfocg 13u9exb @7c,11 7lx 2og8 kzq1yx 4ldqpds y1eho9 4ldqpds 83rhtp x2qxvk app6kd x2qxvk 65y5ht gjdgxs 7gwzv5 gjdgxs 2agc7kf 4ldqpds 2ni0n9r 4ldqpds 2xrcge7 4ldqpds 3aqce9r 4ldqpds 697oj3 89oqgw 6wp3pr 89oqgw gg6k3 ilsnk hx0r9 ilsnk @1c,i @g,i 6iu7un 2aovcow c8odat 2aovcow iril5h 2aovcow n2uaj3 2aovcow tloidr 2aovcow dl7smr x2qxvk g75hdf x2qxvk 2fpxz27 4ldqpds jxgxlb x2qxvk llacjp x2qxvk 1nf86et 2aovcow 1q48jh7 2aovcow 1wn2rbv 2aovcow 20pgw1z 2aovcow 278b3wn 2aovcow @1c,i @g,i d1ofpb 4ldqpds q3cven 4ldqpds 1351b3z 4ldqpds puicgx 2aovcow wdckbl 2aovcow 22wb4oj 4ldqpds 2fxzkdv 4ldqpds 1avveat 2aovcow 6gfced ac3x34 1itrv3z 2aovcow 3afqc6t 4ldqpds 1pbtpun 2aovcow 1vunxpb 2aovcow 406lzu7 4ldqpds 4d8afjj @b0,10 0 0 1 14e737 15cfocg 3h0h19 2aovcow g1n6c5 4ldqpds 444uzj x2qxvk 6q2jq7 x2qxvk 19sxa8h 4ldqpds 1mulpxt 4ldqpds 1zwa5n5 4ldqpds 2cxylch 4ldqpds 2pzn11t 4ldqpds 331bgr5 4ldqpds 3g2zwgh 4ldqpds 3t4oc5t 4ldqpds 42os6xr 4ldqpds 4fqgmn3 @cw,11 8trknv 4ldqpds cggblh 4ldqpds 2cevzp gjdgxs 3gv1yr ko7u68 53klxf ko7u68 684yrd ko7u68 7uuiq1 ko7u68 23fd621 4ldqpds 2gh1lrd 4ldqpds 2tiq1gp 4ldqpds 36keh61 4ldqpds 1q9ngen 2aovcow 1wsho9b 2aovcow 42oa6rl 4ldqpds 4fpymgx @eq,11 c7tkv3 4ldqpds 47usyt 15cfocg 7h9ww5 15cfocg ou2p3 3b2ozk y88rr 3b2ozk rq2tc3 2aovcow y8x16r 2aovcow 133y8ff 2aovcow 19msga3 2aovcow 1g5mo4r 2aovcow 1mogvzf 2aovcow 1qpo3pz 2aovcow 1x8ibkn 2aovcow 42rty5b 4ldqpds 4ftidun @gk,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block004

namespace DiskCovering.N24.B16.PhaseFrames.Block005
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 0 1 7lx 2og8 k3oz97 4ldqpds x5deyj 4ldqpds 13odgrt 4ldqpds 1gq1wh5 4ldqpds 1ptuf6h 4ldqpds 22viuvt 4ldqpds 2c46q39 4ldqpds 2p5v5sl 4ldqpds dlg5n9 ko7u68 f85plx ko7u68 csm0h5 gjdgxs e3kuuh gjdgxs 432oej7 4ldqpds 4g4cu8j 4ldqpds 0 1 @2,y 7lx 2og8 acrseb 2aovcow gvm08z 2aovcow kbqaa5 2aovcow quki4t 2aovcow ckogk1 x2qxvk f6m5ap x2qxvk l7me6b 15cfocg oh1i3n 15cfocg r8eww5 15cfocg uhu0th 15cfocg csb343 gjdgxs e39xhf gjdgxs 21hev4f 2aovcow 28092z3 2aovcow @1c,i @g,i 7lx 2og8 nog247 4ldqpds 10q4htj 4ldqpds 19g5roj 4ldqpds 1mhu7dv 4ldqpds 1w37zpp 4ldqpds 294wff1 4ldqpds 2gs4qdx 4ldqpds 2ttt639 4ldqpds 6x9q9f ac3x34 63s7wl 89oqgw 1rj5zf5 2aovcow 1y2079t 2aovcow 42asm0h 4ldqpds 4fch1pt @3o,13 7lx 1c84 mtr 2og8 a7kwrr x2qxvk ctilif x2qxvk 3qoikb 89oqgw 4e5xqz 89oqgw 2ml2oer 4ldqpds 1gqet8n 2aovcow 34l4o67 4ldqpds 2ft5yh 3b2ozk 3hxkmdt 4ldqpds 3uz9235 4ldqpds 5talpd 6m5dz4 6c2xup 6m5dz4 @1c,i @g,h 0 @k,4 nw31j 4ldqpds 2aff97 x2qxvk l4pxfl 4ldqpds y6ed4x 4ldqpds 1b82su9 4ldqpds 1o9r8jl 4ldqpds 21bfo8x 4ldqpds 2ed43y9 4ldqpds 2resjnl 4ldqpds 34ggzcx 4ldqpds 3hi5f29 4ldqpds 3ujturl 4ldqpds 10v7511 15cfocg 144m8yd 15cfocg @1e,h @g,j 1ps9zj 15cfocg a4ody3 4ldqpds 24i721 gjdgxs d4ybm3 2aovcow jnsjgr 2aovcow 1f8al15 4ldqpds 1s9z0qh 4ldqpds 25bngft 4ldqpds 2idbw55 4ldqpds 2vf0buh 4ldqpds 38gorjt 4ldqpds muqyl tro8w p7ah9 tro8w iefebt ko7u68 k14yah ko7u68 @1c,i @g,i 133rgl gjdgxs 1j0m5v gjdgxs 2tzgj7 gjdgxs 46103x ko7u68 5sqk2l ko7u68 6z3hcd ko7u68 8lt1b1 ko7u68 14ai7q5 2aovcow 1atcfkt 2aovcow 1hc6nfh 2aovcow 1nv0va5 2aovcow 1rtfxln 2aovcow 1yca5gb 2aovcow 43a4cun 4ldqpds 4gbssjz @b2,13 4suz1d 15cfocg 82a2yp 15cfocg 12shpvt 4ldqpds 1fu65l5 4ldqpds 1pzp0jr 4ldqpds 231dg93 4ldqpds 2du3j27 4ldqpds 2qvryrj 4ldqpds md0olt x2qxvk oyydch x2qxvk 3mpp30p 4ldqpds 3zrdiq1 4ldqpds 21ysozd 2aovcow 28hmwu1 @b2,11 d1ofpb 4ldqpds ku719l 4ldqpds xvvgyx 4ldqpds 15gok0d 4ldqpds 1iiczpp 4ldqpds g81txz 15cfocg jhgxvb 15cfocg 2fulnnn 4ldqpds 2swa3cz 4ldqpds 348qcc7 4ldqpds 3haes1j 4ldqpds 3mhoji1 4ldqpds 3zjcz7d 4ldqpds 2ybent 3b2ozk 37pkqh 3b2ozk @1c,i @g,i 7lx 2og8 mqrz03 4ldqpds zsgepf 4ldqpds 5kqiz7 ko7u68 77g2xv ko7u68 1wd3vvv 4ldqpds 29esbl7 4ldqpds 2ifzpkx 4ldqpds 2vho5a9 4ldqpds 35fq0tb 4ldqpds vbz5gn 15cfocg 3qr1j 4rgu8 tnln yakg tg6ezn x2qxvk w243qb x2qxvk @1c,i @g,i @cw,6 clh85z 15cfocg fuwc3b 15cfocg 11d31kz 2aovcow 17vx9fn 2aovcow 9ji8l3 gjdgxs 2zpck81 4ldqpds 37klnsl 4ldqpds fohylv ko7u68 1sknwvt 2aovcow 1z3i4qh 2aovcow 3nursz 44ud8g 3zlheb 44ud8g @1c,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block005

namespace DiskCovering.N24.B16.PhaseFrames.Block006
open PhaseFrameBindings CompactData
def data : Payload := ⟨473, "c 0 @1,4 1 3i4ccr 4ldqpds 1krtpt 15cfocg iswga7 4ldqpds d7dnpr 2aovcow jq7vkf 2aovcow q923f3 2aovcow wrwb9r 2aovcow 13aqj4f 2aovcow 19tkqz3 2aovcow 1gceytr 2aovcow 1mv96of 2aovcow 1te3ej3 2aovcow 1zwxmdr 2aovcow 44bcyrt 4ldqpds 4hd1eh5 4ldqpds 0 1 @2,y 8bu1x 44ud8g ddkywl 4ldqpds qf9elx 4ldqpds 804lnn 15cfocg b9jpkz 15cfocg 29kza3 6m5dz4 2sdbff 6m5dz4 3b5nkr 6m5dz4 3txzq3 6m5dz4 4cqbvf 6m5dz4 4vio0r 6m5dz4 1sy509t 2aovcow 1zgz84h 2aovcow 5wv83r 6m5dz4 6fnk93 6m5dz4 @1c,i @g,i d1ofpb 4ldqpds j5hbe3 4ldqpds w75r3f 4ldqpds 12qijj9 4ldqpds 1fs6z8l 4ldqpds fi0bn5 15cfocg irffkh 15cfocg 2ooo3p 561yjk 33d23d 561yjk 1jzvqbn 2aovcow 1qipy6b 2aovcow 58gvjn 6m5dz4 5r97oz 6m5dz4 43zhgvx 4ldqpds 4h15wl9 @3o,11 7lx 2og8 kwomln 4ldqpds xyd2az 4ldqpds 167hqef 4ldqpds 1j9663r 4ldqpds xgqqth 2aovcow 13zkyo5 2aovcow 2iwe515 4ldqpds 2vy2kqh 4ldqpds 37j126n 4ldqpds 3kj0lsz 4ldqpds 1ujeaxh 2aovcow 2128is5 2aovcow 44dvzph 4ldqpds 4hfkfet @5i,11 d1ofpb 4ldqpds 138nfl 89oqgw 1qq2m9 89oqgw lux58z 2aovcow sdrd3n 2aovcow 1wmodqz 4ldqpds 29octgb 4ldqpds 97t10h gjdgxs airvdt gjdgxs 384l7p5 4ldqpds 3ki4z71 4ldqpds 5b8ud5 6m5dz4 5u16ih 6m5dz4 223f4z5 2aovcow 28m9ctt 2aovcow @1c,i @g,i d1ofpb 4ldqpds 6br8st 15cfocg 9l6cq5 15cfocg 2h6iab 89oqgw 34nxgz 89oqgw iqbok3 15cfocg lzqshf 15cfocg 1cdkxx5 2aovcow 1iwf5rt 2aovcow 3p6bs9 561yjk 3klqthr 4ldqpds ghxwpb ko7u68 i4ngnz ko7u68 43i1hmd 4ldqpds 4gjpxbp @96,10 @1,6 1 6nd6vh 4ldqpds 5bjkun 2aovcow budspb 2aovcow vxes4x 4ldqpds 18z37u9 4ldqpds 1m0rnjl 4ldqpds 1z2g38x 4ldqpds 2c44iy9 4ldqpds 2p5synl 4ldqpds 327hecx 4ldqpds 3f95u29 4ldqpds 6oxjdt 89oqgw 7ceykh 89oqgw 22sixdv 2aovcow 4huov49 @b6,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block006

namespace DiskCovering.N24.B16.PhaseFrames.Block007
open PhaseFrameBindings CompactData
def data : Payload := ⟨601, "c 0 1 338a1b 15cfocg hszesf 4ldqpds uunuhr 4ldqpds ism90v 2aovcow pbggvj 2aovcow v5a08f 2aovcow 11o4833 2aovcow 2g70y4p 4ldqpds 2t8pdu1 4ldqpds 36adtjd 4ldqpds 3jc298p 4ldqpds 1ujc8rb 2aovcow 2126glz 2aovcow 115oa2t 15cfocg 14f3e05 15cfocg 0 1 @2,y 7lx 2og8 57watt 15cfocg 8hber5 15cfocg leglyx 2aovcow rxattl 2aovcow drwtu1 x2qxvk gduikp x2qxvk 2lwnhs9 4ldqpds 2yybxhl 4ldqpds 3as16tt 4ldqpds 3niydl9 4ldqpds 1vr5m87 2aovcow 229zu2v 2aovcow 453j7n5 4ldqpds 4i57nch 4ldqpds @1c,i @g,i 7lx 2og8 46zh7d x2qxvk 6sx5y1 x2qxvk 16zhsep 4ldqpds 1k16841 4ldqpds 1x2untd 4ldqpds 2a4j3ip 4ldqpds 4pec4x 89oqgw 5cvrbl 89oqgw 3axlsgl 4ldqpds 1tt7brp 2aovcow 1vsalgr 2aovcow 22b4tbf 2aovcow 22kcwc7 2aovcow 4i58e49 @1u,13 odwz5j 4ldqpds 11fleuv 4ldqpds 1cvhl8n 4ldqpds 1px60xz 4ldqpds 22yugnb 4ldqpds 2g0iwcn 4ldqpds jowrl9 x2qxvk maugbx x2qxvk 3d3ewx1 4ldqpds 1twifo7 2aovcow 3r033s5 4ldqpds 4m3xx7 561yjk 2286yfr 2aovcow 28r16af 2aovcow @1c,i @g,h @1,6 1 2uupyp 4ldqpds 1rdlof 15cfocg 50splr 15cfocg 8a7tj3 15cfocg bjmxgf 15cfocg et21dr 15cfocg i2h5b3 15cfocg lbw98f 15cfocg olbd5r 15cfocg ruqh33 15cfocg v45l0f 15cfocg ydkoxr 15cfocg 11mzsv3 15cfocg 4b25uih 4ldqpds 4hoiq4d @5o,11 9zb1cp 4ldqpds 7nlw03 2aovcow e6g3ur 2aovcow 11ha6zx 4ldqpds 1eiymp9 4ldqpds 1rkn2el 4ldqpds 24mbi3x 4ldqpds 2hnzxt9 4ldqpds 2upodil 4ldqpds 37rct7x 4ldqpds 3kt18x9 4ldqpds 1wfyzfb 2aovcow 22yt79z 2aovcow 7kxrar 89oqgw 29388ep @3u,10 1 7lx 2og8 kuvahp 4ldqpds xwjq71 4ldqpds 250lmd 89oqgw 2si0t1 89oqgw 3fzfzp 89oqgw 43gv6d 89oqgw ishdt3 x2qxvk lef2jr x2qxvk 3autpop 4ldqpds 3nm9s6h 4ldqpds 3rlliax 4ldqpds 44n9y09 4ldqpds 22l4ha7 2aovcow 292ujzb @1u,13 ahiw3l 2aovcow h0d3y9 2aovcow 1704wfn 4ldqpds 1k1tc4z 4ldqpds 1x3hrub 4ldqpds 2a567jn 4ldqpds 2m5iynf 4ldqpds 2z77ecr 4ldqpds nspvkt x2qxvk wx4okp 15cfocg xwnqnr 15cfocg 1162ul3 15cfocg tu45qf x2qxvk 4i5euvj @b6,13 nosstj 4ldqpds 10qh8iv 4ldqpds 1cijvwx 4ldqpds 1pk8bm9 4ldqpds 22lwrbl 4ldqpds 2fnl70x 4ldqpds 1dzvovb 2aovcow 1kipwpz 2aovcow 3ft2wcn 4ldqpds 3r5quun 4ldqpds 3ujotcj 4ldqpds 11axokz 15cfocg 22s1u87 2aovcow 38pnnb 3b2ozk @1c,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block007

namespace DiskCovering.N24.B16.PhaseFrames.Block008
open PhaseFrameBindings CompactData
def data : Payload := ⟨281, "c 0 @1,8 1 1hdwwn x2qxvk 1a0mxd gjdgxs 2kzhap gjdgxs 12l3pn3 4ldqpds 1fms5cf 4ldqpds 1sogl1r 4ldqpds 25q50r3 4ldqpds 2irtggf 4ldqpds 2vthw5r 4ldqpds 38v6bv3 4ldqpds 3lwurkf 4ldqpds 3y1368b 4ldqpds 4b2rlxn 4ldqpds 4de98i7 4ldqpds wgqv7b x2qxvk 0 1 @2,y 7lx 2og8 jzp39p 4ldqpds x1diz1 4ldqpds ar9uyr 15cfocg e0oyw3 15cfocg ha42tf 15cfocg kjj6qr 15cfocg nsyao3 15cfocg r2delf 15cfocg ubsiir 15cfocg xl7mg3 15cfocg 3vuztft 4ldqpds 48wo955 4ldqpds 24s9kp9 2aovcow 29a61vh 2aovcow @1c,i @g,i 7lx 2og8 bzt0r 2l0z9s jc00l 2l0z9s 8vhxvt x2qxvk bhfmmh x2qxvk e3dbd5 x2qxvk gpb03t x2qxvk jb8ouh x2qxvk lx6dl5 x2qxvk f9t2t7 ko7u68 3r3phdf 4ldqpds 3v1xxn7 4ldqpds 47c24ph 4ldqpds 23u53t1 2aovcow 297um97 @1u,13 nnj3q5 4ldqpds 10p7jfh 4ldqpds c4iks9 15cfocg fdxopl 15cfocg incsmx 15cfocg lwrwk9 15cfocg 697gmt ac3x34 72k8m5 ac3x34 rw6q3 117lb4 1vohbsz 2aovcow 3urbtr5 4ldqpds tvkiez x2qxvk 22v1hud 2aovcow k9kevn ko7u68 @1c,i @g,h @7l,7"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block008

namespace DiskCovering.N24.B16.PhaseFrames.Block009
open PhaseFrameBindings CompactData
def data : Payload := ⟨345, "c 0 0 0 1 13i863 gjdgxs 90apol 2aovcow fj4xj9 2aovcow m1z5dx 2aovcow sktd8l 2aovcow z3nl39 2aovcow 15mhsxx 2aovcow 1c5c0sl 2aovcow 1io68n9 2aovcow 1p70ghx 2aovcow 1vpuocl 2aovcow 10emuu7 15cfocg 13o1yrj 15cfocg 201hzn 22f6m8 21ajar 22f6m8 0 1 @2,y 7lx 2og8 b7anb1 2aovcow hq4v5p 2aovcow nq2env 2aovcow u8wmij 2aovcow 10rqud7 2aovcow 17al27v 2aovcow 1dtfa2j 2aovcow 1kc9hx7 2aovcow 1qv3prv 2aovcow 1xdxxmj 2aovcow hv3gmz ko7u68 18adzz 1bmoe8 j9638j ko7u68 g9t5af gjdgxs @1c,i @g,i 7lx 2og8 n6mzbl 4ldqpds 108bf0x 4ldqpds obwfkf 2aovcow uuqnf3 2aovcow 11dkv9r 2aovcow 17wf34f 2aovcow 1ef9az3 2aovcow 1ky3itr 2aovcow 522dkb 6m5dz4 3urj6vb 4ldqpds hthg37 ko7u68 17z75l 1bmoe8 48yuhdb 4ldqpds 29ara4h 2aovcow @1c,i @g,h @1,c 1 7lx 2og8 4p9i9j x2qxvk 7b7707 x2qxvk 9x4vqv x2qxvk cj2khj x2qxvk f50987 x2qxvk hqxxyv x2qxvk kcvmpj x2qxvk mytbg7 x2qxvk pkr06v x2qxvk s6ooxj x2qxvk 22ilp7j 2aovcow 291fx27 2aovcow g8rcoz gjdgxs 4jdbhhp 4ldqpds @1q,j @g,h 7lx 2og8 69u76z 15cfocg 9j9b4b 15cfocg csof1n 15cfocg g23iyz 15cfocg jbimwb 15cfocg mkxqtn 15cfocg pucuqz 15cfocg t3ryob 15cfocg wd72ln 15cfocg zmm6iz 15cfocg 21pp2aj 2aovcow 7utb2t 89oqgw 13b9nlv 15cfocg 29jyk6t @40,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block009

namespace DiskCovering.N24.B16.PhaseFrames.Block010
open PhaseFrameBindings CompactData
def data : Payload := ⟨473, "c 1 1 28vbtmp spmvwn4 1v8aahdl cre66i9s 2vgy63md cre66i9s 3vpm1pv5 cre66i9s 4vy9xc3x cre66i9s 16fsczo5 2jvmu3nk 6wfloklh cre66i9s 7wo9k6u9 cre66i9s 4gggpwjj 6dp3394w lltbiwl spmvwn4 f45oq21 idiytj4 b5uhgd1z cre66i9s 1e8b6jox 1lf9rta8 bdk97p8t cre66i9s ca1rbfw9 cre66i9s -7k0v6c952nk9 l3r41ifs0q5ts -3ccrg98f0h7 23z405fz79tds -1ymfh 18b47glfy8 -129nmpp 3f2voq3kb28 -5yp9fp fduyl9g1ds -dgw38cp dobiqwe988w -73kx8lz 6u5rdg74m4g -mhb9zlv dobiqwe988w -ni4a4sv dobiqwe988w -wbpjir1 dobiqwe988w -3bmus93 1d8coaftq0w -97339rt 3f2voq3kb28 -10j2mef3 dobiqwe988w -vwxx3l fduyl9g1ds -516u1il 2qgpckvng1s -1a70kd 2qgpckvng1s -1g0e1yf 3f2voq3kb28 1 1 367ehg9 19xtf1ts 1mtpa8e7 cre66i9s 2n2d5umz cre66i9s 3mh58xbd cre66i9s 4mpt4jk5 cre66i9s 5myh05sx cre66i9s 1bu86ct5 2jvmu3nk 7nfsreah cre66i9s 4bu8bi9n 6dp3394w l4o0wvt spmvwn4 ad3lbyc3 cre66i9s 1dz4wm9x 1lf9rta8 b3t38yop cre66i9s gi57255 idiytj4 c9ys0riv cre66i9s -7k0v6c8ujdt9 l3r41ifs0q5ts 3ffk6jxn7vv 23z405fz79tds 1t19jtv 6u5rdg74m4g 22r6v2b 6u5rdg74m4g 1jv9xil 6u5rdg74m4g -48fafsx dobiqwe988w -2hciuc3 6u5rdg74m4g -2ndan0f 2qgpckvng1s -e9nhc93 dobiqwe988w -n38qq79 dobiqwe988w -bzxvizj 6u5rdg74m4g -7ahwtop 3f2voq3kb28 -vqps9ch dobiqwe988w -59ksegt 2qgpckvng1s -bk9zed5 6u5rdg74m4g -37rnv5h dobiqwe988w -2uj4rq5 6u5rdg74m4g 1 1 stdhvgp cre66i9s qfmmanf 6dp3394w hf97bbh 2jvmu3nk 1ncdtnx7 6dp3394w 25gprh1l 6dp3394w 2nl1pa5z 6dp3394w 6bera6kr cre66i9s 7bnf5stj cre66i9s 8bw31f2b cre66i9s 96aw8vuz cre66i9s a6jk4i3r cre66i9s b33l9eub cre66i9s 2rrwbctx 36ujjmkg 1ff29etn 1lf9rta8 65bajzjb 6dp3394w -1iekmv90av29 47y80avyejmrk 6o3f6vbjavl 23z405fz79tds 6ir22pj dobiqwe988w a3yfd7z dobiqwe988w 2rgfa9p 3f2voq3kb28 3rz5ku1 6u5rdg74m4g 6tojwst dobiqwe988w -1b7zn1 cb362lyfi8 -2h9vqs5 dobiqwe988w -bav54qb dobiqwe988w -c7i5gi3 dobiqwe988w -le7hkgv dobiqwe988w -p6okt45 dobiqwe988w -1a4aq1r om6c57wv0g -mf1z9d9 dobiqwe988w -hnyo1j 3f2voq3kb28 -6cvcr01 dobiqwe988w 1 1 pxe94vb cre66i9s 1bedeydn cre66i9s 132s9r89 6dp3394w qrid65n 36ujjmkg hwu61cx 1lf9rta8 18vuaza1 36ujjmkg o9wiuj 1fojlfk 700oz5lp cre66i9s 809curuh cre66i9s 90i0qe39 cre66i9s 205c4egt 2jvmu3nk b0zchmkt cre66i9s 5iho8tj3 6dp3394w bdjekiyx cre66i9s cazh6bf1 cre66i9s -7k0v6c8yo8or l3r41ifs0q5ts akmq18cifg5 23z405fz79tds 9eqatax dobiqwe988w 1k30wex 1d8coaftq0w k0j677n dobiqwe988w 4so4g7z 3f2voq3kb28 igeqk0n dobiqwe988w 10mj3rh 1d8coaftq0w 4kq5g7v 6u5rdg74m4g bv1ihj dobiqwe988w -kryta9 dobiqwe988w -flbz2p5 dobiqwe988w -jdt2bcf dobiqwe988w -br2lccr 6u5rdg74m4g -kat7h3r dobiqwe988w -142dpl 2qgpckvng1s -f3yoyj urpx6iw2rk 1 0 @2,9 1 925ywk7 36ujjmkg 1x795uu3 cre66i9s 2xfx1h2v cre66i9s zf589tx 36ujjmkg b4bsslj spmvwn4 1hjh62yb 36ujjmkg vatkhr9 1lf9rta8 7u1jmnbl cre66i9s 2jnypf5 3oazri8 9dwz06uj cre66i9s ekso30z idiytj4 12xwtci5 19xtf1ts 25vtmp3r 2jvmu3nk bdhv62yt cre66i9s 2fmp5gln 2jvmu3nk -119qkhkbji0r l3r41ifs0q5ts -3uzpwgc81n1 23z405fz79tds -84tx0n 3f2voq3kb28 -mejsfj 1d8coaftq0w -3mwnvpd 6u5rdg74m4g -3uyqngb 3f2voq3kb28 -g64puoh dobiqwe988w -c852oj7 6u5rdg74m4g -cqjkr4p 6u5rdg74m4g -5xspzuh 2qgpckvng1s -ulmmb05 dobiqwe988w -t0a8vgf dobiqwe988w -n316eop dobiqwe988w -fxwuj63 dobiqwe988w -36n7tw3 3f2voq3kb28 -40xgjt dobiqwe988w -xw01gt 6u5rdg74m4g 1 1 h341qan 6dp3394w 1qobtfz1 cre66i9s 2qwzp27t cre66i9s x10k977 36ujjmkg l1l9kvp 1lf9rta8 a6ozcjh mywpiww 6nyjil29 cre66i9s 7k8mtq9f cre66i9s 8khapci7 cre66i9s 158gft4p 1lf9rta8 1zwpvx05 2jvmu3nk ara4qeyh cre66i9s 5dn2d7px 6dp3394w 5mufx1cx 6dp3394w 636vpifp 6dp3394w -1jsetz75hj59 l3r41ifs0q5ts ztf9rrusa9 11zk02pzlmwow 46ug5p 1d8coaftq0w 1czbbh 1pjfud1s5j4 -6pzu4x 3f2voq3kb28 -1gu2mtl 3f2voq3kb28 -6lm1s5l dobiqwe988w -704k01b 6u5rdg74m4g -f12459n dobiqwe988w -jw2t267 dobiqwe988w -ksptdxz dobiqwe988w -58qosev 3f2voq3kb28 -i6pvw13 dobiqwe988w -1doxy3x 1d8coaftq0w -allg9hf dobiqwe988w dan1yx 1d8coaftq0w -f7j5rd 2qgpckvng1s 1 1 mpx91h 96rherk 1l02dn5h cre66i9s 1tnpgnv 96rherk f11wegx 1lf9rta8 1349rpi1 36ujjmkg 11ul6je5 2jvmu3nk 69hlsb7h cre66i9s 22kkp9j 3oazri8 8763rcbr cre66i9s fyjk85x mywpiww zd3jqkf 19xtf1ts ap812ko1 cre66i9s 5cm0jakp 6dp3394w ba8lg90l cre66i9s c70x00k1 cre66i9s -ldqxx33gu9r 59xs0dly06jgg 321uyud611 2dh0064h3ojk 1w26p2b 6u5rdg74m4g dg2w7l urpx6iw2rk 6z6ckj3 dobiqwe988w 6rc3oh fduyl9g1ds 5a100vv dobiqwe988w gom9s5 dobiqwe988w -k4dvev dobiqwe988w -6kvv1zr dobiqwe988w -7hivdrj dobiqwe988w -1umrkv 2gm8ex6vwg -32izf65 3f2voq3kb28 -5vevted 6u5rdg74m4g -8jhsf6z dobiqwe988w 358sdef dobiqwe988w -zpnbp 4x8gtudrsw"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block010

namespace DiskCovering.N24.B16.PhaseFrames.Block011
open PhaseFrameBindings CompactData
def data : Payload := ⟨665, "c 1 1 7c7t7jn 36ujjmkg d3crqql 36ujjmkg 8ac0yep 19xtf1ts av7c8th 19xtf1ts 3zwupsxz cre66i9s 26i39b5 5qq6dq8 1go7s2qz 36ujjmkg 6tkgv19f cre66i9s 7tt4qni7 cre66i9s 33ikq3d 4ldqpds at9amm1 ectfybk 2nk8bxgf 36ujjmkg am8xbqb1 cre66i9s bamvr7zj cre66i9s c7mqyyrb cre66i9s -d3cxc383mq9 23z405fz79tds o78itiaauh f70stvzu95vk 1htbrzx 3f2voq3kb28 alskzkh dobiqwe988w farg5l7 dobiqwe988w 8sca0nv 6u5rdg74m4g 28a64qr 1pjfud1s5j4 7mpn4zv 6u5rdg74m4g 74b52ed 6u5rdg74m4g 6s35mtt dobiqwe988w 5vg5b21 dobiqwe988w -rtj1r cb362lyfi8 -2boy7an 6u5rdg74m4g -1r57csh 2qgpckvng1s -2s70s6b 6u5rdg74m4g jshvop 2qgpckvng1s -c3pz2h 1d8coaftq0w 1 1 rcp2t93 cre66i9s 2f8c7xp mywpiww 4rluyr5 spmvwn4 1dy471tp 6dp3394w 3orfl9pf cre66i9s 4hzz98kp cre66i9s 5i8n4uth cre66i9s 1aw9eht9 2jvmu3nk 7ipyw3b1 cre66i9s 8foyketp cre66i9s 1vziw07p 2jvmu3nk ag6abnb9 cre66i9s 58355twb 6dp3394w bbgerodd cre66i9s c7co7lnl cre66i9s -80hkiaxx7e9 ue1lnrzoibr4 40s0eyczkj5 11zk02pzlmwow 7zfh4x5 dobiqwe988w eikvjsx dobiqwe988w lwdy9lx dobiqwe988w d68s6xj 6u5rdg74m4g 78x4ean 3f2voq3kb28 rpn9q65 dobiqwe988w qou9kz5 dobiqwe988w hv9070z dobiqwe988w gylzv97 dobiqwe988w 57q6wkf dobiqwe988w 1f93nx5 dobiqwe988w -1cjicpz 6u5rdg74m4g i8yi5t dobiqwe988w 1xfgy1n dobiqwe988w -rqm3e9 3f2voq3kb28 1 1 mebqh6b cre66i9s k21kesn 6dp3394w 2kr6n79 idiytj4 175efsxb 6dp3394w 3an3u8wh cre66i9s 463mkgi7 cre66i9s 1al2m0or 36ujjmkg rtmagmh 1lf9rta8 imv9gd x2qxvk 56pwtf 82pk82 2atqhmxj 36ujjmkg 19xy89qv 1lf9rta8 58axz5ql 6dp3394w 5ot39n7t 6dp3394w 17v3vclv 19xtf1ts -y03w9e03959 2myw06sz039q8 akmq1xxdoi1 23z405fz79tds cxstgzx dobiqwe988w mv4j4xj dobiqwe988w 47wig7d 1pjfud1s5j4 jyyjftx 6u5rdg74m4g lk04azr 6u5rdg74m4g 13lzyi8n dobiqwe988w 3ux3fpd 1d8coaftq0w 1hkvujz om6c57wv0g 77qo5tx 3f2voq3kb28 3glo3h7 3f2voq3kb28 50yskmr 6u5rdg74m4g 5xlgrwf dobiqwe988w 2nbuh9 dobiqwe988w -465c0b 6u5rdg74m4g -2dcya01 dobiqwe988w 1 1 1jyvjvj 2jvmu3nk 4i9uevn 36ujjmkg 12nstktr cre66i9s x2apr37 6dp3394w 2ud9b4f7 cre66i9s 3ulx6qnz cre66i9s 4uul2cwr cre66i9s 5v38xz5j cre66i9s 1dgs5x2v 2jvmu3nk 7vkkp7n3 cre66i9s 8vt8ktvv cre66i9s 9w1wgg4n cre66i9s nh7wg2p spmvwn4 2unlyisz 36ujjmkg 62rgwrfh 6dp3394w -3s0fl1k54mxr ajvk0r7w0d2ww akmq2apjcel 23z405fz79tds rka66sl dobiqwe988w 18y4ab09 dobiqwe988w tr5g2f7 6u5rdg74m4g 60eup4t 1d8coaftq0w eugoxm7 3f2voq3kb28 1f3pc82v dobiqwe988w 20468r7 joxvbdj37k 8927ql5 2qgpckvng1s 14co2d5x dobiqwe988w pc423r1 dobiqwe988w ljmyv3r dobiqwe988w 137felx urpx6iw2rk 110v0rb dobiqwe988w -2sclat urpx6iw2rk -1982asd dobiqwe988w 1 0 1 0 1 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 5ye5amoz cre66i9s 1e4k8g6r 2jvmu3nk 7p2lyeqf cre66i9s lp45ib wau8w8 1t60ud0z 2jvmu3nk 9q414c1p cre66i9s f1opdc1 idiytj4 2mugwn4f 36ujjmkg bcj6prbb cre66i9s c26vfj2t cre66i9s 1hw2527x56r 9hw00ohweq68 -8t57lx8xxl 2dh0064h3ojk -84tx0n 3f2voq3kb28 -9i439yr dobiqwe988w -ajvx527 dobiqwe988w -3db2vl 2gm8ex6vwg -9q3nm5z 6u5rdg74m4g -1f6frh scvhqglq8 -ppbrt55 dobiqwe988w -4y0dy4n 2qgpckvng1s -2m2rsq1 1pjfud1s5j4 -3dvw3jr 2qgpckvng1s -8r5kn23 dobiqwe988w -1ch5nqp 6u5rdg74m4g -2pccej9 dobiqwe988w 64pdf5 2qgpckvng1s 9csgmh 1pjfud1s5j4 @1u,4 ybtdd0j 6dp3394w 1gg5b64x 6dp3394w 3tm4fc29 cre66i9s 4tusayb1 cre66i9s phcm4cb 1lf9rta8 6nlm2w8d cre66i9s 7dyqili5 cre66i9s 45d9pzwl 6dp3394w vr0xmqz 19xtf1ts 4skj4udt 6dp3394w adpt1kol cre66i9s 2mmpcdup 36ujjmkg bctre6e3 cre66i9s 2exuqn7j 2jvmu3nk 1n8prwr1soe9 l3r41ifs0q5ts -1mwkddzl2qv 23z405fz79tds -84tx0n 3f2voq3kb28 -14vtcp9 2qgpckvng1s -6q6wmlp dobiqwe988w -bdegujt dobiqwe988w -61u41pj 6u5rdg74m4g -a6lvoh 9ugxnorjls -eo4ogfr dobiqwe988w -dm6hxex dobiqwe988w -5iza0mh 6u5rdg74m4g -uygi0d 1d8coaftq0w -64mer m5k3qapz4 -4avben 6u5rdg74m4g -1ua3dgd dobiqwe988w k2ug0x dobiqwe988w s8100h 6u5rdg74m4g 1 1 107erpd7 cre66i9s 1scswxad cre66i9s 9zbz28t 19xtf1ts zy3ksd 3l7czkw 4ivepfkr cre66i9s 121q5pq1 2jvmu3nk mgi2yqf 19xtf1ts 3hn9pjsh 6dp3394w zq4w3vx 1lf9rta8 24orfrg3 36ujjmkg 9f5llgol cre66i9s 55nrzy6d 6dp3394w nm7oy15 spmvwn4 21lmwy5 2aovcow 61wge80p 6dp3394w -w5242r9y6r 47y80avyejmrk -9bf1aeho57 11zk02pzlmwow -va7r6z dobiqwe988w -6z1tn 1x8dbnoi68 -1n80wrx dobiqwe988w -1evaa7 cb362lyfi8 -a2nn67 3f2voq3kb28 -j09lvb dobiqwe988w s1as1 urpx6iw2rk j0as95 6u5rdg74m4g 47uxyt urpx6iw2rk 2fcdst fduyl9g1ds 279y8b1 dobiqwe988w 25nb1il dobiqwe988w -16vsyjt dobiqwe988w 4eqe6t 3f2voq3kb28 gsys17 dobiqwe988w 1 1 ukfc8v bhgcrgg tpc50l7 6dp3394w bd2aypx 1lf9rta8 37sgy3qv cre66i9s 5wphiut idiytj4 4tdjm4ml cre66i9s 5694hx9 bhgcrgg 88zpkb g5f4g4 1vq3woyf 36ujjmkg 5wocecz 96rherk 97mh3k9f cre66i9s a7v4z6i7 cre66i9s agzft16v cre66i9s 1f4gaxhz 1lf9rta8 c53w7wr3 cre66i9s -bn791772x0r 47y80avyejmrk -toewz450ax izs01czstgcg 66fsjh 1pjfud1s5j4 553fqf joxvbdj37k 79l9zwt dobiqwe988w ag90drl dobiqwe988w 1ejhocl 1d8coaftq0w 39m6kf9 2qgpckvng1s 8zo79fb 6u5rdg74m4g 4f72dml 3f2voq3kb28 u7gnqj om6c57wv0g 1cor4xr 1d8coaftq0w 9qeg4q7 dobiqwe988w p9agx5 1pjfud1s5j4 -2gbg1 32rsinhlvk 3jyalt 3f2voq3kb28 -f38cc9 6u5rdg74m4g 1 1 7wueq9d 36ujjmkg 6v1g5dt 1lf9rta8 15qm7a7d 6dp3394w 6myyipp spmvwn4 3rzbmrep cre66i9s 37l6t4b 96rherk 1ch12drj 36ujjmkg 33hm7upb 6dp3394w 777wbbnf cre66i9s 8051ww2j cre66i9s 1svjk3nv 2jvmu3nk a0mdo4k3 cre66i9s 2m2ctl4l 36ujjmkg 5p13w0i3 6dp3394w 62ltwx9l 6dp3394w -42vdczd8npb9 l3r41ifs0q5ts 2xjew29ffp izs01czstgcg x6q9a7 3f2voq3kb28 1m6eyah 2qgpckvng1s eovb59f dobiqwe988w i12cr3 cb362lyfi8 cvw81qn 6u5rdg74m4g 87d8l1 3ugqnbd0cg mci3j9 9ugxnorjls eonshcb 6u5rdg74m4g sgokmwt dobiqwe988w krmufbl dobiqwe988w gz5r6ob dobiqwe988w 37pepbt 3f2voq3kb28 f3ztg3 dobiqwe988w -c6rpal 6u5rdg74m4g -xy2mgl dobiqwe988w 1 1 tcybl9p cre66i9s cmpj9u5 36ujjmkg 24dqp5kt cre66i9s 1cjk5qfp 6dp3394w oy0yvyb 2jvmu3nk 4420wr4j cre66i9s 50uq9ncr cre66i9s d6jc4gr spmvwn4 1psbbef7 36ujjmkg 7sfuik71 cre66i9s 8soie6ft cre66i9s 9sx69sol cre66i9s itfhqvd mywpiww bdz6yg9h cre66i9s 31ds2n65 36ujjmkg -3igcooufrnb9 ajvk0r7w0d2ww 3wunh16kh2b 23z405fz79tds 5z68cwj dobiqwe988w 2hoaz19 2qgpckvng1s 2q1mkif 1pjfud1s5j4 ekstibj 6u5rdg74m4g gnu96t 65jl1az7r4 15nlm7mb dobiqwe988w 182r4sfv dobiqwe988w aczno5t 3f2voq3kb28 a4twl7v 3f2voq3kb28 sgu8r73 dobiqwe988w ood5ijt dobiqwe988w aa0ikld 6u5rdg74m4g bxf8j7 dobiqwe988w -lcptuh dobiqwe988w -19ejclz dobiqwe988w"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block011

namespace DiskCovering.N24.B16.PhaseFrames.Block012
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 1 1 d1l2y5f 6dp3394w mfmr6jz 6dp3394w 3emz33x mywpiww 2f7u2tyr cre66i9s 35ibevlz cre66i9s 3si8r4r3 cre66i9s 4q6xks2p cre66i9s 5msac9zv cre66i9s 6n0y7w8n cre66i9s 7n9m3ihf cre66i9s jgw4g1n spmvwn4 2exqgoqr 36ujjmkg agj20n1x cre66i9s bdp3kiq5 cre66i9s 2fkxqygx 2jvmu3nk -7k0v5tyyf7n9 l3r41ifs0q5ts 7m1yltayjh 1ipa2zll0wzk 4mh70xp 6u5rdg74m4g i3y5lev dobiqwe988w u1c7zht dobiqwe988w 130vvnjp dobiqwe988w 613kzwr 1pjfud1s5j4 1h7drtzr dobiqwe988w 1iqjtnpx dobiqwe988w 1dk9oe3d dobiqwe988w 1cnmo2bl dobiqwe988w xn2nswp dobiqwe988w exasa4p 6u5rdg74m4g 55938kv 2qgpckvng1s 2qmrg9 6u5rdg74m4g -b9bwb5 dobiqwe988w -7ddg19 1pjfud1s5j4 1 1 28lmn2x 1lf9rta8 vnw56pv cre66i9s p765mav 6dp3394w xuo8dy5 6dp3394w 2m4qbx29 cre66i9s 3cpct6az cre66i9s 4cy0osjr cre66i9s 5d6okesj cre66i9s 19vvaelv 2jvmu3nk 7do0bna3 cre66i9s 11ql0wov 1lf9rta8 2cjc0pxx 36ujjmkg 4oh3kxb 5qq6dq8 bdib7m8h cre66i9s c5vz0jv1 cre66i9s -3s0fkwzf6oor ajvk0r7w0d2ww akmq2nhdh2z 23z405fz79tds 34x187 2gm8ex6vwg 34qcodp 1d8coaftq0w 1brreh2f dobiqwe988w 5uqjrrf 1d8coaftq0w xt6vgwv 6u5rdg74m4g 1x09psfv dobiqwe988w dlhqq8z 2qgpckvng1s btz3925 2qgpckvng1s 1m98fxix dobiqwe988w 178ofo41 dobiqwe988w jq3o7qd 6u5rdg74m4g zbv823n dobiqwe988w 2ajbnxz dobiqwe988w -w6zyp 2qgpckvng1s -3n2tzj urpx6iw2rk 1 1 3i5gbdr 6dp3394w ekhbg7j cre66i9s e5lp0w9 6dp3394w mc06bv1 6dp3394w 10xiuuwd 6dp3394w 31s7skht cre66i9s 420vo6ql cre66i9s 10gb3ylh 2jvmu3nk 62i7ff85 cre66i9s 72qvb1gx cre66i9s 82zj6npp cre66i9s 938729yh cre66i9s 51qfgy3n 6dp3394w 5jurer81 6dp3394w 61z3ckcf 6dp3394w -5fuv2rcd4z9 f70stvzu95vk akmq309wvav 23z405fz79tds e5wtnpd 6u5rdg74m4g o7d695n 6u5rdg74m4g 1xuwbnvn dobiqwe988w 14scsww7 6u5rdg74m4g 2fw2d539 dobiqwe988w 27xeqe91 dobiqwe988w 26wlq921 dobiqwe988w 1y30gv3v dobiqwe988w 1x6dgjc3 dobiqwe988w 1i5tg9x7 dobiqwe988w 1edcd19x dobiqwe988w n4i4byf 6u5rdg74m4g d7oc9r5 dobiqwe988w ytxwsp 1d8coaftq0w 2b0f2r 2qgpckvng1s 1 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 304qjcp5 6dp3394w 3hwu0jbp 6dp3394w 3tmqwhwv 6dp3394w 8danh6jh cre66i9s 4dita5n9 6dp3394w 99exqunf cre66i9s 4zeuongr 6dp3394w ah621d63 cre66i9s bcus0v8h cre66i9s 5yg8ygor 6dp3394w 7k0v5ndo803r l3r41ifs0q5ts -5abd1bz1fep 11zk02pzlmwow -84tx0n 3f2voq3kb28 -9i439yr dobiqwe988w -ajvx527 dobiqwe988w -3db2vl 2gm8ex6vwg -9q3nm5z 6u5rdg74m4g -6mymxnv 3f2voq3kb28 -6q1nnpp 3f2voq3kb28 -2ahs169 1d8coaftq0w -dm2l7z9 dobiqwe988w -32gwhy7 6u5rdg74m4g bfr2nj joxvbdj37k enhxmxt dobiqwe988w -vjcyl om6c57wv0g 3t8r1b 2qgpckvng1s 1h1kgjf @1u,9 zc6rvob 36ujjmkg 4fu2of9 bhgcrgg a74opy5 mywpiww 6injt6af cre66i9s aa7lk4j idiytj4 7x7oxaft cre66i9s 1oevilyz 2jvmu3nk 94a6ma1f cre66i9s mbv509t spmvwn4 1ayu634x 1lf9rta8 6evelav 76epz5s arrqv4j bhgcrgg 3ff4d1gzecir l3r41ifs0q5ts -9b9zxokpbjr 23z405fz79tds @1u,6 -r79925 om6c57wv0g -3626get 2qgpckvng1s -74hlq3z 6u5rdg74m4g -9q2eqht dobiqwe988w -4qpyb1z dobiqwe988w 2gvyo4f dobiqwe988w 1d9fni9 2qgpckvng1s d2oxey7 dobiqwe988w nc1jwf joxvbdj37k 1cpth3 joxvbdj37k -9hxb81 3f2voq3kb28 5evwn1h dobiqwe988w @3o,4 1x84k4xt cre66i9s 2xgsfr6l cre66i9s xc6cobt 36ujjmkg 2azh1jjd 6dp3394w 1biu0fgr 36ujjmkg 63gvhp3z cre66i9s u93almr 1lf9rta8 gyhjml9 spmvwn4 824mj5rb cre66i9s 8x6x1fcb cre66i9s 9ta6r22x cre66i9s afz886td cre66i9s 5p3yidev 6dp3394w c0baofkr cre66i9s a4ycupi0e9 izs01czstgcg -8ki9j3d82cr 23z405fz79tds -84tx0n 3f2voq3kb28 -1k881lr 3f2voq3kb28 -wu396t 1pjfud1s5j4 -1rzv1y7 3f2voq3kb28 -47u086r dobiqwe988w -6urdk3 6u5rdg74m4g 5glwqon dobiqwe988w 2kyeyrb 3f2voq3kb28 21liqn1 1pjfud1s5j4 is285mt dobiqwe988w 416wgbv 2qgpckvng1s a3i9xw7 6u5rdg74m4g cnizkj 6u5rdg74m4g -f1e27d 6u5rdg74m4g 1z7je8x 6u5rdg74m4g @5i,4 wpcfshx 6dp3394w cassvfr 1lf9rta8 fcpavbd 1lf9rta8 489oneut cre66i9s 2fb9jvhr 6dp3394w a55fd8p mywpiww 69l9maj1 cre66i9s w04a48p 1lf9rta8 1jfnf3mz 2jvmu3nk 8pewz4fn cre66i9s 9pnkuqof cre66i9s 57vx8n8t 6dp3394w 1fb0fr6l 1lf9rta8 61acdx8d 6dp3394w -2949fz917bor l3r41ifs0q5ts -5abd0ssp7e7 11zk02pzlmwow -84tx0n 3f2voq3kb28 -2fh7mh1 dobiqwe988w -8ap9tv dobiqwe988w 3uhhgv fduyl9g1ds 4qppq0l 6u5rdg74m4g 1vvxegx 1pjfud1s5j4 b18fjhd 6u5rdg74m4g qraedk7 dobiqwe988w e8tzk3 65jl1az7r4 6chj5u9 2qgpckvng1s rxykkjz dobiqwe988w 4adefp 2gm8ex6vwg 6jcz3d 2qgpckvng1s -9kbcrf 3f2voq3kb28 1p0zdlv @3o,5 uwqwkxv 6dp3394w 19cuxeo3 6dp3394w 34aqh0zv cre66i9s rsucytb 2jvmu3nk 9znj5k1 spmvwn4 57835367 cre66i9s 5u9mbdjx cre66i9s 6q7y0ucv cre66i9s 7ezfybll cre66i9s 8f83txud cre66i9s 1vw5jif1 2jvmu3nk afpfl6bx cre66i9s 2uiygwkh 36ujjmkg 17lvp5iv 19xtf1ts -3e6be270z5b9 ajvk0r7w0d2ww -2n5oib7boot izs01czstgcg -84tx0n 3f2voq3kb28 8cdcxf 2qgpckvng1s 7gduwbz dobiqwe988w dxzhgil dobiqwe988w 86swep 4x8gtudrsw exl08x7 6u5rdg74m4g 11pe9cmf dobiqwe988w 162xpajb dobiqwe988w 19gmv47d dobiqwe988w 15x8szsj dobiqwe988w 7mjxy89 2qgpckvng1s h07sow3 6u5rdg74m4g hjuht9 6u5rdg74m4g -38ydhd 1pjfud1s5j4 6wrotz dobiqwe988w 1 1 gkn1pun 6dp3394w fnyyrz 3l7czkw 42jytuj mywpiww 2t0t6a9h cre66i9s 1r0ybr57 6dp3394w emdx4cd 19xtf1ts 4tqf1lxd cre66i9s 9w5b6dd mywpiww 6gcso3ud cre66i9s 1ta8x6u5 36ujjmkg 1nh4pobh 2jvmu3nk 99mbfzu5 cre66i9s a9uzbm2x cre66i9s ba3n78bp cre66i9s 62ulurav 6dp3394w -7k0v5ku3qsh9 l3r41ifs0q5ts -7hmpho4ubol 23z405fz79tds 13f898h 6u5rdg74m4g 79zcb2d dobiqwe988w gr0d4pl dobiqwe988w p7ws78z dobiqwe988w zp7fcll dobiqwe988w avftxtt 3f2voq3kb28 1f72ctv9 dobiqwe988w 1pat19r fduyl9g1ds 1jbs7upv dobiqwe988w 5yymti7 1pjfud1s5j4 17z7zbe9 dobiqwe988w jxfxh0l 6u5rdg74m4g 3erz9xr 6u5rdg74m4g 3a71e3b dobiqwe988w -1fhyaj5 dobiqwe988w 1 1 7g97vqh 36ujjmkg chg2e2v 36ujjmkg 2a920uv ectfybk 4k0nwqv mywpiww bh60ak9 19xtf1ts 1w1c1f 6gkg6g k9pm5zf 1lf9rta8 57kle4eb cre66i9s 67t99qn3 cre66i9s a9yhr8n idiytj4 855m7j8r cre66i9s 95ea35hj cre66i9s a5mxyrqb cre66i9s b5vludz3 cre66i9s 2fmgcefz 2jvmu3nk -7k0v5ktvuwor l3r41ifs0q5ts -7j58fhxba3 9hw00ohweq68 1drx3t3 3f2voq3kb28 d1fee7d dobiqwe988w p21wy8l dobiqwe988w 8s362nb 3f2voq3kb28 1vnoh65 joxvbdj37k rnptf03 6u5rdg74m4g 69z8wsj 1d8coaftq0w 1srymjox dobiqwe988w 1rvbm7x5 dobiqwe988w aechha1 2qgpckvng1s 1c79c5qv dobiqwe988w ju45az 65jl1az7r4 jvnywt om6c57wv0g 7i8e8fx dobiqwe988w -x9ze2n 6u5rdg74m4g 1 1 1pmihfz spmvwn4 mxuolkd 6dp3394w 1olz37r bhgcrgg l23ldbx 36ujjmkg dcxldl5 1lf9rta8 3i4rxbmt cre66i9s 4aclgas7 cre66i9s 10agy8w5 2jvmu3nk 30uibfcr 6dp3394w 3iyu98h5 6dp3394w 413671lj 6dp3394w 6j0q43x 96rherk 51bu2nub 6dp3394w 5jg60gyp 6dp3394w 61khya33 6dp3394w -3s0fksexhhfr ajvk0r7w0d2ww 2c7nrqcxllx izs01czstgcg 3kr5hl 65jl1az7r4 h3iare3 dobiqwe988w utoq525 dobiqwe988w ai2w91p 3f2voq3kb28 1ivnbu6v dobiqwe988w 1rkuln41 dobiqwe988w e46e103 2qgpckvng1s 1yw79fmj dobiqwe988w yzs4jxd 6u5rdg74m4g rhi4f7x 6u5rdg74m4g 2k4k2w1 om6c57wv0g 1b2718fh dobiqwe988w e0v4u9t dobiqwe988w 11r0rnd 1d8coaftq0w 8564s3 2qgpckvng1s 1 1 9d3q99 5qq6dq8 4eku7eh 1lf9rta8 d7cyddv 36ujjmkg dhus3qb 2jvmu3nk m4v2wxj 36ujjmkg asldicz 19xtf1ts 4clts31 ectfybk 25t6afj 5qq6dq8 1gadgp6r 36ujjmkg uo9psvh 1lf9rta8 1yepeib5 36ujjmkg cpqmb0p idiytj4 9u45d9q5 cre66i9s auct8vyx cre66i9s bulh4i7p cre66i9s -1iekmprmvr59 47y80avyejmrk 1229t3ml51l 7lieexzx4kxs worlln urpx6iw2rk 13xyhqd joxvbdj37k 19cnw84p dobiqwe988w 1mrg1yux dobiqwe988w 217nr75v dobiqwe988w a7ylhe5 1pjfud1s5j4 16v1gqjv 6u5rdg74m4g juxide9 3f2voq3kb28 jmrragb 3f2voq3kb28 fvmr83l 3f2voq3kb28 tv0ytvj 6u5rdg74m4g rsuwn6z 6u5rdg74m4g ba6yg45 6u5rdg74m4g 3t075af 2qgpckvng1s 8peyuh cb362lyfi8"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block012

namespace DiskCovering.N24.B16.PhaseFrames.Block013
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 1 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 61fz9pgp cre66i9s 71on5bph cre66i9s ru7tt2x 19xtf1ts 89fbrpfj cre66i9s 124j6rfz 1lf9rta8 8ll2lt7j cre66i9s 2aig8k7b 36ujjmkg 19sb3qdr 1lf9rta8 40wt1z1 4ldqpds 2xsdkq09 36ujjmkg 7k0v5wiw4oq9 l3r41ifs0q5ts -244jm4sewm1 f70stvzu95vk -84tx0n 3f2voq3kb28 -9i439yr dobiqwe988w -ajvx527 dobiqwe988w -3db2vl 2gm8ex6vwg -9q3nm5z 6u5rdg74m4g -rqcqqpv dobiqwe988w -5r15dkz 2qgpckvng1s -d0t4pcz 6u5rdg74m4g -e12pjz joxvbdj37k z3tayl 3f2voq3kb28 vrsxvs3 dobiqwe988w 17fecp23 dobiqwe988w ae2gawf dobiqwe988w uu6w51 1pjfud1s5j4 d47gc1l dobiqwe988w @1u,c 1npmv6p 3oazri8 6jg9wubd cre66i9s 7305d7kj cre66i9s 7qbczpy1 cre66i9s 210q4fe1 36ujjmkg 26b3qaxd 36ujjmkg 1w2ne7k5 2jvmu3nk afjken37 cre66i9s bek6wnvj cre66i9s 2yor2klj 36ujjmkg 1iekms3r7yk9 47y80avyejmrk -akmq2b5yzfl 23z405fz79tds @1u,a -hmdvbhz dobiqwe988w -aisieir dobiqwe988w -3tnjhz joxvbdj37k 9d7w8m7 dobiqwe988w 23q1789 1pjfud1s5j4 e28b8n3 6u5rdg74m4g gjz5y1b 6u5rdg74m4g a8pvpt 3f2voq3kb28 -16co1gj dobiqwe988w 9ipgxoh @1u,9 dutbskx 19xtf1ts 4qrp367l cre66i9s jbogvk7 19xtf1ts 31lqcfeh 6dp3394w 3b7f5alz 6dp3394w 1tnipg0f 36ujjmkg b4s6n9h idiytj4 8gs8z87r cre66i9s 8ci524h bhgcrgg 2kj7dhsx 36ujjmkg badhdlgh cre66i9s 5yg00ex7 6dp3394w 123zq6bmnxn9 ajvk0r7w0d2ww -5abd0z6vkul 11zk02pzlmwow @3o,6 -65pnq5d 6u5rdg74m4g -4iai5nt 6u5rdg74m4g -3z2fiz fduyl9g1ds aau2ul om6c57wv0g a18fwb 9ugxnorjls 69mijmn 3f2voq3kb28 648115v 2qgpckvng1s 10kmkgrv dobiqwe988w 13l1okwf dobiqwe988w 6jps6qr dobiqwe988w 30cv0yj dobiqwe988w 1h55a1n 2qgpckvng1s @5i,4 5qg8v 117lb4 5bjgwhn mywpiww 1tm8x44d 6dp3394w hxct6z 1fojlfk 18vtbjn5 36ujjmkg kdvty1d 19xtf1ts b4sdo17 mywpiww 1prc0ro7 36ujjmkg 7c6r5f5l cre66i9s 875c7xkj cre66i9s 91kbsxgt cre66i9s a1szojpl cre66i9s b21nk5yd cre66i9s bztj76wn cre66i9s -58hzxdsstir ue1lnrzoibr4 -5abd0sssyd7 11zk02pzlmwow -84tx0n 3f2voq3kb28 -7tkgjqz dobiqwe988w -88poc4n dobiqwe988w -2hvxvd5 6u5rdg74m4g hbn2kz 2qgpckvng1s 536me35 6u5rdg74m4g 59nrqur 3f2voq3kb28 3pljwxf 1pjfud1s5j4 a5t77yv 3f2voq3kb28 18pxlw8j dobiqwe988w 1a7jbrf3 dobiqwe988w yhwrd9 9ugxnorjls 1hjyk83 1d8coaftq0w bc6oggn dobiqwe988w 283a0kz 6u5rdg74m4g @7c,4 1v06647d cre66i9s 2qn0nlh7 cre66i9s u7pyri3 36ujjmkg 21c15m9v 6dp3394w 2at4s085 6dp3394w btjrejd spmvwn4 1g04hn9l 36ujjmkg 1amx8793 2jvmu3nk 708z7omz cre66i9s 80hn3avr cre66i9s wfk3erh 19xtf1ts 50a4euxr 6dp3394w 5iegco25 6dp3394w c11kkyd3 cre66i9s -4ihora8i2k9 izs01czstgcg -akmq18t1pij 23z405fz79tds -84tx0n 3f2voq3kb28 -78xb31 om6c57wv0g -8ggxwj 6u5rdg74m4g 1cgiuvj 3f2voq3kb28 f31rmc9 dobiqwe988w 60u8qkn 3f2voq3kb28 hwclzlf 6u5rdg74m4g jy84jd 65jl1az7r4 1ihyqyat dobiqwe988w 1knpjmr5 dobiqwe988w aknah7z 2qgpckvng1s 1d5mcu8l dobiqwe988w g4agg2x dobiqwe988w 19ajxfh 1d8coaftq0w 1m2l4ur @1u,5 v4g1n8v 6dp3394w 8y0tn4f 19xtf1ts avrohfx 19xtf1ts x14ozwz 36ujjmkg ezjwxj1 19xtf1ts 4tajslp3 cre66i9s 12ne7o2j 2jvmu3nk 1jhvg6nv 36ujjmkg 1psx1wbl 36ujjmkg 8uvvllz ectfybk fzg7537 mywpiww 18hphb03 1lf9rta8 2q1kxikd 36ujjmkg qrxq3s5 spmvwn4 -5cgmcras2rlr l3r41ifs0q5ts -99flepm1c1x 23z405fz79tds -84tx0n 3f2voq3kb28 59ij7f 2qgpckvng1s 8pvhafz dobiqwe988w 8piktjn 6u5rdg74m4g tmlav83 dobiqwe988w 9yiuev5 3f2voq3kb28 1fmxlu3j dobiqwe988w 1n3kybql dobiqwe988w gf9rsz7 3f2voq3kb28 7pmkgrh 1pjfud1s5j4 5sgcg59 1d8coaftq0w 1hs7c43f dobiqwe988w kqvfpxr dobiqwe988w fhk9i5 cb362lyfi8 1kjmpih 2qgpckvng1s 1 1 78bmlwl 2jvmu3nk 1nhdbie7 cre66i9s 1650n1ot 6dp3394w 4le8p5 ko7u68 oskia9n 2jvmu3nk s7757ed 2jvmu3nk 4kaks4xp cre66i9s 2kezpuwz 6dp3394w 1ciwaej 2vd36v4 1cx204nj 2jvmu3nk 7stxw9if cre66i9s 8t2lrvr7 cre66i9s b1h6cxr ectfybk jh72r7n mywpiww 1h82ocb7 1lf9rta8 -1d7y1b6nnth9 59xs0dly06jgg 1awnq6qny3 3sr77gzykagw -thl3cp dobiqwe988w 1qx682b 6u5rdg74m4g dw2fmaj dobiqwe988w 30noncx 1pjfud1s5j4 y08l37 cb362lyfi8 1cpmsxr1 dobiqwe988w 1omwmaux dobiqwe988w xraah4n 6u5rdg74m4g 902o7qz 1pjfud1s5j4 cv2y4tp 2qgpckvng1s 1oixnfh7 dobiqwe988w 2tj2r3t om6c57wv0g nd9mnyf dobiqwe988w b5knch 7oxhamq0ow ah4chl1 dobiqwe988w 1 1 6nqwbeh 2jvmu3nk rc9pqnh 6dp3394w 12ru04on 6dp3394w 2m3y29a5 cre66i9s 36ucwehn cre66i9s 1to1zci3 6dp3394w 12nxnbmv 36ujjmkg z6mh7qf 2jvmu3nk 2wj5vmdz 6dp3394w 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg -2gzshbom0i9r ajvk0r7w0d2ww 4cssd25wh1 y6ssv8zn2m8 21e2d5v dobiqwe988w 1nqg3fz 2qgpckvng1s kmfpgav dobiqwe988w w4rw88b dobiqwe988w bq6sm3l 3f2voq3kb28 3ncerlx urpx6iw2rk z4vekml 6u5rdg74m4g 24ffmlf5 dobiqwe988w 13b4kcw5 6u5rdg74m4g 1uyhuil1 dobiqwe988w cmsy96r 2qgpckvng1s 1n1omwkn dobiqwe988w q0cqiez dobiqwe988w 5m8yc5p 3f2voq3kb28 @cu,4 cxhuwe1 6dp3394w 1oxbmxz idiytj4 c2ctohr 2jvmu3nk 21w04i7h cre66i9s 2kimryal cre66i9s rb7axsv 36ujjmkg 1wp0hr27 6dp3394w 4pgv5kbj cre66i9s 5ppj16kb cre66i9s @1u,c h2flwt1xen9 47y80avyejmrk akmq309zv37 23z405fz79tds 6tm7b3 9ugxnorjls ac1aigr 6u5rdg74m4g ix5snlp 6u5rdg74m4g 1gcptzaz dobiqwe988w ym8ngap 6u5rdg74m4g 148enlrp 6u5rdg74m4g axxjv7j 1pjfud1s5j4 2avov3rp dobiqwe988w 29z1urzx dobiqwe988w @1u,d 0 @gk,c 2ntxtot 5qq6dq8 3c4eu50p 6dp3394w w2zntbf 1lf9rta8 7k0nwk11 cre66i9s 28kjb1b 3oazri8 sx1z081 19xtf1ts @3q,8 h01y4ure8or 1bhg03ehi1mv4 -5y3s5ss3kx 16qi0328ju9s @gk,a -bmgbi6t 6u5rdg74m4g -3tu2gk7 3f2voq3kb28 -12ubgm1 3f2voq3kb28 34s72wn 2qgpckvng1s 5tvjlkl 2qgpckvng1s 6ish7cf 1pjfud1s5j4 @3q,a @ie,6 3y15k61d cre66i9s 2fmoymbb 6dp3394w 1da9exll 36ujjmkg 64phago1 cre66i9s 6lb3oc93 cre66i9s 3khnnmgx 6dp3394w 7hjjgdzn cre66i9s 417zi07f 6dp3394w 8skxgapx cre66i9s 9stlbwyp cre66i9s 25t91i8p 2jvmu3nk 5wngjkq5 6dp3394w t6zpwoaajk9 2myw06sz039q8 -akmq1ydy1lh @gk,7 -fsfloix dobiqwe988w -di9udqn dobiqwe988w -3ppkdtr 6u5rdg74m4g uef70x 2qgpckvng1s 30agv61 2qgpckvng1s m3shsj 9ugxnorjls 13d5axeh dobiqwe988w 2jn86mn om6c57wv0g sg4xbkp 6u5rdg74m4g bxgz4hv 6u5rdg74m4g kbl137j dobiqwe988w ayso2mb dobiqwe988w"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block013

namespace DiskCovering.N24.B16.PhaseFrames.Block014
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 1 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 3rem7nmf cre66i9s 29r4wadf 6dp3394w 2jbsz7rf 6dp3394w 5ol4ci8p cre66i9s m3fbw5z 19xtf1ts 1ccqxvzn 2jvmu3nk 74fiwrax cre66i9s 1yvk3xsr 36ujjmkg 8r966hoh cre66i9s 1yarm0s9 2jvmu3nk arqhxq61 cre66i9s brz5tcet cre66i9s 38iiaff1ricr l3r41ifs0q5ts -j14wha35r1 3sr77gzykagw -84tx0n 3f2voq3kb28 -9i439yr dobiqwe988w -ajvx527 dobiqwe988w -95w963z dobiqwe988w -1r5ppuv dobiqwe988w fvja79 urpx6iw2rk kcd1xjx dobiqwe988w fp5cv7r 6u5rdg74m4g 19wu6im1 dobiqwe988w 1gh5uk37 dobiqwe988w sxbjywb 6u5rdg74m4g t40k83f 6u5rdg74m4g clcm10l 6u5rdg74m4g lncaw8z dobiqwe988w 1jbhqgh 1pjfud1s5j4 @1u,4 1yyweuqz cre66i9s 2we4mh17 cre66i9s 2j6g7ct 96rherk 7k6f5gp mywpiww xouunfh 2jvmu3nk 2ml34g9h 6dp3394w 5pevk6qh cre66i9s 35m0sj5v 6dp3394w rgh183 1fojlfk yu93rq9 1lf9rta8 8qyops2t cre66i9s 9r7clebl cre66i9s arg0h0kd cre66i9s broocmt5 cre66i9s eubi7ipvm89 59xs0dly06jgg -5abd0meo1ar 11zk02pzlmwow -84tx0n 3f2voq3kb28 -3zudg43 6u5rdg74m4g -340gdoj 6u5rdg74m4g -749v4x 6u5rdg74m4g 31b4uf 3xsdgob0n4 l9c9plh dobiqwe988w 1sd5od3 om6c57wv0g 9dxow9r 2qgpckvng1s u89ng49 6u5rdg74m4g 38po0rz om6c57wv0g 69hgybd 1d8coaftq0w t99akw9 6u5rdg74m4g cqlcdtf 6u5rdg74m4g lxtrlun dobiqwe988w 359cnbd 3f2voq3kb28 @3o,4 1u9rvihf cre66i9s 2nhp2pe1 cre66i9s 771z0hh spmvwn4 3tkwa7tl cre66i9s us0dapf 2jvmu3nk 2fer0cfj 6dp3394w 5cc4jiy5 cre66i9s awq4x8n mywpiww 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg 1xwqla3w7frr ajvk0r7w0d2ww -wj2abl9elx 9hw00ohweq68 -84tx0n 3f2voq3kb28 -2dd3zz 9ugxnorjls o3nr2j 3f2voq3kb28 9zuyfz cb362lyfi8 c33wbj7 6u5rdg74m4g ztkoh7r dobiqwe988w 193l1kn cb362lyfi8 c033fff 2qgpckvng1s hdijdfv 3f2voq3kb28 1uyhuil1 dobiqwe988w cmsy96r 2qgpckvng1s 1n1omwkn dobiqwe988w q0cqiez dobiqwe988w 5m8yc5p 3f2voq3kb28 d47gc1l dobiqwe988w @5i,4 7yl0y2d 1lf9rta8 i4rcmk9 2jvmu3nk 1ig20zvv 6dp3394w 1t2e46vp 6dp3394w 41wdzm0v cre66i9s 4mycnb5b cre66i9s 2kmz3mhb 6dp3394w 5xpsdj21 cre66i9s @1u,c 5gklpn0ngbur l3r41ifs0q5ts g8175drtjd 7lieexzx4kxs -84tx0n 3f2voq3kb28 -53b4ef 2qgpckvng1s xsdblv 1pjfud1s5j4 8oay8vd 6u5rdg74m4g vmbuh4l dobiqwe988w 17t8jcpz dobiqwe988w 1lz4r4nb dobiqwe988w 6pgkxwv 1d8coaftq0w 21ysifi7 dobiqwe988w @1u,g f223uqn 36ujjmkg kztb8pn 36ujjmkg 2rxt259j cre66i9s 4rac8gf idiytj4 qoscwx9 2jvmu3nk j9esurl 1lf9rta8 ynlxrf1 2jvmu3nk 5prz3wat @1u,d 3s0fl2tzqs9r ajvk0r7w0d2ww akmq2nhnzm3 23z405fz79tds -84tx0n 3f2voq3kb28 2qz8jk9 dobiqwe988w e6ugqtl dobiqwe988w qawwc8x dobiqwe988w 12iu835 cb362lyfi8 1k9oqe4l dobiqwe988w zf3hstz 6u5rdg74m4g 272ibv03 dobiqwe988w 29wls29f @1u,e 0 2 1 sl5w1zz cre66i9s tkgi3hx 6dp3394w 1bosfwmb 6dp3394w 1tt4dpqp 6dp3394w gsagpdf 19xtf1ts 2u1s9bzh 6dp3394w 3c64753v 6dp3394w 3uag4y89 6dp3394w cign9dz idiytj4 9p2814y3 cre66i9s apavwr6v cre66i9s bpjjsdfn cre66i9s 1kfsj7wl 1lf9rta8 d8ary7 d8ary8 qgljwf qgljwg -b0hlqbe64g9j 1grds3s3g1tekg -83kz8cmmbfxf 1grds3s3g1tekg 0 1 @2,s 2 1 2genmgl 19xtf1ts 1aqtc2fh cre66i9s 2azh7oo9 cre66i9s 3b853ax1 cre66i9s 67vecuh idiytj4 2nuqf9pb 6dp3394w 35z2d2tp 6dp3394w 3o3eavy3 6dp3394w u1jnc7p 19xtf1ts 4oc26i6v 6dp3394w 56ge4bb9 6dp3394w 5okq24fn 6dp3394w 5ysai6xh 6dp3394w covi3v7v cre66i9s 367viyxb 36ujjmkg -1dk77sfb2otb 6lf80h0fi86bk -83kz82u0oo7x @1u,x nfgq0m9 cre66i9s awbmmy5 36ujjmkg 22y7j0kt cre66i9s 2zijz17l cre66i9s 3zr7ungd cre66i9s 77711tt idiytj4 3049sxyz 6dp3394w 3i8lqr3d 6dp3394w 40cxok7r 6dp3394w whuq2o1 19xtf1ts 50llk6gj 6dp3394w 5ipxhzkx 6dp3394w bl0wnpvz cre66i9s 1jqznasf 1lf9rta8 cl74mp41 cre66i9s -2r4efkulvfe3 d6ug0y0v0gcn4 -83kz7t1fcz8d @3o,x mpxuce5 cre66i9s acvg8ff 36ujjmkg 8ne6xop 1lf9rta8 2o0d4nf3 cre66i9s 5afvov7 idiytj4 4ohovvwn cre66i9s 5oqcri5f cre66i9s gxyn01 wau8w8 duzfc4r mywpiww 136jjslz 1lf9rta8 2ff92hs5 36ujjmkg o4crcl3 spmvwn4 g7pqtnh idiytj4 c42wuuwt cre66i9s cib7b2xf cre66i9s -27apy2a10s25 ajvk0r7w0d2ww -41shlrmek74x qdow1w1q0wpa8 @1i,i @g,c 2 1 m86iiqz cre66i9s 13z4oltj cre66i9s 1th1hloh cre66i9s 5k04yi5 spmvwn4 1pzq2w2l 6dp3394w 4fbztz0x cre66i9s 5fknpl9p cre66i9s 6ftbl7ih cre66i9s 1hlzw5y9 2jvmu3nk 8gancg01 cre66i9s 9gjb828t cre66i9s 58dzju8t 6dp3394w 2r8ot8ep 36ujjmkg bxw4sbb1 cre66i9s cgmt9r3t cre66i9s -2r4efkuitmhx d6ug0y0v0gcn4 -1f1njo0cgtt f70stvzu95vk @1i,i @g,c 2 1 ayl8157 6dp3394w 3was6s7 19xtf1ts 1quoqi95 cre66i9s 1670x11d 6dp3394w 38g1yc4z cre66i9s 44gowxbt cre66i9s 54pcsjkl cre66i9s 186sxmrh 2jvmu3nk 756ojs25 cre66i9s 85fcfeax cre66i9s 95o0b0jp cre66i9s a5wo6msh cre66i9s atadwu25 cre66i9s btj1sgax cre66i9s me29lej mywpiww -b0hlqbeezdgp 1grds3s3g1tekg -4fen63tti5xt @96,v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block014

namespace DiskCovering.N24.B16.PhaseFrames.Block015
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 2 1 ld9sm03 cre66i9s xtdubd bhgcrgg 7gvipob 1lf9rta8 fw4mvbv 2jvmu3nk 4cibtm7 idiytj4 3tm7pvct cre66i9s 4tuvlhll cre66i9s 8ejhypp idiytj4 6uc7cq35 cre66i9s 7ukv8cbx cre66i9s 8utj3ykp cre66i9s 9v26zkth cre66i9s am7m0xzj cre66i9s bmg9wk8b cre66i9s 67dmnav9 6dp3394w -ce1sy3tqqwj 1nct0493vk1kw -xslc8mjyzn3 d6ug0y0v0gcn4 0 1 @2,s 2 1 56594xz 36ujjmkg hz3ws49 6dp3394w 14kmvct 96rherk ik4190j 36ujjmkg 1eblucbd 6dp3394w 3ie9khnh cre66i9s 4imxg3w9 cre66i9s 5ivlbq51 cre66i9s 6j497cdt cre66i9s 1i9s7six 2jvmu3nk 8jlkykvd cre66i9s 4rx4f3k3 6dp3394w 22y2b939 2jvmu3nk beyzfvp1 cre66i9s 66w4uiv1 6dp3394w -5i8sv5p3qv6h qdow1w1q0wpa8 -1si096gm3h0b qdow1w1q0wpa8 @1i,i @g,c 2 1 ab6qjb9 6dp3394w fx5z4r 5qq6dq8 r9q8dkv 6dp3394w hq74a6r 36ujjmkg 2mspxh2j cre66i9s 1mpn6i53 6dp3394w 12d2k99n 36ujjmkg npm9kwx 1lf9rta8 69xm09k5 cre66i9s 1gfnkryl 2jvmu3nk 8aexri1p cre66i9s 9anln4ah cre66i9s 550hs5v5 6dp3394w 5n4tpyzj 6dp3394w 6595ns3x 6dp3394w -5i8sv5oz348d qdow1w1q0wpa8 -3vtfl4qn1kd ajvk0r7w0d2ww @1i,i @g,c 2 1 9qcmtl5 6dp3394w xbzcvsl cre66i9s 1a65nkn bhgcrgg gobv423 36ujjmkg mddipmn 36ujjmkg 1jq9gg4n 6dp3394w 43oe9txz cre66i9s 53x25g6r cre66i9s drcvkeh spmvwn4 ctip18f mywpiww 10kvq1d5 1lf9rta8 2a7xezah 36ujjmkg po7pa3 wau8w8 2sc9csev 36ujjmkg axubywb bhgcrgg -fuxzm20gwgn 23z405fz79tds 7srktoyk2wdp 1grds3s3g1tekg @1i,i @g,c 2 1 3y65u3z 36ujjmkg r7j5tpl cre66i9s 16btfgxp cre66i9s 3hnnau1 spmvwn4 1jhnb6l 96rherk 2rdzmxf5 cre66i9s 3rmnijnx cre66i9s 4rvbe5wp cre66i9s 15me95mp 2jvmu3nk 3e6bkp75 6dp3394w 3waniibj 6dp3394w 4eezgbfx 6dp3394w zb2a0wv 19xtf1ts 5ennbxop 6dp3394w 5wrz9qt3 6dp3394w -b0hlqbe3reg1 1grds3s3g1tekg 83kz81yxcjqh @1u,x 47n2env 1lf9rta8 1r4czxyl cre66i9s 1doifs3p 6dp3394w dk62puf 19xtf1ts 2dx6bech 6dp3394w 2w1i97gv 6dp3394w 3e5u70l9 6dp3394w 3wa64tpn 6dp3394w voi0iyt 19xtf1ts 2f7siytj 36ujjmkg fejx3kx idiytj4 5sozi491 6dp3394w bt6jshyr cre66i9s cc39mlhn cre66i9s i41u07t idiytj4 -27apxzm5og37 ajvk0r7w0d2ww -41shm6bhf783 @7c,x 7b2lhv9 36ujjmkg 1htof6s7 cre66i9s 2i2cat0z cre66i9s ch0ey1b 19xtf1ts 28he0jax 6dp3394w 2qlpycfb 6dp3394w 38q1w5jp 6dp3394w 3qudtyo3 6dp3394w ulccr5p 19xtf1ts 99jsfjg1 cre66i9s 54w85kuf 6dp3394w b8jat6zd cre66i9s ko1kq7x mywpiww c31wz4i1 cre66i9s chnsvgkh cre66i9s -os3lvdndawj 3apm08i7r435s -83kz82uhsykn @5i,x 5ojx50f 2jvmu3nk 1fk4yt3b cre66i9s 2cwov9of cre66i9s spusqyf 36ujjmkg r77r3z 2aovcow 1au6qk2t 36ujjmkg dz36d5r spmvwn4 1syiod77 36ujjmkg 110cbmvp 1lf9rta8 8xkh5rc7 cre66i9s 1zk87h47 2jvmu3nk ay1swztr cre66i9s b7t6ya9n cre66i9s bvvrri4z cre66i9s cfhdujp1 cre66i9s -b0hlpy2vqa75 1grds3s3g1tekg -f2advjzv8wz 3apm08i7r435s @1i,i @g,c 2 1 3i1sj2v 1lf9rta8 ckd8a29 36ujjmkg 29fawsgz cre66i9s r3xooq9 36ujjmkg 40oemd5t cre66i9s 18ldhnpd 36ujjmkg 5ym5u929 cre66i9s 6yutpvb1 cre66i9s 7z3hlhjt cre66i9s 8ovto83p cre66i9s 9p4hjuch cre66i9s apd5fgl9 cre66i9s 2r4xh8rn 36ujjmkg br5ypdvb cre66i9s 673ayak1 6dp3394w -ans4j7n8fghx 1grds3s3g1tekg -323rhu90gz1t @96,x rykd737 cre66i9s 74exy9 1u5hvr4 13apw9kj 6dp3394w 55nhke5 mywpiww 3suey2fd cre66i9s 4mrsoeit cre66i9s 2ti8a0dt 6dp3394w 6mi6hivb cre66i9s azmtbq3 idiytj4 47ht8n19 6dp3394w 4pm56g5n 6dp3394w 57qh49a1 6dp3394w 5egn8sq7 6dp3394w bn2cbdj5 cre66i9s cdc9jued cre66i9s -4l24jfop1q0d qdow1w1q0wpa8 -rortok7741t @gi,x 1r9u2hx spmvwn4 1czz8bur cre66i9s 24aeb8b1 cre66i9s 3y545ej idiytj4 1sk6uk7h 6dp3394w jg1ee3t 1lf9rta8 1by8rort 36ujjmkg 8zhxt2j idiytj4 78w4cszz cre66i9s i86g81z spmvwn4 29yvrss3 36ujjmkg 20tmzrh1 2jvmu3nk 240q4g51 2jvmu3nk 5rcq05sj 6dp3394w 66bawkcb 6dp3394w -4kj78leowotf qdow1w1q0wpa8 -hmxapf9uedt 59xs0dly06jgg @1i,i @g,c 2 1 sgnen09 cre66i9s oeirs4x 6dp3394w 22elu183 cre66i9s nqmfs9x 36ujjmkg 3eibayt3 cre66i9s 426a5lbh cre66i9s 18tyqdzp 36ujjmkg 5tn3kl43 cre66i9s rntmz1 1fojlfk 7rdgcdf9 cre66i9s 8rm47zo1 cre66i9s z6oere3 19xtf1ts ab4oizmr cre66i9s bbdcelvj cre66i9s cbm0a84b cre66i9s -2n0lzfse0urt d6ug0y0v0gcn4 -41el33xbulzp @ic,v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block015

namespace DiskCovering.N24.B16.PhaseFrames.Block016
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 2 1 spqpkil cre66i9s 62pn9zd 1lf9rta8 20vsbk61 cre66i9s 2jy0km4l cre66i9s 7bu3qpl spmvwn4 1xf8yds9 6dp3394w 2cpd0jlv 6dp3394w 5hyuwxzr cre66i9s 6i7isk8j cre66i9s 25w0rp7 3oazri8 8ioujsq3 cre66i9s 9ixifeyv cre66i9s 21h34lkl 2jvmu3nk b7m3im3p cre66i9s 63xdp469 6dp3394w -1d9a1ond78h 7f3mij4zg074 -e8dtgfvo7up 3apm08i7r435s 0 1 @2,s 2 1 pzcbdx bhgcrgg 1cbig4e3 cre66i9s 3kk9ltt mywpiww 2h7sie4h cre66i9s mj721zv 2jvmu3nk 1u9od53d 6dp3394w 148xscbh 36ujjmkg 582bju85 cre66i9s mfhxy1p 19xtf1ts 3m9tnjcv 6dp3394w 44e5lch9 6dp3394w 4mihj5ln 6dp3394w 20msrawp 2jvmu3nk b3eno4s9 cre66i9s c3nbjr11 cre66i9s -awhqjh1dqkt7 1grds3s3g1tekg -1uvnrzicfvlj qdow1w1q0wpa8 @1i,i @g,c 2 1 74ojpsb 36ujjmkg 1b92ij39 cre66i9s h8ub7xf 36ujjmkg 16qhd00t 6dp3394w 1hkia425 6dp3394w 1qqf2nkp 6dp3394w 2427getz 6dp3394w 4y0ogisn cre66i9s 5y9cc51f cre66i9s 6yi07ra7 cre66i9s 1lcj7vi7 2jvmu3nk 8yzbyzrr cre66i9s 9z7zum0j cre66i9s azgnq89b cre66i9s bzpblui3 cre66i9s -2r4efhiryphv d6ug0y0v0gcn4 -16mrt8srslr9 1grds3s3g1tekg @1i,i @g,c 2 1 cb3qnt 5qq6dq8 mkecshf 6dp3394w ge9ih0r 36ujjmkg 1mchd0r 96rherk 2tj3bvrh cre66i9s 3b3o0ydp cre66i9s 41kgzzrv cre66i9s 4sgzkqml cre66i9s 5spngcvd cre66i9s 6sybbz45 cre66i9s 1k8lfx2l 2jvmu3nk 8tfn37lp cre66i9s 9toaytuh cre66i9s 5eyhf81n 6dp3394w 8itz2xd 96rherk -5i8suz1ji2y5 qdow1w1q0wpa8 783ilxuq5zo7 @1u,x 925ywk7 36ujjmkg 1wz7rp39 cre66i9s l1kq9gt 2jvmu3nk 3xgjixkt cre66i9s 2gulp9wt 6dp3394w 2yyxn317 6dp3394w p0niktx 19xtf1ts 3z7lip9z 6dp3394w 4hbxgied 6dp3394w 1x8wvo7b 2jvmu3nk 5akur4if 6dp3394w b8lhf6fn cre66i9s bfxmdrev cre66i9s 1797b2hx 19xtf1ts 343vh081 36ujjmkg -27apxwy8kisz ajvk0r7w0d2ww -20w8t35n1k4j d6ug0y0v0gcn4 @1i,i @g,c 2 1 gao4m97 6dp3394w u4f5kfn 6dp3394w 2ohi6r43 cre66i9s 3oq62dcv cre66i9s 4oytxzln cre66i9s 5p7htluf cre66i9s 1cafjg0n 2jvmu3nk 7potkubz cre66i9s 8pxhggkr cre66i9s 9am2jzo7 cre66i9s mxdvg4t spmvwn4 2qigjfc5 36ujjmkg b6dghd0z cre66i9s 5wsfkpgp 6dp3394w 670ix1dv 6dp3394w -b0hlpkriw30f 1grds3s3g1tekg -4tb94x6koqnt @5i,x uwbffxx cre66i9s s75t91x 6dp3394w 99hy7mv 19xtf1ts 3gl6sf0j cre66i9s 4gtuo19b cre66i9s 13ewibwf 2jvmu3nk 6hb6f9qv cre66i9s 7gzoyykx cre66i9s 63rm7m7 96rherk 14op93j9 1lf9rta8 9y6m5bcj cre66i9s 2p13vyf5 36ujjmkg b15vqq7j cre66i9s d6u5gtt ectfybk 8wg1egh 96rherk -1wywnyb0lc6p d6ug0y0v0gcn4 -wiefoncx7 23z405fz79tds @1i,i @g,c 2 1 uu0ecp7 cre66i9s du9f1dh 36ujjmkg 18ld6a99 6dp3394w brvlgw5 19xtf1ts 24zpx5l3 6dp3394w 2l81o49r 6dp3394w 33cdlxe5 6dp3394w 73rqsro9 cre66i9s 840eodx1 cre66i9s 1qjjypqr 2jvmu3nk 9nyok643 cre66i9s 5amcv5dv 6dp3394w 2pt884v1 36ujjmkg 2wmsjkvh 36ujjmkg ccdidrpv cre66i9s -42emnt70g8r9 1grds3s3g1tekg -3w17mjiy319 ajvk0r7w0d2ww @1i,i @g,c 2 1 hikrmd 76epz5s 6v7j2sf 1lf9rta8 llz9nw7 36ujjmkg s1ph781 36ujjmkg t84ejob 2jvmu3nk 4ul8rk3j cre66i9s 5utwn6cb cre66i9s c2mtzil mywpiww 8of0lrn ectfybk bzs9mzd idiytj4 9c3akkst cre66i9s acbyg71l cre66i9s anygo649 cre66i9s 2vn46r1n 36ujjmkg 3jstuh7 3oazri8 -c3g0mq6o86v ajvk0r7w0d2ww -1g4gothoy03z @cu,x fvvs2hj 6dp3394w drqkucj 36ujjmkg 2cnmpeab cre66i9s 1i3m6bpl 6dp3394w 1xf6q9if 6dp3394w 4k8hujcr cre66i9s 5i0yio3b cre66i9s 357mkdsb 6dp3394w 3nbyi6wp 6dp3394w 1lfv9zev 2jvmu3nk 8zg09jb3 cre66i9s 9zoo55jv cre66i9s adszlkgn cre66i9s bdontn2x cre66i9s 32ray8h5 36ujjmkg -2yaqt6dq4tqj 1grds3s3g1tekg -6lsc9qlubokj @cu,x w8v3qrb cre66i9s 1j297ajv cre66i9s kqu3b83 36ujjmkg 2wp0kk7x cre66i9s 6mtq5n3 mywpiww 4bq33o8p cre66i9s 56r0l2ot cre66i9s 2ype40el 6dp3394w 3gtq1tiz 6dp3394w 7ox7c7at cre66i9s ciyd9tl idiytj4 9pej3fsd cre66i9s a7nk95qd cre66i9s b7w84rz5 cre66i9s 2g0z7a1l 2jvmu3nk -32oo9m5l3pyv 1grds3s3g1tekg -3hsq4ytbjxon @gi,x g93d1uz 6dp3394w 1irs9v61 cre66i9s 296kz8kd cre66i9s 2t9w2x33 cre66i9s 3iyhqrvz cre66i9s 10zv5g71 36ujjmkg 4wm46wkd cre66i9s 2susm95d 6dp3394w nsmieur 19xtf1ts 1uzt6tpn 36ujjmkg 120zkv4x 1lf9rta8 2d454mu1 36ujjmkg a3nvobzb cre66i9s b3wjjy83 cre66i9s 2f88opoz 2jvmu3nk -21yu0z2h1mc5 1grds3s3g1tekg -5bae9rqe5i5d @gi,v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block016

namespace DiskCovering.N24.B16.PhaseFrames.Block017
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 2 1 ibjojl 76epz5s r3mir41 6dp3394w 13k4owdh 6dp3394w 63st9dj spmvwn4 o919jn9 2jvmu3nk s358lut 2jvmu3nk xd5lxtf 2jvmu3nk 5ae72bwl cre66i9s 6a0ih9z3 cre66i9s 76nky0m9 cre66i9s 86w8tmv1 cre66i9s 4lkgcmjx 6dp3394w 9zlxrflz cre66i9s azuln1ur cre66i9s c039io3j cre66i9s -1bfemvmdun0z 1grds3s3g1tekg -3obog4kv6itl 1grds3s3g1tekg 0 1 @2,s 2 1 83zv2ax 36ujjmkg qojx59n 6dp3394w 12ejixpv 6dp3394w 5vdztld spmvwn4 780pg5h spmvwn4 3p22fgeh cre66i9s jo50cgf 1lf9rta8 18v711mh 36ujjmkg aoz29rt mywpiww ow56hgr 19xtf1ts 3yl1u8g5 6dp3394w 4gpds1kj 6dp3394w 9vicljqn cre66i9s 2pxr4ahv 36ujjmkg 1hhyjlj1 1lf9rta8 -fjm3lvlekvr qdow1w1q0wpa8 -231qq5fgw2sf @1u,x g6n0k5d 6dp3394w 11zsdlj 96rherk 23400gz9 cre66i9s 2uj56l9 ectfybk m8tpq9h 2jvmu3nk 3jf27nrp cre66i9s 469pls0n cre66i9s 16v2r3fr 36ujjmkg 5ppj16kb cre66i9s 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg -1o2cf2xy4gyj 1grds3s3g1tekg 3lbbaiis5fof @3o,x 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 61fz9pgp cre66i9s 71on5bph cre66i9s 81xb0xy9 cre66i9s d1ofpad idiytj4 2enoqs4h 36ujjmkg 1awmc6y1 1lf9rta8 jt33v57 mywpiww 1eek55ir 1lf9rta8 5w9q2m57 6dp3394w 2h2dvi8b 2jvmu3nk -3hvcnslw0m3b 1grds3s3g1tekg -1mbe8vbq6bz5 ajvk0r7w0d2ww @1i,i @g,c 2 1 105pftuv cre66i9s 1uwydvf3 cre66i9s kmq1wbz 2jvmu3nk 3vea53wn cre66i9s 4vmy0q5f cre66i9s 3b6j2fz 76epz5s cem374r mywpiww 3x88epmb 6dp3394w 4fckciqp 6dp3394w 4o8ywrxz 6dp3394w a3spn75v cre66i9s 2p6yavof 36ujjmkg b0uyda0l cre66i9s 2x6kzxap 36ujjmkg cc5iypu1 cre66i9s -6pppvrsb32d 2myw06sz039q8 -2oi4pce2vq9v @7c,x ydqzzlt cre66i9s vh4raqb 6dp3394w 1dlgp3up 6dp3394w 3pklp83t cre66i9s 2cwmsf6b 6dp3394w 5pnsv8w7 cre66i9s 1xo1d7j 3oazri8 7lf90q9h cre66i9s 1pxkz9p9 2jvmu3nk 4jjiefg3 6dp3394w 18dmap5f 1lf9rta8 amgro3pv cre66i9s avamkseh cre66i9s q2w30kj spmvwn4 cb4g89lf cre66i9s -14zc1ek7bxf1 qdow1w1q0wpa8 khgpq4o9dc5 d6ug0y0v0gcn4 @1i,i @g,c 2 1 y7d0cuh cre66i9s 1jevc87 bhgcrgg 2pt6p7cl cre66i9s 80qv7yh spmvwn4 1555fse3 36ujjmkg ohie58v 1lf9rta8 1m16r71x 36ujjmkg 3mkopenp 6dp3394w 44p0n7s3 6dp3394w 8qztjfpl cre66i9s 9kufn149 cre66i9s aeuan4br cre66i9s 24x1oeu5 2jvmu3nk bhflp7id cre66i9s ca8so7cf cre66i9s -3o2evhb0eh 5xoi0fb6r7cw 185jeew6bq0r qdow1w1q0wpa8 @1i,i @g,c 2 1 8qm4m7x 36ujjmkg utnv5at 6dp3394w 2o4nz81v cre66i9s 3fgjrxb9 cre66i9s 4dvv2mwx cre66i9s 559xhqxp cre66i9s 17z0561l 2jvmu3nk fexherl spmvwn4 7tj4papz cre66i9s 8br9m6hd cre66i9s 4mdfq001 6dp3394w 10jvpush 19xtf1ts agf6k7ml cre66i9s 5ojoyy33 6dp3394w c9kwg8b9 cre66i9s 1lqddl89xvr ajvk0r7w0d2ww -57dh03qy66h 59xs0dly06jgg @1i,i @g,c 2 1 i3mlxov 6dp3394w v7vmbrn 6dp3394w 1bav30zd 6dp3394w tu7faxj 36ujjmkg 465j8ahn cre66i9s 4ui01amv cre66i9s 1fe96u5h 36ujjmkg 6edhfbpd cre66i9s 1tut8zb3 36ujjmkg 3xeckpvz 6dp3394w 8v1d120r cre66i9s 9va0wo9j cre66i9s 5r20dof 76epz5s k7t872z mywpiww 1j2m1xzj 1lf9rta8 54ufil31jg1 59xs0dly06jgg -1zsone8o9v0f @5i,x 925ywk7 36ujjmkg cf3qv9v 2jvmu3nk 5sgtgo5 spmvwn4 5s5l4e1 mywpiww 3lmm1ot bhgcrgg 1asus51 3l7czkw 5fd18n4t cre66i9s 631umbjp cre66i9s 6zqwoa0j cre66i9s 1wfvon8z 36ujjmkg 12r0trwl 1lf9rta8 2ek7mgdd 36ujjmkg 51uzsj1z 6dp3394w 5jzbqc6d 6dp3394w 17mbxmnr 19xtf1ts 1bfhh4zs62p toei24jxs0sg -69z0lf8gvc7j @cu,z cb4shid 2jvmu3nk bb0trsp 1lf9rta8 6fpv29 qgljwg 25jyvv1 76epz5s 4eea2t1f cre66i9s 2kn7h9sd 6dp3394w 15k68krt 2jvmu3nk 3bychnt9 6dp3394w 7cfefrip cre66i9s 8co2bdrh cre66i9s 1vdqu779 2jvmu3nk 2htig1vz 36ujjmkg 1dfu7h83 1lf9rta8 2zxudv0d 36ujjmkg 340spu7fpq8p 1grds3s3g1tekg -4ozy5eajehkh @eo,z c5xn865 2jvmu3nk 8szibub 19xtf1ts 2zq75atn cre66i9s 3nq9finb cre66i9s f1u8y5z 19xtf1ts 4ves82xd cre66i9s cajstbr spmvwn4 19lih8ir 2jvmu3nk 2jq9wwb 4ldqpds 10dpfdhx 1lf9rta8 29tktnk1 36ujjmkg 4xe8cuel 6dp3394w 5fikaniz 6dp3394w 2dgcw6nr 2jvmu3nk 45bz1mn1d3t 1nct0493vk1kw -slczq5ychkd @b0,v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block017

namespace DiskCovering.N24.B16.PhaseFrames.Block018
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 2 1 925ywk7 36ujjmkg 1nyqanib cre66i9s 16rkiqlf 6dp3394w dfold 1njchs 1qubw0pn 6dp3394w 3yue1u8r cre66i9s 4lueobol cre66i9s 2kxrd3s1 6dp3394w r12ft3l 1lf9rta8 1palqwfj 36ujjmkg z6duwhv 1lf9rta8 27exopjx 36ujjmkg 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg 26mzm9iveplx qdow1w1q0wpa8 -a3t111csktr ajvk0r7w0d2ww 0 1 @2,s @1u,4 evkxx8h 36ujjmkg 2c1edj3h cre66i9s 2t1fy70j cre66i9s 7lfucs3 spmvwn4 1wpr7crx 6dp3394w 4f397kqx cre66i9s 4ygts30z cre66i9s 5t9787nv cre66i9s 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 @1u,6 49vypnaf042b qdow1w1q0wpa8 76wmcivkducb 1grds3s3g1tekg @1i,i @g,c @3o,4 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 61fz9pgp cre66i9s 71on5bph cre66i9s 81xb0xy9 cre66i9s d1ofpad idiytj4 2fhb1r17 36ujjmkg 5865evq1 6dp3394w 1cqyl2d3 1lf9rta8 5hwp5yl9 6dp3394w 15k6plab 19xtf1ts c9w2h48f cre66i9s b0hlppouqhxn 1grds3s3g1tekg -83kz8cmrpg2t @1u,z 3lk92v7 mywpiww dizm5g3 1lf9rta8 40gkstth cre66i9s 50p8og29 cre66i9s 17dzb7nt 2jvmu3nk 716kfojt cre66i9s 1z3l06od 36ujjmkg g0nt299 mywpiww 2c0f5rul 36ujjmkg hz3lv4r mywpiww amjurt3h cre66i9s 63mx9c7 76epz5s 2vsfwwc9 36ujjmkg c9ycv2q3 cre66i9s 1hpptut59zx f70stvzu95vk -2v01odm61ln 1bhg03ehi1mv4 @1i,i @g,c @7c,4 ym9djm5 6dp3394w 1gqlbcqj 6dp3394w kenz6l 1u5hvr4 4xyidxyn cre66i9s 5ws23hxd cre66i9s 6x0pz465 cre66i9s 7pa5r59x cre66i9s 12wp89ed 1lf9rta8 92jaftux cre66i9s 1y5cezsf 2jvmu3nk 58023297 6dp3394w aooauvw3 cre66i9s 2uz4xo2l 36ujjmkg c8y69cqz cre66i9s 3nsgiofsq285 1grds3s3g1tekg 15so6i33dk7p qdow1w1q0wpa8 @1i,i @g,c @96,4 1vxwykgf cre66i9s 2w6ku6p7 cre66i9s h6ash7d 1lf9rta8 8ojwrsl mywpiww 85shiz1 idiytj4 6o35pe9d cre66i9s 3p2xj5qf 6dp3394w 8apb50gx cre66i9s ckcwsl1 idiytj4 9g29mc3d cre66i9s 2juhi4if 36ujjmkg 23e7v4x5 2jvmu3nk 5ntajbz5 6dp3394w hlgfydz idiytj4 1jtvs3b6b3tp qdow1w1q0wpa8 2k4smv6pahif @7c,z xn8eyu7 6dp3394w 1frkcryl 6dp3394w xa1o4l5 36ujjmkg 2c71lo6t 6dp3394w 1csfna9p 36ujjmkg 6bnv51c3 cre66i9s 7vclt33 ectfybk 7uvrxrg3 cre66i9s 8astu73v cre66i9s 93c5ikwr cre66i9s 9whlp43f cre66i9s 53lfv0bn 6dp3394w b6oykizl cre66i9s 2fsbotuh 2jvmu3nk xcdwzmrrhbn qdow1w1q0wpa8 -6ovnyahojgr 6lf80h0fi86bk @1i,i @g,c @cu,4 1uuea2pr cre66i9s 2uw0fywl cre66i9s 3lsi6ak1 cre66i9s 4hsibj51 cre66i9s bmj7fjd spmvwn4 5zt898rd cre66i9s 6mlkgw6x cre66i9s 2oo3eh7 4ldqpds 1z9f4tuz 36ujjmkg 8sm5j4ml cre66i9s 4utp745x 6dp3394w a2zyfhwr cre66i9s b38mb45j cre66i9s c3ha6qeb cre66i9s 4q61icsqufs9 1grds3s3g1tekg -34fh3bw3n015 @b0,z x41fje5 6dp3394w p04itoh 36ujjmkg 3gmrdv8h cre66i9s 24vhwvn1 6dp3394w lywauox 1lf9rta8 coyanyv spmvwn4 349hbec7 6dp3394w 3imk5hhz 6dp3394w 3ra52nmh 6dp3394w 24o9sj1f 36ujjmkg 16v7vpst 1lf9rta8 9zfuqh3n cre66i9s azoim3cf cre66i9s 2edu3jin 2jvmu3nk 9o20amzd5yrf 1grds3s3g1tekg -1bq9b559srpz d6ug0y0v0gcn4 @1i,i @g,c @eo,4 1tk901np cre66i9s 2pg2tl6p cre66i9s 60dwfjd mywpiww 3obb517 bhgcrgg kwl4inx 1lf9rta8 j9q3o6j 19xtf1ts 1ha6g32r 36ujjmkg 9nluc7b idiytj4 78xaauln cre66i9s 895y6guf cre66i9s go4payd mywpiww 9un0i2yd cre66i9s 266c2qn1 2jvmu3nk bv4c9bfx cre66i9s 2n38w2qujbcl d6ug0y0v0gcn4 -1zkurgnio3g9 @96,z 1t494489 cre66i9s nut5gdr 36ujjmkg 38lhi1d3 cre66i9s zbzhk55 36ujjmkg 4fwgwxfz cre66i9s 19vg3nb9 36ujjmkg 5ms6nirx cre66i9s 6eagfpl7 cre66i9s 1qxcm21v 36ujjmkg zzrahb1 1lf9rta8 1su58oxt 2jvmu3nk @ic,6 5i8suuum0tjx qdow1w1q0wpa8 -1mtdqf35q74r @gi,z d7slzbt 2jvmu3nk 2o279dir cre66i9s 1m5t6ysr 6dp3394w 3vi2gjk7 cre66i9s 26al3bc1 6dp3394w 2h3ssarn 6dp3394w 137nuv6r 2jvmu3nk 66bawqmf cre66i9s 6svggcz3 cre66i9s 7t44bz7v cre66i9s 8tcs7lgn cre66i9s @k6,6 b0hlppp3clzt 1grds3s3g1tekg 4vk52eo9ihd5 @ic,v"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block018

namespace DiskCovering.N24.B16.PhaseFrames.Block019
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 2 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 kyso4g5 2jvmu3nk 3fbi3iuv cre66i9s sdjj38b 2jvmu3nk 12i49o77 36ujjmkg 8gx0xv5 mywpiww 2jia7bbl 6dp3394w 5szlm85n cre66i9s 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg 27apxxxvrr73 ajvk0r7w0d2ww 41shm0zg0hqr qdow1w1q0wpa8 0 1 @2,s @1u,6 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 61fz9pgp cre66i9s 71on5bph cre66i9s 81xb0xy9 cre66i9s d1ofpad idiytj4 a1v5klez cre66i9s 2ldpskcv 36ujjmkg adiv69wt cre66i9s adymn85b cre66i9s awdwswg3 cre66i9s de7e9l1 ectfybk b0hlq30xkpgv 1grds3s3g1tekg -83kz8cmhbqcp 1grds3s3g1tekg @1i,i @g,c @1u,g 7xitrw5r cre66i9s 4ffhzb61 6dp3394w ksz6sgz spmvwn4 9qcwh9pd cre66i9s a9433skp cre66i9s 9ev0k6r bhgcrgg p4wxu13 spmvwn4 4des12b 4ldqpds 13ncz0auaqgn 59xs0dly06jgg -83kz82u4jwen @1u,17 60gj03b9 cre66i9s a3vydzd idiytj4 1jt1gm8d 2jvmu3nk 1pxt5qwh 2jvmu3nk k7bew8b spmvwn4 1wpkr9wl 2jvmu3nk 2jm9lrfn 36ujjmkg bpveh73 ectfybk 1eh19rrf 1lf9rta8 62yrkd4z 6dp3394w b0hlq30m038f 1grds3s3g1tekg -kv6xs9u4han @5i,13 40ygojid cre66i9s 5174k5r5 cre66i9s 3argb45 76epz5s 3elz3v2z 6dp3394w 7h3zlpd1 cre66i9s 22kz9yvj 36ujjmkg 8o16cuw5 cre66i9s 9ail7eqd cre66i9s 9zclsyz5 cre66i9s 2k6u9xfh 36ujjmkg 288cgjf7 2jvmu3nk c5d0rb0x cre66i9s 8vslr2gp6ma7 1grds3s3g1tekg 42155kk3and 6lf80h0fi86bk @1i,i @g,c @7c,8 3x5wfhnf cre66i9s 4fnwoeb bhgcrgg 5nx66i25 cre66i9s 1az3ng5d 2jvmu3nk 3kkpqfg9 6dp3394w 7x7it683 cre66i9s 45l7ua3x 6dp3394w 8zmqru5l cre66i9s 9qs3wsm1 cre66i9s 20enqdtr 2jvmu3nk b29yjjdj cre66i9s c2imf5mb cre66i9s 8eutctun4n6n 1grds3s3g1tekg 1gy7knkl8l5 @1u,z 20103jbp cre66i9s 309nz5kh cre66i9s ygsjxod 36ujjmkg 2djciyix 6dp3394w 5f6y32o3 cre66i9s 18r6b2ct 2jvmu3nk 1p7p99in 36ujjmkg avt193p idiytj4 3z908t9p 6dp3394w 4cnndy7d 6dp3394w 9jusgb7t cre66i9s 4yxaroj5 6dp3394w 5h1mphnj 6dp3394w 5z5ynarx 6dp3394w aict3azxwv29 1grds3s3g1tekg -3h32y2g4039 @96,z zvjupy3 6dp3394w asryi7p 19xtf1ts 3r40cwz5 cre66i9s 2ap88ieh 6dp3394w 2ln3m2id 6dp3394w 2ypipc2l 6dp3394w 6h1p1tcz cre66i9s 76x23qr7 cre66i9s 7lgylftp cre66i9s 473driuf 6dp3394w 1v7nhgth 2jvmu3nk hngfcih mywpiww obv0ws5 spmvwn4 btiga6r1 cre66i9s 1dk77rdkj8w1 6lf80h0fi86bk -la6neeppoat @b0,13 1v4iiyn3 6dp3394w 295mncxh 6dp3394w 52a55bf9 cre66i9s 5q1g5duv cre66i9s 340qkmqn 6dp3394w 3g3qklxh 6dp3394w 7ajd0ib9 cre66i9s 85b2gdrb cre66i9s 95jqc003 cre66i9s @eo,6 27apy0ls4vwn ajvk0r7w0d2ww klj3dxx1wr5 d6ug0y0v0gcn4 @1i,i @g,c @eo,8 3q9ptebz cre66i9s 28ktb9l1 6dp3394w 8zf82ej mywpiww a22wk4j mywpiww 17gui7eb 2jvmu3nk 1bvii63n 2jvmu3nk 7wpcxu5 ectfybk 7ynsr6qx cre66i9s 1skw4k75 2jvmu3nk @gi,6 2r4efir9f3x1 d6ug0y0v0gcn4 83kz7ie2aesf @eo,13 yhh62yj 36ujjmkg ic2ndd 1fojlfk 4xo005xx cre66i9s 2oekvult 6dp3394w 2u0o4b75 6dp3394w 18mdp3yp 2jvmu3nk @ic,c ce1sxueoqph 1nct0493vk1kw 41shlw37mlxx @ic,w 0"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block019

namespace DiskCovering.N24.B16.PhaseFrames.Block020
open PhaseFrameBindings CompactData
def data : Payload := ⟨537, "c 2 0 2 1 925ywk7 36ujjmkg 925ywk7 1lf9rta8 r6hwpol 36ujjmkg 925ywk7 spmvwn4 517be37x cre66i9s 61fz9pgp cre66i9s 71on5bph cre66i9s 81xb0xy9 cre66i9s 4i8p8hif 6dp3394w 4oqd9tsd 6dp3394w 2dtm1rbb 36ujjmkg 9qbda7w3 cre66i9s m9d2cmt spmvwn4 2pf0p7g1 36ujjmkg 2ntv7at 2vd36v4 5i8sv8620u7p qdow1w1q0wpa8 -20w8t0pis8y5 d6ug0y0v0gcn4 0 1 @2,s @1u,g 3wb0olod 6dp3394w 49pjn7ff 6dp3394w jwkr6ph spmvwn4 95r3yqq9 cre66i9s 1xcbo92r 2jvmu3nk 4xpaapox 6dp3394w 26buht4j 2jvmu3nk bvvwcnvf cre66i9s b0hlqgbw6a13 1grds3s3g1tekg -83kz7t1kbrov 1grds3s3g1tekg @1i,i @g,c @3o,c 6p2z3fl ectfybk 6w8cp3qz cre66i9s 3r7wqxin 6dp3394w 877422kr cre66i9s 1295ls85 1lf9rta8 2849unsh 36ujjmkg 9i9079qj cre66i9s 9tdra699 cre66i9s atmf5si1 cre66i9s btv31eqt cre66i9s 5i8sv86bwfb9 qdow1w1q0wpa8 -1e3no4r5ohdt @3o,17 5u1mgat1 cre66i9s 3cag5byx 6dp3394w 3mkrrclf 6dp3394w 7x83mfv3 cre66i9s 222x99qd 36ujjmkg 8p28kggr cre66i9s 9dkhohmp cre66i9s 4vcct8un 6dp3394w 5dgor1z1 6dp3394w br61dq6v cre66i9s 27apy39m9309 ajvk0r7w0d2ww -b5lyjjy1nl9 ajvk0r7w0d2ww @1i,i @g,c @7c,c 5rzmyn97 cre66i9s 1n1jk1tr 36ujjmkg 1rswketx 36ujjmkg 1jkywlgd 2jvmu3nk 80cvqgrr cre66i9s 3t1h1sr 5qq6dq8 99cy4sw3 cre66i9s 2fo1mwvv 36ujjmkg 1cd3swq1 1lf9rta8 2xsdkq09 36ujjmkg b0hlqgca09dj 1grds3s3g1tekg 5j9q4tf7qys9 @5i,17 khn8j6p 19xtf1ts myp6vhh 19xtf1ts 6ue4aocr cre66i9s 7exw7x05 cre66i9s 3u6trv7j 6dp3394w 83rh2j41 cre66i9s 29rng4ol 36ujjmkg @1u,6 5i8sv868igfz qdow1w1q0wpa8 41shlheclj9v qdow1w1q0wpa8 @1i,i @g,c @b0,a 4z9ejwml cre66i9s 1430l0zn 2jvmu3nk m5x81ex 19xtf1ts 6juc63wx cre66i9s 71n9zvfx cre66i9s 7a3svx6n cre66i9s 3w7kwpfh 6dp3394w 4ebwuijv 6dp3394w @3o,6 b0hlqgcabh67 1grds3s3g1tekg 83kz78lcagb3 @96,17 16h59v4p 2jvmu3nk 676afkmd cre66i9s 3406beld 6dp3394w 36f15xfb 6dp3394w 6py6wst3 cre66i9s 7q6usf1v cre66i9s jngx02x spmvwn4 @5i,6 os3lwisa71h 3apm08i7r435s 2a09whjni4t eu79129yw0e8 @1i,i @g,c 2 0 2 0 3 0"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block020

namespace DiskCovering.N24.B16.PhaseFrames.Block021
open PhaseFrameBindings CompactData
def data : Payload := ⟨409, "c 3 0 3 1 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag mtr 1c84 1h9f 2og8 1dvtyvt 2aovcow 2uj6me3 4ldqpds 2uj6me3 4ldqpds 1fz477f 2aovcow 35vecfh 4ldqpds 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,c 23u5d4f 4ldqpds h4v81z x2qxvk 2i7tic7 4ldqpds buj10r ko7u68 2pr87c3 4ldqpds a67prd gjdgxs 1kx5m19 2aovcow @1u,1e 2ciyb 5yc1s 3ncrfv 89oqgw 292ny9t 4ldqpds 2cpws3h 4ldqpds hzc3 xhms 2mivjez 4ldqpds boj jag gi5 o42 @3o,1e 1svm3gn 4ldqpds 4imr9j ac3x34 13xhmh3 2aovcow 15h44kh 2aovcow 2dq4rn7 4ldqpds 1adwrbj 2aovcow @1u,1i 7lx jag 1z40i0z 4ldqpds 1148hdj 2aovcow @2,4 ped 1c84 @3o,19 0 @2,9 @9g,b jja6z5 15cfocg mkeze7 15cfocg 9l8wmb gjdgxs pi603j 15cfocg 1gfkdyd 2aovcow 3ds75r 561yjk 3abo8cd @9g,15"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block021

namespace DiskCovering.N24.B16.PhaseFrames.Block022
open PhaseFrameBindings CompactData
def data : Payload := ⟨537, "c 3 1 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag ih8k4t 15cfocg 2bn3p9x 4ldqpds 187f7ul 2aovcow 2n1yd9t 4ldqpds 2t0lchz 4ldqpds d6jybb ko7u68 nfse2j x2qxvk 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,8 p1t6rb 2aovcow 1pr39xz 4ldqpds ymrs1r 2aovcow 133z7jj 2aovcow 2arxbgr 4ldqpds mf1w65 15cfocg 2oos0bd 4ldqpds 1ewyhqr 2aovcow 1lfsplf 2aovcow @1u,1c 1czwgmf 4ldqpds 1npt5f9 4ldqpds goh3vv 15cfocg 23bomaj 4ldqpds 7z6otd gjdgxs 17eh3bv 2aovcow 5wkruf ac3x34 boj jag gi5 o42 @3o,1c c9d6uh 15cfocg 2ygn2p 89oqgw wr8qan 2aovcow 215kcgp 4ldqpds 7nu5fx gjdgxs 29elxyv 4ldqpds 5ppaxx @1u,1a 0 @2,7 @7k,b mtr 1c84 1h9f 2og8 7lx c21 5os73v 89oqgw @2,4 txosx5 15cfocg @7k,1c @9e,4 24lkag1 4ldqpds 2gl68y1 4ldqpds 1b6gxzh 2aovcow 2ttw6ld 4ldqpds 5cti53 89oqgw rrzkpt 15cfocg 1ortj9t 2aovcow w1thzp 15cfocg zb8lx1 15cfocg 12knpud 15cfocg @1e,i @g,g @b8,8 a6jyop x2qxvk crc0mv x2qxvk 2097r53 4ldqpds km762b 15cfocg 2fnrc41 4ldqpds 1bss9b3 2aovcow ab7olz gjdgxs 67wgb 9ixog 3bzc41h 4ldqpds 1rzh82d 2aovcow 1yibfx1 2aovcow 2515nrp 2aovcow @1e,i @g,g @d2,8 1diljor 4ldqpds 1wju9n 561yjk y85tnz 2aovcow fjjogv x2qxvk 159msgl 2aovcow 3lvje1 6m5dz4 jk1my5 x2qxvk 2uyo47l 4ldqpds 380cjwx 4ldqpds @d2,14"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block022

namespace DiskCovering.N24.B16.PhaseFrames.Block023
open PhaseFrameBindings CompactData
def data : Payload := ⟨601, "c 3 1 7lx 2og8 56xrmz x2qxvk 7svgdn x2qxvk o99zq3 2aovcow 1n5mcqf 4ldqpds x44k91 2aovcow 2354oib 4ldqpds 13x5f0l 2aovcow lvtnwf 15cfocg nx1kph 15cfocg co00lz ko7u68 eapkkn ko7u68 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,4 p7e4gx 4ldqpds 11sj1gl 4ldqpds nbl911 2aovcow sd6qzb 2aovcow 1rjfawp 4ldqpds 4iqrnz ac3x34 j9hsej 15cfocg 2d1m1ud 4ldqpds 2lwyw99 4ldqpds boj jag gi5 o42 @1u,18 pklpcp 4ldqpds iqblhf 2aovcow 14ovxl 44ud8g 1hpolwb 4ldqpds to0ol9 2aovcow 2o6yvp 6m5dz4 hlq5ft 15cfocg 24egljz 4ldqpds 2hg519b @1u,1a 0 @2,5 1 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag mtr 1c84 1h9f 2og8 2tjfnj7 4ldqpds 33yq5zn 4ldqpds sdabaj 15cfocg 386tb8t 4ldqpds 1qhvswb 2aovcow 1sylgi3 2aovcow zlfnm5 15cfocg 12uurjh 15cfocg @1k,i @g,g @1u,c f1p5ir x2qxvk lqx007 15cfocg 2kuyxi7 4ldqpds 2th55lp 4ldqpds dmvho9 ko7u68 1kvad1b 2aovcow ch233r gjdgxs 3mr9ikr 4ldqpds 3zpgwx5 4ldqpds 4cr5cmh 4ldqpds @1e,i @g,g @3o,8 pg2q25 2aovcow 1rrrhfd 4ldqpds 911fa1 ko7u68 1583klv 2aovcow 8rjgub gjdgxs 1bsxiyb 2aovcow 1fkl9j7 2aovcow 300gte7 4ldqpds 3c0uft3 4ldqpds 3k03sjv 4ldqpds 3x1s897 4ldqpds 4a3gnyj @1u,13 6d4pe5 15cfocg 9mjtbh 15cfocg 1cguvyj 4ldqpds byk5f3 x2qxvk guyxxv 15cfocg 2543u09 4ldqpds kkah8n 15cfocg 19cdmdr 2aovcow ore1a3 15cfocg d1zrph ko7u68 eopbo5 ko7u68 3izfhzn 4ldqpds 3w13xoz 4ldqpds 492sdeb @3o,13 oq59eb 4ldqpds 11bj9xd 4ldqpds 1adr2z5 4ldqpds 5or773 gjdgxs g0h2ez 15cfocg 968cjf ko7u68 26gw9pd 4ldqpds 5g2qsr ac3x34 2o4kbjt 4ldqpds a7f4tx gjdgxs bidz79 gjdgxs @d0,18 ok867h 4ldqpds 7d7ydd x2qxvk 19ma8qf 4ldqpds 1jt5znz 4ldqpds ck5x9z x2qxvk hzni1x 15cfocg 12hqymp 2aovcow 16tt1k5 2aovcow 2yqsjj 561yjk a3x7cv gjdgxs bew1q7 @1u,15"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block023

namespace DiskCovering.N24.B16.PhaseFrames.Block024
open PhaseFrameBindings CompactData
def data : Payload := ⟨665, "c 3 1 7lx 2og8 n15w15 4ldqpds xr2r45 4ldqpds 15eua7b 4ldqpds 1ek61wn 4ldqpds 1l225et 4ldqpds 1u16e5r 4ldqpds 1z6oh3x 4ldqpds 10bdm1 22f6m8 n2gdgj 15cfocg boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,4 10etvx 6m5dz4 zyk90t 4ldqpds 241un3 89oqgw ofjk01 2aovcow 6n5qqr ko7u68 1nilb8v 4ldqpds 1qvi87h 4ldqpds 176t 2og8 ped 1c84 @1u,19 0 3 0 @3s,4 7lx 1c84 mtr 2og8 7lx o42 7lx jag mtr 1c84 1h9f 2og8 1di57pf 2aovcow lpx463 x2qxvk 36ry7r9 4ldqpds 3awtpzf 4ldqpds 1shlz57 2aovcow 3q50etj 4ldqpds 20hs8lr 2aovcow 13abvv7 15cfocg @1i,i @g,g @1u,c f0ym79 x2qxvk lps2nj 15cfocg 2kqk21p 4ldqpds pcvo55 15cfocg 3183uix 4ldqpds 1kyxxwb 2aovcow 3h07ea5 4ldqpds 21p7gh 2l0z9s 4hsdgd 561yjk 4wgrg1 561yjk @1e,i @g,g @7g,4 p8rtrh 4ldqpds 12ag9gt 4ldqpds 1dcp9il 4ldqpds fidkw3 15cfocg zcg9ff 2aovcow 53g57f ac3x34 2f7d7bj 4ldqpds 2o83ntx 4ldqpds 2wx3whj 4ldqpds 3261ayr 4ldqpds 27ctr 2z60w 3lsetwt 4ldqpds 3yu39m5 4ldqpds 4bvrpbh 4ldqpds @1e,i @g,g @9a,4 o6g7q7 4ldqpds 112xw31 4ldqpds nci4mf 2aovcow 1m1h3xz 4ldqpds wz2s4x 2aovcow 9j2v0h ko7u68 a8cz15 ko7u68 2jbn69t 4ldqpds 1ef1tfl 2aovcow ao22dv gjdgxs bz0wr7 gjdgxs cuzubd gjdgxs e5yoop gjdgxs fgxj21 gjdgxs @1e,i @g,g @b4,4 2duyl3 gjdgxs 1080koz 4ldqpds 19e98o9 4ldqpds e2lp6t 15cfocg vyxxkn 2aovcow 221fxvz 4ldqpds jwts8v 15cfocg 18nke5d 2aovcow cea6nl ko7u68 2xb2od3 4ldqpds 3acr42f 4ldqpds 1s02rvh 2aovcow 1yiwzq5 2aovcow 251r7kt 2aovcow @1e,i @g,g @cy,4 boorw3 2aovcow z161an 4ldqpds 17mjt7j 4ldqpds as7vl1 x2qxvk 1p817ir 4ldqpds hrghlj 15cfocg 24mt6h9 4ldqpds 2ejyoot 4ldqpds jdpgn7 x2qxvk 1fppkx5 2aovcow 1m8jsrt 2aovcow fwdwiv ko7u68 hj3ghj ko7u68 j5t0g7 ko7u68 @1e,i @g,g @es,4 mkvuot 4ldqpds 89qvlb 15cfocg kcylyz 2aovcow 1dz7lbj 4ldqpds 1kmvd4n 4ldqpds 1tw2z57 4ldqpds 1zbu6qr 4ldqpds 39cwih 6m5dz4 4n0ntn 89oqgw @es,1c 24dud5 gjdgxs y3gxp 561yjk 9787ff 15cfocg 18tf8gz 4ldqpds cotrzf 15cfocg tqwrhn 2aovcow 1szmpz7 4ldqpds fdq6q7 x2qxvk hznvgv x2qxvk @gm,18"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block024

namespace DiskCovering.N24.B16.PhaseFrames.Block025
open PhaseFrameBindings CompactData
def data : Payload := ⟨665, "c 3 0 3 0 3 1 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag fflt0t x2qxvk i1jhrh x2qxvk obfk2b 15cfocg 1hp1x7r 2aovcow 1m7t0xz 2aovcow 3dg60sn 4ldqpds 3oao70x 4ldqpds riiwrj x2qxvk tjcw5j x2qxvk 13kapmb 15cfocg 0 1 @2,w @1u,4 p94a6f 4ldqpds 12aspvr 4ldqpds a603vx x2qxvk crxsml x2qxvk 10w8p4x 2aovcow aqwykz ko7u68 2k7gi2l 4ldqpds 2tpive9 4ldqpds 1jcr5ej 2aovcow 37v00if 4ldqpds 3jd41xd 4ldqpds 1unw8hh 2aovcow 29pq19 2l0z9s fr2631 gjdgxs @1e,i @g,g @3o,4 nwqr7j 4ldqpds 10yf6wv 4ldqpds y8jy3 3b2ozk f1slqr 15cfocg 1x52yll 4ldqpds 28nr07z 4ldqpds 5ffeqr ac3x34 2oyf9e3 4ldqpds 1hd53o5 2aovcow 34bfx0l 4ldqpds 3gr3oo9 4ldqpds 1toplqh 2aovcow 207jtl5 2aovcow 26qe1ft 2aovcow @1e,i @g,g @5i,4 kua13 44ud8g 4fjxtd ko7u68 4hg35b gjdgxs 1k8ihov 4ldqpds cvzgah x2qxvk 23cta8t 4ldqpds 14qxsj7 2aovcow n0ilvj 15cfocg 3lyk5 5tb7d 1igmcch 2aovcow 1ozgk75 2aovcow 1t2g0fj 2aovcow 1zla8a7 2aovcow 2644g4v @1u,13 n198td 4ldqpds z4l6q7 4ldqpds jy8m3 22f6m8 1jiz3ll 4ldqpds 1rm3mtn 4ldqpds iluttf 15cfocg 28k5q33 4ldqpds 2j7duyx 4ldqpds 2tzwlfr 4ldqpds 1i6lmrh 2aovcow 1opfum5 2aovcow 848vl7 ac3x34 8xlnkj ac3x34 9qyfjv ac3x34 @1e,i @g,g @96,4 b7kngj 2aovcow 6pkutb x2qxvk 46z3pd gjdgxs ag0yqv x2qxvk tvnoah 2aovcow 1y3isyn 4ldqpds 2463pzr 4ldqpds hfstzf x2qxvk jr54rv x2qxvk 1gviv3r 2aovcow 1ned2yf 2aovcow pqyo9l x2qxvk scwd09 x2qxvk uyu1qx x2qxvk @1e,i @g,g 3 1 cykbyf 4ldqpds lizdn9 4ldqpds frkn2l 2aovcow 12zfpy7 4ldqpds yqk07 3b2ozk rk8pep 2aovcow g7v5ef 15cfocg 1yu58xr 4ldqpds 2a9xw65 4ldqpds 4qnqm7 89oqgw ki8y79 x2qxvk n46mxx x2qxvk cqlxvf gjdgxs e1ks8r gjdgxs fcjmm3 @96,11 cdmcj3 4ldqpds mt533 561yjk t9zu8x 4ldqpds 8ymjnv 15cfocg 4enq31 gjdgxs 1e95lt3 4ldqpds 1ncdmm1 4ldqpds 85a6y3 ko7u68 25mwiet 4ldqpds 2ioky45 4ldqpds boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 @1e,i @g,g @eo,4 131nxh 89oqgw tglokb 4ldqpds xtvj3r 4ldqpds z42gv 44ud8g 25ax2j 89oqgw 1fb83yl 4ldqpds 4g4 c21 176t 2og8 ped 1c84 @1u,1c @gi,8 mtr 1c84 1h9f 2og8 7lx c21 1wh9 2og8 3jwehk3 4ldqpds 1s46pqr 2aovcow 1uwiubp 2aovcow 8icvbd ac3x34 3ylvi59 4ldqpds 12slpob @gi,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block025

namespace DiskCovering.N24.B16.PhaseFrames.Block026
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 3 1 7lx 2og8 1jgoj3 ac3x34 2ctgif ac3x34 3668hr ac3x34 3zj0h3 ac3x34 f6z80f x2qxvk hswwr3 x2qxvk 2onc5i5 4ldqpds 2zv664t 4ldqpds 3a5ie53 4ldqpds ffzv61 ko7u68 1vb8w87 2aovcow 3vs6dcv 4ldqpds 11atpip 15cfocg 27gcqkx 2aovcow 0 1 @2,w 3 1 6efwvd 2aovcow 2ungnz ko7u68 4hd0mn ko7u68 now9dn 2aovcow u7qh8b 2aovcow 1yz3jpp 4ldqpds 2c0rzf1 4ldqpds 2uqo9x 561yjk 2utrf3d 4ldqpds 362tkfj 4ldqpds c00muf gjdgxs qeh9k3 x2qxvk 3toujs5 4ldqpds 221ldzd 2aovcow ju0bz3 ko7u68 @1e,i @g,g @3o,4 mvohpx 4ldqpds zrbrjf 4ldqpds 19y8dvr 4ldqpds t8ubat 2aovcow xtwht9 2aovcow 27qg0nf 4ldqpds 2eehd81 4ldqpds c6iqdt ko7u68 djqzmb ko7u68 slph9t 15cfocg 3j6farh 4ldqpds 1ut2lsz 2aovcow 1511j1 1aihmw 4e2bcef 4ldqpds @1e,i @g,g 3 1 cubpbf 4ldqpds b1hjoh 2aovcow xue55b 4ldqpds ar7707 15cfocg 2pyvgn 89oqgw sbckd 22f6m8 22ffg1d 4ldqpds g82kfr x2qxvk 1af1851 2aovcow 2wkq8fb 4ldqpds 5k35e1 89oqgw 67kkkp 89oqgw qb9st9 x2qxvk sx7hjx x2qxvk vj56al x2qxvk @1e,i @g,g 3 1 1lf5vd ko7u68 zeel 7fx28 xbt99n 4ldqpds 5xubt n98tg 1hc1w81 4ldqpds 65vc9l gjdgxs 10h3j0n 2aovcow 7ymcqp gjdgxs 2ab9k9 44ud8g 2vhe95p 4ldqpds rkl4w9 15cfocg uu08tl 15cfocg ge8fwn ko7u68 i0xzvb ko7u68 jnnjtz @5i,11 chqjx1 4ldqpds 2nbiu7 ko7u68 6dxfjz x2qxvk a1oxy7 15cfocg p97iob 2aovcow ekpjz3 15cfocg dtrf8r x2qxvk 23pwxyt 4ldqpds 17xodnr 2aovcow 2smqgdz 4ldqpds r02chl 15cfocg u9hgex 15cfocg 3m4hnbh 4ldqpds 3z6630t 4ldqpds 4c7uiq5 @5i,11 h7w7p 6m5dz4 k13vg3 4ldqpds tsg8vr 4ldqpds 116isrd 4ldqpds 9av3pf x2qxvk aq5nr7 x2qxvk crl737 x2qxvk e2il7r x2qxvk 2be7drt 4ldqpds 2ofvth5 4ldqpds 2wpx0nl 4ldqpds 39rlgcx 4ldqpds 55ans5 6m5dz4 5o2zxh 6m5dz4 66vc2t 6m5dz4 @1e,i @g,g 3 1 p1euj ac3x34 4ma1ex 15cfocg r8ae4t 4ldqpds xtkokp 4ldqpds akn5s7 15cfocg hlh5r 1njchs tcumwj 2aovcow gehquj 15cfocg jnwurv 15cfocg mxbyp7 15cfocg a4u7pd gjdgxs bft22p gjdgxs 3jcbvq9 4ldqpds 3we0bfl 4ldqpds 49for4x @96,11 2fqohr 15cfocg 380rkv x2qxvk nqnabf 4ldqpds 3ojj7t ko7u68 2ba1q3 ac3x34 lk6z1b 2aovcow 1gw0dk9 4ldqpds 4g4 c21 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 @1e,i @g,g @gi,4 7lx 1c84 mtr 2og8 7lx o42 7lx jag mtr 1c84 1h9f 2og8 ppwuqf 15cfocg szbynr 15cfocg 4zead1 6m5dz4 3888bn 44ud8g hczkpp ko7u68 8y7li3 ac3x34 23hoz8r 2aovcow 4fimbf7 @cu,11 cru6nn 4ldqpds n58ce7 4ldqpds 106ws3j 4ldqpds 1d8l7sv 4ldqpds 1qa9ni7 4ldqpds 22qmr8r 4ldqpds 2fsb6y3 4ldqpds 2o1rt7l 4ldqpds 1i880tf 2aovcow 3by3p3z 4ldqpds 3hormjb 4ldqpds 8jvtur ac3x34 zgerz5 15cfocg 46jyem9 4ldqpds 27qzt9j @ic,11 byw039 4ldqpds fe6sp 3b2ozk oscvd 3b2ozk 94z295 x2qxvk bqwqzt x2qxvk 1xrk27j 4ldqpds 2at8hwv 4ldqpds 2isp7pn 4ldqpds 1fqz2nz 2aovcow 37v21md 4ldqpds 1p240kf 2aovcow 3q5ut9v 4ldqpds 8q550r ac3x34 22mnf0r 2aovcow jw5vrx @ic,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block026

namespace DiskCovering.N24.B16.PhaseFrames.Block027
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 3 1 2ayb4z x2qxvk a583k1 2aovcow wdyk13 4ldqpds 169y8gh 4ldqpds 1iwr05v 4ldqpds 1ssitll 4ldqpds 25u79ax 4ldqpds 16u16qv 2aovcow 1dcvelj 2aovcow 1jvpmg7 2aovcow 3ajqhhr 4ldqpds wvpr1l 15cfocg 3thec0v 4ldqpds et2beh gjdgxs 27g3gqn 2aovcow 0 1 @2,w 3 1 5p6mzl 2aovcow 202dah gjdgxs fx5orz 2aovcow kqlzph 2aovcow dgfxl3 15cfocg 1l6iw9 44ud8g 1wx8hl 44ud8g 2ckcdyp 4ldqpds 2pm0to1 4ldqpds 32np9dd 4ldqpds 39qtpwh 4ldqpds 3msi5lt 4ldqpds 3sxmo8v 4ldqpds ih3z65 ko7u68 7xwydf 89oqgw @1e,i @g,g 3 1 ayjekt 4ldqpds 9jpzub 2aovcow f1m1vl 2aovcow 9quqb7 15cfocg p92yxj 2aovcow 1npmdcv 4ldqpds 10c2bsz 2aovcow 296hqiv 4ldqpds 2m86687 4ldqpds 2z9ulxj 4ldqpds subh0p 15cfocg w3qky1 15cfocg 3r65b0p 4ldqpds 42yd3nt 4ldqpds 27cb53b @3o,11 beqllb 4ldqpds 9r96lp 2aovcow twk3up 4ldqpds 121x10z 4ldqpds o8n9t9 2aovcow 2jr7h 7fx28 1w8181b 4ldqpds 11x612r 2aovcow 18g08xf 2aovcow 1eyugs3 2aovcow 1j24wch 2aovcow 1pkz475 2aovcow qa3nnn x2qxvk sw1ceb x2qxvk vhz14z x2qxvk @1e,i @g,g 3 1 aqj4tz 4ldqpds i6mygx 4ldqpds rkdwrj 4ldqpds yur5b9 4ldqpds 1duu6b 561yjk 56or57 gjdgxs vi1vr1 2aovcow zjk6bv 2aovcow 162ee6j 2aovcow 1cl8m17 2aovcow qpz19r 15cfocg tze573 15cfocg 1t0st75 2aovcow 1zjn11t 2aovcow 262h8wh @7c,11 9yq31v 4ldqpds 1o8svb gjdgxs p59mpd 4ldqpds vmpvrv 4ldqpds 197rzz 561yjk 1b4obyb 4ldqpds 1ltcetp 4ldqpds 455hb7 ac3x34 4yi9aj ac3x34 5rv19v ac3x34 1ft4alb 2aovcow 1mbyifz 2aovcow 1sd5pl5 2aovcow 1yvzxft 2aovcow 25eu5ah @96,11 92oewd 4ldqpds dmnhl 44ud8g bb27qh 2aovcow e5xk7r 2aovcow 4i3m73 ko7u68 l6lbjj 2aovcow 3add23 ac3x34 uquosn 2aovcow 119ownb 2aovcow 17sj4hz 2aovcow 1ebdccn 2aovcow 1ku7k7b 2aovcow 1rd1s1z 2aovcow 1xvvzwn 2aovcow 24eq7rb @b0,11 7lx 2og8 pjyw2f 4ldqpds 12lnbrr 4ldqpds 1fnbrh3 4ldqpds 1sp076f 4ldqpds 25qomvr 4ldqpds 2isd2l3 4ldqpds 2t1z9sp 4ldqpds 363npi1 4ldqpds vkumsd 15cfocg 1twea5z 2aovcow 3xzrswl 4ldqpds 42bwbyh 4ldqpds j6mppf ko7u68 k2v8b5 ko7u68 @1e,i @g,g 3 1 bxxy5z 4ldqpds 25y9op gjdgxs 3gx421 gjdgxs 9i54x7 x2qxvk c42tnv x2qxvk idxtk5 15cfocg lncxhh 15cfocg 2nq1b9p 4ldqpds 30rpqz1 4ldqpds 3dsxyv9 4ldqpds 1rxiukr 2aovcow hd953v ko7u68 3zpggkt 4ldqpds uclde7 x2qxvk 80199v @cu,11 1e3y1j ko7u68 9yz4yn 2aovcow gdbtfz 2aovcow 2qg0ud ac3x34 3jsstp ac3x34 1wiifon 4ldqpds 29k6vdz 4ldqpds 2izjj6n 4ldqpds 2w17yvz 4ldqpds 392welb 4ldqpds 3g604ad 4ldqpds 3sei5z9 4ldqpds 3xosf99 4ldqpds 60up1l 6m5dz4 4fom3hr 4ldqpds @1e,i @g,g 3 1 aohbdn 4ldqpds iypmbl 4ldqpds 3uiqkr ko7u68 856rnz x2qxvk ar4gen x2qxvk 82ro3x ko7u68 9ph82l ko7u68 17noq05 2aovcow 1e6ixut 2aovcow 1kpd5ph 2aovcow 3dao4ch 4ldqpds 3qcck1t 4ldqpds 3w2m8qd 4ldqpds 45ozmzh 4ldqpds fy1bg5 gjdgxs @1e,i @g,g 3 1 aknb05 4ldqpds 3qvdlp x2qxvk y3s3f 561yjk k0endn 2aovcow 1gttnw3 4ldqpds 1rhxgpf 4ldqpds 24jlwer 4ldqpds 2ecj1z3 4ldqpds 2re7hof 4ldqpds 34fvxdr 4ldqpds 3cmu7uz 4ldqpds 3poinkb 4ldqpds 3vko85z 4ldqpds 45ffsf7 4ldqpds 6dipgz 6m5dz4 @1e,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block027

namespace DiskCovering.N24.B16.PhaseFrames.Block028
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 3 1 a17a69 4ldqpds 1rd4xn gjdgxs s4vq0n 4ldqpds ifa1xv 2aovcow lt5yt 22f6m8 ekxthx 15cfocg hucxf9 15cfocg 39ufap 6m5dz4 3smrg1 6m5dz4 4bf3ld 6m5dz4 2cn5bn 3b2ozk 2m1beb 3b2ozk 3t9voxt 4ldqpds 448mbtt 4ldqpds vtlxhf x2qxvk 0 1 @2,w 3 1 2cfj7j 15cfocg 42x0dp 15cfocg pua4dz 4ldqpds 8ep2e1 15cfocg 4exux9 gjdgxs 1h7al35 4ldqpds 1u8z0sh 4ldqpds 25a6vgl 4ldqpds 2ibvb5x 4ldqpds 2vdjqv9 4ldqpds mw2v9z x2qxvk pi0k0n x2qxvk 3qyxizp 4ldqpds 21jsgf3 2aovcow 4evexe9 4ldqpds @1e,i @g,g 3 1 4t8pej 2aovcow 224wgn ko7u68 pfx9td 4ldqpds wkqzmj 4ldqpds l1qzd1 2aovcow ci7x13 15cfocg 1xvmnv 561yjk zxo919 2aovcow 16gigvx 2aovcow 1czcoql 2aovcow 5gdfzf 89oqgw 63uv63 89oqgw 3nd35ev 4ldqpds 40erl47 4ldqpds 4dgg0tj @1u,11 4g7scp 2aovcow 30v6zd x2qxvk bkvskt 2aovcow 7dgss9 15cfocg 122sbzp 4ldqpds 19c1ehj 4ldqpds 1kulzr9 4ldqpds 1v0756n 4ldqpds 281vkvz 4ldqpds 2l3k0lb 4ldqpds 2xxzcxd 4ldqpds 3aznsmp 4ldqpds 3m2hz9v 4ldqpds 3z46ez7 4ldqpds 4c5uuoj @3o,11 7qha09 4ldqpds d4hvj5 4ldqpds mm5yp 561yjk pmetez 4ldqpds xddvwv 4ldqpds 144fmup 4ldqpds 1fkwbm7 4ldqpds 2iltpr 6m5dz4 31e5v3 6m5dz4 3k6i0f 6m5dz4 42yu5r 6m5dz4 4lr6b3 6m5dz4 54jigf 6m5dz4 5nbulr 6m5dz4 6646r3 6m5dz4 @1e,i @g,g 3 1 7lx 2og8 o21n0h 4ldqpds 113q2pt 4ldqpds 1e5eif5 4ldqpds 1r72y4h 4ldqpds 248rdtt 4ldqpds 2haftj5 4ldqpds 1ep2cql 2aovcow 1l7wkl9 2aovcow 1rqqsfx 2aovcow 6p5kbh 89oqgw 103f1ox 15cfocg tq1hfn x2qxvk 12s8389 15cfocg 28ox51x 2aovcow @1e,i @g,g 3 1 2sdk4p 15cfocg 41nlrl x2qxvk 6nlai9 x2qxvk mwluz1 2aovcow tfg2tp 2aovcow zyaaod 2aovcow 16h4ij1 2aovcow 1c85z7t 2aovcow 1ir072h 2aovcow 1p9uex5 2aovcow 1sy8q6v 2aovcow 3xbqvkj 4ldqpds 4207esb 4ldqpds 12ch1y7 15cfocg 4gp0yot @96,11 568urx 2aovcow 9aev9f 2aovcow hbnll 2l0z9s 2lje6l ac3x34 3ew65x ac3x34 1v64y0b 4ldqpds 287tdpn 4ldqpds 2jqok71 4ldqpds 2wsczwd 4ldqpds 39u1flp 4ldqpds 3i561cn 4ldqpds 3unsltn 4ldqpds 1zwm7ht 2aovcow 480ii21 4ldqpds 1021e1 117lb4 @1e,i @g,g 3 1 4xexur 2aovcow hke6ql 4ldqpds stkidf 4ldqpds 12hzlej 4ldqpds 1fjo13v 4ldqpds vk8vyz 2aovcow 12333tn 2aovcow lzviz9 15cfocg p9amwl 15cfocg sipqtx 15cfocg oof9c3 x2qxvk racy2r x2qxvk ziohsr 15cfocg 4705ja9 4ldqpds 4fydj3z @cu,11 2fsgi9 15cfocg 4c6fwp 15cfocg 3jt1or ko7u68 ixjcmj 2aovcow pd0v8h 2aovcow cf667b x2qxvk f13uxz x2qxvk 2f3gdn7 4ldqpds 2s54tcj 4ldqpds 356t91v 4ldqpds 1pef1wf 2aovcow 1vx99r3 2aovcow 3xmjwyj 4ldqpds 46r2767 4ldqpds 4fvtga7 @eo,11 98i04p 4ldqpds 42kikp 15cfocg 6l4fo9 15cfocg heya83 2aovcow n82v7z 2aovcow sg6cj7 2aovcow yz0kdv 2aovcow gi9f0p x2qxvk j473rd x2qxvk lq4si1 x2qxvk 3bt4ql7 4ldqpds 3out6aj 4ldqpds 3vdiau1 4ldqpds 45iqbh7 4ldqpds 7z7c73 89oqgw @1e,i @g,g 3 1 1pxc5r x2qxvk 7j447h 2aovcow c2w1xb 2aovcow ea7qv 22f6m8 l44q8v 2aovcow 1fscycf 4ldqpds 1su1e1r 4ldqpds 25vptr3 4ldqpds 2ixe9gf 4ldqpds 2vz2p5r 4ldqpds nd0v59 x2qxvk pyyjvx x2qxvk 3ffnrt 44ud8g 16q61v 1bmoe8 4f9liz7 @ic,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block028

namespace DiskCovering.N24.B16.PhaseFrames.Block029
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 3 1 809xvb 4ldqpds 6z3kpz 2aovcow m6zyvl 4ldqpds t039dr 4ldqpds j9l1q5 2aovcow bsv20p 15cfocg f2a5y1 15cfocg ibp9vd 15cfocg ll4dsp 15cfocg oujhq1 15cfocg s3ylnd 15cfocg vddpkp 15cfocg 1uwtc4l 2aovcow 1u0kvj 22f6m8 4yokuh 561yjk 0 1 @2,w 3 1 ydcun ko7u68 d6kl1h 4ldqpds 44ylax x2qxvk qs8plj 4ldqpds zd3gyh 4ldqpds 4awrm9 gjdgxs rwdlyh 2aovcow 6ufbmt gjdgxs 85e605 gjdgxs 9gd0dh gjdgxs arbuqt gjdgxs c2ap45 gjdgxs 3n30t7x 4ldqpds 404p8x9 4ldqpds 4d6doml 4ldqpds @1e,i @g,g 3 1 17uhif x2qxvk 2nu44x 15cfocg 8i08xj 2aovcow g2ts3 3b2ozk 26qj1 bwo3k 5hl7x ntc74 7d819 ntc74 98uul ntc74 b4hnx ntc74 d04h9 ntc74 evral ntc74 gre3x ntc74 in0x9 ntc74 kinql ntc74 meajx ntc74 @1e,i @g,g 3 1 7lx 2og8 nu2myz 4ldqpds 10vr2ob 4ldqpds 1dxfidn 4ldqpds 1qz3y2z 4ldqpds 240sdsb 4ldqpds 2h2gthn 4ldqpds kaq4l7 x2qxvk mwntbv x2qxvk pili2j x2qxvk 1v4mson 2aovcow 91lbll ac3x34 ew690p gjdgxs jf6pjz ko7u68 4hhmzyt @3o,11 2o1cnh 15cfocg 4cniv 117lb4 7abx7 117lb4 8xuzk1 x2qxvk bjsoap x2qxvk e5qd1d x2qxvk gro1s1 x2qxvk jdlqip x2qxvk lzjf9d x2qxvk olh401 x2qxvk 3nd4gcp 4ldqpds 3z0vxr5 4ldqpds 21tp2d1 2aovcow 25ac6v5 2aovcow 28lci87 2aovcow @1e,i @g,g 3 1 4uitwv 2aovcow hfza3n 4ldqpds t6jixl 4ldqpds zvh71 44ud8g 1bm6sd 44ud8g 1ncwdp 44ud8g 1z3lz1 44ud8g 2aubkd 44ud8g 2ml15p 44ud8g 2ybqr1 44ud8g w2sqmd 15cfocg 3xc8znd 4ldqpds 7bkudh 89oqgw 9ma3d5 ac3x34 148xi7n 15cfocg @1e,i @g,g 3 1 916kc3 4ldqpds g6jizt 4ldqpds qvy2rr 4ldqpds i6yj13 2aovcow opsqvr 2aovcow 1q3xt5z 4ldqpds 235m8vb 4ldqpds 2g7aokn 4ldqpds 2t8z49z 4ldqpds 36anjzb 4ldqpds 3hqpxrn 4ldqpds 3usedgz 4ldqpds efylf9 gjdgxs 48o9itf 4ldqpds 1454u6n @1u,11 8wbzw3 4ldqpds 7ync7j 2aovcow 7fir1 1aihmw zoqeq9 4ldqpds 1cqeufl 4ldqpds 1p79olz 4ldqpds 228y4bb 4ldqpds 2famk0n 4ldqpds 2scazpz 4ldqpds 35dzffb 4ldqpds 3h6yy7x 4ldqpds 3u8ndx9 4ldqpds 200gxa3 2aovcow 48fxqmv 4ldqpds k288i3 ko7u68 @1e,i @g,g 3 1 47tiq3 2aovcow f01k7n 4ldqpds 65tdc7 15cfocg 6lrskb x2qxvk b8fpfr 15cfocg 1keu58p 4ldqpds 1xgiky1 4ldqpds 2ai70nd 4ldqpds 2njvgcp 4ldqpds 30ljw21 4ldqpds 3dn8brd 4ldqpds 3qowrgp 4ldqpds 1yofr6l 2aovcow dl40l evu4g 280ggpj @7c,11 87knjz 4ldqpds 78fctp 2aovcow qccmp 561yjk uzxtc3 4ldqpds 232r09 89oqgw 1ft6947 4ldqpds 1suuotj 4ldqpds 25wj4iv 4ldqpds 2iy7k87 4ldqpds 2vzvzxj 4ldqpds 391kfmv 4ldqpds 3m38vc7 4ldqpds 3tmrs9v 4ldqpds 44ticuj 4ldqpds 4fdnjvt @eo,11 1zmev 1bmoe8 caubaf 4ldqpds k5f3h9 4ldqpds 2p4q5v gjdgxs qr87v 3b2ozk 1bdnnj3 4ldqpds 1ofc38f 4ldqpds 21h0ixr 4ldqpds 2eioyn3 4ldqpds 2rkdecf 4ldqpds 34m1u1r 4ldqpds 3hnq9r3 4ldqpds guwb7b ko7u68 10yufxl 15cfocg 27j7yf3 @b0,11 bd8qp ac3x34 9bhtpb 4ldqpds 1l8hfb gjdgxs m050p5 4ldqpds vyrvqp 4ldqpds 170v5nf 4ldqpds 1k2jlcr 4ldqpds 1x48123 4ldqpds 2a5wgrf 4ldqpds 2n7kwgr 4ldqpds 3099c63 4ldqpds 3daxrvf 4ldqpds 3ozq71z 4ldqpds 421emrb 4ldqpds 4ep2qwx @ic,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block029

namespace DiskCovering.N24.B16.PhaseFrames.Block030
open PhaseFrameBindings CompactData
def data : Payload := ⟨729, "c 3 1 2t32ux 4ldqpds 1g4pnd 15cfocg b0qjg1 4ldqpds 1n2dk5 gjdgxs 59o5hd x2qxvk je0s17 2aovcow pwuzvv 2aovcow wfp7qj 2aovcow 12yjfl7 2aovcow 19hdnfv 2aovcow 1g07vaj 2aovcow 1mj2357 2aovcow 1t1wazv 2aovcow 1zkqiuj 2aovcow 263kqp7 2aovcow 0 1 @2,w 3 1 cjw861 4ldqpds mxl50z 4ldqpds zz9kqb 4ldqpds 1d0y0fn 4ldqpds 1q2mg4z 4ldqpds 234avub 4ldqpds 2g5zbjn 4ldqpds 2t7nr8z 4ldqpds 369c6yb 4ldqpds 3jb0mnn 4ldqpds 6t9pst 89oqgw 43i5gbv 4ldqpds 23xafx7 2aovcow 4dp80jz 4ldqpds 4iffrql 4ldqpds @1e,i @g,g 3 1 agybvh 4ldqpds 9hxsy7 2aovcow g0s0sv 2aovcow 8w449l x2qxvk bi1t09 x2qxvk e3zhqx x2qxvk gpx6hl x2qxvk jbuv89 x2qxvk lxsjyx x2qxvk ojq8pl x2qxvk 3o48j45 4ldqpds 2vsbex 3b2ozk 117ht81 15cfocg 25rd3bd 2aovcow 4hjtulv @1u,11 2f7wq1 15cfocg hfp6a1 4ldqpds t66n4l 4ldqpds 9yoj9r 15cfocg d83n73 15cfocg ghir4f 15cfocg jqxv1r 15cfocg n0cyz3 15cfocg q9s2wf 15cfocg tj76tr 15cfocg 3kbzaqd 4ldqpds 8u370x ac3x34 42gsq1z 4ldqpds 49xfpu5 4ldqpds 4h033ql @3o,11 8wvknf 4ldqpds 7zr65r 2aovcow qmkp9v 4ldqpds 785hg5 x2qxvk 9u366t x2qxvk 1q3g7av 4ldqpds 2354n07 4ldqpds 2g6t2pj 4ldqpds 2t8hiev 4ldqpds 36a5y47 4ldqpds p88k0h x2qxvk ru68r5 x2qxvk 40up19z 4ldqpds 2e20f9 2l0z9s 28ca9tn @7c,11 vltpf gjdgxs 3xki3p 15cfocg 6jez39 15cfocg zf1c0n 4ldqpds 1cgprpz 4ldqpds uknppj 2aovcow 113hxk7 2aovcow 17mc5ev 2aovcow 1e56d9j 2aovcow 1ko0l47 2aovcow 3hk260t 4ldqpds 3ulqlq5 4ldqpds 40esypn 4ldqpds 126lfud 15cfocg g25jst gjdgxs @1e,i @g,g 3 1 8t35l 561yjk 71czkb 2aovcow 5v6vjb 15cfocg fx6dex 2aovcow b1803t 15cfocg s9di45 2aovcow ys7pyt 2aovcow 15b1xth 2aovcow 1btw5o5 2aovcow 1icqdit 2aovcow 1ovkldh 2aovcow 1veet85 2aovcow sdgv0j x2qxvk 47jjlyn 4ldqpds 282shu9 @b0,11 2zyaid 2aovcow 5k88yb 2aovcow 2rmh5 ntc74 qvfap9 4ldqpds 7titvt x2qxvk afgimh x2qxvk d1e7d5 x2qxvk fnbw3t x2qxvk i99kuh x2qxvk kv79l5 x2qxvk nh4ybt x2qxvk q32n2h x2qxvk 1xu6bzf 2aovcow 475ui3j 4ldqpds biexz bwo3k @1e,i @g,g 3 1 422pef 4ldqpds 20h8bb 15cfocg ewx9pn 4ldqpds b0e5s3 2aovcow ymfu17 4ldqpds 1bo49qj 4ldqpds 1opspfv 4ldqpds 21rh557 4ldqpds 2et5kuj 4ldqpds 2ruu0jv 4ldqpds 34wig97 4ldqpds 3hy6vyj 4ldqpds 3tyr2vf 4ldqpds 470fikr 4ldqpds 27vocir @eo,11 hjd3 6m5dz4 2n2w2l 4ldqpds 245q95 15cfocg 4aaks5 15cfocg 7jpoph 15cfocg at4smt 15cfocg e2jwk5 15cfocg hbz0hh 15cfocg kle4et 15cfocg nut8c5 15cfocg r48c9h 15cfocg udng6t 15cfocg xn2k45 15cfocg 10who1h 15cfocg 4z4235 561yjk @1e,i @g,g 3 0 3 1 625hqn 2aovcow m5fi0x 4ldqpds z73xq9 4ldqpds 1c8sdfl 4ldqpds 1pagt4x 4ldqpds 22c58u9 4ldqpds 2fdtojl 4ldqpds 2sfi48x 4ldqpds 35h6jy9 4ldqpds 3iiuznl 4ldqpds 1xe2o5z 2aovcow 23kbabr 2aovcow 4bnvri3 4ldqpds 81fxvj 89oqgw 29u733p @ie,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block030

namespace DiskCovering.N24.B16.PhaseFrames.Block031
open PhaseFrameBindings CompactData
def data : Payload := ⟨473, "c 3 1 9yz0tf 4ldqpds 1t7cd9 gjdgxs fheu7v 2aovcow ax6kiz 15cfocg e6logb 15cfocg hg0sdn 15cfocg kpfwaz 15cfocg nyv08b 15cfocg r8a45n 15cfocg uhp82z 15cfocg 6qdivn 89oqgw 7duy2b 89oqgw uifz8v x2qxvk 2794d5h 2aovcow 14oi2l3 15cfocg 0 1 @2,w 3 1 8doh9v 4ldqpds fjb34z 4ldqpds yfbx 5tb7d jp1exz 2aovcow q7vmsn 2aovcow wqpunb 2aovcow 139k2hz 2aovcow 19seacn 2aovcow 1gb8i7b 2aovcow 1mu2q1z 2aovcow 1tcwxwn 2aovcow 1zvr5rb 2aovcow 46q98oz 4ldqpds 3ye8yn 44ud8g 297d5rz 2aovcow @1e,i @g,g 3 1 44y8a3 2aovcow 7oom1v 2aovcow dhhr9v 2aovcow 135ifz9 4ldqpds 1g76vol 4ldqpds 1t8vbdx 4ldqpds 26ajr39 4ldqpds 2jc86sl 4ldqpds 2wdwmhx 4ldqpds 39fl279 4ldqpds 3mh9hwl 4ldqpds 3zixxlx 4ldqpds 46n4cwx 4ldqpds ftmwmb gjdgxs 4iedkqh 4ldqpds @1e,i @g,g 3 1 35t5yh 2aovcow caqkgz 4ldqpds 4jdt4p x2qxvk 1qd2sl 89oqgw 2duhz9 89oqgw 31bx5x 89oqgw 3otccl 89oqgw 4carj9 89oqgw 4zs6px 89oqgw 5n9lwl 89oqgw 6ar139 89oqgw 6y8g9x 89oqgw imnmar ko7u68 4ekbblf 4ldqpds 294gcvh @3o,11 vyg6h x2qxvk 4nussv 2aovcow 3pbump x2qxvk xwkyn 561yjk 1ckyyb 561yjk 1r9cxz 561yjk 25xqxn 561yjk 2km4xb 561yjk 2zaiwz 561yjk 3dywwn 561yjk 3snawb 561yjk 47bovz 561yjk 5wex4j 6m5dz4 4ezsuk7 4ldqpds 4i5vdm9 @3o,11 1 5yc1s 3dvld ac3x34 1krngj ko7u68 37h7f7 ko7u68 4u6rdv ko7u68 6gwbcj ko7u68 83lvb7 ko7u68 9qbf9v ko7u68 bd0z8j ko7u68 czqj77 ko7u68 emg35v ko7u68 g95n4j ko7u68 hvv737 ko7u68 jikr1v ko7u68 4in4vy9 @5i,10 0 @2,4 4 @2,4 1 7lx 2og8 7lx 1c84 mtr 2og8 o045nr 2aovcow 1kmkp0b 4ldqpds 1o4ansd 4ldqpds 6aq405 gjdgxs 1wca8kb 4ldqpds 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 @1o,i @g,g"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block031

namespace DiskCovering.N24.B16.PhaseFrames.Block032
open PhaseFrameBindings CompactData
def data : Payload := ⟨473, "c 4 1 7lx 2og8 7lx 1c84 mtr 2og8 zigxt 3b2ozk 3owbsl ac3x34 vnd6ol 2aovcow xqtaer 2aovcow 1zrzl5h 4ldqpds 1285eaj 2aovcow 2fx7ep5 4ldqpds boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,8 1g26cgv 4ldqpds 1rsomn7 4ldqpds 1x20q2j 4ldqpds ew31ul x2qxvk ffs1sf x2qxvk 28ub9av 4ldqpds mln2tt 15cfocg @1u,19 0 @2,5 1 7lx 2og8 pzk9tb 4ldqpds 4mvod3 ko7u68 16un427 4ldqpds 1cb7plh @2,5 4g4 c21 176t 2og8 ped 1c84 @3u,1c or7s8x 4ldqpds 111snap 4ldqpds mdnowx 2aovcow 1hweirx 4ldqpds 5tds0h gjdgxs 1shtue7 4ldqpds ecyudf x2qxvk 9ne3st ko7u68 2hauu0n @5o,1d 10tg2t 6m5dz4 1jls85 6m5dz4 bpbvlt 15cfocg 1kfikut 4ldqpds uh52x9 2aovcow gxk1sn 15cfocg 11b3fxr 2aovcow 18r1ab 2l0z9s 2in9r5z @7i,1h 1dj3yvh 4ldqpds 1owln41 4ldqpds 8akctn ko7u68 2ywvih 6m5dz4 jzndzn 15cfocg 1619zbp 2aovcow 2ll2ky1 4ldqpds 1ejeftl 2aovcow 1l0pggx 2aovcow @9c,1c 7lx o42 7lx jag 25j1q4b 4ldqpds m86ee3 15cfocg m86ee3 15cfocg 18t4d9p 2aovcow 2nyf987 4ldqpds 2tjxz1j 4ldqpds @9c,1a"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block032

namespace DiskCovering.N24.B16.PhaseFrames.Block033
open PhaseFrameBindings CompactData
def data : Payload := ⟨665, "c 4 1 7lx 2og8 lp5pmb 4ldqpds 3xb9p5 ko7u68 akwn1 1aihmw 19m4bcd 4ldqpds 1d3ci07 4ldqpds 1ibk2az 4ldqpds d2pnlr x2qxvk 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w @1u,4 c8dbxl 2aovcow 3nv5dl gjdgxs 18c0d8z 4ldqpds qstpmn 2aovcow 2wd7bv 89oqgw 1sp03op 4ldqpds 77x85t gjdgxs 12ss067 2aovcow hxatxp x2qxvk @1u,1c p6fvex 4ldqpds 2diwhj ac3x34 cyx7l 1aihmw rvh0on 2aovcow 1obeuwl 4ldqpds 47g9sd ac3x34 22fgv9b 4ldqpds 9xiyyf ko7u68 2innq1x 4ldqpds @3o,1c 7lx 1c84 mtr 2og8 1dfjgiz 4ldqpds 7liamj ko7u68 gjxm1d 15cfocg etyd5x x2qxvk 280zr69 4ldqpds 2c71chv 4ldqpds 2lrzlot 4ldqpds cnsu23 ko7u68 367r0qr 4ldqpds @1u,1c 7lx o42 7lx jag 2295re5 4ldqpds 16ohpov 2aovcow 18c67nl 2aovcow mxg8ux 15cfocg 1dxb8wv 2aovcow 1h0f3hn 2aovcow 1mf2ha1 2aovcow @7c,15 0 4 0 4 1 6ceel5 2aovcow ezust 3b2ozk 62m9x1 x2qxvk 10nv9dz 4ldqpds 1910da9 4ldqpds ohzyen 2aovcow 1jpakq7 4ldqpds 1ubcbyn 4ldqpds @9a,1g bjfwov 2aovcow yltfof 4ldqpds 169k3tl 4ldqpds aeshe3 x2qxvk 1kyl22x 4ldqpds 1tavv1f 4ldqpds 10y7max 2aovcow 27ial4t 4ldqpds 2jjyu6v 4ldqpds 41lnzt 6m5dz4 4ke055 6m5dz4 1rl9uft 2aovcow 1y442ah 2aovcow 24mya55 2aovcow @1e,i @g,g @cy,4 n8f4sn 4ldqpds hgc2nn 2aovcow lbtn8b 2aovcow ai5agr x2qxvk sq7x1d 2aovcow 7eidh ilsnk 22c6jtd 4ldqpds 13y8pqf 2aovcow 4lby9d 89oqgw 41vntt 6m5dz4 4knzz5 6m5dz4 3j7vtn5 4ldqpds 3w9k9ch 4ldqpds 49b8p1t 4ldqpds @1e,i @g,g @es,4 1m6ne3 ac3x34 2fjfdf ac3x34 1c87hj5 4ldqpds 1nbdigf 4ldqpds wd01sd 2aovcow 2160k4p 4ldqpds 14c3pnt 2aovcow h45219 x2qxvk c0if0r ko7u68 57d7it 89oqgw 5uumph 89oqgw 1rwgmz5 2aovcow 1yfautt 2aovcow 24y52oh @3o,13 @9a,8 3lymsz 89oqgw 14zft9l 2aovcow 18ceeu9 2aovcow 2l5cvm9 4ldqpds 1fcfk5x 2aovcow 31mwipv 4ldqpds 3cvhwxv 4ldqpds 3l0bpsl 4ldqpds 3y205hx 4ldqpds 4b3ol79 @3o,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block033

namespace DiskCovering.N24.B16.PhaseFrames.Block034
open PhaseFrameBindings CompactData
def data : Payload := ⟨665, "c 4 0 4 1 o8cz3 ac3x34 3exrg9 x2qxvk at4rd 22f6m8 e3wys1 2aovcow 6vpfvz x2qxvk ie7s97 2aovcow ryz 2og8 4g4 c21 176t 2og8 ped 1c84 boj jag gi5 o42 21mh 2og8 14m7 1c84 2gub 2og8 0 1 @2,w 4 1 b6ugtl 4ldqpds 4omng9 15cfocg s41nd7 4ldqpds hb2eob 2aovcow 8q69v3 x2qxvk o6jhmj 2aovcow eamdmb 15cfocg 1w4f7t5 4ldqpds 11onp1h 2aovcow 187hww5 2aovcow 2iq0rp 44ud8g 2ugqd1 44ud8g 367fyd 44ud8g 3hy5jp 44ud8g 3tov51 44ud8g @1e,i @g,g 4 1 7lx 2og8 b21jdh 2aovcow gkw39b 2aovcow 53b9jb ko7u68 1epoe7d 4ldqpds 28gqup 6m5dz4 8450s3 ko7u68 11b3nfj 2aovcow 831t8n gjdgxs ng6wzb 15cfocg 2vuvm2f 4ldqpds 38wk1rr 4ldqpds 1sdtcpl 2aovcow 1ywnkk9 2aovcow 25fhsex 2aovcow @1e,i @g,g @1u,4 bjq2zd 2aovcow 4e2q49 ko7u68 lny2lx 2aovcow qxiy3x 2aovcow tmgvlr 2aovcow 1wcsms5 4ldqpds fiukft x2qxvk 15rkorf 2aovcow 9kritf gjdgxs 23nwkh 3b2ozk 2d22n5 3b2ozk 384olx 44ud8g 3jve79 44ud8g 3vm3sl @3o,13 64ipd3 15cfocg 9dxtaf 15cfocg 9c1y8r x2qxvk ehu81x 15cfocg 1rnlh5t 4ldqpds 20tgsxf 4ldqpds 29hehv7 4ldqpds 2ez96nx 4ldqpds 2qb52w3 4ldqpds lc9xjr x2qxvk ny7maf x2qxvk pvselt x2qxvk shq3ch x2qxvk v3ns35 x2qxvk @1e,i @g,g @5i,4 7lx 1c84 mtr 2og8 6ee9ip ko7u68 813thd ko7u68 e7rsrf x2qxvk 295tvkx 4ldqpds malkmx 15cfocg 1b3m22x 2aovcow 2wdh8lt 4ldqpds ve55b 1aihmw 1pgypin 2aovcow 1t74021 2aovcow 1zpy7wp 2aovcow 268sfrd @5i,10 0 4 1 slehn gjdgxs 3sp0f 1aihmw u27cx 6m5dz4 d3c0tf 2aovcow 8kehqv 15cfocg jd5sbb 2aovcow 4x6e4f gjdgxs 6858hr gjdgxs @b2,1e a6zdi9 4ldqpds 9pzuz 2l0z9s qftfi5 4ldqpds wzdi09 4ldqpds 169i1o7 4ldqpds 1w7v7x 6m5dz4 eax6pt 15cfocg 1xa5jwj 4ldqpds 2557v25 4ldqpds 2i6warh 4ldqpds 2uswwfp 4ldqpds 37ulc51 4ldqpds 3kw9rud 4ldqpds 3xxy7jp 4ldqpds 4azmn91 4ldqpds @1e,i @g,g 4 1 c4as1v 4ldqpds ab693f 2aovcow fpk3fp 2aovcow 131yhgr 4ldqpds 330q4z ac3x34 1ivo5hp 4ldqpds 1stbr1l 4ldqpds 23ovrxd 4ldqpds 15avnfh 2aovcow 1btpva5 2aovcow l8ge5x x2qxvk nue2wl x2qxvk 3lzxlw3 4ldqpds 3z1m1lf 4ldqpds 4c3ahar @1u,11 7lx 2og8 mrbxv5 4ldqpds yxzmqn 4ldqpds 135clv 44ud8g uqcr7 2l0z9s c3irpl x2qxvk 8t3sip ko7u68 19bmfx 2l0z9s 8opjun gjdgxs 2rcpg05 4ldqpds 30i8y6t 4ldqpds 3djxdw5 4ldqpds 1tctjh5 2aovcow 1zvnrbt 2aovcow 26ehz6h @cw,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block034

namespace DiskCovering.N24.B16.PhaseFrames.Block035
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 4 1 7lx 2og8 nb7j1l 4ldqpds 103jejn 4ldqpds 191wpj5 4ldqpds 1kk3byr 4ldqpds v9soez 2aovcow 2wgo1x 6m5dz4 gh6mgv x2qxvk m49udz 15cfocg 2sis1nx 4ldqpds ax8t93 gjdgxs c87nmf gjdgxs q6igr5 x2qxvk ssg5ht x2qxvk vedu8h x2qxvk 0 1 @2,w @1u,4 7lx 1c84 mtr 2og8 1l1jjp 561yjk 1zpxjd 561yjk 3izcwh 89oqgw 28taigz 4ldqpds 2hfhijt 4ldqpds nof81z 15cfocg 2x65k8p 4ldqpds e2fwut ko7u68 1pxwliv 2aovcow 1ti8zlh 2aovcow 20137g5 2aovcow 26jxfat 2aovcow @1e,i @g,g @1u,8 7lx o42 7lx jag mtr 1c84 1h9f 2og8 2udc0h9 4ldqpds 2mdd0v 44ud8g 33fscdd 4ldqpds 37nag77 4ldqpds 3f6nbnr 4ldqpds 3jy0e29 4ldqpds 3wzotrl 4ldqpds 4a1d9gx 4ldqpds @1e,i @g,g 4 1 1dsx3z x2qxvk 1i84sn ko7u68 3ulsff x2qxvk cbwkxz 2aovcow 1bq03x 6m5dz4 4s8dhx ko7u68 1eqpxnl 4ldqpds 1rsedcx 4ldqpds 9bs1wb ko7u68 ayhluz ko7u68 cl75tn ko7u68 e7wpsb ko7u68 fum9qz ko7u68 hhbtpn ko7u68 j41dob ko7u68 @1e,i @g,g 4 1 15kep9 ko7u68 fvfyfx 4ldqpds ori7z5 4ldqpds var799 4ldqpds tc7av 3b2ozk 4mgmgv gjdgxs 1lak6a1 4ldqpds 1yc8lzd 4ldqpds 270ogez 4ldqpds 2k2cw4b 4ldqpds l0folp x2qxvk nmddcd x2qxvk g90ltb ko7u68 hvq5rz ko7u68 jifpqn @1u,11 b3lgoj 4ldqpds 3tlby3 x2qxvk etrjjv 2aovcow 7grwq3 x2qxvk 1bvsgrh 4ldqpds 1htrgyf 4ldqpds 10fjor 2l0z9s 24w4eot 4ldqpds 168ob81 2aovcow 1crij2p 2aovcow 6rso8j ac3x34 7l5g7v ac3x34 3n2wf5x 4ldqpds 404kuv9 4ldqpds 4d69akl @5i,11 6b5k7d 2aovcow lv01i5 4ldqpds 8hladf 15cfocg 49r213 gjdgxs dkrdw3 15cfocg 1omulmt 4ldqpds 1zll0pj 4ldqpds 15cak3x 2aovcow 2hewl1t 4ldqpds 1lhtoj 2l0z9s 1jn4h61 2aovcow 1q5yp0p 2aovcow 3o40mw9 4ldqpds 415p2ll 4ldqpds fthy9t gjdgxs @1e,i @g,g 4 1 csl0th 4ldqpds b3c5mb 2aovcow h8hotn 2aovcow 17cwzyf 4ldqpds 1j30ik5 4ldqpds uq3biv 2aovcow i3l11f 15cfocg af94df ko7u68 2i1rf3n 4ldqpds 1fch4w7 2aovcow 33m9w3h 4ldqpds 3gnybst 4ldqpds gjfpcj ko7u68 i659b7 ko7u68 13jvgot 15cfocg @1e,i @g,g @eo,4 p5g3u3 4ldqpds 1274jjf 4ldqpds 1d919ml 4ldqpds 1qappbx 4ldqpds duzzg7 x2qxvk 50lnnv ac3x34 b9way1 ko7u68 2o4qgl3 4ldqpds dev2a7 ko7u68 edqe5t ko7u68 cnwnyp gjdgxs qonbjz x2qxvk 41i43wb 4ldqpds 26xkdot @cu,1b 12tuohv 2aovcow 19cowcj 2aovcow ousean 15cfocg ktx4n7 x2qxvk mofni1 x2qxvk twftnb 15cfocg 3l84ekd 4ldqpds 1vay641 2aovcow i44aoh ko7u68 4dbayg9 @cu,11 5wtmff 4ldqpds 1bif43 ko7u68 hfz9eb 4ldqpds bf78u7 2aovcow vn9wht 4ldqpds iyhiwh 2aovcow phbqr5 2aovcow w05ylt 2aovcow 24mpvs5 4ldqpds 2hoebhh 4ldqpds 2uq2r6t 4ldqpds 37rr6w5 4ldqpds 3ktfmlh 4ldqpds 3xv42at 4ldqpds 4awsi05 @eo,11 tnx7t gjdgxs 3letdt 15cfocg kmv7r 44ud8g tepvun 4ldqpds 7svm0z x2qxvk 192mksl 4ldqpds 1m4b0hx 4ldqpds 1z5zg79 4ldqpds 14i13pt 2aovcow 1b0vbkh 2aovcow 1hjpjf5 2aovcow 1o2jr9t 2aovcow q6hyw9 x2qxvk ssfnmx x2qxvk vedcdl @k6,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block035

namespace DiskCovering.N24.B16.PhaseFrames.Block036
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 4 1 i8n7n 89oqgw 4etmqv 15cfocg k2ekv 3b2ozk 3jwyfp gjdgxs 1a9r32l 4ldqpds 1god8tp 4ldqpds 1t1ciq9 4ldqpds 2630yfl 4ldqpds 177doyz 2aovcow 1dq7wtn 2aovcow 32fiabx 4ldqpds 3fh6q19 4ldqpds qeu5a3 x2qxvk t0ru0r x2qxvk vmpirf x2qxvk 0 1 @2,w 4 1 bw7dfd 4ldqpds 45ttyv x2qxvk wtj1ul 4ldqpds kv9qkd 2aovcow 1hoi42x 4ldqpds 1ofx25x 4ldqpds 3m2sj9 89oqgw 2cckzph 4ldqpds 2jlwl97 4ldqpds 2wnl0yj 4ldqpds 35vsv8p 4ldqpds 3ixhay1 4ldqpds 3q90s0r 4ldqpds 4kr3j3 561yjk jt65xj ko7u68 @1e,i @g,g 4 1 68q0wz 2aovcow lxkfn1 4ldqpds 8nznwp 15cfocg b0yasf 15cfocg bbc6df x2qxvk vqqkrn 2aovcow 30bktl 6m5dz4 17hbl7h 2aovcow iscpwj x2qxvk 1ha9fvp 2aovcow 77f1xb ac3x34 1ryudnj 2aovcow 1vgngx1 2aovcow 42ozf6n 4ldqpds 278986r 2aovcow @1e,i @g,g 4 1 6bypvb 2aovcow 5n821d 15cfocg 8wn5yp 15cfocg 989bef x2qxvk bu7053 x2qxvk 46ldg1 ac3x34 36usdv 6m5dz4 2k62qwn 4ldqpds juszil x2qxvk 33g4sy3 4ldqpds 3bn4psj 4ldqpds 3ndmzhv 4ldqpds 3tleqt7 4ldqpds 10zve0f 15cfocg 27dbain @1u,11 7lx 2og8 7lx 1c84 mtr 2og8 7lx o42 7lx jag 11jwb6h 2aovcow 182qj15 2aovcow 2rdvudh 4ldqpds 1gqaj9r 2aovcow szg9m1 15cfocg 3ev8f35 4ldqpds 3p1hxcx 4ldqpds 3ugboql 4ldqpds tl3fov x2qxvk fuhka1 gjdgxs @1e,i @g,g 4 1 493rk3 4ldqpds 83ey7v 4ldqpds 1g3jox gjdgxs jxj5mb 4ldqpds trvw0n 4ldqpds 12zxit3 4ldqpds 1g1lyif 4ldqpds 1t3ae7r 4ldqpds 264ytx3 4ldqpds 2j6n9mf 4ldqpds 2w8bpbr 4ldqpds 39a0513 4ldqpds q16egt x2qxvk sn437h x2qxvk v91ry5 @96,11 7579sx 4ldqpds cqlgyd 4ldqpds 58efmp 15cfocg rfckwf 4ldqpds 3qx9yl gjdgxs 9042v1 x2qxvk bm1rlp x2qxvk e7zgcd x2qxvk aei97v ko7u68 c17t6j ko7u68 dnxd57 ko7u68 famx3v ko7u68 3nya6s3 4ldqpds 40zymhf 4ldqpds 4e1n26r 4ldqpds @1e,i @g,g 4 1 95tl1v 4ldqpds t3j2v 89oqgw 6igrmh 15cfocg xpo47d 4ldqpds 18rtgfn 4ldqpds 1g7nap1 4ldqpds 1t9bqed 4ldqpds 26b063p 4ldqpds 2g7ul9r 4ldqpds 2t9j0z3 4ldqpds 34s6zkf 4ldqpds 3htvf9r 4ldqpds 3pvwkrd 4ldqpds klnn7 n98tg 4elcb87 @1u,11 9zuw37 4ldqpds hu9jaj 4ldqpds t3uval 4ldqpds 121b9p9 4ldqpds 1enubt9 4ldqpds 1ncsuvj 4ldqpds 20ehakv 4ldqpds 2dg5qa7 4ldqpds j216cr x2qxvk lnyv3f x2qxvk 3aaj7y1 4ldqpds 3nc7nnd 4ldqpds yi4x49 15cfocg 44hxoqb 4ldqpds 4f1oubl @3o,11 5onwm3 2aovcow kdba5j 4ldqpds 45hldd ko7u68 265n2n 89oqgw 2tn29b 89oqgw 1t7d5u1 4ldqpds 2691ljd 4ldqpds 2jaq18p 4ldqpds 68eywf ac3x34 71rqvr ac3x34 3ddh63l 4ldqpds 1uni7dj 2aovcow 3vbfrat 4ldqpds 1v2bz7 22f6m8 27k7x3z @cu,11 bomy2t 4ldqpds kz2gbj 4ldqpds y0qw0v 4ldqpds 1s74zd 6m5dz4 2azh4p 6m5dz4 gmcbnr 15cfocg jvrfl3 15cfocg n56jif 15cfocg 2suii5x 4ldqpds 73mw8j ac3x34 oee0qz x2qxvk dd8run gjdgxs 1xsc6jp 2aovcow ttub27 x2qxvk fww43p @b0,11 7lx 2og8 ci3djb 2aovcow j0xldz 2aovcow pjrt8n 2aovcow w2m13b 2aovcow 10xkg83 2aovcow 17geo2r 2aovcow 1dz8vxf 2aovcow 6oygyt ac3x34 nnda19 x2qxvk 1qqgk45 2aovcow 3rqg1fj 4ldqpds e3fsgx gjdgxs 22uclgz 2aovcow 27l5m7j @gi,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block036

namespace DiskCovering.N24.B16.PhaseFrames.Block037
open PhaseFrameBindings CompactData
def data : Payload := ⟨793, "c 4 1 2ghkiz 4ldqpds 2pgli9 2aovcow 5l6xiz 2aovcow 8bugeh 2aovcow dtlyp9 2aovcow 14ehhwr 4ldqpds 1hg5xm3 4ldqpds 1uhudbf 4ldqpds 27jit0r 4ldqpds 2kl78q3 4ldqpds 2xmvoff 4ldqpds 3aok44r 4ldqpds 3mxtldb 4ldqpds 3zzi12n 4ldqpds 4d16grz 4ldqpds 0 1 @2,w 4 1 csl0d ac3x34 ajku1b 4ldqpds 1513qd ac3x34 cdkcyb 2aovcow znolxd 4ldqpds 19rthyt 4ldqpds 1mthxo5 4ldqpds 1zv6ddh 4ldqpds 2cwut2t 4ldqpds 2pyj8s5 4ldqpds 3307ohh 4ldqpds 3g1w46t 4ldqpds qnwymr x2qxvk t9undf x2qxvk 277xbn9 2aovcow @1e,i @g,g 4 1 1fb98r x2qxvk 3948s1 15cfocg m27tnl 4ldqpds 5xoi07 x2qxvk 15nnrwx 4ldqpds q83qbh 2aovcow wqxy65 2aovcow 139s60t 2aovcow 19smdvh 2aovcow 1gbglq5 2aovcow te13fv 15cfocg wng7d7 15cfocg 3u20nzb 4ldqpds 44ts4vb 4ldqpds 27kakwr @1u,11 920old 4ldqpds 39nmdb x2qxvk dkvn4l 2aovcow 1swyh1 89oqgw 2gednp 89oqgw 1ncirn5 4ldqpds 20e77ch 4ldqpds 2dfvn1t 4ldqpds 1cm1gjv 2aovcow 1j4voej 2aovcow 3ckjpqh 4ldqpds 3pm85ft 4ldqpds 3vy51nj 4ldqpds 22stenz 2aovcow 27ooawp @3o,11 5d46q5 2aovcow 4un2wh 15cfocg 20fkhn ac3x34 2oehsr ac3x34 3hr9s3 ac3x34 45i4cb ac3x34 4yuwbn ac3x34 5s7oaz ac3x34 2um31rb 4ldqpds 37nrhgn 4ldqpds 4z1znx 6m5dz4 r6x7s3 x2qxvk 3xk6x2p 4ldqpds iskz6j ko7u68 4fk1nud @7c,11 aqdlbz 4ldqpds 4upirn 15cfocg w7deqf 4ldqpds lfizlj 2aovcow ryd7g7 2aovcow 8b330j ko7u68 9xsmz7 ko7u68 bki6xv ko7u68 2umkd65 4ldqpds 37o8svh 4ldqpds 3gcq99b 4ldqpds 3rytlvx 4ldqpds hp1iwb ko7u68 236d6p7 2aovcow zwewx 117lb4 @1e,i @g,g 4 1 1a0q79 gjdgxs bonkyf 2aovcow i7hst3 2aovcow oqc0nr 2aovcow v968if 2aovcow 7dhjtd gjdgxs 8oge6p gjdgxs 9zf8k1 gjdgxs 1iaznm5 2aovcow 3cidggl 4ldqpds 1rzh485 2aovcow 3u704pt 4ldqpds 1zkyaj5 2aovcow 11sb9y7 15cfocg 4frhwen @b0,11 1 7fx28 1 7fx28 13iveh 15cfocg fco5k3 4ldqpds secl9f 4ldqpds 15g10yr 4ldqpds 1ihpgo3 4ldqpds 1vjdwdf 4ldqpds 28l2c2r 4ldqpds 2lmqrs3 4ldqpds 2yof7hf 4ldqpds 3bq3n6r 4ldqpds 3ors2w3 4ldqpds 41tgilf 4ldqpds ftugrl gjdgxs @1e,i @g,g 4 1 h5wrd ko7u68 3v9dwz 2aovcow et9ui3 4ldqpds 4anfgj x2qxvk h0hgg7 2aovcow njboav 2aovcow u25w5j 2aovcow 10l0407 2aovcow 173ubuv 2aovcow 1dmojpj 2aovcow 1k5irk7 2aovcow 1qoczev 2aovcow 3qw98ln 4ldqpds 10x6mzh 15cfocg 13mv8xf 15cfocg @1e,i @g,g 4 1 ukcr9 ko7u68 68ydzf 2aovcow uttch 6m5dz4 t0x5mf 4ldqpds km4b9v 2aovcow ajhif7 x2qxvk d5f75v x2qxvk frcvwj x2qxvk idakn7 x2qxvk kz89dv x2qxvk nl5y4j x2qxvk q73mv7 x2qxvk 3ufo6sr 4ldqpds ttbrtv x2qxvk jw9tc7 ko7u68 @1e,i @g,g 4 1 40plyz 2aovcow epvynz 4ldqpds p1rxz5 4ldqpds h0reb5 2aovcow njlm5t 2aovcow gspcr 1aihmw 2k3lu 5tb7d o4wcl 1aihmw dwhx9 n98tg vh3cf 1aihmw ok0qjj x2qxvk r5yfa7 x2qxvk hqj59x ko7u68 46so7an 4ldqpds 13xiqht @3o,11 9vbw6f 4ldqpds hzb4jf 4ldqpds dmiul 22f6m8 14zdak5 4ldqpds 1i11q9h 4ldqpds gmk7id 15cfocg jvzbfp 15cfocg n5efd1 15cfocg 1gc2t9d 2aovcow 1mux141 2aovcow 52budz 6m5dz4 h98bql ko7u68 hx0zux ko7u68 23pk4t1 2aovcow 4fxoay1 @k6,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block037

namespace DiskCovering.N24.B16.PhaseFrames.Block038
open PhaseFrameBindings CompactData
def data : Payload := ⟨537, "c 4 1 a0nkfp 4ldqpds 94lmi9 2aovcow uqqps3 4ldqpds 15me295 4ldqpds 1io2hyh 4ldqpds 1v6ep57 4ldqpds 28834uj 4ldqpds 2l9rkjv 4ldqpds 1gl0soh 2aovcow 1n3v0j5 2aovcow 3iz1wmh 4ldqpds 1x4tdu7 2aovcow sp62e3 x2qxvk 23r0rfj 2aovcow 4fyklhn 4ldqpds 0 1 @2,w 4 1 brj9x7 4ldqpds ast4fh 2aovcow hbnca5 2aovcow 1bot8x5 4ldqpds 1oqhomh 4ldqpds 21s64bt 4ldqpds 2etuk15 4ldqpds 2rvizqh 4ldqpds 32akvmt 4ldqpds 4wr4jz 6m5dz4 wkpolz 15cfocg 3wbvfl9 4ldqpds 20i4gmb 2aovcow 245fwlp 2aovcow 4g7wqnx @1u,10 0 4 1 9 1njchs 1l37i9 4ldqpds 91jw7p 4ldqpds av2ovz 2aovcow hdwwqn 2aovcow nwr4lb 2aovcow uflcfz 2aovcow 10yfkan 2aovcow 17h9s5b 2aovcow 1e03zzz 2aovcow 1kiy7un 2aovcow 1r1sfpb 2aovcow 1xkmnjz 2aovcow 243gven 2aovcow 4fhyfpl @3q,11 4odxh1 4ldqpds 4qd2bx 2aovcow i8no5t 4ldqpds rh0wvf 4ldqpds 14ipckr 4ldqpds 1hkdsa3 4ldqpds 1um27zf 4ldqpds 27nqnor 4ldqpds 2kpf3e3 4ldqpds 2xr3j3f 4ldqpds 3asrysr 4ldqpds 3nugei3 4ldqpds 4e1et5 561yjk 23jpt8d 2aovcow 2hqykn 2l0z9s @1e,i @g,g 4 1 7ku32j 4ldqpds 70nd6j 2aovcow 62whj7 15cfocg 6qsd65 x2qxvk 9cq1wt x2qxvk bynqnh x2qxvk eklfe5 x2qxvk h6j44t x2qxvk jsgsvh x2qxvk meehm5 x2qxvk 3ftd79f 4ldqpds 3sv1myr 4ldqpds 3z1p451 4ldqpds uc6dnr x2qxvk 27zyuob 2aovcow @1e,i @g,g 4 1 8z8spx 4ldqpds gm24rr 4ldqpds 76xfcv 15cfocg 149iwjz 4ldqpds 1hb7c9b 4ldqpds 1ucvryn 4ldqpds 27ek7nz 4ldqpds 2kg8ndb 4ldqpds 2xhx32n 4ldqpds 3ajlirz 4ldqpds 3krnj9d 4ldqpds 3wnnn87 4ldqpds 20zbl95 2aovcow 49d8vdn 4ldqpds i2f4j ilsnk @1e,i @g,g 4 1 9m72sn 4ldqpds 8wozrz 2aovcow ffj7mn 2aovcow jitr3 22f6m8 pe6jr 22f6m8 v9jcf 22f6m8 114w53 22f6m8 1708xr 22f6m8 1cvlqf 22f6m8 1iqyj3 22f6m8 1tkzr1f 2aovcow 1z4lhj1 2aovcow 2xzbsn 3b2ozk 12ir9fr 15cfocg 4guz4tf @b2,11 149ueb gjdgxs 44ul8v x2qxvk 6qs9zj x2qxvk 9cpyq7 x2qxvk bynngv x2qxvk eklc7j x2qxvk h6j0y7 x2qxvk jsgpov x2qxvk meeefj x2qxvk p0c367 x2qxvk 3pcv87d 4ldqpds 3zfp07h 4ldqpds 43xxald 4ldqpds 2573ll5 2aovcow 4h1c4q5 @b2,12 0 4 0"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block038

namespace DiskCovering.N24.B16.PhaseFrames.Block039
open PhaseFrameBindings CompactData
def data : Payload := ⟨471, "b 4 1 5cm6i9 4ldqpds 4x8tf 22f6m8 je9z9 44ud8g xxp24z 4ldqpds 1azdhub 4ldqpds 1o11xjn 4ldqpds 212qd8z 4ldqpds 2e4esyb 4ldqpds 2r638nn 4ldqpds 347rocz 4ldqpds 3h9g42b 4ldqpds 3ub4jrn 4ldqpds 4264bcz 4ldqpds 9oej5b ac3x34 81fa3r 89oqgw 0 1 @2,w 4 1 8ncekt 4ldqpds g4jjxf 4ldqpds sas4k7 4ldqpds 511nu7 ko7u68 6nr7sv ko7u68 8agrrj ko7u68 9x6bq7 ko7u68 bjvvov ko7u68 d6lfnj ko7u68 etazm7 ko7u68 1sqfh39 2aovcow hpi53j ko7u68 431x8yb 4ldqpds 4a8gyu7 4ldqpds 4gvzzbz 4ldqpds @1e,i @g,g 4 1 9m4uvl 4ldqpds htldr7 4ldqpds uv9tgj 4ldqpds 8oss0j x2qxvk baqgr7 x2qxvk dwo5hv x2qxvk gilu8j x2qxvk j4jiz7 x2qxvk lqh7pv x2qxvk ocewgj x2qxvk 3n94m17 4ldqpds e8fugv gjdgxs 43a74t1 4ldqpds 12jc6n5 15cfocg 28fw9zb 2aovcow @1e,i @g,g 4 1 b49h5r 4ldqpds 44hkfj x2qxvk 6qf967 x2qxvk 9ccxwv x2qxvk byamnj x2qxvk ek8be7 x2qxvk h6604v x2qxvk js3ovj x2qxvk me1dm7 x2qxvk ozz2cv x2qxvk 3prvacd 4ldqpds 401z5tr 4ldqpds 44mm2t3 4ldqpds 4aygx7p 4ldqpds k5kytl ko7u68 @1e,i @g,g 4 0 @2,7 1 62hlgv 4ldqpds 20zgb ntc74 3wm9n ntc74 5s92z ntc74 7nvwb ntc74 9jipn ntc74 bf5iz ntc74 dascb ntc74 f6f5n ntc74 h21yz ntc74 ixosb ntc74 ktbln ntc74 4b3nsol 4ldqpds 29gg0hr 2aovcow 4jerf0n @5q,11 4thpbd 2aovcow igdt7l 4ldqpds vi28wx 4ldqpds 18jqom9 4ldqpds 1llf4bl 4ldqpds 1yn3k0x 4ldqpds 2borzq9 4ldqpds 2oqgffl 4ldqpds 31s4v4x 4ldqpds 3ettau9 4ldqpds 3rvhqjl 4ldqpds tnwzx9 x2qxvk 49mlbgx 4ldqpds 27ls2o5 2aovcow 4iqu0pz @7k,11 2nfesr 15cfocg k7sup7 4ldqpds x9haej 4ldqpds 1ab5q3v 4ldqpds 1ncu5t7 4ldqpds 20eilij 4ldqpds 2dg717v 4ldqpds 2qhvgx7 4ldqpds 33jjwmj 4ldqpds 3gl8cbv 4ldqpds 1pqc59 22f6m8 4509p8x 4ldqpds 12ip9lf 15cfocg 4fffacv 4ldqpds 4ivpvw3 @9e,z"⟩
def witnesses := (parse data (readList readWitness)).getD []
theorem valid : (parse data (readList readWitness)).isSome=true := by native_decide
attribute [irreducible] data witnesses
end DiskCovering.N24.B16.PhaseFrames.Block039

namespace DiskCovering.N24.B16.PhaseFrames
open PhaseFrameBindings
-- Reuse the same five exact Schur tables for every block.
private def frameBlocks : Vector (List PhaseAffine.Cell × List Witness) 40 := #v[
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

@[noinline] private def checkBlocks (tables : Vector Energy.RoundedSchur.Table 5) : Bool :=
  (List.finRange 40).all fun i =>
    let block := frameBlocks[i]
    checkMatches (Vector.ofFn PhaseFrameBindings.net) tables
      (Vector.ofFn PhaseFrameBindings.modes) block.1 block.2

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
theorem accepted : «matches» PhaseGrids.rows witnesses=true := by
  simp only [PhaseGrids.rows, witnesses, List.append_nil, List.append_assoc]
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
end DiskCovering.N24.B16.PhaseFrames
