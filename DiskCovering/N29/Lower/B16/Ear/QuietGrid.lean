module

public import DiskCovering.N29.Lower.B16.Ear.QuietEdge
public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
public import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid
meta import DiskCovering.N29.Lower.B16.Ear.QuietEdge
meta import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
meta import DiskCovering.N29.Lower.B16.SingleEarMatrixGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
open Exact.Interval B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice DiskCovering.N29.Lower.B16.Classification.AnnularPrice B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain Geometry.Circle.HarmonicCapTree
abbrev Rad:=Fin 128
abbrev Bin:=Bool×Rad
def node (k : ℕ) : ℚ := B18.Classification.Eighteen.Chord.q-1+(k:ℚ)^2/128^2*(min 1 ((k:ℚ)/16))^2
def box (i:Rad) : Bounds := ⟨node i.val,node (i.val+1)⟩
def ordinate (k : ℕ) (b : Bool) (j : ℕ) : ℚ := ((ordinates[258*k+(if b then 129 else 0)+j]?.getD 0:ℤ):ℚ)/100000000
def incline (k:ℕ) (i:Bin) : ℚ := (ordinate k i.1 (i.2.val+1)-ordinate k i.1 i.2.val)/(node (i.2.val+1)-node i.2.val)
def enclosure (k:ℕ) (i:Bin) (V:Bounds) : Bounds :=
  addBounds (pointBounds (ordinate k i.1 i.2.val)) (scaleBounds (subBounds V (pointBounds (node i.2.val))) (incline k i))
def minimum : ℚ := (rawMinimum:ℚ)/100000000
def jumpFee (i j:Bin) (V W:Bounds) := minimum-(enclosure 7 i V).lo-(enclosure 7 j W).lo
def difference (i j:Bin) (V W:Bounds) (k:ℕ) :=
  max ((enclosure (k+1) i V).hi-(enclosure k j W).lo) ((enclosure (k+1) j W).hi-(enclosure k i V).lo)
def ordinaryFee (i j:Bin) (V W:Bounds) := (List.range 7).foldl (fun f k=>max f (difference i j V W k)) (-200)
def test (jump:Bool) (i j:Bin) (V W T:Bounds) :=
  cellTest (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus jump) i.1 j.1 (if jump then jumpFee i j V W else ordinaryFee i j V W) V W T

def maxIncline (i : Bin) : ℚ := (List.range 8).foldl (fun m k => max m |incline k i|) 1

def run (jump:Bool) (i j:Bin) (V W T:Bounds) : ℕ→Bool
  | 0 => test jump i j V W T
  | k+1 => test jump i j V W T || (
      if 3*(T.hi-T.lo)≥max (maxIncline i*(V.hi-V.lo)) (maxIncline j*(W.hi-W.lo)) then
        run jump i j V W (leftHalf T) k && run jump i j V W (rightHalf T) k
      else if maxIncline i*(V.hi-V.lo)≥maxIncline j*(W.hi-W.lo) then
        run jump i j (leftHalf V) W T k && run jump i j (rightHalf V) W T k
      else run jump i j V (leftHalf W) T k && run jump i j V (rightHalf W) T k)

private structure BinData where
  role : Bool
  x0 : ℚ
  o0 : ℚ
  m0 : ℚ
  o1 : ℚ
  m1 : ℚ
  o2 : ℚ
  m2 : ℚ
  o3 : ℚ
  m3 : ℚ
  o4 : ℚ
  m4 : ℚ
  o5 : ℚ
  m5 : ℚ
  o6 : ℚ
  m6 : ℚ
  o7 : ℚ
  m7 : ℚ
  maxInc : ℚ

private def mkBinData (b : Bin) : BinData :=
  let x0 := node b.2.val
  let dx := node (b.2.val + 1) - x0
  let o0 := ordinate 0 b.1 b.2.val; let m0 := (ordinate 0 b.1 (b.2.val + 1) - o0) / dx
  let o1 := ordinate 1 b.1 b.2.val; let m1 := (ordinate 1 b.1 (b.2.val + 1) - o1) / dx
  let o2 := ordinate 2 b.1 b.2.val; let m2 := (ordinate 2 b.1 (b.2.val + 1) - o2) / dx
  let o3 := ordinate 3 b.1 b.2.val; let m3 := (ordinate 3 b.1 (b.2.val + 1) - o3) / dx
  let o4 := ordinate 4 b.1 b.2.val; let m4 := (ordinate 4 b.1 (b.2.val + 1) - o4) / dx
  let o5 := ordinate 5 b.1 b.2.val; let m5 := (ordinate 5 b.1 (b.2.val + 1) - o5) / dx
  let o6 := ordinate 6 b.1 b.2.val; let m6 := (ordinate 6 b.1 (b.2.val + 1) - o6) / dx
  let o7 := ordinate 7 b.1 b.2.val; let m7 := (ordinate 7 b.1 (b.2.val + 1) - o7) / dx
  let maxInc := max (max (max (max (max (max (max (max 1 |m0|) |m1|) |m2|) |m3|) |m4|) |m5|) |m6|) |m7|
  ⟨b.1, x0, o0, m0, o1, m1, o2, m2, o3, m3, o4, m4, o5, m5, o6, m6, o7, m7, maxInc⟩

private def encFast (x0 o m : ℚ) (V : Bounds) : Bounds :=
  let a := o + (V.lo - x0) * m
  let b := o + (V.hi - x0) * m
  ⟨min a b, max a b⟩

private theorem encFast_eq (k : ℕ) (b : Bin) (V : Bounds) :
    encFast (node b.2.val) (ordinate k b.1 b.2.val) (incline k b) V = enclosure k b V := by
  simp only [encFast, enclosure, addBounds, pointBounds, scaleBounds, mulBounds, subBounds,
    negBounds, sub_eq_add_neg, add_min, add_max, min_self, max_self]

private def feeFast (jump : Bool) (di dj : BinData) (V W : Bounds) : ℚ :=
  if jump then
    minimum - (encFast di.x0 di.o7 di.m7 V).lo - (encFast dj.x0 dj.o7 dj.m7 W).lo
  else
    let i0 := encFast di.x0 di.o0 di.m0 V; let j0 := encFast dj.x0 dj.o0 dj.m0 W
    let i1 := encFast di.x0 di.o1 di.m1 V; let j1 := encFast dj.x0 dj.o1 dj.m1 W
    let i2 := encFast di.x0 di.o2 di.m2 V; let j2 := encFast dj.x0 dj.o2 dj.m2 W
    let i3 := encFast di.x0 di.o3 di.m3 V; let j3 := encFast dj.x0 dj.o3 dj.m3 W
    let i4 := encFast di.x0 di.o4 di.m4 V; let j4 := encFast dj.x0 dj.o4 dj.m4 W
    let i5 := encFast di.x0 di.o5 di.m5 V; let j5 := encFast dj.x0 dj.o5 dj.m5 W
    let i6 := encFast di.x0 di.o6 di.m6 V; let j6 := encFast dj.x0 dj.o6 dj.m6 W
    let i7 := encFast di.x0 di.o7 di.m7 V; let j7 := encFast dj.x0 dj.o7 dj.m7 W
    let f0 := max (-200) (max (i1.hi - j0.lo) (j1.hi - i0.lo))
    let f1 := max f0 (max (i2.hi - j1.lo) (j2.hi - i1.lo))
    let f2 := max f1 (max (i3.hi - j2.lo) (j3.hi - i2.lo))
    let f3 := max f2 (max (i4.hi - j3.lo) (j4.hi - i3.lo))
    let f4 := max f3 (max (i5.hi - j4.lo) (j5.hi - i4.lo))
    let f5 := max f4 (max (i6.hi - j5.lo) (j6.hi - i5.lo))
    max f5 (max (i7.hi - j6.lo) (j7.hi - i6.lo))

private theorem mkBinData_maxInc (b : Bin) : (mkBinData b).maxInc = maxIncline b := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold maxIncline mkBinData
  rw [hr]
  simp only [List.foldl, incline]

private theorem feeFast_eq (jump : Bool) (i j : Bin) (V W : Bounds) :
    feeFast jump (mkBinData i) (mkBinData j) V W =
      if jump then jumpFee i j V W else ordinaryFee i j V W := by
  cases jump with
  | true =>
    simp only [feeFast, ite_true, jumpFee, mkBinData]
    change minimum - (encFast (node i.2.val) (ordinate 7 i.1 i.2.val) (incline 7 i) V).lo -
      (encFast (node j.2.val) (ordinate 7 j.1 j.2.val) (incline 7 j) W).lo = _
    rw [encFast_eq, encFast_eq]
  | false =>
    have hr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
    simp only [feeFast, Bool.false_eq_true, ite_false, ordinaryFee, hr, List.foldl, difference]
    dsimp only [mkBinData]
    change max (max (max (max (max (max (max (-200)
      (max ((encFast (node i.2.val) (ordinate 1 i.1 i.2.val) (incline 1 i) V).hi - (encFast (node j.2.val) (ordinate 0 j.1 j.2.val) (incline 0 j) W).lo)
           ((encFast (node j.2.val) (ordinate 1 j.1 j.2.val) (incline 1 j) W).hi - (encFast (node i.2.val) (ordinate 0 i.1 i.2.val) (incline 0 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 2 i.1 i.2.val) (incline 2 i) V).hi - (encFast (node j.2.val) (ordinate 1 j.1 j.2.val) (incline 1 j) W).lo)
           ((encFast (node j.2.val) (ordinate 2 j.1 j.2.val) (incline 2 j) W).hi - (encFast (node i.2.val) (ordinate 1 i.1 i.2.val) (incline 1 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 3 i.1 i.2.val) (incline 3 i) V).hi - (encFast (node j.2.val) (ordinate 2 j.1 j.2.val) (incline 2 j) W).lo)
           ((encFast (node j.2.val) (ordinate 3 j.1 j.2.val) (incline 3 j) W).hi - (encFast (node i.2.val) (ordinate 2 i.1 i.2.val) (incline 2 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 4 i.1 i.2.val) (incline 4 i) V).hi - (encFast (node j.2.val) (ordinate 3 j.1 j.2.val) (incline 3 j) W).lo)
           ((encFast (node j.2.val) (ordinate 4 j.1 j.2.val) (incline 4 j) W).hi - (encFast (node i.2.val) (ordinate 3 i.1 i.2.val) (incline 3 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 5 i.1 i.2.val) (incline 5 i) V).hi - (encFast (node j.2.val) (ordinate 4 j.1 j.2.val) (incline 4 j) W).lo)
           ((encFast (node j.2.val) (ordinate 5 j.1 j.2.val) (incline 5 j) W).hi - (encFast (node i.2.val) (ordinate 4 i.1 i.2.val) (incline 4 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 6 i.1 i.2.val) (incline 6 i) V).hi - (encFast (node j.2.val) (ordinate 5 j.1 j.2.val) (incline 5 j) W).lo)
           ((encFast (node j.2.val) (ordinate 6 j.1 j.2.val) (incline 6 j) W).hi - (encFast (node i.2.val) (ordinate 5 i.1 i.2.val) (incline 5 i) V).lo)))
      (max ((encFast (node i.2.val) (ordinate 7 i.1 i.2.val) (incline 7 i) V).hi - (encFast (node j.2.val) (ordinate 6 j.1 j.2.val) (incline 6 j) W).lo)
           ((encFast (node j.2.val) (ordinate 7 j.1 j.2.val) (incline 7 j) W).hi - (encFast (node i.2.val) (ordinate 6 i.1 i.2.val) (incline 6 i) V).lo)) = _
    simp only [encFast_eq]

private def runCore (jump : Bool) (di dj : BinData) (extra rt slope rebTerm : ℚ)
    (V W T : Bounds)
    (rowV : ℚ × ℚ) (okV : Thunk Bool)
    (rowW : ℚ × ℚ) (okW : Thunk Bool)
    (fee : Thunk ℚ) : ℕ → Bool
  | 0 => cellTestCore extra di.role dj.role rt slope rebTerm fee rowV okV rowW okW V W T
  | k+1 =>
    cellTestCore extra di.role dj.role rt slope rebTerm fee rowV okV rowW okW V W T || (
      let wV := di.maxInc * (V.hi - V.lo)
      let wW := dj.maxInc * (W.hi - W.lo)
      if 3 * (T.hi - T.lo) ≥ max wV wW then
        runCore jump di dj extra rt slope rebTerm V W (leftHalf T) rowV okV rowW okW fee k &&
        runCore jump di dj extra rt slope rebTerm V W (rightHalf T) rowV okV rowW okW fee k
      else if wV ≥ wW then
        let Vl := leftHalf V
        let rVl := angleUpperFast Vl
        let oVl := ⟨fun _ => checkAngleFast Vl rVl⟩
        let fVl := ⟨fun _ => feeFast jump di dj Vl W⟩
        let Vr := rightHalf V
        let rVr := angleUpperFast Vr
        let oVr := ⟨fun _ => checkAngleFast Vr rVr⟩
        let fVr := ⟨fun _ => feeFast jump di dj Vr W⟩
        runCore jump di dj extra rt slope rebTerm Vl W T rVl oVl rowW okW fVl k &&
        runCore jump di dj extra rt slope rebTerm Vr W T rVr oVr rowW okW fVr k
      else
        let Wl := leftHalf W
        let rWl := angleUpperFast Wl
        let oWl := ⟨fun _ => checkAngleFast Wl rWl⟩
        let fWl := ⟨fun _ => feeFast jump di dj V Wl⟩
        let Wr := rightHalf W
        let rWr := angleUpperFast Wr
        let oWr := ⟨fun _ => checkAngleFast Wr rWr⟩
        let fWr := ⟨fun _ => feeFast jump di dj V Wr⟩
        runCore jump di dj extra rt slope rebTerm V Wl T rowV okV rWl oWl fWl k &&
        runCore jump di dj extra rt slope rebTerm V Wr T rowV okV rWr oWr fWr k)

private theorem runCore_eq (jump : Bool) (i j : Bin) :
    ∀ (k : ℕ) (V W T : Bounds) (okV okW : Thunk Bool) (fee : Thunk ℚ),
      okV.get = checkAngleFast V (angleUpperFast V) →
      okW.get = checkAngleFast W (angleUpperFast W) →
      fee.get = (if jump then jumpFee i j V W else ordinaryFee i j V W) →
      runCore jump (mkBinData i) (mkBinData j) (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus jump) (rate i.1 j.1)
        (totalRate - rate i.1 j.1) (rebate * (bval i.1 + bval j.1) / 2)
        V W T (angleUpperFast V) okV (angleUpperFast W) okW fee k =
        run jump i j V W T k := by
  intro k
  induction k with
  | zero =>
    intro V W T okV okW fee hv hw hf
    unfold runCore run test cellTest
    exact cellTestCore_congr hf hv hw
  | succ k ih =>
    intro V W T okV okW fee hv hw hf
    unfold runCore run
    have hHead : cellTestCore (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus jump) (mkBinData i).role (mkBinData j).role
        (rate i.1 j.1) (totalRate - rate i.1 j.1) (rebate * (bval i.1 + bval j.1) / 2)
        fee (angleUpperFast V) okV (angleUpperFast W) okW V W T = test jump i j V W T := by
      unfold test cellTest
      exact cellTestCore_congr hf hv hw
    rw [hHead, mkBinData_maxInc, mkBinData_maxInc]
    congr 1
    dsimp only
    by_cases h1 : 3 * (T.hi - T.lo) ≥ max (maxIncline i * (V.hi - V.lo)) (maxIncline j * (W.hi - W.lo))
    · rw [ite_eq_left h1, ite_eq_left h1,
          ih V W (leftHalf T) okV okW fee hv hw hf,
          ih V W (rightHalf T) okV okW fee hv hw hf]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : maxIncline i * (V.hi - V.lo) ≥ maxIncline j * (W.hi - W.lo)
      · rw [ite_eq_left h2, ite_eq_left h2,
            ih (leftHalf V) W T ⟨fun _ => checkAngleFast (leftHalf V) (angleUpperFast (leftHalf V))⟩ okW
              ⟨fun _ => feeFast jump (mkBinData i) (mkBinData j) (leftHalf V) W⟩ rfl hw (feeFast_eq jump i j (leftHalf V) W),
            ih (rightHalf V) W T ⟨fun _ => checkAngleFast (rightHalf V) (angleUpperFast (rightHalf V))⟩ okW
              ⟨fun _ => feeFast jump (mkBinData i) (mkBinData j) (rightHalf V) W⟩ rfl hw (feeFast_eq jump i j (rightHalf V) W)]
      · rw [ite_eq_right h2, ite_eq_right h2,
            ih V (leftHalf W) T okV ⟨fun _ => checkAngleFast (leftHalf W) (angleUpperFast (leftHalf W))⟩
              ⟨fun _ => feeFast jump (mkBinData i) (mkBinData j) V (leftHalf W)⟩ hv rfl (feeFast_eq jump i j V (leftHalf W)),
            ih V (rightHalf W) T okV ⟨fun _ => checkAngleFast (rightHalf W) (angleUpperFast (rightHalf W))⟩
              ⟨fun _ => feeFast jump (mkBinData i) (mkBinData j) V (rightHalf W)⟩ hv rfl (feeFast_eq jump i j V (rightHalf W))]

private def binTableF : Vector BinData 128 := Vector.ofFn (fun r => mkBinData (false, r))
private def binTableT : Vector BinData 128 := Vector.ofFn (fun r => mkBinData (true, r))
private def getBinData (b : Bin) : BinData := if b.1 then binTableT[b.2] else binTableF[b.2]

private theorem getBinData_eq (b : Bin) : getBinData b = mkBinData b := by
  rcases b with ⟨flag, r⟩
  cases flag <;> simp [getBinData, binTableF, binTableT]

@[no_expose] def runPrepared (jump : Bool) (i j : Bin) (V W T : Bounds) (k : ℕ) : Bool :=
  let di := getBinData i
  let dj := getBinData j
  let rV := angleUpperFast V
  let oV := ⟨fun _ => checkAngleFast V rV⟩
  let rW := angleUpperFast W
  let oW := ⟨fun _ => checkAngleFast W rW⟩
  let f := ⟨fun _ => feeFast jump di dj V W⟩
  runCore jump di dj (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus jump) (rate i.1 j.1) (totalRate - rate i.1 j.1)
    (rebate * (bval i.1 + bval j.1) / 2) V W T rV oV rW oW f k

@[csimp] theorem run_eq_prepared : run = runPrepared := by
  funext jump i j V W T k
  simp only [runPrepared, getBinData_eq]
  exact (runCore_eq jump i j k V W T
    ⟨fun _ => checkAngleFast V (angleUpperFast V)⟩
    ⟨fun _ => checkAngleFast W (angleUpperFast W)⟩
    ⟨fun _ => feeFast jump (mkBinData i) (mkBinData j) V W⟩
    rfl rfl (feeFast_eq jump i j V W)).symm

def check (jump:Bool) (i j:Bin) := run jump i j (box i.2) (box j.2) ⟨0,1⟩ 64
theorem zeroth : ∀ i:Bin,ordinate 0 i.1 i.2.val=0 ∧ ordinate 0 i.1 (i.2.val+1)=0 := by native_decide
theorem arithmetic : (24645/1000:ℚ)<minimum+2*totalRate*(3141592/1000000)-5*rebate := by
  norm_num [minimum,rawMinimum,totalRate,rebate]

noncomputable section
def line (k:ℕ) (i:Bin) (x:ℝ) := (ordinate k i.1 i.2.val:ℝ)+(x-(node i.2.val:ℝ))*(incline k i:ℝ)
theorem contains {V:Bounds} {x:ℝ} (sv:Contains V x) (k:ℕ) (i:Bin) : Contains (enclosure k i V) (line k i x) := by
  apply addBounds_contains (show Contains (pointBounds (ordinate k i.1 i.2.val)) (ordinate k i.1 i.2.val:ℝ) from ⟨le_rfl,le_rfl⟩)
  exact scaleBounds_contains (subBounds_contains sv (show Contains (pointBounds (node i.2.val)) (node i.2.val:ℝ) from ⟨le_rfl,le_rfl⟩)) (incline k i)
theorem zero (i:Bin) (x:ℝ) : line 0 i x=0 := by simp [line,incline,(zeroth i).1,(zeroth i).2]
theorem jump_bound {V W:Bounds} {v w:ℝ} (sv:Contains V v) (sw:Contains W w) (i j:Bin) :
    (minimum:ℝ)-line 7 i v-line 7 j w≤(jumpFee i j V W:ℝ) := by
  have a:=(contains sv 7 i).1;have b:=(contains sw 7 j).1;dsimp [jumpFee];push_cast;linarith only [a,b]
theorem edge_bounds {V W:Bounds} {v w:ℝ} (sv:Contains V v) (sw:Contains W w) (i j:Bin) (k:Fin 7) :
    line (k.val+1) i v-line k.val j w≤(ordinaryFee i j V W:ℝ) ∧ line (k.val+1) j w-line k.val i v≤(ordinaryFee i j V W:ℝ) := by
  let f:=difference i j V W
  have above (l:List ℕ) (a:ℚ) : a≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil=>exact le_rfl
    | cons u r ih=>exact (le_max_left _ _).trans (ih _)
  have present (l:List ℕ) (a:ℚ) (m:k.val∈l) : f k.val≤l.foldl (fun n t=>max n (f t)) a := by
    induction l generalizing a with
    | nil=>simp at m
    | cons u r ih=>
      rcases List.mem_cons.mp m with h|h
      · rw [h];exact (le_max_right _ _).trans (above r _)
      · exact ih _ h
  have cap : (f k.val:ℝ)≤(ordinaryFee i j V W:ℝ) := by exact_mod_cast present (List.range 7) (-200) (List.mem_range.mpr k.isLt)
  have upper : ((enclosure (k.val+1) i V).hi:ℝ)-(enclosure k.val j W).lo≤(f k.val:ℝ) := by exact_mod_cast (le_max_left _ _ : _≤difference i j V W k.val)
  have lower : ((enclosure (k.val+1) j W).hi:ℝ)-(enclosure k.val i V).lo≤(f k.val:ℝ) := by exact_mod_cast (le_max_right _ _ : _≤difference i j V W k.val)
  constructor
  · linarith only [cap,upper,(contains sv (k.val+1) i).2,(contains sw k.val j).1]
  · linarith only [cap,lower,(contains sw (k.val+1) j).2,(contains sv k.val i).1]

theorem cover {x : ℝ} (h : Contains ownerRange x) : ∃ i : Rad,Contains (box i) x := by
  by_contra absent
  have no (i : Rad) : ¬Contains (box i) x := fun h'=>absent ⟨i,h'⟩
  have base : (node 0:ℝ)≤x := by simpa [node,ownerRange] using h.1
  have stop : x≤(node 128:ℝ) := h.2.trans (by norm_num [node,ownerRange,far,B18.Classification.Eighteen.Chord.q])
  have pass (k : ℕ) : k<128 → (node (k+1):ℝ)<x := by
    induction k with
    | zero => intro _;by_contra! bad;exact no 0 ⟨base,bad⟩
    | succ k ih => intro hk;by_contra! bad;exact no ⟨k+1,hk⟩ ⟨(ih (by omega)).le,bad⟩
  exact (pass 127 (by decide)).not_ge stop
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Grid
