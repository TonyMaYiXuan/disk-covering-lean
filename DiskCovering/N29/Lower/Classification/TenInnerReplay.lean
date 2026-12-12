module

public import DiskCovering.N29.Lower.Classification.TenInnerLeaf
public import DiskCovering.N29.Lower.NativeKernel
public import Std.Data.HashMap.Lemmas
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.IntegerRadianBounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.Classification.TenPrice Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped BigOperators

/-- Integer arithmetic proposes a radian upper bound. All operands reaching
the proof are independently rechecked by InverseTrigUpper and the original
rational tangent inequalities. -/
def angleScale : Nat := 10^12
def cosScale : Nat := 10^30
def cosProposal (x : Nat) : Int := Lower.NativeKernel.Trig.cosProposal x

def bisectAngle (c : ℚ) (lo hi : Nat) (k : Nat) : Nat :=
  Lower.NativeKernel.Trig.bisectAngle c.num c.den lo hi k

def proposeAngle (c : ℚ) : ℚ :=
  if 1≤c then 0 else ((bisectAngle c 0 (3*angleScale/2) 42 + 2 : Nat) : ℚ)/angleScale

def rootScale : Nat := 10^18
def lowerRoot (x : ℚ) : ℚ :=
  (Lower.NativeKernel.Trig.lowerRootNat x.num x.den : ℚ)/rootScale

def angleRow (T : Bounds) (R : ℚ) : AngleRow :=
  let ratio (t : ℚ) := (t^2+R^2-1)/(2*t*R)
  let c := if T.lo^2 ≤ R^2-1 ∧ R^2-1 ≤ T.hi^2 then lowerRoot (1-1/R^2)
           else min (ratio T.lo) (ratio T.hi)
  ⟨c,proposeAngle c⟩

@[noinline] def fixedRows (l : Layer) (T : Bounds) : Vector AngleRow (terms l) :=
  Vector.ofFn (fun k => angleRow T (DiskCovering.N29.Lower.Classification.TenPrice.radius l k))

def cornersMax (k e l h a b : ℚ) : ℚ :=
  max (max (DiskCovering.N29.Lower.Classification.NineDisk.bracket k e l a) (DiskCovering.N29.Lower.Classification.NineDisk.bracket k e h a))
    (max (DiskCovering.N29.Lower.Classification.NineDisk.bracket k e l b) (DiskCovering.N29.Lower.Classification.NineDisk.bracket k e h b))

def movingRow (T S : Bounds) : MovingRow :=
  ⟨proposeAngle (S.lo/2),
   ⟨lowerRoot (1-S.hi^2/4),lowerRoot (1-S.lo^2/4)+1/rootScale⟩,
   max (cornersMax (1/2) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo))
       (cornersMax 1 ((49/100)^2/2) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo))⟩

def acceptFixed (l : Layer) (T : Bounds) (cap : ℚ) : Bool :=
  let v := (fixedRows l T).get
  decide (paidFixed l v ≤ cap) && checkFixed l T v

theorem acceptFixed_sound {l : Layer} {T : Bounds} {cap : ℚ} (h : acceptFixed l T cap=true)
    {t : ℝ} (ht : Contains T t) : fixedMass l t ≤ (cap : ℝ) := by
  obtain ⟨hcap,hf⟩ := Bool.and_eq_true_iff.mp h
  exact (fixed_sound hf ht).trans (by exact_mod_cast (of_decide_eq_true hcap))

def acceptNear (l : Layer) (T S : Bounds) : Bool :=
  let v := (fixedRows l T).get
  let M := movingRow T S
  (decide (paidFixed l v+paidMoving l M ≤ shellCap l) && checkFixed l T v) && M.check T S

def EndBounds (l : Layer) (t s : ℝ) : Prop :=
  fixedMass l t + movingMass l t s ((t-s)^2) ≤ (shellCap l : ℝ) ∧
  fixedMass l t + movingMass l t s ((49/100 : ℝ)^2) ≤ (shellCap l : ℝ)

theorem acceptNear_sound {l : Layer} {T S : Bounds} (h : acceptNear l T S=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) : EndBounds l t s := by
  obtain ⟨h',hm⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hcap,hf⟩ := Bool.and_eq_true_iff.mp h'
  have hC : (paidFixed l (fixedRows l T).get : ℝ)+(paidMoving l (movingRow T S) : ℝ) ≤ (shellCap l : ℝ) := by
    exact_mod_cast (of_decide_eq_true hcap)
  have hF := fixed_sound hf ht
  obtain ⟨ha,hb⟩ := (movingRow T S).sound l hm ht hs
  exact ⟨(add_le_add hF ha).trans hC,(add_le_add hF hb).trans hC⟩

def fixedRun (l : Layer) (cap : ℚ) (T : Bounds) : Nat → Bool
  | 0 => acceptFixed l T cap
  | k+1 => acceptFixed l T cap || (fixedRun l cap (leftHalf T) k && fixedRun l cap (rightHalf T) k)

theorem fixedRun_sound {l : Layer} {cap : ℚ} (fuel : Nat) {T : Bounds} (H : fixedRun l cap T fuel=true)
    {t : ℝ} (ht : Contains T t) : fixedMass l t ≤ (cap : ℝ) := by
  induction fuel generalizing T with
  | zero => exact acceptFixed_sound H ht
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp H with ha | hb
    · exact acceptFixed_sound ha ht
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hb
      rcases midpoint_cases ht with hx | hx
      · exact ih hl hx
      · exact ih hr hx

def outsideBand (T S : Bounds) : Prop := 49/100<T.lo-S.hi ∨ 49/100<S.lo-T.hi
instance (T S : Bounds) : Decidable (outsideBand T S) := by unfold outsideBand; infer_instance

def nearRun (l : Layer) (T S : Bounds) : Nat → Bool
  | 0 => decide (outsideBand T S) || acceptNear l T S
  | k+1 => (decide (outsideBand T S) || acceptNear l T S) ||
    (if S.hi-S.lo ≤ T.hi-T.lo then nearRun l (leftHalf T) S k && nearRun l (rightHalf T) S k
     else nearRun l T (leftHalf S) k && nearRun l T (rightHalf S) k)

private abbrev IntervalMemo (α : Type) := Std.HashMap (ℚ × ℚ) α
private def endPoints (T : Bounds) : ℚ × ℚ := (T.lo, T.hi)
private def memoValid {α : Type} (f : Bounds → α) (m : IntervalMemo α) : Prop :=
  ∀ T a, m[endPoints T]? = some a → a = f T

private def memoValue {α : Type} (f : Bounds → α) (m : IntervalMemo α) (T : Bounds) :
    α × IntervalMemo α :=
  match m[endPoints T]? with
  | some a => (a, m)
  | none =>
    let a := f T
    (a, m.insert (endPoints T) a)

private theorem memoValue_spec {α : Type} (f : Bounds → α) (m : IntervalMemo α) (T : Bounds)
    (valid : memoValid f m) :
    (memoValue f m T).1 = f T ∧ memoValid f (memoValue f m T).2 := by
  cases found : m[endPoints T]? with
  | some a => simpa only [memoValue, found] using And.intro (valid T a found) valid
  | none =>
    refine ⟨by simp [memoValue, found], ?_⟩
    intro U a
    simp only [memoValue, found, Std.HashMap.getElem?_insert]
    split
    · rename_i same
      have h : endPoints T = endPoints U := eq_of_beq same
      have eq : T = U := by cases T; cases U; simpa [endPoints] using h
      subst U
      exact fun ha => (Option.some.inj ha).symm
    · exact valid U a

@[noinline] private def nearFixed (l : Layer) (T : Bounds) : ℚ × Bool :=
  let v := (fixedRows l T).get
  (paidFixed l v, checkFixed l T v)

private def movingDistance (S : Bounds) : ℚ × Bounds × Bool :=
  let a := proposeAngle (S.lo/2)
  (a, ⟨lowerRoot (1-S.hi^2/4), lowerRoot (1-S.lo^2/4)+1/rootScale⟩,
    Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) a)

private def acceptNearWith (l : Layer) (T S : Bounds) (fixed : ℚ × Bool)
    (moving : ℚ × Bounds × Bool) : Bool :=
  let M : MovingRow := ⟨moving.1, moving.2.1,
    max (cornersMax (1/2) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo))
        (cornersMax 1 ((49/100)^2/2) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo))⟩
  (decide (fixed.1 + paidMoving l M ≤ shellCap l) && fixed.2) &&
    (decide (1≤T.lo ∧ 0<S.lo ∧ S.hi≤2 ∧ CheckSqrt ⟨1-S.hi^2/4,1-S.lo^2/4⟩ M.root ∧
      DiskCovering.N29.Lower.Classification.NineDisk.corners (1/2) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo) M.bracketMax ∧
      DiskCovering.N29.Lower.Classification.NineDisk.corners 1 ((49/100)^2/2) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo) M.bracketMax) &&
     moving.2.2)

private abbrev NearMemo := IntervalMemo (ℚ × Bool) × IntervalMemo (ℚ × Bounds × Bool)

private def nearValid (l : Layer) (memo : NearMemo) : Prop :=
  memoValid (nearFixed l) memo.1 ∧ memoValid movingDistance memo.2

private def earlyWith (l : Layer) (T S : Bounds) (m : NearMemo) : Bool × NearMemo :=
  if outsideBand T S then (true, m)
  else
    let f := memoValue (nearFixed l) m.1 T
    let d := memoValue movingDistance m.2 S
    (acceptNearWith l T S f.1 d.1, (f.2, d.2))

private theorem earlyWith_spec (l : Layer) (T S : Bounds) (m : NearMemo) (valid : nearValid l m) :
    (earlyWith l T S m).1 = (decide (outsideBand T S) || acceptNear l T S) ∧
      nearValid l (earlyWith l T S m).2 := by
  by_cases h : outsideBand T S
  · simpa [earlyWith, h] using valid
  · obtain ⟨hf, vf⟩ := memoValue_spec (nearFixed l) m.1 T valid.1
    obtain ⟨hd, vd⟩ := memoValue_spec movingDistance m.2 S valid.2
    simp only [earlyWith, h, ite_false, decide_false, Bool.false_or, nearValid]
    refine ⟨?_, vf, vd⟩
    simp only [hf, hd, acceptNearWith, nearFixed, movingDistance, acceptNear, movingRow,
      MovingRow.check]
    rfl

private def nearRunMemo (l : Layer) (T S : Bounds) (m : NearMemo) : Nat → Bool × NearMemo
  | 0 => earlyWith l T S m
  | k+1 =>
    let (ok, m) := earlyWith l T S m
    if ok then (true, m)
    else
      let radial := S.hi-S.lo ≤ T.hi-T.lo
      let (lo, m) := if radial then nearRunMemo l (leftHalf T) S m k
        else nearRunMemo l T (leftHalf S) m k
      if lo then
        if radial then nearRunMemo l (rightHalf T) S m k
        else nearRunMemo l T (rightHalf S) m k
      else (false, m)

private theorem nearRunMemo_spec (l : Layer) (fuel : Nat) (T S : Bounds) (m : NearMemo)
    (valid : nearValid l m) :
    (nearRunMemo l T S m fuel).1 = nearRun l T S fuel ∧
      nearValid l (nearRunMemo l T S m fuel).2 := by
  induction fuel generalizing T S m with
  | zero => exact earlyWith_spec l T S m valid
  | succ k ih =>
    obtain ⟨he, ve⟩ := earlyWith_spec l T S m valid
    by_cases early : (earlyWith l T S m).1 = true
    · have hit := he.symm.trans early
      simpa [nearRunMemo, nearRun, early, hit] using ve
    · have miss := Bool.eq_false_iff.mpr early
      have miss' := he.symm.trans miss
      by_cases radial : S.hi-S.lo ≤ T.hi-T.lo
      · obtain ⟨hl, vl⟩ := ih (leftHalf T) S _ ve
        by_cases left : (nearRunMemo l (leftHalf T) S (earlyWith l T S m).2 k).1 = true
        · have hit := hl.symm.trans left
          simpa [nearRunMemo, nearRun, miss, miss', radial, left, hit] using
            ih (rightHalf T) S _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [nearRunMemo, nearRun, miss, miss', radial, fail, hl.symm.trans fail] using vl
      · obtain ⟨hl, vl⟩ := ih T (leftHalf S) _ ve
        by_cases left : (nearRunMemo l T (leftHalf S) (earlyWith l T S m).2 k).1 = true
        · have hit := hl.symm.trans left
          simpa [nearRunMemo, nearRun, miss, miss', radial, left, hit] using
            ih T (rightHalf S) _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [nearRunMemo, nearRun, miss, miss', radial, fail, hl.symm.trans fail] using vl

@[no_expose] def nearRunExecutable (l : Layer) (T S : Bounds) (fuel : Nat) : Bool :=
  (nearRunMemo l T S (∅, ∅) fuel).1

@[csimp] theorem nearRun_eq_with : nearRun = nearRunExecutable := by
  funext l T S fuel
  exact (nearRunMemo_spec l fuel T S (∅, ∅) (by simp [nearValid, memoValid])).1.symm

private theorem earlyNear {l : Layer} {T S : Bounds}
    (H : (decide (outsideBand T S) || acceptNear l T S)=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hw : |t-s|≤49/100) : EndBounds l t s := by
  rcases Bool.or_eq_true_iff.mp H with hem | ha
  · have h : outsideBand T S := of_decide_eq_true hem
    obtain ⟨h₁,h₂⟩ := _root_.abs_le.mp hw
    rcases h with h | h
    · have he : (49/100 : ℝ)<(T.lo:ℝ)-S.hi := by
        simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub] using
          (Rat.cast_lt.mpr h : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
      exfalso; linarith [ht.1,hs.2]
    · have he : (49/100 : ℝ)<(S.lo:ℝ)-T.hi := by
        simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub] using
          (Rat.cast_lt.mpr h : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
      exfalso; linarith [ht.2,hs.1]
  · exact acceptNear_sound ha ht hs

theorem nearRun_sound {l : Layer} (fuel : Nat) {T S : Bounds} (H : nearRun l T S fuel=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hw : |t-s|≤49/100) : EndBounds l t s := by
  induction fuel generalizing T S with
  | zero => exact earlyNear H ht hs hw
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp H with h | h
    · exact earlyNear h ht hs hw
    · split at h
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases ht with hx | hx
        · exact ih hl hx hs
        · exact ih hr hx hs
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with hx | hx
        · exact ih hl ht hx
        · exact ih hr ht hx

def outerDomain : Bounds := ⟨351/100,22/5⟩
def farDomain : Bounds := ⟨249/100,351/100⟩
def nearDomain : Bounds := ⟨151/100,249/100⟩
def distanceDomain : Bounds := ⟨102/100,2⟩

theorem caps_of_replay {l : Layer}
    (ho : fixedRun l (outerCap l) outerDomain 24=true)
    (hf : fixedRun l (shellCap l) farDomain 24=true)
    (hn : nearRun l nearDomain distanceDomain 32=true) : FiniteCaps l := by
  refine ⟨fun t ht => fixedRun_sound 24 ho ?_,fun t ht => fixedRun_sound 24 hf ?_,
    fun t ht s hs hw => nearRun_sound 32 hn ?_ ?_ hw⟩
  · simpa [outerDomain,Contains] using ht
  · simpa [farDomain,Contains] using ht
  · simpa [nearDomain,Contains] using ht
  · simpa [distanceDomain,Contains] using hs

end DiskCovering.N29.Lower.Classification.TenInnerRadial
