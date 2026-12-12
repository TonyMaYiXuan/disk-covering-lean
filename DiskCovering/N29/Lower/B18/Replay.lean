module

public import DiskCovering.N29.Lower.B18.Leaf
public import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree Set
open scoped BigOperators

@[noinline] def fixedRows (T : Bounds) : Vector AngleRow 40 :=
  Vector.ofFn (fun k => angleRow T (testRadius k))

def markedRowWith (T S : Bounds) (angle : ℚ) (root : Bounds) : MovingRow :=
  ⟨angle, root, max (cornersMax (1/4) 0 S.lo S.hi (T.lo-S.hi) (T.hi-S.lo))
       (cornersMax (1/2) ((49/100)^2/4) S.lo S.hi (projection49 T.lo S.hi) (projection49 T.hi S.lo))⟩

def markedDistance (S : Bounds) : ℚ × Bounds × Bool :=
  let a := proposeAngle (S.lo/2)
  (a, ⟨lowerRoot (1-S.hi^2/4), lowerRoot (1-S.lo^2/4)+1/rootScale⟩,
    Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) a)

def markedRow (T S : Bounds) : MovingRow :=
  let d := markedDistance S
  markedRowWith T S d.1 d.2.1

def acceptFixed (T : Bounds) (cap : ℚ) : Bool :=
  let v := (fixedRows T).get
  decide (paidFixed v ≤ cap) && checkFixed T v

theorem acceptFixed_sound {T : Bounds} {cap : ℚ} (h : acceptFixed T cap=true)
    {t : ℝ} (ht : Contains T t) : fixedMass t ≤ (cap : ℝ) := by
  obtain ⟨hcap,hf⟩ := Bool.and_eq_true_iff.mp h
  exact (fixed_sound hf ht).trans (by exact_mod_cast (of_decide_eq_true hcap))

def acceptNearWith (T S : Bounds) (fixed : ℚ × Bool)
    (moving : ℚ × Bounds × Bool) : Bool :=
  let M := markedRowWith T S moving.1 moving.2.1
  (decide (fixed.1 + paidMoving M ≤ markedCap) && fixed.2) &&
    (checkMovingNumeric M T S && moving.2.2)

@[noinline] def nearFixed (T : Bounds) : ℚ × Bool :=
  let v := (fixedRows T).get
  (paidFixed v, checkFixed T v)

def acceptNear (T S : Bounds) : Bool :=
  acceptNearWith T S (nearFixed T) (markedDistance S)

def EndBounds (t s : ℝ) : Prop :=
  fixedMass t + movingMass t s ((t-s)^2) ≤ (markedCap : ℝ) ∧
  fixedMass t + movingMass t s ((49/100 : ℝ)^2) ≤ (markedCap : ℝ)

theorem acceptNear_sound {T S : Bounds} (h : acceptNear T S=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) : EndBounds t s := by
  have parts (fixed : ℚ × Bool) (moving : ℚ × Bounds × Bool)
      (ok : acceptNearWith T S fixed moving = true) :
      let row := markedRowWith T S moving.1 moving.2.1
      fixed.1 + paidMoving row ≤ markedCap ∧ fixed.2 = true ∧
      (checkMovingNumeric row T S && moving.2.2) = true := by
    unfold acceptNearWith at ok
    obtain ⟨hfixed, hmoving⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hcost, hrows⟩ := Bool.and_eq_true_iff.mp hfixed
    exact ⟨of_decide_eq_true hcost, hrows, hmoving⟩
  unfold acceptNear at h
  obtain ⟨hcap, hf, hm⟩ := parts (nearFixed T) (markedDistance S) h
  have hf' : checkFixed T (fixedRows T).get = true := by simpa only [nearFixed] using hf
  have hm' : checkMoving (markedRow T S) T S = true := by
    simpa only [checkMoving, markedRow, markedRowWith, markedDistance] using hm
  have hC : (paidFixed (fixedRows T).get : ℝ) + (paidMoving (markedRow T S) : ℝ) ≤ (markedCap : ℝ) := by
    simpa only [nearFixed, markedRow, Rat.cast_add] using (Rat.cast_le (K := ℝ)).2 hcap
  have hF := fixed_sound hf' ht
  obtain ⟨ha, hb⟩ := moving_sound (markedRow T S) hm' ht hs
  exact ⟨(add_le_add hF ha).trans hC,(add_le_add hF hb).trans hC⟩

def fixedRun (cap : ℚ) (T : Bounds) : Nat → Bool
  | 0 => acceptFixed T cap
  | k+1 => acceptFixed T cap || (fixedRun cap (leftHalf T) k && fixedRun cap (rightHalf T) k)

theorem fixedRun_sound {cap : ℚ} (fuel : Nat) {T : Bounds} (H : fixedRun cap T fuel=true)
    {t : ℝ} (ht : Contains T t) : fixedMass t ≤ (cap : ℝ) := by
  induction fuel generalizing T with
  | zero => exact acceptFixed_sound H ht
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp H with ha | hb
    · exact acceptFixed_sound ha ht
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hb
      rcases midpoint_cases ht with hx | hx
      · exact ih hl hx
      · exact ih hr hx

def nearRun (T S : Bounds) : Nat → Bool
  | 0 => decide (outsideBand T S) || acceptNear T S
  | k+1 => (decide (outsideBand T S) || acceptNear T S) ||
    (if S.hi-S.lo ≤ T.hi-T.lo then nearRun (leftHalf T) S k && nearRun (rightHalf T) S k
     else nearRun T (leftHalf S) k && nearRun T (rightHalf S) k)

/-! The fixed-circle tariff depends only on the radial interval. The moving
angle and square-root bracket depend only on the distance interval. The
corner checks still see the entire rectangle at every accepted leaf. -/
abbrev IntervalMemo (α : Type) := Std.HashMap (ℚ × ℚ) α

def endPoints (T : Bounds) : ℚ × ℚ := (T.lo, T.hi)

private def memoValid {α : Type} (f : Bounds → α) (m : IntervalMemo α) : Prop :=
  ∀ T a, m[endPoints T]? = some a → a = f T

def memoValue {α : Type} (f : Bounds → α) (m : IntervalMemo α) (T : Bounds) :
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

abbrev NearMemo := IntervalMemo (ℚ × Bool) × IntervalMemo (ℚ × Bounds × Bool)

private def nearValid (memo : NearMemo) : Prop :=
  memoValid nearFixed memo.1 ∧ memoValid markedDistance memo.2

def earlyWith (T S : Bounds) (m : NearMemo) : Bool × NearMemo :=
  if outsideBand T S then (true, m)
  else
    let f := memoValue nearFixed m.1 T
    let d := memoValue markedDistance m.2 S
    (acceptNearWith T S f.1 d.1, (f.2, d.2))

private theorem earlyWith_spec (T S : Bounds) (m : NearMemo) (valid : nearValid m) :
    (earlyWith T S m).1 = (decide (outsideBand T S) || acceptNear T S) ∧
      nearValid (earlyWith T S m).2 := by
  by_cases h : outsideBand T S
  · simpa [earlyWith, h] using valid
  · obtain ⟨hf, vf⟩ := memoValue_spec nearFixed m.1 T valid.1
    obtain ⟨hd, vd⟩ := memoValue_spec markedDistance m.2 S valid.2
    simpa [earlyWith, h, hf, hd, acceptNear, nearValid] using And.intro vf vd

def nearRunMemo (T S : Bounds) (m : NearMemo) : Nat → Bool × NearMemo
  | 0 => earlyWith T S m
  | k+1 =>
    let (ok, m) := earlyWith T S m
    if ok then (true, m)
    else
      let radial := S.hi-S.lo ≤ T.hi-T.lo
      let (lo, m) := if radial then nearRunMemo (leftHalf T) S m k
        else nearRunMemo T (leftHalf S) m k
      if lo then
        if radial then nearRunMemo (rightHalf T) S m k
        else nearRunMemo T (rightHalf S) m k
      else (false, m)

private theorem nearRunMemo_spec (fuel : Nat) (T S : Bounds) (m : NearMemo) (valid : nearValid m) :
    (nearRunMemo T S m fuel).1 = nearRun T S fuel ∧
      nearValid (nearRunMemo T S m fuel).2 := by
  induction fuel generalizing T S m with
  | zero => exact earlyWith_spec T S m valid
  | succ k ih =>
    obtain ⟨he, ve⟩ := earlyWith_spec T S m valid
    by_cases early : (earlyWith T S m).1 = true
    · have hit := he.symm.trans early
      simpa [nearRunMemo, nearRun, early, hit] using ve
    · have miss := Bool.eq_false_iff.mpr early
      have miss' := he.symm.trans miss
      by_cases radial : S.hi-S.lo ≤ T.hi-T.lo
      · obtain ⟨hl, vl⟩ := ih (leftHalf T) S _ ve
        by_cases left : (nearRunMemo (leftHalf T) S (earlyWith T S m).2 k).1 = true
        · have hit := hl.symm.trans left
          simpa [nearRunMemo, nearRun, miss, miss', radial, left, hit] using
            ih (rightHalf T) S _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [nearRunMemo, nearRun, miss, miss', radial, fail, hl.symm.trans fail] using vl
      · obtain ⟨hl, vl⟩ := ih T (leftHalf S) _ ve
        by_cases left : (nearRunMemo T (leftHalf S) (earlyWith T S m).2 k).1 = true
        · have hit := hl.symm.trans left
          simpa [nearRunMemo, nearRun, miss, miss', radial, left, hit] using
            ih T (rightHalf S) _ vl
        · have fail := Bool.eq_false_iff.mpr left
          simpa [nearRunMemo, nearRun, miss, miss', radial, fail, hl.symm.trans fail] using vl

def nearRunExecutable (T S : Bounds) (fuel : Nat) : Bool :=
  (nearRunMemo T S (∅, ∅) fuel).1

@[csimp] theorem nearRun_eq_with : nearRun = nearRunExecutable := by
  funext T S fuel
  exact (nearRunMemo_spec fuel T S (∅, ∅) (by simp [nearValid, memoValid])).1.symm

private theorem earlyNear {T S : Bounds}
    (H : (decide (outsideBand T S) || acceptNear T S)=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hw : |t-s|≤49/100) : EndBounds t s := by
  rcases Bool.or_eq_true_iff.mp H with hem | ha
  · have h : outsideBand T S := of_decide_eq_true hem
    obtain ⟨h₁,h₂⟩ := _root_.abs_le.mp hw
    have lift {a b : ℚ} (h : 49/100 < a-b) : (49/100 : ℝ) < (a:ℝ)-b := by
      have he : ((49/100 : ℚ) : ℝ) < ((a-b : ℚ) : ℝ) := by exact_mod_cast h
      push_cast at he
      exact he
    rcases h with h | h
    · have he := lift h
      exfalso; linarith [ht.1,hs.2]
    · have he := lift h
      exfalso; linarith [ht.2,hs.1]
  · exact acceptNear_sound ha ht hs

theorem nearRun_sound (fuel : Nat) {T S : Bounds} (H : nearRun T S fuel=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hw : |t-s|≤49/100) : EndBounds t s := by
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


def fixedDomain : Bounds := ⟨151/100,351/100⟩

theorem caps_of_replay
    (ho : fixedRun outerCap outerDomain 24=true) (hf : fixedRun fixedCap fixedDomain 24=true)
    (hn : nearRun nearDomain distanceDomain 32=true) : FiniteCaps := by
  refine ⟨fun t ht => fixedRun_sound 24 ho ?_,fun t ht => fixedRun_sound 24 hf ?_,
    fun t ht s hs hw => nearRun_sound 32 hn ?_ ?_ hw⟩
  · simpa [outerDomain,Contains] using ht
  · simpa [fixedDomain,Contains] using ht
  · simpa [nearDomain,Contains] using ht
  · simpa [distanceDomain,Contains] using hs

end DiskCovering.N29.Lower.B18.Classification.Eighteen
