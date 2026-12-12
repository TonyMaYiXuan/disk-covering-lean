module

public import DiskCovering.N29.Lower.Classification.SmallDeepData
meta import DiskCovering.N29.Lower.Classification.SmallDeepData

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SmallDeep
open Geometry.Basic (length sqNorm)
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree Set
open scoped BigOperators

noncomputable def mass (t : ℝ) := ∑ k,(weight k : ℝ)*beta (B18.Classification.Eighteen.testRadius k) t
def paid (v : B18.Classification.Eighteen.FixedRow) : ℚ := ∑ k,weight k*(v k).upper

theorem paid_sound {T : Bounds} {v : B18.Classification.Eighteen.FixedRow} (H : B18.Classification.Eighteen.checkFixed T v=true)
    {t : ℝ} (ht : Contains T t) : mass t≤(paid v : ℝ) := by
  unfold B18.Classification.Eighteen.checkFixed at H
  have checks : ∀ k,(v k).check T (B18.Classification.Eighteen.testRadius k)=true := of_decide_eq_true H
  simp only [mass,paid,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ((v k).sound (checks k) ht)
    (by exact_mod_cast valid.1 k))

def acceptFixed (T : Bounds) (cap : ℚ) : Bool :=
  let v := (B18.Classification.Eighteen.fixedRows T).get
  decide (paid v≤cap) && B18.Classification.Eighteen.checkFixed T v

theorem acceptFixed_sound {T : Bounds} {cap : ℚ} (h : acceptFixed T cap=true)
    {t : ℝ} (ht : Contains T t) : mass t≤(cap : ℝ) := by
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp h
  exact (paid_sound hv ht).trans (by exact_mod_cast (of_decide_eq_true hc))

def acceptNear (T S : Bounds) : Bool :=
  let v := (B18.Classification.Eighteen.fixedRows T).get
  let M := B18.Classification.Eighteen.markedRow T S
  (decide (paid v+mu/B18.Classification.Eighteen.lam*B18.Classification.Eighteen.paidMoving M≤shellCap) && B18.Classification.Eighteen.checkFixed T v) &&
    B18.Classification.Eighteen.checkMoving M T S

def EndBounds (t s : ℝ) : Prop :=
  mass t+(mu : ℝ)*capMass (-2) 1 t s ((t-s)^2)≤(shellCap : ℝ) ∧
  mass t+(mu : ℝ)*capMass (-2) 1 t s ((49/100 : ℝ)^2)≤(shellCap : ℝ)

theorem acceptNear_sound {T S : Bounds} (h : acceptNear T S=true) {t s : ℝ}
    (ht : Contains T t) (hs : Contains S s) : EndBounds t s := by
  obtain ⟨h',hm⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp h'
  let M := B18.Classification.Eighteen.markedRow T S
  have bound : (paid (B18.Classification.Eighteen.fixedRows T).get : ℝ)+(mu : ℝ)/(B18.Classification.Eighteen.lam : ℝ)*(B18.Classification.Eighteen.paidMoving M : ℝ)
      ≤(shellCap : ℝ) := by exact_mod_cast (of_decide_eq_true hc)
  have scale {y : ℝ} (h : B18.Classification.Eighteen.movingMass t s y ≤ (B18.Classification.Eighteen.paidMoving M : ℝ)) :
      (mu : ℝ)*capMass (-2) 1 t s y≤(mu : ℝ)/(B18.Classification.Eighteen.lam : ℝ)*(B18.Classification.Eighteen.paidMoving M : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left h
      (show 0≤(mu : ℝ)/(B18.Classification.Eighteen.lam : ℝ) by norm_num [mu,B18.Classification.Eighteen.lam])
    simpa only [B18.Classification.Eighteen.movingMass,←mul_assoc,div_mul_cancel₀ _ (show (B18.Classification.Eighteen.lam:ℝ)≠0 by norm_num [B18.Classification.Eighteen.lam])] using hh
  obtain ⟨ha,hb⟩ := B18.Classification.Eighteen.moving_sound M hm ht hs
  exact ⟨(add_le_add (paid_sound hv ht) (scale ha)).trans bound,
    (add_le_add (paid_sound hv ht) (scale hb)).trans bound⟩

def fixedRun (cap : ℚ) (T : Bounds) : Nat → Bool
  | 0 => acceptFixed T cap
  | k+1 => acceptFixed T cap || (fixedRun cap (leftHalf T) k && fixedRun cap (rightHalf T) k)

theorem fixedRun_sound {cap : ℚ} (fuel : Nat) {T : Bounds} (H : fixedRun cap T fuel=true)
    {t : ℝ} (ht : Contains T t) : mass t ≤ (cap : ℝ) := by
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

private theorem earlyNear {T S : Bounds}
    (H : (decide (outsideBand T S) || acceptNear T S)=true)
    {t s : ℝ} (ht : Contains T t) (hs : Contains S s) (hw : |t-s|≤49/100) : EndBounds t s := by
  rcases Bool.or_eq_true_iff.mp H with hem | ha
  · have h : outsideBand T S := of_decide_eq_true hem
    obtain ⟨h₁,h₂⟩ := _root_.abs_le.mp hw
    rcases h with h | h
    · have he : (49/100 : ℝ)<(T.lo:ℝ)-S.hi := by
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 h
      exfalso; linarith [ht.1,hs.2]
    · have he : (49/100 : ℝ)<(S.lo:ℝ)-T.hi := by
        simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 h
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

def farDomain : Bounds := ⟨249/100,351/100⟩

set_option maxRecDepth 8192 in
theorem outer_closed : fixedRun outerCap outerDomain 32=true := by native_decide
set_option maxRecDepth 8192 in
theorem far_closed : fixedRun shellCap farDomain 32=true := by native_decide
set_option maxRecDepth 8192 in
theorem near_closed : nearRun nearDomain distanceDomain 32=true := by native_decide

theorem outer_bound {t : ℝ} (ht : 351/100≤t) : mass t≤(outerCap : ℝ) := by
  have box {u : ℝ} (hu : u∈Icc (351/100 : ℝ) (22/5)) : mass u≤(outerCap : ℝ) :=
    fixedRun_sound 32 outer_closed (by simpa [Contains,outerDomain] using hu)
  by_cases h : t≤22/5
  · exact box ⟨ht,h⟩
  apply le_trans _ (box ⟨by norm_num,le_rfl⟩)
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨lo,hi,_⟩ := B18.Classification.Eighteen.prices_valid.1 k
  exact mul_le_mul_of_nonneg_left (B18.Classification.Eighteen.beta_tail
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 lo)
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hi)
    (le_of_not_ge h)) (by exact_mod_cast valid.1 k)

theorem marked_bound {S X : Point} (ht : 151/100≤length S) (hx : length X≤49/100) :
    mass (length S)+(mu : ℝ)*capMass (-2) 1 (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X)≤(shellCap : ℝ) := by
  apply B18.Classification.Eighteen.marked_of_endpoints (by norm_num [mu]) _ _ ht hx
  · intro t hl
    by_cases h : 351/100≤t
    · exact (outer_bound h).trans (by norm_num [outerCap,shellCap])
    · exact fixedRun_sound 32 far_closed (by
        simpa [Contains,farDomain] using And.intro hl (le_of_not_ge h))
  · intro t ht s hs hw
    exact nearRun_sound 32 near_closed (by simpa [Contains,nearDomain] using ht)
      (by simpa [Contains,distanceDomain] using hs) hw

end DiskCovering.N29.Lower.Classification.SmallDeep
