module

public import DiskCovering.N26.Lower.Residual.StarRadical
public import DiskCovering.Geometry.Circle.HarmonicCapEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Envelope

open Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapEnvelope DiskCovering.N26.Lower.Residual.Star.Radical
noncomputable section

abbrev E : ℚ := 74/100
abbrev b : ℚ := -3/2

def productSquare (x : Bounds) := mulBounds x x

def upperAt (t s : Bounds) (maximum : Bool) : ℚ :=
  let y := if maximum then pointBounds (E^2) else productSquare (subBounds t s)
  let w := if maximum then
    mulBounds (subBounds (subBounds (productSquare t) (productSquare s)) y)
      (scaleBounds (reciprocal s) (1/2))
    else subBounds t s
  let body := addBounds (scaleBounds w b)
    (mulBounds s (subBounds (productSquare w) (scaleBounds y (1/2))))
  let root := rootI (subBounds (pointBounds 1) (scaleBounds (productSquare s) (1/4)))
  arccosUp (s.lo/2)+(mulBounds root body).hi

private theorem scale_mem {a : Bounds} {x : ℝ} (h : Contains a x) (k : ℚ) :
    Contains (scaleBounds a k) (x*(k:ℝ)) := mulBounds_contains h (pointBounds_contains k)

private theorem sq_mem {a : Bounds} {x : ℝ} (h : Contains a x) :
    Contains (productSquare a) (x^2) := by simpa only [productSquare,pow_two] using mulBounds_contains h h

theorem upperAt_sound {t s : Bounds} {T S : ℝ}
    (ht : Contains t T) (hs : Contains s S) (sp : 0<s.lo) (high : Bool) :
    capMass (b:ℝ) 1 T S (if high then (E:ℝ)^2 else (T-S)^2) ≤ (upperAt t s high:ℝ) := by
  let Y := if high then pointBounds (E^2) else productSquare (subBounds t s)
  let y := if high then (E:ℝ)^2 else (T-S)^2
  let W := if high then mulBounds (subBounds (subBounds (productSquare t) (productSquare s)) Y)
      (scaleBounds (reciprocal s) (1/2)) else subBounds t s
  let w := (T^2-S^2-y)/(2*S)
  have sp' : (0:ℝ)<s.lo := by exact_mod_cast sp
  have sPos := sp'.trans_le hs.1
  have hy : Contains Y y := by
    cases high
    · exact sq_mem (subBounds_contains ht hs)
    · change Contains (pointBounds (E^2)) ((E:ℝ)^2)
      have square := pointBounds_contains (E^2)
      push_cast at square
      simpa only [E,Rat.cast_div,Rat.cast_ofNat] using square
  have hw : Contains W w := by
    cases high
    · have e : w=T-S := by
        dsimp [w,y]
        field_simp [sPos.ne']
        ring
      rw [e]; exact subBounds_contains ht hs
    · have e := mulBounds_contains (subBounds_contains (subBounds_contains (sq_mem ht) (sq_mem hs)) hy)
        (scale_mem (reciprocal_sound sp hs) (1/2))
      change Contains
        (mulBounds (subBounds (subBounds (productSquare t) (productSquare s)) Y)
          (scaleBounds (reciprocal s) (1/2))) w
      have coord : w = (T^2-S^2-y)*(1/S*((1/2:ℚ):ℝ)) := by
        dsimp only [w]
        push_cast
        ring
      exact coord ▸ e
  have hb := addBounds_contains (scale_mem hw b) (mulBounds_contains hs
    (subBounds_contains (sq_mem hw) (scale_mem hy (1/2))))
  have hrad := rootI_sound (subBounds_contains (pointBounds_contains 1) (scale_mem (sq_mem hs) (1/4)))
  have cost := (mulBounds_contains hrad hb).2
  have a := arccosUp_sound (x:=s.lo/2) (y:=S/2) (by push_cast; linarith only [hs.1])
  unfold capMass upperAt
  dsimp only [w,y] at cost
  push_cast at cost ⊢
  convert add_le_add a cost using 1
  ring_nf

def smallTree (test : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0,l,h => test l h
  | k+1,l,h => test l h || (smallTree test k l ((l+h)/2) && smallTree test k ((l+h)/2) h)

theorem smallTree_sound {test : ℚ → ℚ → Bool} {P : ℝ → Prop}
    (step : ∀ {l h},test l h=true → ∀ x,Contains ⟨l,h⟩ x → P x)
    {k l h} (check : smallTree test k l h=true) {x : ℝ} (hx : Contains ⟨l,h⟩ x) : P x := by
  induction k generalizing l h with
  | zero => exact step check x hx
  | succ k ih =>
    simp only [smallTree,Bool.or_eq_true,Bool.and_eq_true] at check
    rcases check with leaf|⟨left,right⟩
    · exact step leaf x hx
    · by_cases hm : x≤(((l+h)/2:ℚ):ℝ)
      · exact ih left ⟨hx.1,hm⟩
      · exact ih right ⟨(le_of_not_ge hm),hx.2⟩

def starCheck (t : Bounds) (limit : ℚ) : Bool :=
  smallTree (fun l h =>
    let s : Bounds := ⟨l,h⟩
    decide (0<l ∧ upperAt t s false≤limit ∧ upperAt t s true≤limit))
    21 (t.lo-E) (min 2 (t.hi+E))

theorem starCheck_sound {t : Bounds} {limit : ℚ} (ck : starCheck t limit=true)
    {T S X : ℝ} (ht : Contains t T) (pos : 0<S) (sx : 0≤X)
    (xcap : X≤(E:ℝ)) (triangle : |T-S|≤X) (physical : S≤2) :
    capMass (b:ℝ) 1 T S (X^2) ≤ (limit:ℝ) := by
  have span := abs_le.mp triangle
  have xcap' : X ≤ (74/100:ℝ) := by simpa only [E,Rat.cast_div,Rat.cast_ofNat] using xcap
  have hs : Contains ⟨t.lo-E,min 2 (t.hi+E)⟩ S := by
    constructor <;> dsimp <;> push_cast
    · linarith only [ht.1,span.2,xcap']
    · exact le_min physical (by linarith only [ht.2,span.1,xcap'])
  refine (smallTree_sound (P:=fun u => u=S → capMass (b:ℝ) 1 T u (X^2)≤(limit:ℝ)) ?_ ck hs) rfl
  intro l h ok u hu heq
  obtain ⟨lpos,b0,b1⟩ := of_decide_eq_true ok
  subst u
  apply capMass_le_of_y_endpoints (by norm_num) pos
      (low:=(T-S)^2) (high:=(E:ℝ)^2)
  · exact ⟨by nlinarith only [sq_abs (T-S),mul_self_le_mul_self (abs_nonneg _) triangle],
        by nlinarith only [mul_self_le_mul_self sx xcap]⟩
  · exact (upperAt_sound ht hu lpos false).trans (by exact_mod_cast b0)
  · exact (upperAt_sound ht hu lpos true).trans (by exact_mod_cast b1)

end
end DiskCovering.N26.Lower.Residual.Star.Envelope
