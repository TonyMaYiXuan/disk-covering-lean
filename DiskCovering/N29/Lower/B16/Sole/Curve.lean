module

public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
meta import DiskCovering.N29.Lower.B16.Sole.RimMeasure

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree Geometry.Rod.TwoLayerBoundaryCount B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide

def left (k : Kind) : ℚ := q-3+kindRadius k-1
def right (k : Kind) : ℚ := kindRadius k+1+E
def knot (k : Kind) (i : ℕ) : ℚ := left k+(right k-left k)*i/420
def cell (k : Kind) (i : Fin 420) : Bounds := ⟨knot k i.val,knot k (i.val+1)⟩
def distances (k : Kind) (T : Bounds) : Bounds := ⟨T.lo-E,min (kindRadius k+1) (T.hi+E)⟩
def price (k : Kind) (i : Fin 420) : ℚ := (((prices k).get (i.castLE (by decide)) : ℕ):ℚ)/100000
def away (T S : Bounds) := decide (E<T.lo-S.hi ∨ E<S.lo-T.hi)
def run (c cap : ℚ) (T S : Bounds) : Nat→Bool
  | 0 => away T S || paid c cap T S
  | j+1 => (away T S || paid c cap T S) ||
    (if T.hi-T.lo>S.hi-S.lo then run c cap (leftHalf T) S j && run c cap (rightHalf T) S j
     else run c cap T (leftHalf S) j && run c cap T (rightHalf S) j)
def check (k : Kind) (i : Fin 420) (fuel : Nat) :=
  run (kindRadius k) (price k i) (cell k i) (distances k (cell k i)) fuel

set_option maxRecDepth 10000 in
theorem samples : check .shell sample (testDepth .shell)=true ∧ check .provider sample (testDepth .provider)=true := by native_decide

theorem run_sound {c cap : ℚ} {t s y : ℝ} (lo : (t-s)^2≤y) (hi : y≤(E:ℝ)^2)
    (within : |t-s|≤(E:ℝ)) {T S : Bounds} (ht : Contains T t) (hs : Contains S s)
    (fuel : Nat) (ok : run c cap T S fuel=true) : footprint t s y c≤(cap:ℝ) := by
  have base {T S : Bounds} (ht : Contains T t) (hs : Contains S s)
      (h : (away T S || paid c cap T S)=true) : footprint t s y c≤(cap:ℝ) := by
    rcases Bool.or_eq_true_iff.mp h with off|paid
    · rcases of_decide_eq_true off with a|a
      · have bad : (E:ℝ)<(T.lo:ℝ)-S.hi:=by exact_mod_cast a
        linarith only [ht.1,hs.2,(abs_le.mp within).2,bad]
      · have bad : (E:ℝ)<(S.lo:ℝ)-T.hi:=by exact_mod_cast a
        linarith only [ht.2,hs.1,(abs_le.mp within).1,bad]
    · exact paid_sound paid ht hs lo hi
  induction fuel generalizing T S with
  | zero=>exact base ht hs ok
  | succ j ih=>
    rcases Bool.or_eq_true_iff.mp ok with done_|more
    · exact base ht hs done_
    · split at more
      · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp more
        rcases midpoint_cases ht with h|h
        · exact ih h hs a
        · exact ih h hs b
      · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp more
        rcases midpoint_cases hs with h|h
        · exact ih ht h a
        · exact ih ht h b

theorem no_arc {c s : ℝ} (one : 1≤c) (far : 1+c≤s) (t y : ℝ) : footprint t s y c=0 := by
  have pos : 0<s:=by linarith
  have big : 1≤threshold s c := by
    unfold threshold;apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0≤s-1-c by linarith) (show 0≤s-1+c by linarith)]
  have root : Real.sqrt (1-(threshold s c)^2)=0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg (threshold s c-1)])
  simp [footprint,Real.arccos_of_one_le big,root]

theorem metric (X Y : Point) (hx : length X≤(E:ℝ)) :
    let t:=length Y;let s:=length (vsub Y X);let y:=sqNorm X
    |t-s|≤(E:ℝ) ∧ (t-s)^2≤y ∧ y≤(E:ℝ)^2 := by
  let t:=length Y;let s:=length (vsub Y X)
  have a : t≤s+length X:=by simpa only [length_vsub_zero] using length_vsub_triangle Y X (0,0)
  have b : s≤t+length X:=by simpa only [length_vsub_zero,length_zero_vsub] using length_vsub_triangle Y (0,0) X
  have ab : |t-s|≤length X:=abs_le.mpr ⟨by linarith,by linarith⟩
  have sq:=pow_le_pow_left₀ (abs_nonneg _) ab 2
  rw [sq_abs,length_sq] at sq
  exact ⟨ab.trans hx,sq,(length_sq X) ▸ pow_le_pow_left₀ (length_nonneg X) hx 2⟩

theorem physical (X Y : Point) (hx : length X≤(E:ℝ)) (k : Kind) (i : Fin 420) (fuel : Nat)
    (ok : check k i fuel=true) (inCell : Contains (cell k i) (length Y)) :
    radialMass X Y (kindRadius k)≤(price k i:ℝ) := by
  let c:ℝ:=kindRadius k
  let s:=length (vsub Y X)
  let t:=length Y
  have one : 1≤c:=by cases k <;> norm_num [c,kindRadius]
  obtain ⟨within,lo,hi⟩:=metric X Y hx
  by_cases far : 1+c≤s
  · change footprint t s (sqNorm X) c≤_
    rw [no_arc one far]
    unfold price;positivity
  have sd : Contains (distances k (cell k i)) s := by
    obtain ⟨l,h⟩:=abs_le.mp within
    constructor <;> dsimp only [distances] <;> push_cast
    · linarith only [inCell.1,h]
    · exact le_min (by change s≤c+1;linarith only [lt_of_not_ge far]) (by linarith only [inCell.2,l])
  exact run_sound lo hi within inCell sd fuel ok

noncomputable section
open scoped Classical
/-- Debit only an audited original cell; the remaining cells retain their exact harmonic masses. -/
def debit (k : Kind) (X Y : Point) : ℝ :=
  if Contains (cell k sample) (length Y) then (price k sample:ℝ) else radialMass X Y (kindRadius k)

theorem debit_upper (X Y : Point) (hx : length X≤(E:ℝ)) (k : Kind) :
    radialMass X Y (kindRadius k)≤debit k X Y := by
  classical
  unfold debit
  split
  · rename_i inside
    exact physical X Y hx k sample (testDepth k) (by cases k <;> first | exact samples.1 | exact samples.2) inside
  · rfl
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve
