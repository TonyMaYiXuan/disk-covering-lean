module

public import DiskCovering.N24.Lower.B15.Radial.SevenHessian.AllCorners
public import DiskCovering.N24.Lower.B15.Radial.SevenResponsibility
public import DiskCovering.Energy.Simplex.QuinticSimplex
public import DiskCovering.Exact.Interval.HighPrecisionTrig
public import DiskCovering.Exact.Interval.IntervalPositiveInverse
meta import DiskCovering.N24.Lower.B15.Radial.SevenHessian.AllCorners
meta import DiskCovering.N24.Lower.B15.Radial.SevenResponsibility
meta import DiskCovering.Energy.Simplex.QuinticSimplex
meta import DiskCovering.Exact.Interval.HighPrecisionTrig

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenHessian
open DiskCovering.Geometry.Basic (length)
open Exact.Interval Energy.Simplex.QuinticSimplex DiskCovering.N24.Lower.B15.Radial.SevenResponseData
open scoped BigOperators
noncomputable section

abbrev Pattern := Fin 5 → Bool
def sgn (b : Bool) : Int := if b then -1 else 1
def pattern (m : Pair) (v : Index) : Pattern := fun j => inside m (v j)
def tally (u : Pattern) := ((List.ofFn u).filter id).length
def pick (m : Pair) (f : Bool) (n : ℕ) : Int :=
  sourceWords.getD (14+12*m.val+2*n+(if f then 1 else 0)) 0
def angleInt (m : Pair) (f : Bool) (v : Index) : Int := if f then (trig v m).2 else (trig v m).1
theorem pick_eq (m : Pair) (f : Bool) (v : Index) :
    angleInt m f v=pick m f (tally (pattern m v)) := by
  have cnt : tally (pattern m v)=multiplicity v m := by
    simp only [tally,multiplicity,List.ofFn_eq_map,List.filter_map,List.length_map]
    rfl
  cases f <;> simp [angleInt,pick,trig,cnt,Nat.add_assoc]

def width : ℝ := (7*(201/200)-2*Real.pi)/2
def widthBox : Bounds := scaleBounds (subBounds (pointBounds (7*(201/200))) (scaleBounds Exact.Interval.HighPrecisionTrig.piBounds 2)) (1/2)
theorem width_mem : Contains widthBox width := by
  have h := scaleBounds_contains (subBounds_contains (pointBounds_contains (7*(201/200)))
    (scaleBounds_contains Exact.Interval.HighPrecisionTrig.piBounds_contains 2)) (1/2)
  convert h using 1 <;> push_cast [widthBox,width] <;> ring_nf

theorem width_nonneg : 0≤width := by
  dsimp [width]; linarith [Real.pi_lt_d2]

def centerQ (m : Pair) : ℚ := (201/200)*(((pair m).2.val:ℚ)-(pair m).1.val-7/2)
def center (m : Pair) (f : Bool) : ℝ := (centerQ m:ℝ)+(if f then Real.pi/2 else Real.pi)
def shift (m : Pair) (i : Port) : ℝ := (sgn (inside m i):ℝ)*width
def cosQ (r : ℚ) : Bounds := ⟨(Exact.Interval.RationalTrig.cosRadianBounds r).1,(Exact.Interval.RationalTrig.cosRadianBounds r).2⟩
def sinQ (r : ℚ) : Bounds := ⟨(Exact.Interval.RationalTrig.sinRadianBounds r).1,(Exact.Interval.RationalTrig.sinRadianBounds r).2⟩
def centerCos (m : Pair) (f : Bool) := scaleBounds (if f then sinQ (centerQ m) else cosQ (centerQ m)) (-1)
def negCenterSin (m : Pair) (f : Bool) :=
  if f then scaleBounds (cosQ (centerQ m)) (-1) else sinQ (centerQ m)
private theorem center_mem (m : Pair) (f : Bool) :
    Contains (centerCos m f) (Real.cos (center m f)) ∧ Contains (negCenterSin m f) (-Real.sin (center m f)) := by
  have bounded : ∀ m : Pair, |centerQ m|≤7 := by native_decide
  have cc : Contains (cosQ (centerQ m)) (Real.cos (centerQ m)) := Exact.Interval.RationalTrig.cosRadian_enclosed _ (bounded m)
  have ss : Contains (sinQ (centerQ m)) (Real.sin (centerQ m)) := Exact.Interval.RationalTrig.sinRadian_enclosed _ (bounded m)
  cases f
  · simpa [centerCos,negCenterSin,center] using And.intro (scaleBounds_contains cc (-1)) ss
  · simpa [centerCos,negCenterSin,center,Real.cos_add,Real.sin_add] using And.intro
      (scaleBounds_contains ss (-1)) (scaleBounds_contains cc (-1))

def e1 (a b c d e : Int) := a+b+c+d+e
def e2 (a b c d e : Int) := a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e
def e3 (a b c d e : Int) := a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e
def e4 (a b c d e : Int) := a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e
def e5 (a b c d e : Int) := a*b*c*d*e

def sym (u : Pattern) (f : Int → Int → Int → Int → Int → Int) : Int :=
  f (sgn (u 0)) (sgn (u 1)) (sgn (u 2)) (sgn (u 3)) (sgn (u 4))

noncomputable def cosPolar (R : ℝ) (u : Pattern) : ℝ := 1-(sym u e2:ℝ)*R^2/20+(sym u e4:ℝ)*R^4/120
noncomputable def sinPolar (R : ℝ) (u : Pattern) : ℝ := (sym u e1:ℝ)*R/5-(sym u e3:ℝ)*R^3/60+(sym u e5:ℝ)*R^5/120

def cosBox (p : Bounds) (u : Pattern) : Bounds :=
  addBounds (subBounds (pointBounds 1) (scaleBounds (nonnegativePowBounds p 2) ((sym u e2:ℚ)/20)))
    (scaleBounds (nonnegativePowBounds p 4) ((sym u e4:ℚ)/120))

def sinBox (p : Bounds) (u : Pattern) : Bounds :=
  addBounds (subBounds (scaleBounds p ((sym u e1:ℚ)/5))
      (scaleBounds (nonnegativePowBounds p 3) ((sym u e3:ℚ)/60)))
    (scaleBounds (nonnegativePowBounds p 5) ((sym u e5:ℚ)/120))

theorem polar_boxes {p : Bounds} {R : ℝ} (h : Contains p R) (hp : 0≤p.lo) (u : Pattern) :
    Contains (cosBox p u) (cosPolar R u) ∧ Contains (sinBox p u) (sinPolar R u) := by
  have hc := addBounds_contains (subBounds_contains (pointBounds_contains 1)
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 2) ((sym u e2:ℚ)/20)))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 4) ((sym u e4:ℚ)/120))
  have hs := addBounds_contains (subBounds_contains (scaleBounds_contains h ((sym u e1:ℚ)/5))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 3) ((sym u e3:ℚ)/60)))
    (scaleBounds_contains (nonnegativePowBounds_contains hp h 5) ((sym u e5:ℚ)/120))
  refine ⟨?_,?_⟩
  · convert hc using 1
    all_goals first | rfl | (push_cast [cosPolar]; ring)
  · convert hs using 1
    all_goals first | rfl | (push_cast [sinPolar]; ring)


def polarBox (m : Pair) (f : Bool) (u : Pattern) : Bounds :=
  addBounds (mulBounds (centerCos m f) (cosBox widthBox u))
    (mulBounds (negCenterSin m f) (sinBox widthBox u))
def closes (m : Pair) (f : Bool) (u : Pattern) : Bool :=
  let n := (pick m f (tally u):ℚ)/10^12
  let b := polarBox m f u
  decide (n-1/10^7≤b.lo ∧ b.hi≤n+1/10^7)

private theorem valid (m : Pair) : ∀ (f : Bool) (u : Pattern),closes m f u=true := by
  have h : ∀ (m : Pair) (f : Bool) (u : Pattern), closes m f u=true := by native_decide
  exact h m

theorem rounded_polar (m : Pair) (f : Bool) (u : Pattern) :
    |(pick m f (tally u):ℝ)/10^12 -
      (Real.cos (center m f)*cosPolar width u-Real.sin (center m f)*sinPolar width u)|≤1/10^7 := by
  obtain ⟨cc,cs⟩ := center_mem m f
  obtain ⟨pc,ps⟩ := polar_boxes width_mem (by native_decide : 0≤widthBox.lo) u
  have b := addBounds_contains (mulBounds_contains cc pc) (mulBounds_contains cs ps)
  have h := of_decide_eq_true (valid m f u)
  change (pick m f (tally u):ℚ)/10^12-1/10^7≤(polarBox m f u).lo ∧
    (polarBox m f u).hi≤(pick m f (tally u):ℚ)/10^12+1/10^7 at h
  change Contains (polarBox m f u) _ at b
  have h1 : (((pick m f (tally u):ℚ)/10^12-1/10^7 : ℚ) : ℝ)≤((polarBox m f u).lo:ℝ) := by
    exact_mod_cast h.1
  have h2 : ((polarBox m f u).hi:ℝ)≤(((pick m f (tally u):ℚ)/10^12+1/10^7 : ℚ) : ℝ) := by
    exact_mod_cast h.2
  push_cast at h1 h2
  exact abs_le.mpr ⟨by linarith [b.2],by linarith [b.1]⟩

theorem polar_sign_identity {I : Type} (mask : I → Bool) (R c : ℝ) (i j k l n : I) :
    polar5 (fun h => (sgn (mask h):ℝ)*R) (1*Real.cos c) (-1*Real.sin c)
      (-1*Real.cos c/2) (1*Real.sin c/6) (1*Real.cos c/24) (-1*Real.sin c/120) i j k l n =
      Real.cos c*cosPolar R ![mask i,mask j,mask k,mask l,mask n]-
      Real.sin c*sinPolar R ![mask i,mask j,mask k,mask l,mask n] := by
  simp only [polar5,cosPolar,sinPolar,sym,e1,e2,e3,e4,e5]
  dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  push_cast
  ring

private theorem polar_eq (m : Pair) (c : ℝ) (i j k l n : Port) :
    polar5 (shift m) (1*Real.cos c) (-1*Real.sin c) (-1*Real.cos c/2)
      (1*Real.sin c/6) (1*Real.cos c/24) (-1*Real.sin c/120) i j k l n =
      Real.cos c*cosPolar width (pattern m (tuple i j k l n))-
      Real.sin c*sinPolar width (pattern m (tuple i j k l n)) := by
  simp only [polar5,shift,pattern,cosPolar,sinPolar,sym,e1,e2,e3,e4,e5]
  dsimp only [tuple,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  push_cast
  ring

theorem mode_error (x : Port → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) (m : Pair) (f : Bool) :
    |Real.cos (center m f+∑ i,x i*shift m i) -
      average5 x (fun i j k l n => (angleInt m f (tuple i j k l n):ℝ)/10^12)| ≤ 1/200000 := by
  have q : |width|≤377/1000 := by rw [abs_of_nonneg width_nonneg]; dsimp [width]; linarith [Real.pi_gt_d4]
  rw [abs_of_nonneg width_nonneg] at q
  have r := pow_le_pow_left₀ width_nonneg q 6
  have he := cosine5_envelope_error x (shift m) hx hs 1 (center m f) width (1/10^7)
    (fun i => by cases b : inside m i <;> simp [shift,b,sgn,abs_of_nonneg width_nonneg])
    (fun i j k l n => (angleInt m f (tuple i j k l n):ℝ)/10^12)
    (fun i j k l n => by rw [polar_eq,pick_eq]; exact rounded_polar m f _)
  norm_num at he
  nlinarith only [he,r]

end
end DiskCovering.N24.Lower.B15.Radial.SevenHessian
