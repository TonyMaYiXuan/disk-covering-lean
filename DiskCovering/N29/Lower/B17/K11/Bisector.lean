module

public import DiskCovering.N29.Lower.B17.K11.Windows
public import DiskCovering.Geometry.Circle.EqualRadiusBisector

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open Geometry.Basic (cross dot sqDist_eq sqNorm sqNorm_nonneg vsub)
open Exact.Interval Geometry.Circle.HarmonicCapTree B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical
namespace Bisector

def square (a : Bounds) : Bounds := let s := mulBounds a a; ⟨max 0 s.lo,s.hi⟩
def angleGap (b : FaceBox) := subBounds b.angleNew b.angleOld
def product (b : FaceBox) := mulBounds b.old b.new
def dott (b : FaceBox) := mulBounds (product b) (trig true (angleGap b))
def detSq (b : FaceBox) := square (mulBounds (product b) (trig false (angleGap b)))
def lengthSq (b : FaceBox) := addBounds (square (subBounds b.old b.new))
  (scaleBounds (mulBounds (product b) (subBounds (pointBounds 1) (trig true (angleGap b)))) 2)
def diffSq (b : FaceBox) := square (subBounds (square b.old) (square b.new))

/-- Polynomial consequences of a single physical equal-distance witness,
valid throughout its stated squared-radius interval. -/
def reject (b : FaceBox) (K : Bounds) : Bool :=
  let d := lengthSq b
  let l := max 0 d.lo
  let h := min 4 d.hi
  let j := detSq b
  let q := dott b
  let g := K.lo-1-q.hi
  let u := 1+q.lo-K.hi
  decide ((0<g ∧ (4-l)*j.hi<l*g^2) ∨ 4*K.hi*h<(diffSq b).lo ∨
    (h*(4-l)≤4*j.lo ∧ 0<u ∧ (4-l)*j.hi<l*u^2))

noncomputable section
private theorem squared {b : Bounds} {x : ℝ} (hit : Contains b x) : Contains (square b) (x^2) := by
  have h := mulBounds_contains hit hit
  constructor
  · change ((max 0 (mulBounds b b).lo : ℚ):ℝ)≤x^2
    rw [Rat.cast_max,Rat.cast_zero];exact max_le (sq_nonneg _) (by simpa only [pow_two] using h.1)
  · simpa only [square,pow_two] using h.2

private theorem enclose {b : FaceBox} {t : Vars} (hit : Inside b t) :
    let x := oldPoint t;let y := newPoint t
    Contains (dott b) (dot x y) ∧ Contains (detSq b) ((cross x y)^2) ∧
    Contains (lengthSq b) (sqDist x y) ∧ Contains (diffSq b) ((sqNorm x-sqNorm y)^2) := by
  obtain ⟨_,a,c,u,v⟩ := hit
  let x := oldPoint t;let y := newPoint t
  have dx : dot x y=t.a*t.b*Real.cos (t.v-t.u) := Geometry.Wheel.PolarChordDistance.dot_polarPoint .. 
  have jx : cross x y=t.a*t.b*Real.sin (t.v-t.u) := by dsimp [x,y,oldPoint,newPoint,cross];rw [Real.sin_sub];ring
  have nx : sqNorm x=t.a^2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  have ny : sqNorm y=t.b^2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  have dr := subBounds_contains v u
  have prod := mulBounds_contains a c
  change Contains _ (dot x y) ∧ Contains _ ((cross x y)^2) ∧ Contains _ (sqDist x y) ∧ Contains _ ((sqNorm x-sqNorm y)^2)
  rw [sqDist_eq,dx,jx,nx,ny]
  refine ⟨mulBounds_contains prod (trig_sound true dr),squared (mulBounds_contains prod (trig_sound false dr)),?_,
    squared (subBounds_contains (squared a) (squared c))⟩
  have cosine : Contains (trig true (angleGap b)) (Real.cos (t.v-t.u)) := trig_sound true dr
  have one : Contains (pointBounds 1) (1:ℝ) := by
    simpa only [Rat.cast_one] using pointBounds_contains 1
  have good := addBounds_contains (squared (subBounds_contains a c))
    (scaleBounds_contains (mulBounds_contains prod (subBounds_contains one cosine)) 2)
  change Contains (lengthSq b) ((t.a-t.b)^2+t.a*t.b*(1-Real.cos (t.v-t.u))*((2:ℚ):ℝ)) at good
  convert good using 1
  push_cast
  ring

theorem sound {b : FaceBox} {t : Vars} {K : Bounds} (hit : Inside b t) (ok : reject b K=true) : ¬ChordWitness t K := by
  rintro ⟨w,rng,eq,cov⟩
  let x := oldPoint t;let y := newPoint t
  let d := sqDist x y;let J := (cross x y)^2
  let l := max 0 (lengthSq b).lo;let h := min 4 (lengthSq b).hi
  obtain ⟨db,jb,span,rad⟩ := enclose hit
  obtain ⟨outer,spread,inner,_⟩ := Geometry.Circle.EqualRadiusBisector.radial eq cov
  have first := (Geometry.Circle.EqualRadiusBisector.conservation eq).1
  have d4 : d≤4 := by linarith only [cov,first,sqNorm_nonneg (Geometry.Circle.EqualRadiusBisector.normal x y w)]
  have d0 : 0≤d := sqNorm_nonneg (vsub x y)
  have low : (l:ℝ)≤d := by dsimp only [l];push_cast;exact max_le d0 span.1
  have high : d≤(h:ℝ) := by dsimp only [h];push_cast;exact le_min d4 span.2
  have l0 : 0≤(l:ℝ) := by exact_mod_cast (le_max_left (0:ℚ) (lengthSq b).lo)
  have rhs : (4-d)*J≤(4-(l:ℝ))*((detSq b).hi:ℝ) :=
    mul_le_mul (sub_le_sub_left low 4) jb.2 (sq_nonneg _) (sub_nonneg.mpr (low.trans d4))
  have lower {g v : ℝ} (start : 0≤g) (up : g≤v) : (l:ℝ)*g^2≤d*v^2 :=
    mul_le_mul low (pow_le_pow_left₀ start up 2) (sq_nonneg _) d0
  rcases of_decide_eq_true ok with ⟨positive,stop⟩|stop|⟨cut,positive,stop⟩
  · let g := K.lo-1-(dott b).hi
    have p : 0<(g:ℝ) := by exact_mod_cast positive
    have bound : (g:ℝ)≤sqNorm w-1-dot x y := by dsimp only [g];push_cast;linarith only [rng.1,db.2]
    have val := (lower p.le bound).trans ((outer (p.le.trans bound)).trans rhs)
    exact (not_lt_of_ge val) (by exact_mod_cast stop)
  · have bound := mul_le_mul (mul_le_mul_of_nonneg_left rng.2 (by norm_num : (0:ℝ)≤4)) high d0
      (mul_nonneg (by norm_num : (0:ℝ)≤4) ((sqNorm_nonneg w).trans rng.2))
    exact (not_lt_of_ge (rad.1.trans (spread.trans bound))) (by exact_mod_cast stop)
  · let g := 1+(dott b).lo-K.hi
    have p : 0<(g:ℝ) := by exact_mod_cast positive
    have bound : (g:ℝ)≤1+dot x y-sqNorm w := by dsimp only [g];push_cast;linarith only [rng.2,db.1]
    have mul := mul_le_mul high (sub_le_sub_left low 4) (sub_nonneg.mpr d4) (d0.trans high)
    have checked : (h:ℝ)*(4-(l:ℝ))≤4*((detSq b).lo:ℝ) := by exact_mod_cast cut
    have feasible := mul.trans (checked.trans (mul_le_mul_of_nonneg_left jb.1 (by norm_num : (0:ℝ)≤4)))
    have val := (lower p.le bound).trans ((inner feasible (p.le.trans bound)).trans rhs)
    exact (not_lt_of_ge val) (by exact_mod_cast stop)

end
end Bisector
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
