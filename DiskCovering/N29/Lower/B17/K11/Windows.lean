module

public import DiskCovering.N29.Lower.B17.K11.Domains

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.Classification (empty_circle_identity)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped Classical

abbrev Rect := Bounds × Bounds
def InRect (P : Rect) (p : Point) : Prop := Contains P.1 p.1 ∧ Contains P.2 p.2
def line (B : Bounds) := (B.lo+B.hi)/2
def width (B : Bounds) := (B.hi-B.lo)/2
def trig (cosine : Bool) (B : Bounds) : Bounds :=
  if |line B|≤7 then
    let v := if cosine then Exact.Interval.RationalTrig.cosRadianBounds (line B) else Exact.Interval.RationalTrig.sinRadianBounds (line B)
    ⟨v.1-width B,v.2+width B⟩
  else ⟨-1,1⟩

theorem trig_sound (flag : Bool) {B : Bounds} {x : ℝ} (hit : Contains B x) :
    Contains (trig flag B) (if flag then Real.cos x else Real.sin x) := by
  by_cases v : |line B|≤7
  · have bound : line B-width B≤B.lo ∧ B.hi≤line B+width B := by dsimp [line,width];constructor <;> linarith
    cases flag with
    | false =>
      exact Exact.Interval.ScalarTrigInterval.sin_contains (line B) (width B) (Exact.Interval.RationalTrig.sinRadianBounds (line B)).1 (Exact.Interval.RationalTrig.sinRadianBounds (line B)).2
        (decide_eq_true ⟨v,le_rfl,le_rfl⟩) bound (by simp [trig,v]) hit
    | true =>
      exact Exact.Interval.ScalarTrigInterval.cos_contains (line B) (width B) (Exact.Interval.RationalTrig.cosRadianBounds (line B)).1 (Exact.Interval.RationalTrig.cosRadianBounds (line B)).2
        (decide_eq_true ⟨v,le_rfl,le_rfl⟩) bound (by simp [trig,v]) hit
  · cases flag <;> simp only [trig,ite_eq_right v,Bool.false_eq_true,ite_false,ite_true,Contains]
    · simpa using And.intro (Real.neg_one_le_sin x) (Real.sin_le_one x)
    · simpa using And.intro (Real.neg_one_le_cos x) (Real.cos_le_one x)

def polarBox (R A : Bounds) : Rect := (mulBounds R (trig true A),mulBounds R (trig false A))
def axisBox (B : FaceBox) : Rect := (B.hold,pointBounds 0)
def minus (a b : Rect) : Rect := (subBounds a.1 b.1,subBounds a.2 b.2)
def det (a b : Rect) := subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)
def norm (a : Rect) := addBounds (tSquared a.1) (tSquared a.2)
def dist (a b : Rect) := norm (minus a b)
def oldBox (B : FaceBox) := polarBox B.old B.angleOld
def newBox (B : FaceBox) := polarBox B.new B.angleNew
def turnBox (B : FaceBox) := det (minus (oldBox B) (axisBox B)) (minus (newBox B) (axisBox B))

theorem polar_cover {R A : Bounds} {r a : ℝ} (p : Contains R r) (q : Contains A a) :
    InRect (polarBox R A) (r*Real.cos a,r*Real.sin a) :=
  ⟨mulBounds_contains p (trig_sound true q),mulBounds_contains p (trig_sound false q)⟩
theorem get_points {B : FaceBox} {t : Vars} (d : Inside B t) :
    InRect (axisBox B) (axial t) ∧ InRect (oldBox B) (oldPoint t) ∧ InRect (newBox B) (newPoint t) :=
  ⟨⟨d.1,by
    change Contains (pointBounds 0) (0:ℝ)
    simpa only [Rat.cast_zero] using pointBounds_contains 0⟩,polar_cover d.2.1 d.2.2.2.1,polar_cover d.2.2.1 d.2.2.2.2⟩
theorem minus_cover {A B : Rect} {p q : Point} (a : InRect A p) (b : InRect B q) :
    InRect (minus A B) (vsub p q) := ⟨subBounds_contains a.1 b.1,subBounds_contains a.2 b.2⟩
theorem det_cover {A B : Rect} {p q : Point} (a : InRect A p) (b : InRect B q) :
    Contains (det A B) (cross p q) := subBounds_contains (mulBounds_contains a.1 b.2) (mulBounds_contains a.2 b.1)
theorem norm_cover {A : Rect} {p : Point} (a : InRect A p) : Contains (norm A) (sqNorm p) := by
  simpa only [sqNorm,pow_two,norm,tSquared] using addBounds_contains (mulBounds_contains a.1 a.1) (mulBounds_contains a.2 a.2)
theorem dist_cover {A B : Rect} {p q : Point} (a : InRect A p) (b : InRect B q) :
    Contains (dist A B) (sqDist p q) := norm_cover (minus_cover a b)

def separate (A B : Bounds) := decide (A.hi<B.lo ∨ B.hi<A.lo)
theorem overlap {A B : Bounds} {x : ℝ} (a : Contains A x) (b : Contains B x) (stop : separate A B=true) : False := by
  rcases of_decide_eq_true stop with h|h
  · exact (not_lt_of_ge (b.1.trans a.2)) (by exact_mod_cast h)
  · exact (not_lt_of_ge (a.1.trans b.2)) (by exact_mod_cast h)

/-- For the two kinds of bisector witness, eliminate the *same* point
only when all boxes covering its possible coordinates are impossible. -/
def witnessLeaf (B : FaceBox) (W : Rect) (K : Bounds) : Bool :=
  let x := dist W (oldBox B)
  let y := dist W (newBox B)
  (separate (norm W) K || separate x y) || decide (1<x.lo)

def witnessRun (B : FaceBox) (K : Bounds) (W : Rect) : ℕ → Bool
  | 0 => witnessLeaf B W K
  | k+1 => witnessLeaf B W K || (if W.1.hi-W.1.lo≥W.2.hi-W.2.lo then
    witnessRun B K (leftHalf W.1,W.2) k && witnessRun B K (rightHalf W.1,W.2) k else
    witnessRun B K (W.1,leftHalf W.2) k && witnessRun B K (W.1,rightHalf W.2) k)

theorem no_witness {B : FaceBox} {t : Vars} (hit : Inside B t) {w : Point} {K : Bounds}
    (nr : Contains K (sqNorm w)) (tie : sqDist w (oldPoint t)=sqDist w (newPoint t))
    (arm : sqDist w (oldPoint t)≤1) {W : Rect} (inside : InRect W w) (k : ℕ)
    (ck : witnessRun B K W k=true) : False := by
  have leaf {W : Rect} (wbox : InRect W w) (done : witnessLeaf B W K=true) : False := by
    have pts := get_points hit
    have e := dist_cover wbox pts.2.1
    have f := dist_cover wbox pts.2.2
    rcases Bool.or_eq_true_iff.mp done with b|c
    · rcases Bool.or_eq_true_iff.mp b with n|q
      · exact overlap (norm_cover wbox) nr n
      · exact overlap e (tie.symm ▸ f) q
    · exact (not_lt_of_ge (e.1.trans arm)) (by exact_mod_cast (of_decide_eq_true c))
  induction k generalizing W with
  | zero => exact leaf inside ck
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ck with h|split
    · exact leaf inside h
    split_ifs at split
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp split
      rcases midpoint_cases inside.1 with first|second
      · exact ih (W := (leftHalf W.1,W.2)) ⟨first,inside.2⟩ l
      · exact ih (W := (rightHalf W.1,W.2)) ⟨second,inside.2⟩ r
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp split
      rcases midpoint_cases inside.2 with first|second
      · exact ih (W := (W.1,leftHalf W.2)) ⟨inside.1,first⟩ l
      · exact ih (W := (W.1,rightHalf W.2)) ⟨inside.1,second⟩ r

def witnessRoot : Rect := (⟨-5,5⟩,⟨-5,5⟩)
theorem disqualify {B : FaceBox} {t : Vars} (hit : Inside B t) {K : Bounds}
    (h : K.hi≤25) (k : ℕ) (ck : witnessRun B K witnessRoot k=true) : ¬ChordWitness t K := by
  rintro ⟨w,rad,tie,arm⟩
  have upper : w.1^2+w.2^2≤25 := rad.2.trans (by exact_mod_cast h)
  have keep : InRect witnessRoot w := by
    change ((↑(-5:ℚ):ℝ)≤w.1 ∧ w.1≤(↑(5:ℚ):ℝ)) ∧
      ((↑(-5:ℚ):ℝ)≤w.2 ∧ w.2≤(↑(5:ℚ):ℝ))
    norm_num only [Rat.cast_neg,Rat.cast_ofNat]
    constructor <;> constructor <;> nlinarith only [upper,sq_nonneg w.1,sq_nonneg w.2]
  exact no_witness hit rad tie arm keep k ck

/-- The true circumradius constraint 4 det² ≥ product of the three squared
side lengths is tested on the rotated/reflected coordinates. -/
def impossibleTriangle (B : FaceBox) := 
  let h := axisBox B
  let x := oldBox B
  let y := newBox B
  let d := turnBox B
  decide (4<(dist h x).lo ∨ 4<(dist h y).lo ∨ 4<(dist x y).lo ∨ d.hi<0 ∨ (scaleBounds (tSquared d) 4).hi <
    (mulBounds (mulBounds (dist h x) (dist h y)) (dist x y)).lo)

theorem triangle_sound {B : FaceBox} {t : Vars} (hit : Inside B t) (geom : Edges t)
    (done : impossibleTriangle B=true) : False := by
  obtain ⟨a,b,c⟩ := get_points hit
  have dt := det_cover (minus_cover b a) (minus_cover c a)
  have d2 := (scaleBounds_contains (mulBounds_contains dt dt) 4).2
  have sides := (mulBounds_contains (mulBounds_contains (dist_cover a b) (dist_cover a c)) (dist_cover b c)).1
  obtain ⟨sign,o,tie1,tie2,leg⟩ := geom
  have id := empty_circle_identity tie1 tie2
  have pos := mul_le_mul_of_nonneg_left leg (show 0≤4*(orient (axial t) (oldPoint t) (newPoint t))^2 by positivity)
  have pair {a b : Point} (a1 : sqDist o a≤1) (b1 : sqDist o b≤1) : sqDist a b≤4 := by
    have A := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using a1 : sqDist o a≤(1:ℝ)^2)
    have B := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using b1 : sqDist o b≤(1:ℝ)^2)
    have triangle := length_vsub_triangle a o b
    rw [length_vsub_swap a o] at triangle
    have up := pow_le_pow_left₀ (length_nonneg _) (show length (vsub a b)≤2 by linarith only [triangle,A,B]) 2
    norm_num [length_sq] at up
    exact up
  rcases of_decide_eq_true done with h|h|h|h|h
  · exact (not_lt_of_ge ((dist_cover a b).1.trans (pair leg (tie1 ▸ leg)))) (by exact_mod_cast h)
  · exact (not_lt_of_ge ((dist_cover a c).1.trans (pair leg (tie2 ▸ leg)))) (by exact_mod_cast h)
  · exact (not_lt_of_ge ((dist_cover b c).1.trans (pair (tie1 ▸ leg) (tie2 ▸ leg)))) (by exact_mod_cast h)
  · exact (not_lt_of_ge (sign.trans dt.2)) (by exact_mod_cast h)
  · have h' : ((scaleBounds (tSquared (turnBox B)) 4).hi:ℝ) <
        (mulBounds (mulBounds (dist (axisBox B) (oldBox B)) (dist (axisBox B) (newBox B))) (dist (oldBox B) (newBox B))).lo :=
      by exact_mod_cast h
    change 4*(orient (axial t) (oldPoint t) (newPoint t))^2*_= _ at id
    change orient (axial t) (oldPoint t) (newPoint t)*orient (axial t) (oldPoint t) (newPoint t)*_≤
      ((scaleBounds (tSquared (turnBox B)) 4).hi:ℝ) at d2
    push_cast at d2
    nlinarith only [pos,id,h',sides,d2]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
