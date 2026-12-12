module

public import DiskCovering.N30.Lower.B18.Lenses.Pair.Support
public import DiskCovering.N30.Lower.B18.K8.Path

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
open Root (radius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification
noncomputable section

def cosine (t : ℝ) := Real.cos (2*Real.pi*t)
def sine (t : ℝ) := Real.sin (2*Real.pi*t)
def localPoint (m : ℝ) (z : Point) := rotatePoint (-m) z

private theorem preserve (t : ℝ) (z w : Point) :
    sqDist (rotatePoint t z) (rotatePoint t w)=sqDist z w := by
  change sqNorm (vsub (rotatePoint t z) (rotatePoint t w))=sqNorm (vsub z w)
  rw [rotatePoint_vsub,sqNorm_rotatePoint]

theorem original_endpoints (m t : ℝ) (z : Point) {r : ℝ}
    (upper : sqDist z (boundaryPoint (m+t))≤r^2)
    (lower : sqDist z (boundaryPoint (m-t))≤r^2) :
    Inside (localPoint m z).1 (localPoint m z).2 (cosine t) (sine t) r := by
  rw [←preserve (-m) z _,rotatePoint_boundaryPoint,show m+t+-m=t by ring] at upper
  rw [←preserve (-m) z _,rotatePoint_boundaryPoint,show m-t+-m= -t by ring] at lower
  constructor
  · simpa only [sqDist,localPoint,boundaryPoint,cosine,sine] using upper
  · simpa only [sqDist,localPoint,boundaryPoint,cosine,sine,mul_neg,Real.cos_neg,Real.sin_neg,sub_neg_eq_add] using lower

theorem flip_y {x y c s r : ℝ} (h : Inside x y c s r) : Inside x (-y) c s r := by
  constructor
  · nlinarith only [h.minus]
  · nlinarith only [h.plus]

private theorem rotate_add (a b : ℝ) (z : Point) :
    rotatePoint a (rotatePoint b z)=rotatePoint (a+b) z := by
  unfold rotatePoint
  rw [show 2*Real.pi*(a+b)=2*Real.pi*a+2*Real.pi*b by ring,Real.cos_add,Real.sin_add]
  apply Prod.ext <;> dsimp only <;> ring

theorem right_projection (m d : ℝ) (z : Point) :
    sine d*(localPoint (m+d) z).1+cosine d*(localPoint (m+d) z).2=(localPoint m z).2 := by
  change (rotatePoint d (rotatePoint (-(m+d)) z)).2=(rotatePoint (-m) z).2
  rw [rotate_add,show d+ -(m+d)= -m by ring]

theorem left_projection (m d : ℝ) (z : Point) :
    sine d*(localPoint (m-d) z).1+cosine d*(-(localPoint (m-d) z).2)= -(localPoint m z).2 := by
  have same:=congrArg Prod.snd (rotate_add (-d) (-(m-d)) z)
  rw [show -d+ -(m-d)= -m by ring] at same
  change Real.sin (2*Real.pi* -d)*(localPoint (m-d) z).1+
    Real.cos (2*Real.pi* -d)*(localPoint (m-d) z).2=(localPoint m z).2 at same
  rw [mul_neg,Real.sin_neg,Real.cos_neg] at same
  dsimp only [sine,cosine]
  linarith only [same]

/-- If the two supporting projections exceed the length of a true path,
the two original endpoint lenses cannot be joined by that path. -/
theorem separation (m d : ℝ) (z w : Point) {lo hi budget : ℝ}
    (left : lo≤sine d*(localPoint (m-d) z).1+cosine d*(-(localPoint (m-d) z).2))
    (right : hi≤sine d*(localPoint (m+d) w).1+cosine d*(localPoint (m+d) w).2)
    (path : length (vsub w z)≤budget) (excess : budget<lo+hi) : False := by
  rw [left_projection] at left
  rw [right_projection] at right
  let v:=vsub (localPoint m w) (localPoint m z)
  have normalized : length v=length (vsub w z):=length_vsub_rotatePoint _ _ _
  have projection : v.2≤length v:=by
    have h : |v.2|^2≤(length v)^2:=by rw [sq_abs,length_sq];dsimp [sqNorm];nlinarith only [sq_nonneg v.1]
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (length_nonneg _)).mp h)
  change (localPoint m w).2-(localPoint m z).2≤length v at projection
  rw [normalized] at projection
  linarith only [left,right,path,excess,projection]

variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {fs : List (List Nat)}

theorem ball_on {ρ : ℝ} (A : Caps.B18Actual.CapRodPrice.Measurements ρ fs) (nn : 0≤ρ) {v a k : Nat} {r : ℝ}
    (p : a∈K8.B18Actual.EightPath.reaches fs v k) (budget : (k:ℝ)*ρ≤r) :
    sqDist (A.point v) (A.point a)≤r^2 := by
  have d:=K8.B18Actual.EightPath.distance A nn v k a p
  change length (vsub (A.point v) (A.point a))≤(k:ℝ)*ρ at d
  change sqNorm (vsub (A.point v) (A.point a))≤r^2
  rw [←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) (d.trans budget) 2

theorem lens_on {ρ : ℝ} (A : Caps.B18Actual.CapRodPrice.Measurements ρ fs) (nn : 0≤ρ) {v a b k : Nat} {r m t : ℝ}
    (plus : a∈K8.B18Actual.EightPath.reaches fs v k) (minus : b∈K8.B18Actual.EightPath.reaches fs v k)
    (budget : (k:ℝ)*ρ≤r) (first : A.point a=boundaryPoint (m+t))
    (last : A.point b=boundaryPoint (m-t)) :
    Inside (localPoint m (A.point v)).1 (localPoint m (A.point v)).2 (cosine t) (sine t) r := by
  apply original_endpoints
  · rw [←first];exact ball_on A nn plus budget
  · rw [←last];exact ball_on A nn minus budget

theorem original_ball (T : K9.Shell.B18Actual.NineSource.Table V hB fs) {v a k : Nat} {r : ℝ}
    (p : a∈K8.B18Actual.EightPath.reaches fs v k) (budget : (k:ℝ)*V.rho≤r) :
    sqDist (T.point v) (T.point a)≤r^2 := by
  have d:=K8.B18Actual.EightPath.distance (Caps.B18Actual.CapRodPrice.measurements T) V.radius_nonneg v k a p
  change length (vsub (T.point v) (T.point a))≤(k:ℝ)*V.rho at d
  change sqNorm (vsub (T.point v) (T.point a))≤r^2
  rw [←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) (d.trans budget) 2

theorem original_lens (T : K9.Shell.B18Actual.NineSource.Table V hB fs) {v a b k : Nat} {r m t : ℝ}
    (plus : a∈K8.B18Actual.EightPath.reaches fs v k) (minus : b∈K8.B18Actual.EightPath.reaches fs v k)
    (budget : (k:ℝ)*V.rho≤r) (first : T.point a=boundaryPoint (m+t))
    (last : T.point b=boundaryPoint (m-t)) :
    Inside (localPoint m (T.point v)).1 (localPoint m (T.point v)).2 (cosine t) (sine t) r := by
  apply original_endpoints
  · rw [←first];exact original_ball T plus budget
  · rw [←last];exact original_ball T minus budget

end
end DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
