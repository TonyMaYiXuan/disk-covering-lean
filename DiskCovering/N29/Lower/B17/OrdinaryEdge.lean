module

public import DiskCovering.N29.Lower.B17.OrdinaryFoot
public import DiskCovering.N29.Lower.B17.TipArea
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-! Both ordinary outer-edge prices use the very same two owners, the same
point of handover on the target circle, and the same base used by the SOO. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
open Classification.B17Unit22.OrdinaryFoot (q)
open Geometry.Basic (Rotation cross sqNorm)
open Geometry.Wheel.WheelTriangleGeometry

private noncomputable def penalty (P : Tariff) (c s : ℝ) :=
  c*s+(P.beta:ℝ)*s^2+(P.extra:ℝ)*(s-(P.slope:ℝ)*c)^2

private theorem pair_support (P : Tariff) (which : P=paid ∨ P=bare) (a x b y : ℝ) :
    a*y+b*x+(P.beta:ℝ)/2*((a-b)^2+(x+y)^2) ≤ penalty P a x+penalty P b y := by
  rcases which with rfl | rfl
  · norm_num [penalty,paid]
    nlinarith only [sq_nonneg ((a-b)+(89085/33212:ℝ)*(x-y)),sq_nonneg (x-y),
      sq_nonneg (x+y-(17/15:ℝ)*(a+b))]
  · norm_num [penalty,bare]
    nlinarith only [sq_nonneg ((a-b)+(9981800/8866107:ℝ)*(x-y)),sq_nonneg (x-y),
      sq_nonneg (x+y-(177/200:ℝ)*(a+b))]

theorem chord_price (a b t o : Point)
    (ha : sqDist a o≤1) (hb : sqDist b o≤1) (ht : sqDist t o≤1) :
    triangleArea a b t≤9441/10000+(537/1000:ℝ)*sqDist a b/4 := by
  obtain ⟨x,y,_,_,base,ball,face⟩ := DiskCovering.N29.Lower.B17.B17Unit22.TipArea.midpoint_cap a b t o 1 (by norm_num)
    (by simpa using ha) (by simpa using hb) (by simpa using ht)
  let v : ℝ := 567/1000
  let z : ℝ := v+537/1000-1/(4*v)
  have s₁ := sq_nonneg (y-x/(2*v))
  have s₂ := sq_nonneg (x-1/(2*z))
  norm_num [v,z] at s₁ s₂
  nlinarith only [base,ball,face,s₁,s₂]

private theorem in_frame (P : Tariff) (which : P=paid ∨ P=bare) (a b : Point)
    (ha : sqDist a ((q:ℝ),0)≤1) (hb : sqDist b ((q:ℝ),0)≤1)
    (xa : a.1≤(q:ℝ)) (xb : b.1≤(q:ℝ)) :
    -(P.budget:ℝ)≤cross a b/2-10*Geometry.Basic.SignedAngle.value a b-(P.beta:ℝ)*sqDist a b/4 := by
  let c := (q:ℝ)-a.1
  let x := -a.2
  let d := (q:ℝ)-b.1
  let y := b.2
  have h₁ : c^2+x^2≤1 := by dsimp [c,x,sqDist] at *; nlinarith only [ha]
  have h₂ : d^2+y^2≤1 := by dsimp [d,y,sqDist] at *; nlinarith only [hb]
  have q1 : (1:ℝ)<q := by norm_num [q]
  have ca : 0<a.1 := by
    have m : c≤1 := by nlinarith [sq_nonneg x]
    dsimp [c] at m
    linarith
  have cb : 0<b.1 := by
    have m : d≤1 := by nlinarith [sq_nonneg y]
    dsimp [d] at m
    linarith
  have l := actual P which c x (sub_nonneg.mpr xa) h₁
  have r := actual P which d y (sub_nonneg.mpr xb) h₂
  have joint := pair_support P which c x d y
  simp only [charge,c,d,x,y,sub_sub_cancel,neg_div,Real.arctan_neg] at l r
  simp only [penalty,c,d,x,y] at joint
  rw [Geometry.Basic.SignedAngle.value_eq_axisPhase_sub ca cb]
  dsimp [Geometry.Basic.SignedAngle.axisPhase,cross,sqDist]
  nlinarith only [l,r,joint]

/-- Ordinary charge including the maximal actual SOO area, and its bare
version when that face is moved into the selected twenty-four. -/
theorem original_prices (a b t o Z : Point) (circle : sqNorm Z=(q:ℝ)^2)
    (ha : sqDist a Z≤1) (hb : sqDist b Z≤1) (ara : sqNorm a≤(q:ℝ)^2) (arb : sqNorm b≤(q:ℝ)^2)
    (fa : sqDist a o≤1) (fb : sqDist b o≤1) (ft : sqDist t o≤1) :
    -(221/100:ℝ)≤cross a b/2-10*Geometry.Basic.SignedAngle.value a b-triangleArea a b t ∧
    -1≤cross a b/2-10*Geometry.Basic.SignedAngle.value a b := by
  have qpos : (0:ℝ)<q := by norm_num [q]
  have zpos : 0<sqNorm Z := by rw [circle]; positivity
  let R := Geometry.Basic.Rotation.align Z zpos
  have axis : R.apply Z=((q:ℝ),0) := by rw [Geometry.Basic.Rotation.align_axis,circle,Real.sqrt_sq qpos.le]
  have first (p : Point) (sq : sqNorm p≤(q:ℝ)^2) : (R.apply p).1≤q := by
    have eq := R.sqNorm_apply p
    change (R.apply p).1^2+(R.apply p).2^2=sqNorm p at eq
    nlinarith [sq_nonneg (R.apply p).2]
  have row (P : Tariff) (hp : P=paid ∨ P=bare) : -(P.budget:ℝ)≤
      cross a b/2-10*Geometry.Basic.SignedAngle.value a b-(P.beta:ℝ)*sqDist a b/4 := by
    have ra : sqDist (R.apply a) ((q:ℝ),0)≤1 := by rw [←axis,R.sqDist_apply]; exact ha
    have rb : sqDist (R.apply b) ((q:ℝ),0)≤1 := by rw [←axis,R.sqDist_apply]; exact hb
    simpa only [Geometry.Basic.SignedAngle.rotation_cross,Geometry.Basic.SignedAngle.rotation_value,Geometry.Basic.Rotation.sqDist_apply] using
      in_frame P hp (R.apply a) (R.apply b) ra rb (first a ara) (first b arb)
  have charged := row paid (Or.inl rfl)
  have free := row bare (Or.inr rfl)
  norm_num [paid,bare] at charged free
  exact ⟨by linarith only [charged,chord_price a b t o fa fb ft],by linarith only [free]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot
