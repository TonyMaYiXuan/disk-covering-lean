module

public import DiskCovering.N24.Lower.B16.PhaseRange

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhasePayments
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseTaylor DiskCovering.N24.Lower.B16.PhaseDomain
open scoped BigOperators
noncomputable section

/-- A free slope is allowed for each projected penalty. The larger of the
two endpoint costs pays the quadratic over the whole closed interval. -/
theorem pay_square {b l h u a k : ℝ} (hb : 0≤b) (hl : l≤u) (hu : u≤h) :
    b*(u-a)^2 ≤ k*u+max (b*(l-a)^2-k*l) (b*(h-a)^2-k*h) := by
  let f := fun x : ℝ => b*(x-a)^2-k*x
  have dU : (u-l)*(h-u)≥0 := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have cv : (h-l)*f u ≤ (h-u)*f l+(u-l)*f h := by
    dsimp [f]
    nlinarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (hl.trans hu))) dU]
  rcases eq_or_lt_of_le (hl.trans hu) with eq|lt
  · have e : u=l := le_antisymm (hu.trans_eq eq.symm) hl
    subst u
    linarith only [le_max_left (b*(l-a)^2-k*l) (b*(h-a)^2-k*h)]
  · let m:=max (f l) (f h)
    have b₁ := mul_le_mul_of_nonneg_left (le_max_left (f l) (f h)) (sub_nonneg.mpr hu)
    have b₂ := mul_le_mul_of_nonneg_left (le_max_right (f l) (f h)) (sub_nonneg.mpr hl)
    have step : (h-l)*f u≤(h-l)*m := by dsimp only [m]; linarith only [cv,b₁,b₂]
    have fin := (mul_le_mul_iff_right₀ (sub_pos.mpr lt)).mp step
    dsimp [f,m] at fin
    linarith only [fin]

structure Plane where
  term : Term
  slope : ℚ
  lo : ℚ
  hi : ℚ

def T (t : Term) (x : Axis → ℝ) := ∑ i,(t.form i:ℝ)*x i
def fee (p : Plane) (a : Axis → ℝ) :=
  let z:=T p.term a
  max ((p.term.weight:ℝ)*((p.lo:ℝ)-z)^2-(p.slope:ℝ)*p.lo)
      ((p.term.weight:ℝ)*((p.hi:ℝ)-z)^2-(p.slope:ℝ)*p.hi)
def charge (p : Plane) (a y : Axis → ℝ) := (p.slope:ℝ)*T p.term y+fee p a

private theorem T_sub (t : Term) (a y : Axis → ℝ) :
    T t (fun i=>y i-a i)=T t y-T t a := by simp [T,mul_sub,Finset.sum_sub_distrib]

theorem paid (ps : List Plane) (a y : Axis → ℝ)
    (hb : ∀ p∈ps,0≤p.term.weight)
    (hy : ∀ p∈ps,T p.term y∈Set.Icc (p.lo:ℝ) p.hi) :
    value (ps.map Plane.term) (fun i=>y i-a i)≤(ps.map (fun p=>charge p a y)).sum := by
  induction ps with
  | nil => simp [value]
  | cons p ps ih =>
    have box := hy p (List.mem_cons_self ..)
    have nonnegative : (0 : ℝ) ≤ (p.term.weight : ℝ) := by
      exact_mod_cast hb p (List.mem_cons_self ..)
    have h := pay_square (a := T p.term a) (k := (p.slope : ℝ)) nonnegative box.1 box.2
    have rest := ih (fun q h => hb q (List.mem_cons_of_mem _ h)) (fun q h => hy q (List.mem_cons_of_mem _ h))
    change (p.term.weight:ℝ)*T p.term (fun i=>y i-a i)^2+
      value (ps.map Plane.term) (fun i=>y i-a i)≤charge p a y+(ps.map (fun q=>charge q a y)).sum
    rw [T_sub]
    exact add_le_add h rest

/-- A support for a physical common-phase vector, including both indefinite
directions and all fifteen coordinate errors. -/
theorem lower (n : Net) (m : Modes) (ok : DiskCovering.N24.Lower.B16.PhaseCurvature.check n m=true)
    (a y : Axis → ℝ) (ha : InRange a) (hy : InRange y) (ps : List Plane)
    (same : ps.map Plane.term=penalties m) (hb : ∀ p∈ps,0≤p.term.weight)
    (hp : ∀ p∈ps,T p.term y∈Set.Icc (p.lo:ℝ) p.hi) :
    E n a+DiskCovering.N24.Lower.B16.PhaseTaylor.linear n a y-(ps.map (fun p=>charge p a y)).sum/2≤E n y := by
  have l := DiskCovering.N24.Lower.B16.PhaseTaylor.lower n m ok a y ha hy
  have r := paid ps a y hb hp
  rw [same] at r
  linarith

theorem lower_for_cover {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (n : Net) (m : Modes) (ok : DiskCovering.N24.Lower.B16.PhaseCurvature.check n m=true)
    (a : Axis → ℝ) (ha : InRange a) (ps : List Plane)
    (same : ps.map Plane.term=penalties m) (hw : ∀ p∈ps,0≤p.term.weight)
    (hp : ∀ p∈ps,T p.term (x D hb)∈Set.Icc (p.lo:ℝ) p.hi) :
    E n a+DiskCovering.N24.Lower.B16.PhaseTaylor.linear n a (x D hb)-(ps.map (fun p => charge p a (x D hb))).sum/2≤
      boundaryEnergy n (DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb) := by
  rw [←DiskCovering.N24.Lower.B16.PhaseRange.network_energy]
  exact lower n m ok a (x D hb) ha (DiskCovering.N24.Lower.B16.PhaseRange.original D hb hu) ps same hw hp

end
end DiskCovering.N24.Lower.B16.PhasePayments
