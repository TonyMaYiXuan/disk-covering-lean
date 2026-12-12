module

public import DiskCovering.N24.Lower.B15.Circle.SixPriceSound
meta import DiskCovering.N24.Lower.B15.Circle.SixPriceSound

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixPrice
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqDist_eq vsmul)
open DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy DiskCovering.N24.Lower.B15.Circle.SixGuardRods DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators
noncomputable section
def phases6 (a : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![a,a+g 0,a+g 0+g 1,a+g 0+g 1+g 2,a+g 0+g 1+g 2+g 3,a+g 0+g 1+g 2+g 3+g 4]

/-- The phase at each original shell label is lifted from the first label
using its real principal signed edge angles. -/
theorem lift6 (S : Fin 6 → Point) (hp : ∀ i,0<length (S i))
    (g : Fin 6 → ℝ) (hg : ∀ i,g i=value (S i) (S (finRotate 6 i))) :
    ∃ a, ∀ i,S i=polarPoint (length (S i)) (phases6 a g i) := by
  obtain ⟨φ,_,hφ⟩ := DiskCovering.Geometry.Radial.DiskRadialShadow.polar_turn (hp 0)
  let a := 2*Real.pi*φ
  have h0 : S 0=polarPoint (length (S 0)) (phases6 a g 0) := by
    simpa only [a,phases6,polarPoint,DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint,vsmul,Matrix.cons_val_zero] using hφ
  have h1 : S 1=polarPoint (length (S 1)) (phases6 a g 1) := by
    have hv := second_endpoint_phase (q:=S (finRotate 6 0)) (hp 0) h0
    rw [← hg] at hv
    exact hv
  have h2 : S 2=polarPoint (length (S 2)) (phases6 a g 2) := by
    have hv := second_endpoint_phase (q:=S (finRotate 6 1)) (hp 1) h1
    rw [← hg] at hv
    exact hv
  have h3 : S 3=polarPoint (length (S 3)) (phases6 a g 3) := by
    have hv := second_endpoint_phase (q:=S (finRotate 6 2)) (hp 2) h2
    rw [← hg] at hv
    exact hv
  have h4 : S 4=polarPoint (length (S 4)) (phases6 a g 4) := by
    have hv := second_endpoint_phase (q:=S (finRotate 6 3)) (hp 3) h3
    rw [← hg] at hv
    exact hv
  have h5 : S 5=polarPoint (length (S 5)) (phases6 a g 5) := by
    have hv := second_endpoint_phase (q:=S (finRotate 6 4)) (hp 4) h4
    rw [← hg] at hv
    exact hv
  exact ⟨a,fun i => by fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5⟩

private theorem phase_difference (base : ℝ) (x : Fin 6 → ℝ) (hs : ∑ i, x i = 1)
    (p : PairId) :
    let g := fun k => 2 * Real.pi * ((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap : ℝ) - (6 * (DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap : ℝ) - 1) * x k)
    phases6 base g (ends p).2 - phases6 base g (ends p).1 = center p + ∑ k, x k * signShift p k := by
  dsimp only
  have sum : x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5)))) = 1 := by
    simpa [Fin.sum_univ_succ] using hs
  have budget := congrArg (fun t : ℝ => t * Real.pi) sum
  change (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + x 5))))) * Real.pi = 1 * Real.pi at budget
  fin_cases p <;>
    norm_num [phases6, ends, center, centerTurn, distance, inside, signShift,
      Radial.SevenHessian.sgn, width, DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap, Fin.sum_univ_succ] <;> nlinarith only [budget]

private theorem reversed_phases (base : ℝ) (g : Fin 6 → ℝ) (j : Fin 6) :
    phases6 base (fun k => -g k) j = 2 * base - phases6 base g j := by
  fin_cases j <;> norm_num [phases6] <;> ring

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : DiskCovering.N24.Lower.B14.CentralGeometry D}
variable {H : ActualLayer D C} {L : DiskCovering.N24.Lower.B15.Circle.CoreLabels.Labels D C} {i : Core} {a : Action}

theorem excluded (X : Priced D C H L i a) (hu : D.rho≤comparisonRadius) (m : Trial)
    (σ : Fin 6 ≃ Fin 6) (hm : tag (mark m)=i) (hg : σ ∘ guard (mark m)=X.physical.guard) : False := by
  let pt := fun j => D.center (D.boundary.owner (X.physical.owners (σ j)))
  let r := fun j => DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.normRadius (pt j)
  let arcs := fun j => (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (X.physical.owners (σ j))
  let dist := fun p : PairId => sqDist (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (pt (ends p).1)) (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (pt (ends p).2))
  have pos (j) : 0<length (pt j) := by
    have f := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary (X.physical.owners (σ j)))
    dsimp [pt]; linarith [comparison_lt_quarter]
  obtain ⟨x,hpos,hs,_nonnegative,steps⟩ := DiskCovering.N24.Lower.B15.Circle.SixGuardFrame.coords X hu (mark m) σ hg
  let g := fun k => (if a.val<8 then (1:ℝ) else -1)*(2*Real.pi*
      ((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-(6*(DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap:ℝ)-1)*x k))
  have adv (k) : g k=value (pt k) (pt (finRotate 6 k)) := by
    have h := steps k
    change DiskCovering.N24.Lower.B15.Circle.SixGuardFrame.orientation a (turn (pt k) (pt (finRotate 6 k))) = _ at h
    dsimp only [g]
    unfold DiskCovering.N24.Lower.B15.Circle.SixGuardFrame.orientation turn at h
    by_cases f : a.val<8 <;> simp [f] at h ⊢ <;> field_simp [Real.pi_ne_zero] at h <;> linarith
  obtain ⟨base,original⟩ := lift6 pt pos g adv
  have q (j) : DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (pt j)=polarPoint (r j) (phases6 base g j) :=
    DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.polar _ (original j)
  have metric (p : PairId) : dist p=(r (ends p).1-r (ends p).2)^2+
      r (ends p).1*r (ends p).2*(2*(1-mode x p)) := by
    let forward := fun k => 2 * Real.pi * ((DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap : ℝ) - (6 * (DiskCovering.N24.Lower.B15.Circle.GuardAngles.cap : ℝ) - 1) * x k)
    have fd : phases6 base forward (ends p).2 - phases6 base forward (ends p).1 =
        center p + ∑ k, x k * signShift p k := phase_difference base x hs p
    have cosine : Real.cos (phases6 base g (ends p).2 - phases6 base g (ends p).1) = mode x p := by
      by_cases f : a.val < 8
      · have same : g = forward := funext (fun k => by simp [g, forward, f])
        rw [same, fd, mode]
      · have rev : g = fun k => -forward k := funext (fun k => by simp [g, forward, f])
        rw [rev, reversed_phases, reversed_phases]
        rw [show 2 * base - phases6 base forward (ends p).2 - (2 * base - phases6 base forward (ends p).1) =
          -(phases6 base forward (ends p).2 - phases6 base forward (ends p).1) by ring,
          Real.cos_neg, fd, mode]
    change sqDist (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (pt (ends p).1)) (DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.clip (pt (ends p).2)) = _
    rw [q (ends p).1, q (ends p).2, sqDist_eq, sqNorm_polarPoint, sqNorm_polarPoint, dot_polarPoint, cosine]
    ring
  have bins (j) := DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.actual D hu (X.physical.owners (σ j))
  have floor : ∀ k : Radial.DirectPrice.Bin, (2:ℚ)≤Radial.DirectPrice.tmin k := by native_decide
  have top : DiskCovering.N24.Lower.B15.Circle.SixGuardRadius.cut/comparisonRadius≤4 := by
    apply (div_le_iff₀ (by norm_num [comparisonRadius,comparisonQ])).mpr
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [comparisonRadius,comparisonQ]
  have domain : Domain x r arcs dist := by
    refine ⟨hpos,hs,?_,?_,?_,metric⟩
    · intro j
      obtain ⟨k,_,_,low,b⟩ := bins j
      have l : (2:ℝ)≤Radial.DirectPrice.tmin k := by exact_mod_cast floor k
      exact ⟨by dsimp [r,pt]; linarith only [l,low],b.trans top⟩
    · intro j
      obtain ⟨k,_,ar,low,_⟩ := bins j
      exact ⟨k,low,ar⟩
    · dsimp only [arcs]
      rw [σ.sum_comp (fun t=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (X.physical.owners t))]
      convert X.physical.responsibility using 1
      norm_num
  have lower := mean_lower m domain
  have upper := X.clipped (mark m) σ hm hg
  simp only [pin,X.physical.owners_at] at upper
  change (∑ p,(stiff (mark m) p:ℝ)*dist p)≤massScale at upper
  have total : (∑ p,(weight m p:ℝ)*dist p) =
      (∑ p,(stiff (mark m) p:ℝ)*dist p)/(massScale:ℝ) := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl
    intro p _; dsimp [weight]; push_cast; ring
  rw [total] at lower
  have small := (div_le_one (by norm_num [massScale] : 0<(massScale:ℝ))).mpr upper
  linarith

/-- Each checked mark is ruled out in the same labels as the realized network. -/
def Unmatched (X : Priced D C H L i a) : Prop :=
  ∀ (m : Trial) (σ : Fin 6 ≃ Fin 6), tag (mark m)=i → σ ∘ guard (mark m) ≠ X.physical.guard

theorem unmatched (X : Priced D C H L i a) (hu : D.rho≤comparisonRadius) : Unmatched X :=
  fun m σ hm hg => excluded X hu m σ hm hg

end
end DiskCovering.N24.Lower.B15.Circle.SixPrice
