module

public import DiskCovering.N24.Lower.B15.Circle.Check

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (sqDist_eq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Energy.Simplex.QuinticSimplex DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue DiskCovering.Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

private theorem phase_prefix (a : ℝ) (g : Port → ℝ) (j : Port) :
    phases a g j = a + ∑ k : Port, if k < j then g k else 0 := by
  fin_cases j <;> norm_num [phases,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

private theorem pair_order (p : Pair) : (pair p).1 ≤ (pair p).2 := by
  fin_cases p <;> decide +kernel

private theorem pair_width (p : Pair) :
    (∑ k : Port, if inside p k then (1 : ℕ) else 0) = distance p := by
  fin_cases p <;> decide +kernel

theorem mode_dist (z : V → Point) (F : Frame z) (p : Pair) :
    sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2))=2*(1-mode F.x p) := by
  let g:=fun k => (if F.forwards then (1:ℝ) else -1)*(2*Real.pi*(4/25-(7/25)*F.x k))
  have hp:=F.polar (pair p).1
  have hq:=F.polar (pair p).2
  let U : ℝ := 2 * Real.pi * (4/25)
  let direction : ℝ := if F.forwards then 1 else -1
  have one (k : Port) :
      (if inside p k then 2*Real.pi*(4/25-(7/25)*F.x k) else 0) =
        (if inside p k then U else 0) + F.x k * signShift p k - F.x k * width := by
    cases b : inside p k <;> simp [U,b,signShift,Radial.SevenHessian.sgn,width]; ring
  have coins : (∑ k : Port, if inside p k then U else 0) = (distance p : ℝ)*U := by
    rw [←pair_width p, Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    cases inside p k <;> simp
  have arg : phases F.base g (pair p).2-phases F.base g (pair p).1 =
      direction * (center p+∑ k,F.x k*signShift p k) := by
    rw [phase_prefix,phase_prefix,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    calc
      _ = ∑ k : Port, if inside p k then g k else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have h := pair_order p
        simp only [inside,decide_eq_true_eq]
        by_cases lo : k < (pair p).1
        · have up : k < (pair p).2 := lo.trans_le h
          simp [lo,up,not_le_of_gt lo]
        · by_cases up : k < (pair p).2 <;> simp [lo,up,le_of_not_gt lo]
      _ = direction * ∑ k : Port, ((if inside p k then U else 0) +
          F.x k * signShift p k - F.x k * width) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [←one k]
        cases inside p k <;> simp [g,direction]
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,coins,←Finset.sum_mul,F.total,one_mul]
        unfold center centerTurn U width
        push_cast
        ring
  rw [hp,hq,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
  change (1:ℝ)^2+1^2-2*(1*1*Real.cos (phases F.base g (pair p).2-phases F.base g (pair p).1))=_
  have cosDirection (x : ℝ) : Real.cos (direction*x)=Real.cos x := by
    unfold direction
    cases F.forwards <;> simp
  rw [arg,cosDirection,mode]
  ring

private theorem score_lower (m : Model) (v : Index) :
    (bound:ℝ)*massScale ≤ ∑ p,(stiffness m p:ℝ)*((chord p (count v p):ℝ)/coeffScale) := by
  have chk:=of_decide_eq_true (scoreTests m v)
  change bound*(massScale:ℚ)*(coeffScale:ℚ)≤(score m v:ℚ) at chk
  have ck : (bound:ℝ)*(massScale:ℝ)*(coeffScale:ℝ)≤(score m v:ℝ) := by exact_mod_cast chk
  have eq : (score m v:ℝ) = ∑ p,(stiffness m p:ℝ)*(chord p (count v p):ℝ) := by
    push_cast [score]; rfl
  calc
    _ ≤ (score m v:ℝ)/coeffScale := (le_div_iff₀ (by norm_num [coeffScale] : (0:ℝ)<coeffScale)).mpr ck
    _ = _ := by rw [eq,Finset.sum_div]; apply Finset.sum_congr rfl; intro p _; ring

theorem model_excluded (m : Model) (z : V → Point) (F : Frame z)
    (rods : ∀ e, sqDist (z (rod (model m) e).1) (z (rod (model m) e).2)≤DiskCovering.N24.Lower.B15.Radial.tau^2) : False := by
  let A := fun (p : Pair) (i j k l n : Port) => (chord p (count (tuple i j k l n) p):ℝ)/coeffScale
  have one:=average5_mono F.x F.nonneg (fun _ _ _ _ _ => (bound:ℝ)*massScale)
    (fun i j k l n => ∑ p : Pair,(stiffness m p:ℝ)*A p i j k l n)
    (fun i j k l n => score_lower m (tuple i j k l n))
  rw [average5_const _ F.total,average5_sum] at one
  simp only [average5_smul] at one
  have hle : (bound:ℝ)*massScale ≤ ∑ p,(stiffness m p:ℝ)*2*(1-mode F.x p) :=
    one.trans (Finset.sum_le_sum (fun p _=> by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (chord_lower F.x F.nonneg F.total p) (Nat.cast_nonneg _)))
  have upper:=energy_le m z rods
  simp only [mode_dist z F] at upper
  simp only [mul_assoc] at hle
  have gap := hle.trans upper
  norm_num [bound,DiskCovering.N24.Lower.B15.Radial.tau,DiskCovering.N24.Lower.B15.Radial.wall,comparisonRadius,comparisonQ,massScale] at gap

/-- Every surviving physical B=15 patch has a labelled representative outside the
23 circle-price graphs. The witness for each of the eight triples and both incidences
of each original outside witness are kept in the same frame. -/
theorem actual_remaining {R : ℝ} (D : RadialStrictVoronoiCover 24 R)
    (C : DiskCovering.N24.Lower.B14.CentralGeometry D) (H : ActualLayer D C) (hR : R≤comparisonRadius)
    (hb : D.B=15) (hm : D.m=24) :
    ∃ (L : Labels D C) (i : Core) (a : Action),
      (family D C L).image vertices=pattern i a ∧ ∀ m : Model,model m≠i := by
  obtain ⟨L,i,a,hit⟩:=CoreCatalogue.actual D C H hR hb hm
  refine ⟨L,i,a,hit,?_⟩
  intro m eq
  subst i
  have hu:=D.rho_lt.le.trans hR
  obtain ⟨F,_,boundRods⟩:=forty_rods D C H L (model m) a hit hu
  obtain ⟨frm⟩:=angular_frame D C H L a hu F
  exact model_excluded m (position D C H L a F) frm boundRods

end
end DiskCovering.N24.Lower.B15.Circle
