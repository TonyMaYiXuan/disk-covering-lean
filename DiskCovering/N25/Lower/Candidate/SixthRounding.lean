module

public import DiskCovering.N25.Lower.Candidate.SixthIntervals

@[expose] public section

/-! Explicit roundoff accounting. Two scalar coefficients and two table
entries are rounded independently. Their four errors are charged before
the seventh-order Taylor remainder is subtracted. -/
namespace DiskCovering.N25.Lower.Candidate.Sixth
open Root (radius)

open scoped BigOperators
noncomputable section

private theorem product_error (a a₀ x x₀ ea ex : ℝ)
    (ha : |a-a₀| ≤ ea) (hx : |x-x₀| ≤ ex) :
    |a*x-a₀*x₀| ≤ ea*(|x₀|+ex)+|a₀| * ex := by
  have hea : 0 ≤ ea := (abs_nonneg _).trans ha
  have hex : 0 ≤ ex := (abs_nonneg _).trans hx
  have hxx : |x| ≤ |x₀|+ex := by
    calc
      |x| = |(x-x₀)+x₀| := by congr 1; ring
      _ ≤ |x-x₀|+|x₀| := abs_add_le _ _
      _ ≤ |x₀|+ex := by linarith
  calc
    _ = |(a-a₀)*x+a₀*(x-x₀)| := by congr 1; ring
    _ ≤ |a-a₀| * |x|+|a₀| * |x-x₀| := by
      simpa only [abs_mul] using abs_add_le ((a-a₀)*x) (a₀*(x-x₀))
    _ ≤ ea*(|x₀|+ex)+|a₀| * ex := by gcongr

private theorem two_product_error (a a₀ b b₀ x x₀ y y₀ ea ex : ℝ)
    (ha : |a-a₀| ≤ ea) (hb : |b-b₀| ≤ ea)
    (hx : |x-x₀| ≤ ex) (hy : |y-y₀| ≤ ex) :
    |a*x+b*y-(a₀*x₀+b₀*y₀)| ≤
      ea*(|x₀|+|y₀|+2*ex)+ex*(|a₀|+|b₀|) := by
  calc
    _ = |(a*x-a₀*x₀)+(b*y-b₀*y₀)| := by congr 1; ring
    _ ≤ |a*x-a₀*x₀|+|b*y-b₀*y₀| := abs_add_le _ _
    _ ≤ (ea*(|x₀|+ex)+|a₀| * ex)+(ea*(|y₀|+ex)+|b₀| * ex) :=
      add_le_add (product_error a a₀ x x₀ ea ex ha hx)
        (product_error b b₀ y y₀ ea ex hb hy)
    _ = _ := by ring

private theorem int_abs_real (u : ℤ) : |(u : ℝ)| = (u.natAbs : ℝ) := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]

theorem polar_rounding (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (htables : checkTables c = true) (hrounded : checkRounded c f = true)
    (hbudget : checkBudget c f = true) (m : Mode) (t : Fin 6 → Anchor) :
    |-coefficient f m*Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t -
      (((roundedCos c m : ℝ)*
          (table c (radiusClass c m) (positiveCount c m (tupleIndex t))
            (negativeCount c m (tupleIndex t))).1 +
        (roundedSin c m : ℝ)*
          (table c (radiusClass c m) (positiveCount c m (tupleIndex t))
            (negativeCount c m (tupleIndex t))).2)/(matrixScale : ℝ))| ≤
      (roundingError c m : ℝ) := by
  let p := positiveCount c m (tupleIndex t)
  let n := negativeCount c m (tupleIndex t)
  let u : ℝ := roundedCos c m
  let v : ℝ := roundedSin c m
  let tc : ℝ := (table c (radiusClass c m) p n).1
  let ts : ℝ := (table c (radiusClass c m) p n).2
  let U : ℝ := coefficientScale
  let T : ℝ := tableScale
  have hU : 0 < U := by norm_num [U,coefficientScale]
  have hT : 0 < T := by norm_num [T,tableScale]
  have hS : (matrixScale : ℝ) = U*T := by simp [matrixScale,U,T]
  have hpn : p+n ≤ 6 := counts_tuple_le c f hphase m t
  obtain ⟨ha,hb⟩ := rounded_errors c f hphase htrig hrounded m
  obtain ⟨hx,hy⟩ := table_errors c f hphase htables m p n hpn
  obtain ⟨hcx,hsy⟩ := table_absolute_bounds c f hbudget m p n hpn
  have hprod := two_product_error
    (-coefficient f m*Real.cos (center c m)) (u/U)
    (coefficient f m*Real.sin (center c m)) (v/U)
    (evenPolynomial (radius c m) p n) (tc/T)
    (oddPolynomial (radius c m) p n) (ts/T) (2/U) (2/T) ha hb hx hy
  have hbound :
      (2/U)*(|tc/T|+|ts/T|+2*(2/T))+(2/T)*(|u/U|+|v/U|) ≤
        (roundingError c m : ℝ) := by
    rw [abs_div,abs_div,abs_div,abs_div,abs_of_pos hT,abs_of_pos hU]
    calc
      _ ≤ (2/U)*((maxCos c (radiusClass c m) : ℝ)/T+
          (maxSin c (radiusClass c m) : ℝ)/T+2*(2/T))+
          (2/T)*(|u|/U+|v|/U) := by
        gcongr
      _ = _ := by
        simp only [u,v,int_abs_real,roundingError]
        push_cast
        rw [hS]
        field_simp [hU.ne',hT.ne']
        ring
  have hid :
      -coefficient f m*Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t -
        (u*tc+v*ts)/(matrixScale : ℝ) =
      (-coefficient f m*Real.cos (center c m))*evenPolynomial (radius c m) p n +
        (coefficient f m*Real.sin (center c m))*oddPolynomial (radius c m) p n -
        ((u/U)*(tc/T)+(v/U)*(ts/T)) := by
    rw [polar_table c f hphase,hS]
    dsimp [p,n]
    field_simp [hU.ne',hT.ne']
    ring
  change |-coefficient f m*Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t -
    (u*tc+v*ts)/(matrixScale : ℝ)| ≤ _
  rw [hid]
  exact hprod.trans hbound

/-- Every exact lower Taylor coefficient dominates the rounded coefficient
after paying the explicitly checked per-mode error. -/
theorem coefficient_lower (c : Certificate) (f : FourierCertificate)
    (hphase : checkPhase c f = true) (htrig : checkTrig c = true)
    (htables : checkTables c = true) (hrounded : checkRounded c f = true)
    (hbudget : checkBudget c f = true) (m : Mode) (t : Fin 6 → Anchor) :
    (coefficientNumerator c m (tupleIndex t) : ℝ)/(matrixScale : ℝ)-
      (roundingError c m : ℝ) ≤
    -coefficient f m*Energy.Analytic.TrigonometricSixth.polar (vertexOffset c m) (center c m) t -
      |coefficient f m| * (radius c m)^7/5040 := by
  have hp := (_root_.abs_le.mp
    (polar_rounding c f hphase htrig htables hrounded hbudget m t)).1
  have hr := remainder_bound c f hrounded m
  have hidentity :
      (coefficientNumerator c m (tupleIndex t) : ℝ)/(matrixScale : ℝ) =
      (((roundedCos c m : ℝ)*
          (table c (radiusClass c m) (positiveCount c m (tupleIndex t))
            (negativeCount c m (tupleIndex t))).1+
        (roundedSin c m : ℝ)*
          (table c (radiusClass c m) (positiveCount c m (tupleIndex t))
            (negativeCount c m (tupleIndex t))).2)/(matrixScale : ℝ))-
        (remainder c m : ℝ)/(coefficientScale : ℝ) := by
    simp only [coefficientNumerator,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,matrixScale,Nat.cast_mul]
    norm_num [coefficientScale,tableScale]
    ring
  rw [hidentity]
  linarith

end
end DiskCovering.N25.Lower.Candidate.Sixth
