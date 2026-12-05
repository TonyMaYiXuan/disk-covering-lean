module

public import DiskCovering.N20.Root.PolynomialData

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.QuadraticInput

@[expose] public section

/-! The original sparse coefficients have an exact integer representation.
No second coefficient table is stored: its integers are the numerators of
the already-bound rational input. -/
namespace DiskCovering.N20.Root.Quadratic

def Polynomial.integral {n : ℕ} (p : Polynomial n) : Bool :=
  decide (p.constant.den = 1) &&
    p.linear.all (fun t => decide (t.coefficient.den = 1)) &&
    p.quadratic.all (fun t => decide (t.coefficient.den = 1))

theorem integral_coefficient (q : ℚ) (h : q.den = 1) : (q.num : ℚ) = q :=
  Rat.intCast_num_of_den_eq_one h

end DiskCovering.N20.Root.Quadratic

namespace DiskCovering.N20.Root.PolynomialData

/-- Every coefficient of every one of the actual 198 rows is integral. -/
theorem actual_integral : ∀ i : Fin 198, (polynomials i).integral = true := by
  native_decide

end DiskCovering.N20.Root.PolynomialData
