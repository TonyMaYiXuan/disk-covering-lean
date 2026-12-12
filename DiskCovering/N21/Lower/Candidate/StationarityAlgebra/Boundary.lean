module

public import DiskCovering.N21.Root.Contacts

@[expose] public section

/-! Local algebra on actual geometric inputs; no competitor assumptions. -/

namespace DiskCovering.N21.Lower.Candidate.StationarityAlgebra
open Geometry.Basic (cross sqNorm vsmul vsub)
noncomputable section

def boundaryB (a b : Point) (r : ℝ) : Fin 2 → ℝ :=
  ![Geometry.Basic.cross (Root.Upper.boundaryNumerator a b r) b,
    Geometry.Basic.cross a (Root.Upper.boundaryNumerator a b r)]

def boundaryDGradient (a b : Point) : Fin 2 → Point :=
  ![(b.2, -b.1), (-a.2, a.1)]

def boundaryGradient (a b : Point) (r : ℝ) : Fin 2 → Point :=
  let A := (1 + sqNorm a - r^2) / 2
  let B := (1 + sqNorm b - r^2) / 2
  let m := Root.Upper.boundaryNumerator a b r
  let d := Geometry.Basic.cross a b
  ![(2*m.1*(a.1*b.2)+2*m.2*(B-b.1*a.1)-2*d*b.2,
      2*m.1*(a.2*b.2-B)-2*m.2*b.1*a.2+2*d*b.1),
    (-2*m.1*b.1*a.2+2*m.2*(a.1*b.1-A)+2*d*a.2,
      2*m.1*(A-b.2*a.2)+2*m.2*a.1*b.2-2*d*a.1)]

theorem boundary_numerator_identity (a b : Point) (r : ℝ) (j : Fin 2) :
    vsmul (2 * boundaryB a b r j)
      (vsub (vsmul (Geometry.Basic.cross a b) (![a,b] j)) (Root.Upper.boundaryNumerator a b r)) =
    vsub (vsmul (Geometry.Basic.cross a b) (boundaryGradient a b r j))
      (vsmul (2 * Root.Upper.boundaryPolynomial a b r) (boundaryDGradient a b j)) := by
  fin_cases j <;> apply Prod.ext <;>
    norm_num [boundaryB, boundaryGradient, boundaryDGradient, Root.Upper.boundaryPolynomial,
      Root.Upper.boundaryNumerator, vsmul, vsub, sqNorm, Geometry.Basic.cross] <;> ring

private theorem cancel_boundary {d B x m g e t : ℝ}
    (hd : d ≠ 0) (he : e = 0) (h : 2*B*(d*x-m) = d*g-2*e*t) :
    B * (x-m/d) = g/2 := by
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hd))
  calc
    2*d*(B*(x-m/d)) = 2*B*(d*x-m) := by field_simp [hd]
    _ = d*g := by simpa only [he, mul_zero, zero_mul, sub_zero] using h
    _ = 2*d*(g/2) := by ring

theorem boundary_force_identity (a b : Point) (r : ℝ) (j : Fin 2)
    (hd : Geometry.Basic.cross a b ≠ 0) (he : Root.Upper.boundaryPolynomial a b r = 0) :
    vsmul (boundaryB a b r j) (vsub (![a,b] j) (Root.Upper.boundaryPointOf a b r)) =
      vsmul (1/2) (boundaryGradient a b r j) := by
  have h := boundary_numerator_identity a b r j
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · simpa [vsmul, vsub, Root.Upper.boundaryPointOf, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using cancel_boundary hd he hx
  · simpa [vsmul, vsub, Root.Upper.boundaryPointOf, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using cancel_boundary hd he hy

/-- Boundary balance is exactly radial; its scalar multiplier is polynomial. -/
theorem boundary_endpoint_radial (a b : Point) (r scale : ℝ)
    (hd : Geometry.Basic.cross a b ≠ 0) :
    let q := Root.Upper.boundaryPointOf a b r
    let μ := scale * (boundaryB a b r 0 + boundaryB a b r 1 - (Geometry.Basic.cross a b)^2)
    (scale * boundaryB a b r 0 * (q.1-a.1) +
      scale * boundaryB a b r 1 * (q.1-b.1),
      scale * boundaryB a b r 0 * (q.2-a.2) +
      scale * boundaryB a b r 1 * (q.2-b.2)) = vsmul μ q := by
  apply Prod.ext <;>
    dsimp [Root.Upper.boundaryPointOf, boundaryB, vsmul]
  all_goals field_simp [hd]
  all_goals dsimp [Geometry.Basic.cross, Root.Upper.boundaryNumerator, sqNorm]; ring

end
end DiskCovering.N21.Lower.Candidate.StationarityAlgebra
