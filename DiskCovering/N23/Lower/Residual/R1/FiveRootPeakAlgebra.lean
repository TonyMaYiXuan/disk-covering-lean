module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

@[expose] public section

/-! The two squarings used in the original five-root peak proof are
necessary implications, proved as polynomial identities.  In particular,
the root-cover checks are allowed to retain additional roots introduced
by squaring; no reverse implication or root-count assumption is used. -/

namespace DiskCovering.N23.Lower.Residual.R1.FiveRootPeakAlgebra

open DiskCovering.N23.Lower.Exact.PositiveBasisRootCover DiskCovering.Exact.Root.PolynomialListCertificate DiskCovering.N23.Lower.Residual.R1.FiveRootPeakSource

noncomputable section

def nearResidual (s t : ℝ) : ℝ :=
  let d := (comparisonScale : ℝ)
  let u := (t - s) / 2
  let m := s + u
  let h := 1 - u^2
  let c := d^2 - 1 - t^2
  let delta := ((d + 1)^2 - t^2) * (t^2 - (d - 1)^2)
  let j := 16 * (price : ℝ)^2 * c^2 * h * m^2
  let k := t^2 * delta
  (j * (m^2 - 1 - h) - k * ((1 + u*s)^2 + h))^2 -
    4*h*(j + k*(1 + u*s))^2

def farResidual (s t : ℝ) : ℝ :=
  let d := (comparisonScale : ℝ)
  let l := t - 1
  let c := d^2 - 1 - t^2
  let delta := ((d + 1)^2 - t^2) * (t^2 - (d - 1)^2)
  let triangle := ((l+s)^2 - 9) * (9 - (l-s)^2)
  let x := 16*(price : ℝ)^2*c^2*l^2*triangle*(l^2-1)
  let y := (l^2-s^2+9)^2*t^2*delta*(l^2-1)
  let z := t^2*delta*triangle
  (x-y-z)^2 - 4*y*z

theorem nearPolynomial_eval (s : ℚ) (t : ℝ) :
    eval (nearPolynomial s) t = nearResidual (s : ℝ) t := by
  simp only [nearPolynomial, radialNumerator, radialDiscriminant,
    variablePolynomial, eval_add, eval_scale, eval_mul, eval_power, eval]
  push_cast
  dsimp only [nearResidual]
  ring

theorem farPolynomial_eval (s : ℚ) (t : ℝ) :
    eval (farPolynomial s) t = farResidual (s : ℝ) t := by
  simp only [farPolynomial, radialNumerator, radialDiscriminant,
    variablePolynomial, eval_add, eval_scale, eval_mul, eval_power, eval]
  push_cast
  dsimp only [farResidual]
  ring

theorem near_two_squarings {j k m v h H : ℝ}
    (hh : h^2 = H)
    (hstation : j*(m^2-(1+h)^2) = k*(v+h)^2) :
    (j*(m^2-1-H)-k*(v^2+H))^2 - 4*H*(j+k*v)^2 = 0 := by
  have he : j*(m^2-1-H)-k*(v^2+H) = 2*h*(j+k*v) := by
    calc
      j*(m^2-1-H)-k*(v^2+H) =
          j*(m^2-(1+h)^2)-k*(v+h)^2+2*h*(j+k*v) := by
        rw [← hh]
        ring
      _ = 2*h*(j+k*v) := by rw [hstation]; ring
  rw [he]
  calc
    (2*h*(j+k*v))^2 - 4*H*(j+k*v)^2 =
        4*(h^2-H)*(j+k*v)^2 := by ring
    _ = 0 := by rw [hh]; ring

theorem far_two_squarings {a b c X Y Z : ℝ}
    (ha : a^2 = X) (hb : b^2 = Y) (hc : c^2 = Z)
    (hstation : a = b+c) :
    (X-Y-Z)^2 - 4*Y*Z = 0 := by
  rw [← ha, ← hb, ← hc, hstation]
  ring

theorem near_stationary_zero (s : ℚ) (t h v w : ℝ)
    (hh : h^2 = 1-((t-(s : ℝ))/2)^2)
    (hv : v^2 = (((comparisonScale : ℝ)+1)^2-t^2)*
      (t^2-((comparisonScale : ℝ)-1)^2))
    (hw : w^2 = ((s : ℝ)+(t-(s : ℝ))/2)^2-(1+h)^2)
    (hstation : 4*(price : ℝ)*((comparisonScale : ℝ)^2-1-t^2)*
      h*((s : ℝ)+(t-(s : ℝ))/2)*w =
      t*v*(1+((t-(s : ℝ))/2)*(s : ℝ)+h)) :
    eval (nearPolynomial s) t = 0 := by
  rw [nearPolynomial_eval]
  let u := (t-(s : ℝ))/2
  let m := (s : ℝ)+u
  let H := 1-u^2
  let C := (comparisonScale : ℝ)^2-1-t^2
  let D := (((comparisonScale : ℝ)+1)^2-t^2)*
    (t^2-((comparisonScale : ℝ)-1)^2)
  let J := 16*(price : ℝ)^2*C^2*H*m^2
  let K := t^2*D
  have hh' : h^2 = H := hh
  have hv' : v^2 = D := hv
  have hw' : w^2 = m^2-(1+h)^2 := hw
  have hs' : 4*(price : ℝ)*C*h*m*w = t*v*(1+u*(s : ℝ)+h) := hstation
  have hsquare : J*(m^2-(1+h)^2) = K*(1+u*(s : ℝ)+h)^2 := by
    calc
      J*(m^2-(1+h)^2) = (4*(price : ℝ)*C*h*m*w)^2 := by
        dsimp only [J]
        rw [← hw', ← hh']
        ring
      _ = (t*v*(1+u*(s : ℝ)+h))^2 := congrArg (fun x : ℝ => x^2) hs'
      _ = K*(1+u*(s : ℝ)+h)^2 := by
        dsimp only [K]
        rw [← hv']
        ring
  exact near_two_squarings hh' hsquare

theorem far_stationary_zero (s : ℚ) (t v w h : ℝ)
    (hv : v^2 = (((comparisonScale : ℝ)+1)^2-t^2)*
      (t^2-((comparisonScale : ℝ)-1)^2))
    (hw : w^2 = (((t-1)+(s : ℝ))^2-9)*
      (9-((t-1)-(s : ℝ))^2))
    (hh : h^2 = (t-1)^2-1)
    (hstation : 4*(price : ℝ)*((comparisonScale : ℝ)^2-1-t^2)*(t-1)*w*h =
      t*v*((t-1)^2-(s : ℝ)^2+9)*h+t*v*w) :
    eval (farPolynomial s) t = 0 := by
  rw [farPolynomial_eval]
  let l := t-1
  let C := (comparisonScale : ℝ)^2-1-t^2
  let D := (((comparisonScale : ℝ)+1)^2-t^2)*
    (t^2-((comparisonScale : ℝ)-1)^2)
  let delta := ((l+(s : ℝ))^2-9)*(9-(l-(s : ℝ))^2)
  have hv' : v^2 = D := hv
  have hw' : w^2 = delta := hw
  have hh' : h^2 = l^2-1 := hh
  have ha : (4*(price : ℝ)*C*l*w*h)^2 =
      16*(price : ℝ)^2*C^2*l^2*delta*(l^2-1) := by
    rw [← hw', ← hh']
    ring
  have hb : (t*v*(l^2-(s : ℝ)^2+9)*h)^2 =
      (l^2-(s : ℝ)^2+9)^2*t^2*D*(l^2-1) := by
    rw [← hv', ← hh']
    ring
  have hc : (t*v*w)^2 = t^2*D*delta := by
    rw [← hv', ← hw']
    ring
  exact far_two_squarings ha hb hc hstation

end
end DiskCovering.N23.Lower.Residual.R1.FiveRootPeakAlgebra
