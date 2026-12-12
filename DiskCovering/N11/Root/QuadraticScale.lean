module

public import DiskCovering.N11.Root.JetContacts
public import DiskCovering.N11.Lower.Exact.QuadraticTraceCore

@[expose] public section

/-!
The 104-row certificate stores horizontal coordinates and physical vertical
coordinates divided by y = sqrt(1-x²).  These short algebraic bridges bind
that convention to RootJet11's literal geometric chart.  Choose
w = 2*b*y*f, so its required square is automatic on either proportional
seed.  No second square root branch needs to be constructed.
-/
namespace DiskCovering.N11.Root.RootQuadraticScale11

open Lower.Exact.QuadraticContact
section Ring
variable {K : Type*} [CommRing K]

def toScaled (inverseY : K) (p : RPoint K) : RPoint K :=
  (p.1,inverseY*p.2)

def fromScaled (y : K) (p : RPoint K) : RPoint K := (p.1,y*p.2)

def weightedDot (Y : K) (p q : RPoint K) : K := p.1*q.1+Y*p.2*q.2

theorem from_toScaled (y inverseY : K) (hy : inverseY*y = 1) (p : RPoint K) :
    fromScaled y (toScaled inverseY p) = p := by
  apply Prod.ext
  · rfl
  · change y*(inverseY*p.2) = p.2
    calc
      _ = (inverseY*y)*p.2 := by ring
      _ = _ := by rw [hy,one_mul]

theorem toScaled_sub (inverseY : K) (p q : RPoint K) :
    toScaled inverseY (sub p q) = sub (toScaled inverseY p) (toScaled inverseY q) := by
  apply Prod.ext <;> dsimp [toScaled,sub]; ring

theorem toScaled_scale (inverseY a : K) (p : RPoint K) :
    toScaled inverseY (scale a p) = scale a (toScaled inverseY p) := by
  apply Prod.ext <;> dsimp [toScaled,scale]; ring

theorem weightedDot_toScaled (y inverseY : K) (hy : inverseY*y = 1)
    (p q : RPoint K) :
    weightedDot (y^2) (toScaled inverseY p) (toScaled inverseY q) =
      Lower.Exact.QuadraticContact.dot p q := by
  dsimp [weightedDot,toScaled,Lower.Exact.QuadraticContact.dot]
  linear_combination p.2*q.2*(inverseY*y+1)*hy

theorem toScaled_reflection (y inverseY R k : K)
    (hy : inverseY*y = 1) (p u : RPoint K)
    (hk : k*(R^2+1-2*Lower.Exact.QuadraticContact.dot p u) = R^2-1) :
    toScaled inverseY (sub (scale k (sub p u)) u) =
      Lower.Exact.QuadraticContact.sub (scale k
        (Lower.Exact.QuadraticContact.sub (toScaled inverseY p) (toScaled inverseY u)))
        (toScaled inverseY u) ∧
      k*(R^2+1-2*weightedDot (y^2) (toScaled inverseY p) (toScaled inverseY u)) =
      R^2-1 := by
  constructor
  · rw [toScaled_sub,toScaled_scale,toScaled_sub]
  · rw [weightedDot_toScaled y inverseY hy]
    exact hk

end Ring

noncomputable section
open Lower.Exact.DualNormClosure
open DiskCovering.N11.Root.RootJet11

namespace Chart

def extensionRoot (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet := 2*z.b*z.y*z.f

def extensionSquare (z : DiskCovering.N11.Root.RootJet11.Chart) : Jet :=
  (1-z.x^2)*(4*z.b^2-(z.R^2-z.b^2-1)^2)

theorem y_fst_ne_zero (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) : z.y.fst ≠ 0 := by
  exact (Real.sqrt_pos.mpr hz.y_radicand_pos).ne'

theorem extensionRoot_sq (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) :
    extensionRoot z ^ 2 = extensionSquare z := by
  have hy : z.y^2 = 1-z.x^2 := sqrtJet_sq _ hz.y_radicand_pos
  have hf : z.f^2 = 1-z.e^2 := sqrtJet_sq _ hz.f_radicand_pos
  have hb : (2*z.b).fst ≠ 0 := by
    change (2 : ℝ)*z.b.fst ≠ 0
    exact mul_ne_zero (by norm_num) hz.b_ne
  have he : z.e*(2*z.b) = z.R^2-z.b^2-1 := by
    rw [RootJet11.Chart.e,mul_assoc,TrivSqZeroExt.inv_mul_cancel hb,mul_one]
  unfold extensionRoot extensionSquare
  calc
    _ = z.y^2*((2*z.b)^2*z.f^2) := by ring
    _ = z.y^2*((2*z.b)^2*(1-z.e^2)) := by rw [hf]
    _ = z.y^2*((2*z.b)^2-(z.e*(2*z.b))^2) := by ring
    _ = _ := by rw [he,hy]; ring

theorem extensionRoot_fst_pos (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular)
    (hb : 0 < z.b.fst) : 0 < (extensionRoot z).fst := by
  have hy : 0 < z.y.fst := Real.sqrt_pos.mpr hz.y_radicand_pos
  have hf : 0 < z.f.fst := Real.sqrt_pos.mpr hz.f_radicand_pos
  change 0 < 2*z.b.fst*z.y.fst*z.f.fst
  positivity

/-- Atom B in the stored trace is (R²+b²−1)/(2b). -/
theorem q0_horizontal_atom (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) :
    z.q0.1*(2*z.b) = z.R^2+z.b^2-1 := by
  have hb : (2*z.b).fst ≠ 0 := by
    change (2 : ℝ)*z.b.fst ≠ 0
    exact mul_ne_zero (by norm_num) hz.b_ne
  have he : z.e*(2*z.b) = z.R^2-z.b^2-1 := by
    rw [RootJet11.Chart.e,mul_assoc,TrivSqZeroExt.inv_mul_cancel hb,mul_one]
  change (z.b+z.e)*(2*z.b) = _
  linear_combination he

/-- Atom f_div_y has triple (0,1,2*b*(1-x²)); this is exactly the
normalized vertical component of the source chart. -/
theorem q0_vertical_atom (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) :
    (toScaled z.y⁻¹ z.q0).2*(2*z.b*(1-z.x^2)) = extensionRoot z := by
  have hy : z.y^2 = 1-z.x^2 := sqrtJet_sq _ hz.y_radicand_pos
  have hi : z.y⁻¹*z.y = 1 := TrivSqZeroExt.inv_mul_cancel (y_fst_ne_zero z hz)
  change (z.y⁻¹*z.f)*(2*z.b*(1-z.x^2)) = 2*z.b*z.y*z.f
  rw [← hy]
  calc
    _ = (z.y⁻¹*z.y)*(2*z.b*z.y*z.f) := by ring
    _ = _ := by rw [hi,one_mul]

theorem up_down_atoms (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular) :
    toScaled z.y⁻¹ z.uMinus = (z.x,-1) ∧
    toScaled z.y⁻¹ z.uPlus = (z.x,1) := by
  have hi : z.y⁻¹*z.y = 1 := TrivSqZeroExt.inv_mul_cancel (y_fst_ne_zero z hz)
  constructor
  · apply Prod.ext
    · rfl
    · simpa [toScaled,RootJet11.Chart.uMinus,mul_neg] using congrArg Neg.neg hi
  · apply Prod.ext
    · rfl
    · exact hi

/-- The scaled reflector has literally the same denominator and operation
DAG as the actual Jet reflector. The three applications use the same lemma. -/
theorem reflected_point_binding (z : DiskCovering.N11.Root.RootJet11.Chart) (hz : z.Regular)
    (q u : JPoint) :
    toScaled z.y⁻¹ (DiskCovering.N11.Root.RootJet11.otherCirclePoint z.R q u) =
      let q' := toScaled z.y⁻¹ q
      let u' := toScaled z.y⁻¹ u
      let k := (z.R^2-1)*(z.R^2+1-2*weightedDot (1-z.x^2) q' u')⁻¹
      Lower.Exact.QuadraticContact.sub (Lower.Exact.QuadraticContact.scale k
        (Lower.Exact.QuadraticContact.sub q' u')) u' := by
  have hy : z.y^2 = 1-z.x^2 := sqrtJet_sq _ hz.y_radicand_pos
  have hi : z.y⁻¹*z.y = 1 := TrivSqZeroExt.inv_mul_cancel (y_fst_ne_zero z hz)
  have hd := weightedDot_toScaled z.y z.y⁻¹ hi q u
  rw [hy] at hd
  dsimp only
  rw [hd]
  unfold DiskCovering.N11.Root.RootJet11.otherCirclePoint
  rw [toScaled_sub,toScaled_scale,toScaled_sub]

end Chart


end
end DiskCovering.N11.Root.RootQuadraticScale11
