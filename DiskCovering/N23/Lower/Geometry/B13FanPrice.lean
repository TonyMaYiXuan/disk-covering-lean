module

public import DiskCovering.N23.Lower.Geometry.TrianglePriceData

@[expose] public section

/-! Fixed B13 prices, attached to the two original triangles sharing the
same shallow point and middle owner. There is no convexity assumption on
the outside polygon and no sign condition on the actual exterior turn. -/
namespace DiskCovering.N23.Lower.Geometry.B13FanPrice
open Root (U U_pos)
open DiskCovering.Geometry.Basic (cross vsub)

open DiskCovering.N23.Lower.Geometry.TrianglePrice DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry
noncomputable section

def p : ℝ := 4412536/10^7
def q : ℝ := 7230559/10^7
def eta : ℝ := 12/25

def theta (s o a : Point) : ℝ := angle (vsub o s) (vsub a s)
def middleAngle (s o a : Point) : ℝ := angle (vsub a o) (vsub s o)
def epsilon (s o a b : Point) : ℝ := Real.pi-middleAngle s o a-middleAngle s o b

theorem nonuniform_triangle (a b c : ℝ) (h : angleDomain a b c) :
    normalizedArea a b c+p*a+q*b≤2595155574/10^9 := by
  have hh := nonuniformCert.sound nonuniform_checked a b c h
  norm_num [nonuniformCert,p,q] at hh ⊢
  exact hh

theorem preserved_triangle (a b c : ℝ) (h : angleDomain a b c) :
    normalizedArea a b c+(p+eta)*a+q*b≤3154004725/10^9 := by
  have hs : angleDomain b a c := ⟨h.2.1,h.1,h.2.2.1,by linarith [h.2.2.2]⟩
  have hh := preservedCert.sound preserved_checked b a c hs
  norm_num [preservedCert,p,q,eta] at hh ⊢
  unfold normalizedArea at hh ⊢
  nlinarith

private theorem nonuniform_pair_budget :
    2*(2595155574/10^9 : ℝ)-q*Real.pi<2918765/10^6 := by
  unfold q
  linarith [Real.pi_gt_d20]

private theorem preserved_pair_budget :
    2*(3154004725/10^9 : ℝ)-q*Real.pi<4036462347/10^9 := by
  unfold q
  linarith [Real.pi_gt_d20]

/-- Two supplied circumcircles belong to the same actual fan. The price is
proved for its full real angle domain, and not assumed of this pair. -/
theorem pair_bound {s o a b h₀ h₁ : Point} {R₀ R₁ u P Q C K : ℝ}
    (hu : 0<u) (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hR₀u : R₀≤u) (hR₁u : R₁≤u)
    (hs₀ : sqDist s h₀=R₀^2) (ho₀ : sqDist o h₀=R₀^2) (ha₀ : sqDist a h₀=R₀^2)
    (hs₁ : sqDist s h₁=R₁^2) (ho₁ : sqDist o h₁=R₁^2) (hb₁ : sqDist b h₁=R₁^2)
    (hne₀ : cross (vsub o s) (vsub a s)≠0)
    (hne₁ : cross (vsub o s) (vsub b s)≠0)
    (price : ∀ a b c : ℝ, angleDomain a b c → normalizedArea a b c+P*a+Q*b≤C)
    (budget : 2*C-Q*Real.pi<K) :
    triangleArea s o a+triangleArea s o b+u^2*P*(theta s o a+theta s o b)<
      u^2*(K+Q*epsilon s o a b) := by
  have h₀ := actual_price hR₀ hu.le hR₀u hs₀ ho₀ ha₀ hne₀ price
  have h₁ := actual_price hR₁ hu.le hR₁u hs₁ ho₁ hb₁ hne₁ price
  have hm := mul_lt_mul_of_pos_left budget (sq_pos_of_pos hu)
  unfold theta epsilon middleAngle
  nlinarith

theorem nonuniform_pair {s o a b h₀ h₁ : Point} {R₀ R₁ : ℝ}
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hR₀U : R₀≤U) (hR₁U : R₁≤U)
    (hs₀ : sqDist s h₀=R₀^2) (ho₀ : sqDist o h₀=R₀^2) (ha₀ : sqDist a h₀=R₀^2)
    (hs₁ : sqDist s h₁=R₁^2) (ho₁ : sqDist o h₁=R₁^2) (hb₁ : sqDist b h₁=R₁^2)
    (hne₀ : cross (vsub o s) (vsub a s)≠0)
    (hne₁ : cross (vsub o s) (vsub b s)≠0) :
    triangleArea s o a+triangleArea s o b+U^2*p*(theta s o a+theta s o b)<
      U^2*(2918765/10^6+q*epsilon s o a b) :=
  pair_bound U_pos hR₀ hR₁ hR₀U hR₁U hs₀ ho₀ ha₀ hs₁ ho₁ hb₁ hne₀ hne₁
    nonuniform_triangle nonuniform_pair_budget

theorem preserved_pair {s o a b h₀ h₁ : Point} {R₀ R₁ : ℝ}
    (hR₀ : 0≤R₀) (hR₁ : 0≤R₁) (hR₀U : R₀≤U) (hR₁U : R₁≤U)
    (hs₀ : sqDist s h₀=R₀^2) (ho₀ : sqDist o h₀=R₀^2) (ha₀ : sqDist a h₀=R₀^2)
    (hs₁ : sqDist s h₁=R₁^2) (ho₁ : sqDist o h₁=R₁^2) (hb₁ : sqDist b h₁=R₁^2)
    (hne₀ : cross (vsub o s) (vsub a s)≠0)
    (hne₁ : cross (vsub o s) (vsub b s)≠0) :
    triangleArea s o a+triangleArea s o b+U^2*(p+eta)*(theta s o a+theta s o b)<
      U^2*(4036462347/10^9+q*epsilon s o a b) :=
  pair_bound U_pos hR₀ hR₁ hR₀U hR₁U hs₀ ho₀ ha₀ hs₁ ho₁ hb₁ hne₀ hne₁
    preserved_triangle preserved_pair_budget

end
end DiskCovering.N23.Lower.Geometry.B13FanPrice
