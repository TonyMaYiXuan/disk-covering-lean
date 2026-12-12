module

public import DiskCovering.N11.Lower.Exact.DualNormClosure

@[expose] public section

/-!
Small polynomial identities behind all N11 contacts.  They work over a
commutative ring, including dual numbers.  No differentiable path, implicit
function theorem, or expanded contact polynomial certificate is needed.
-/

namespace DiskCovering.N11.Lower.Exact.QuadraticContact

abbrev RPoint (K : Type*) := K × K

section Ring

variable {K : Type*} [CommRing K]

def sub (p q : RPoint K) : RPoint K := (p.1-q.1, p.2-q.2)
def scale (a : K) (p : RPoint K) : RPoint K := (a*p.1, a*p.2)
def mirror (p : RPoint K) : RPoint K := (p.1, -p.2)
def dot (p q : RPoint K) : K := p.1*q.1+p.2*q.2
def sqNorm (p : RPoint K) : K := p.1^2+p.2^2
def sqDist (p q : RPoint K) : K := (p.1-q.1)^2+(p.2-q.2)^2

theorem sqNorm_mirror (p : RPoint K) : sqNorm (mirror p) = sqNorm p := by
  dsimp [sqNorm, mirror]
  ring

theorem sqDist_mirror (p q : RPoint K) :
    sqDist (mirror p) (mirror q) = sqDist p q := by
  dsimp [sqDist, mirror]
  ring

theorem sqDist_mirror_axis (p : RPoint K) (a : K) :
    sqDist (mirror p) (a,0) = sqDist p (a,0) := by
  dsimp [sqDist, mirror]
  ring

theorem sqDist_sub_center (q u : RPoint K) :
    sqDist q (sub q u) = sqNorm u := by
  dsimp [sqDist, sub, sqNorm]
  ring

theorem sqDist_scale (a : K) (p q : RPoint K) :
    sqDist (scale a p) (scale a q) = a^2*sqDist p q := by
  dsimp [sqDist, scale]
  ring

theorem sqNorm_scale (a : K) (p : RPoint K) :
    sqNorm (scale a p) = a^2*sqNorm p := by
  dsimp [sqNorm, scale]
  ring

/-- The reflection formula only needs one multiplicative equation for k.
Its denominator is proved a unit separately when this is evaluated in Jets. -/
theorem reflection_incidence (R k : K) (q u : RPoint K)
    (hq : sqNorm q = R^2) (hu : sqNorm u = 1)
    (hk : k*(R^2+1-2*dot q u) = R^2-1) :
    sqNorm (sub (scale k (sub q u)) u) = R^2 ∧
      sqDist (sub (scale k (sub q u)) u) (sub q u) = 1 := by
  dsimp [sqNorm, sqDist, dot, sub, scale] at *
  constructor
  · linear_combination k^2*hq + (k+1)^2*hu + (k+1)*hk
  · linear_combination (k-1)^2*hq + k^2*hu + (k-1)*hk

/-- The only nontrivial final-center contact identity.  The two relations
are exactly 2g=L-R and vy=-g(qx+R), so no division is hidden in this lemma. -/
theorem last_center_defect
    (qx y R L g v : K)
    (hg : 2*g = L-R) (hv : v*y = -g*(qx+R)) :
    4*y^2*(sqDist (-R,0) (g,v)-1) =
      2*(qx+R)*(2*(1-R*L)*qx+R*(L^2+R^2-2)) +
      ((L+R)^2-4)*(sqNorm (qx,y)-R^2) := by
  have hL : L = 2*g+R := by linear_combination -hg
  rw [hL]
  dsimp [sqDist, sqNorm]
  linear_combination 4*(v*y-g*(qx+R))*hv

theorem last_center_left_equal
    (R L g v : K) (hg : 2*g = L-R) :
    sqDist (L,0) (g,v) = sqDist (-R,0) (g,v) := by
  dsimp [sqDist]
  linear_combination -(L+R)*hg

theorem last_center_outer_equal
    (qx y R g v : K)
    (hq : sqNorm (qx,y) = R^2) (hv : v*y = -g*(qx+R)) :
    sqDist (qx,y) (g,v) = sqDist (-R,0) (g,v) := by
  dsimp [sqDist, sqNorm] at *
  linear_combination hq - 2*hv

end Ring

noncomputable section
open DiskCovering.N11.Lower.Exact.DualNormClosure

/-- Nonzero scalar part is the exact unit condition needed by each
reflection denominator.  A nonzero Jet itself would not suffice. -/
theorem jet_reflection_incidence (R : Jet) (q u : RPoint Jet)
    (hq : sqNorm q = R^2) (hu : sqNorm u = 1)
    (hD : (R^2+1-2*dot q u).fst ≠ 0) :
    let k := (R^2-1)*(R^2+1-2*dot q u)⁻¹
    sqNorm (sub (scale k (sub q u)) u) = R^2 ∧
      sqDist (sub (scale k (sub q u)) u) (sub q u) = 1 := by
  apply reflection_incidence R _ q u hq hu
  rw [mul_assoc, TrivSqZeroExt.inv_mul_cancel hD, mul_one]

/-- Scalar branch closure and its two first-order companions all use the
same contact proof.  The cancellation is valid for the entire Jet. -/
theorem jet_last_center_contacts
    (qx y R L g v : Jet)
    (hg : 2*g = L-R) (hv : v*y = -g*(qx+R))
    (hq : sqNorm (qx,y) = R^2)
    (hG : 2*(1-R*L)*qx+R*(L^2+R^2-2) = 0)
    (hy : y.fst ≠ 0) :
    sqDist (-R,0) (g,v) = 1 ∧
      sqDist (L,0) (g,v) = 1 ∧ sqDist (qx,y) (g,v) = 1 := by
  have hid := last_center_defect qx y R L g v hg hv
  rw [hG, hq, sub_self, mul_zero, mul_zero, add_zero] at hid
  have hunit : (4*y^2).fst ≠ 0 := by
    change (4 : ℝ)*y.fst^2 ≠ 0
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
  have hfirst : sqDist (-R,0) (g,v) = 1 := by
    apply sub_eq_zero.mp
    apply zero_of_mul_right (b := 4*y^2) _ hunit
    simpa only [mul_comm] using hid
  exact ⟨hfirst, (last_center_left_equal R L g v hg).trans hfirst,
    (last_center_outer_equal qx y R g v hq hv).trans hfirst⟩

end
end DiskCovering.N11.Lower.Exact.QuadraticContact
