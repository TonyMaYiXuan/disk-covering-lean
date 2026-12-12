module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Coordinates
public import DiskCovering.N25.Lower.Exact.PolarLinearCertificate

@[expose] public section

/-! Affine sector, perspective secant and perspective tangent rows on the
same actual ray. Its product coordinate is its actual radius times its
unwrapped signed angle. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.AngularSector

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Exact.Interval DiskCovering.N25.Lower.Exact.PolarLinearCertificate

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} {g : Family} (H : Chart P g)

def slope (s : DiskCovering.N25.Lower.B16.Plane.Short.Sector) : ℚ := (s.last-s.first)/(s.hi-s.lo)
def intercept (s : DiskCovering.N25.Lower.B16.Plane.Short.Sector) : ℚ := s.first-slope s*s.lo

theorem affine (v : Ray) (s : DiskCovering.N25.Lower.B16.Plane.Short.Sector) (hc : s.check=true) {r₀ : ℝ}
    (lower : r₀≤v.rad (P:=P))
    (range : (s.lo:ℝ)≤v.phase H ∧ v.phase H≤(s.hi:ℝ)) :
    -(s.x:ℝ)*(point H v.knot).1-(s.y:ℝ)*(point H v.knot).2+
    ((min s.first s.last:ℚ):ℝ)*v.rad (P:=P)+
    r₀*(slope s:ℝ)*v.phase H≤
      -r₀*((intercept s:ℝ)-((min s.first s.last:ℚ):ℝ))+32/10^8 := by
  have h := s.sound hc (v.polar H) (v.rad_nonnegative (P:=P)) lower
    (coord_box H v.knot) range
  dsimp only [intercept,slope]
  push_cast at h ⊢
  linarith only [h]

theorem product (v : Ray) (s : DiskCovering.N25.Lower.B16.Plane.Short.Sector) (hc : s.check=true)
    (range : (s.lo:ℝ)≤v.phase H ∧ v.phase H≤(s.hi:ℝ)) :
    -(s.x:ℝ)*(point H v.knot).1-(s.y:ℝ)*(point H v.knot).2+
    (intercept s:ℝ)*v.rad (P:=P)+(slope s:ℝ)*(v.rad (P:=P)*v.phase H)≤32/10^8 := by
  have h := s.sound hc (v.polar H) (v.rad_nonnegative (P:=P)) (le_refl _)
    (coord_box H v.knot) range
  dsimp only [intercept,slope]
  push_cast at h ⊢
  linarith only [h]

structure Tangent where
  cert : Polar
  x : ℚ
  y : ℚ
  intercept : ℚ
  slope : ℚ
  deriving DecidableEq

def coordBounds : Bounds := ⟨-5,5⟩
def radialBounds : Bounds := ⟨0,5⟩
def productBounds (t : Tangent) : Bounds :=
  mulBounds radialBounds ⟨t.cert.lower,t.cert.upper⟩

def Tangent.check (t : Tangent) : Bool :=
  t.cert.check && t.cert.tangent && decide (
    roundingError t.cert.xBox coordBounds t.x+
    roundingError t.cert.yBox coordBounds t.y+
    roundingError t.cert.radiusBox radialBounds (-t.intercept)+
    roundingError t.cert.productBox (productBounds t) (-t.slope)≤32/10^8)

theorem Tangent.sound (t : Tangent) {H : Chart P g} (v : Ray) (hc : t.check=true)
    (range : (t.cert.lower:ℝ)≤v.phase H ∧ v.phase H≤(t.cert.upper:ℝ)) :
    (t.x:ℝ)*(point H v.knot).1+(t.y:ℝ)*(point H v.knot).2-
    (t.intercept:ℝ)*v.rad (P:=P)-(t.slope:ℝ)*(v.rad (P:=P)*v.phase H)≤32/10^8 := by
  have c := Bool.and_eq_true_iff.mp hc
  have hc' := (Bool.and_eq_true_iff.mp c.1).1
  have b := coord_box H v.knot
  have box {z : ℝ} (bound : |z|≤5) : Contains coordBounds z := by
    simpa [Contains,coordBounds] using abs_le.mp bound
  have br : Contains radialBounds (v.rad (P:=P)) :=
    ⟨by simpa [radialBounds] using v.rad_nonnegative (P:=P),
     by simpa [radialBounds] using v.rad_le_five (P:=P)⟩
  have bt : Contains (productBounds t) (v.rad (P:=P)*v.phase H) :=
    mulBounds_contains br (show Contains ⟨t.cert.lower,t.cert.upper⟩ (v.phase H) from range)
  have paid := DiskCovering.N25.Lower.Exact.PolarLinearCertificate.Polar.rounded_row hc' (v.polar H) (v.rad_nonnegative (P:=P)) range
    (box b.1) (box b.2) br bt t.x t.y (-t.intercept) (-t.slope) (32/10^8)
    (of_decide_eq_true c.2)
  push_cast at paid
  linarith only [paid]

end DiskCovering.N25.Lower.B16.Plane.Contraction.AngularSector
