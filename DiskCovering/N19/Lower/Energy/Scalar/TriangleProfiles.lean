module

public import DiskCovering.N19.Lower.Energy.Scalar.FGConcavity
public import DiskCovering.N19.Lower.Energy.TriangleCapacitySaturation

@[expose] public section

/-!
The actual staircase capacity formulas, with one source of definitions.
The displayed functions are used only on the declared physical domains.
In particular their total real-valued definitions do not assert concavity
of an artificial continuation past the triangle-intersection endpoint.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
open Root (radius radius_pos)

open Classification.Model
noncomputable section

def Ebody (a d : ℝ) : ℝ := DiskCovering.Energy.Analytic.TriangleCapacity.e (T a - 1) d
def EGbody (a d : ℝ) : ℝ := DiskCovering.Energy.Analytic.TriangleCapacity.e (T a / 2) (d / 2)
def Mbody (a z : ℝ) : ℝ :=
  DiskCovering.Energy.Analytic.TriangleCapacity.e (T a) (z + 1) + Real.arcsin (1 / (z + 1)) / Real.pi
def Nbody (a d z : ℝ) : ℝ :=
  DiskCovering.Energy.Analytic.TriangleCapacity.e (T a) (z + 1) + DiskCovering.Energy.Analytic.TriangleCapacity.e (z + 1) d

def EFirst (a d : ℝ) : ℝ :=
  DiskCovering.Energy.Analytic.TriangleCapacity.eFirst (T a - 1) d * DiskCovering.Energy.SupportCapacity.radialFirst radius a
def EGFirst (a d : ℝ) : ℝ :=
  DiskCovering.Energy.Analytic.TriangleCapacity.eFirst (T a / 2) (d / 2) * (DiskCovering.Energy.SupportCapacity.radialFirst radius a / 2)
def MFirst (a z : ℝ) : ℝ :=
  DiskCovering.Energy.Analytic.TriangleCapacity.eFirst (T a) (z + 1) * DiskCovering.Energy.SupportCapacity.radialFirst radius a
def NFirst (a _d z : ℝ) : ℝ := MFirst a z

def E (a d : ℝ) : ℝ :=
  if (T a - 1) ^ 2 ≤ d ^ 2 + 1 then F a else Ebody a d

def EG (a d : ℝ) : ℝ :=
  if (T a) ^ 2 ≤ d ^ 2 + 4 then G a else EGbody a d

def M (a z : ℝ) : ℝ :=
  if (T a) ^ 2 ≤ (z + 1) ^ 2 + 3 then G a else Mbody a z

def linkedB (a z : ℝ) : ℝ := (T a) ^ 2 - (z + 1) ^ 2 - 1
def linkedC (d z : ℝ) : ℝ := (z + 1) ^ 2 - d ^ 2 + 1

def N (a d z : ℝ) : ℝ :=
  if linkedC d z ≤ 2 then M a z
  else if linkedB a z ≤ linkedC d z then EG a d
  else Nbody a d z

/-- True feasible responsibility domain for E or EG at fixed radial cap. -/
def domain (d : ℝ) : Set ℝ := {a ∈ Set.Icc (0 : ℝ) A | T a - 2 ≤ d}

def linkedDomain (d z : ℝ) : Set ℝ :=
  {a ∈ Set.Icc (0 : ℝ) A | T a - 2 ≤ d ∧ T a - 2 ≤ z}

theorem T_convex : ConvexOn ℝ (Set.Icc 0 A) T :=
  DiskCovering.Energy.Analytic.TriangleCapacity.Radial.radial_convexOn radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths

theorem T_monotone : MonotoneOn T (Set.Icc 0 A) :=
  DiskCovering.Energy.Analytic.TriangleCapacity.Radial.radial_monotoneOn radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths

theorem domain_convex (d : ℝ) : Convex ℝ (domain d) := by
  have h := T_convex.convex_le (d + 2)
  simpa only [domain, sub_le_iff_le_add] using h

theorem linkedDomain_convex (d z : ℝ) : Convex ℝ (linkedDomain d z) := by
  have h := (domain_convex d).inter (domain_convex z)
  convert h using 1
  ext a
  simp only [linkedDomain, domain, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem argument_E (a : ℝ) :
    DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 1 1 a = T a - 1 := by
  change (T a - 1) / 1 = T a - 1
  exact div_one _

theorem argument_EG (a : ℝ) :
    DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 2 a = T a / 2 := by
  change (T a - 0) / 2 = T a / 2
  rw [sub_zero]

theorem argument_lens (a : ℝ) :
    DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 1 a = T a := by
  change (T a - 0) / 1 = T a
  rw [sub_zero, div_one]

theorem capArgument_E (a : ℝ) : DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 1 1 a = F a := by
  simp only [DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument, DiskCovering.Energy.Analytic.TriangleCapacity.cap, argument_E]
  rfl

theorem capArgument_EG (a : ℝ) : DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 0 2 a = G a := by
  simp only [DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument, DiskCovering.Energy.Analytic.TriangleCapacity.cap, argument_EG, one_div_div]
  rfl

theorem E_eq_saturated {a d : ℝ} (ha : a ∈ Set.Icc 0 A) :
    E a d = DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated radius 1 1 d a := by
  have hu : 0 < T a - 1 := by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha).1]
  have hroot := Real.sqrt_nonneg (d ^ 2 + 1)
  have hsq := Real.sq_sqrt (show 0 ≤ d ^ 2 + 1 by positivity)
  have hcondition : (T a - 1) ^ 2 ≤ d ^ 2 + 1 ↔
      T a - 1 ≤ Real.sqrt (d ^ 2 + 1) := by constructor <;> intro h <;> nlinarith
  simp only [E, DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body,
    argument_E, capArgument_E, Ebody, hcondition]

theorem EG_eq_saturated {a d : ℝ} (ha : a ∈ Set.Icc 0 A) :
    EG a d = DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated radius 0 2 (d / 2) a := by
  have hu : 0 < T a / 2 := by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha).1]
  have hroot := Real.sqrt_nonneg ((d / 2) ^ 2 + 1)
  have hsq := Real.sq_sqrt (show 0 ≤ (d / 2) ^ 2 + 1 by positivity)
  have hcondition : (T a) ^ 2 ≤ d ^ 2 + 4 ↔
      T a / 2 ≤ Real.sqrt ((d / 2) ^ 2 + 1) := by
    constructor <;> intro h <;> nlinarith
  simp only [EG, DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body,
    argument_EG, capArgument_EG, EGbody, hcondition]

theorem E_cap_concave : ConcaveOn ℝ (DiskCovering.Energy.SupportCapacity.physicalDomain radius)
    (DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 1 1) := by
  have he : DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 1 1 = F := funext capArgument_E
  rw [he]
  exact Model.FGConcavity.F_concave

theorem EG_cap_concave : ConcaveOn ℝ (DiskCovering.Energy.SupportCapacity.physicalDomain radius)
    (DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 0 2) := by
  have he : DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.capArgument radius 0 2 = G := funext capArgument_EG
  rw [he]
  exact Model.FGConcavity.G_concave

/-- A false-majorant E row controls the complete feasible saturated E,
including the F side of its seam.  The source row's body anchor is kept. -/
theorem E_le_body_tangent {a a₀ d : ℝ} (hd : 0 < d)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ domain d)
    (hbody : d ^ 2 ≤ (T a₀ - 1) ^ 2 - 1) (hstrict : T a₀ - 2 < d) :
    E a d ≤ Ebody a₀ d + EFirst a₀ d * (a - a₀) := by
  have ha₀int : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain radius) := by
    simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, DiskCovering.Energy.SupportCapacity.maxArc, A, interior_Icc] using ha₀
  have hp₀ : DiskCovering.Energy.Analytic.TriangleCapacity.Physical
      (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 1 1 a₀) d := by
    rw [argument_E]
    exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha₀.1.le, ha₀.2.le⟩).1], hd,
      hbody, by linarith⟩
  have h := DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated_le_body_tangent
    radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths (by norm_num : (0 : ℝ) < 1) hd
    E_cap_concave ha₀int ha.1 hp₀
    (by rw [argument_E]; linarith) (by rw [argument_E]; linarith [ha.2])
  rw [← E_eq_saturated ha.1] at h
  simpa only [DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.bodyFirst,
    argument_E, div_one, Ebody, EFirst] using h

/-- The corresponding EG line crosses its G/body seam by the same exact
contact theorem, after scaling both triangle lengths by two. -/
theorem EG_le_body_tangent {a a₀ d : ℝ} (hd : 0 < d)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ domain d)
    (hbody : d ^ 2 ≤ (T a₀) ^ 2 - 4) (hstrict : T a₀ - 2 < d) :
    EG a d ≤ EGbody a₀ d + EGFirst a₀ d * (a - a₀) := by
  have ha₀int : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain radius) := by
    simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, DiskCovering.Energy.SupportCapacity.maxArc, A, interior_Icc] using ha₀
  have hp₀ : DiskCovering.Energy.Analytic.TriangleCapacity.Physical
      (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 2 a₀) (d / 2) := by
    rw [argument_EG]
    refine ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha₀.1.le, ha₀.2.le⟩).1],
      by positivity, by nlinarith, by linarith⟩
  have h := DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated_le_body_tangent
    radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths (by norm_num : (0 : ℝ) < 2)
    (by positivity : 0 < d / 2) EG_cap_concave ha₀int ha.1 hp₀
    (by rw [argument_EG]; linarith) (by rw [argument_EG]; linarith [ha.2])
  rw [← EG_eq_saturated ha.1] at h
  simpa only [DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.bodyFirst,
    argument_EG, EGbody, EGFirst] using h

theorem E_le_F {a d : ℝ} (hd : 0 < d) (ha : a ∈ domain d) : E a d ≤ F a := by
  rw [E_eq_saturated ha.1, ← capArgument_E a]
  apply DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated_le_capArgument hd
  rw [argument_E]
  linarith [ha.2]

theorem EG_le_G {a d : ℝ} (hd : 0 < d) (ha : a ∈ domain d) : EG a d ≤ G a := by
  rw [EG_eq_saturated ha.1, ← capArgument_EG a]
  apply DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.saturated_le_capArgument (by positivity : 0 < d / 2)
  rw [argument_EG]
  linarith [ha.2]

/-- Lens-body tangents on their whole physical body domain.  Saturation
gluing for M and the additional N seam is handled separately. -/
theorem Mbody_le_tangent {a a₀ z : ℝ} (hz : 0 < z)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ domain z)
    (hbody₀ : (z + 1) ^ 2 ≤ (T a₀) ^ 2 - 1)
    (hbody : (z + 1) ^ 2 ≤ (T a) ^ 2 - 1) (hstrict : T a₀ - 2 < z) :
    Mbody a z ≤ Mbody a₀ z + MFirst a₀ z * (a - a₀) := by
  have ha₀int : a₀ ∈ interior (DiskCovering.Energy.SupportCapacity.physicalDomain radius) := by
    simpa only [DiskCovering.Energy.SupportCapacity.physicalDomain, DiskCovering.Energy.SupportCapacity.maxArc, A, interior_Icc] using ha₀
  have hp₀ : DiskCovering.Energy.Analytic.TriangleCapacity.Physical
      (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 1 a₀) (z + 1) := by
    rw [argument_lens]
    exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha₀.1.le, ha₀.2.le⟩).1],
      by linarith, hbody₀, by linarith⟩
  have hp : DiskCovering.Energy.Analytic.TriangleCapacity.Physical
      (DiskCovering.Energy.Analytic.TriangleCapacity.Radial.argument radius 0 1 a) (z + 1) := by
    rw [argument_lens]
    exact ⟨by linarith [(DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1], by linarith,
      hbody, by linarith [ha.2]⟩
  have h := DiskCovering.N19.Lower.Energy.TriangleCapacity.Radial.body_le_tangent_of_physical
    radius_pos DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < z + 1) ha₀int ha.1 hp₀ hp
    (by rw [argument_lens]; linarith)
  simp only [DiskCovering.Energy.Analytic.TriangleCapacity.Radial.body, DiskCovering.Energy.Analytic.TriangleCapacity.Radial.bodyFirst,
    argument_lens, div_one] at h
  dsimp [Mbody, MFirst]
  linarith

theorem Nbody_le_tangent {a a₀ d z : ℝ} (hz : 0 < z)
    (ha₀ : a₀ ∈ Set.Ioo 0 A) (ha : a ∈ linkedDomain d z)
    (hbody₀ : (z + 1) ^ 2 ≤ (T a₀) ^ 2 - 1)
    (hbody : (z + 1) ^ 2 ≤ (T a) ^ 2 - 1) (hstrict : T a₀ - 2 < z) :
    Nbody a d z ≤ Nbody a₀ d z + NFirst a₀ d z * (a - a₀) := by
  have h := Mbody_le_tangent hz ha₀ ⟨ha.1, ha.2.2⟩ hbody₀ hbody hstrict
  dsimp [Mbody, Nbody, NFirst] at h ⊢
  linarith

end
end DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles
