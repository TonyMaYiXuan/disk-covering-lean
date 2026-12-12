module

public import DiskCovering.Exact.Interval.IntervalHorner
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Exact polynomial and rational univariate representation for the
Neville–Bezdek root. The isolating box also identifies the retained atlas
orientation's half-chord parameter. -/

namespace DiskCovering.N5.Root

noncomputable section

def radiusPolynomialCoefficients : List ℤ :=
  [625, -800, 22, -1776, 1665, 1360, -3480, 2112, 1296]

/-- The degree-eight polynomial in the small-disk radius. -/
def radiusPolynomial (r : ℝ) : ℝ :=
  Exact.Interval.IntervalHorner.eval radiusPolynomialCoefficients r

theorem radiusPolynomial_expand (r : ℝ) :
    radiusPolynomial r = 1296*r^8 + 2112*r^7 - 3480*r^6 + 1360*r^5 + 1665*r^4
      - 1776*r^3 + 22*r^2 - 800*r + 625 := by
  norm_num [radiusPolynomial, radiusPolynomialCoefficients, Exact.Interval.IntervalHorner.eval]
  ring

theorem root_exists :
    ∃ r ∈ Set.Ioo (0.6093828640807096546777101695986736315096819515809997683472565455467277 : ℝ)
      0.6093828640807096546777101695986736315096819515809997683472565455467278, radiusPolynomial r = 0 := by
  let lo : ℝ := 0.6093828640807096546777101695986736315096819515809997683472565455467277
  let hi : ℝ := 0.6093828640807096546777101695986736315096819515809997683472565455467278
  have hlo : 0 < radiusPolynomial lo := by norm_num [lo, radiusPolynomial_expand]
  have hhi : radiusPolynomial hi < 0 := by norm_num [hi, radiusPolynomial_expand]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (show lo ≤ hi by norm_num [lo, hi])
    (Exact.Interval.IntervalHorner.continuous_eval radiusPolynomialCoefficients).continuousOn
    (show 0 ∈ Set.Icc (radiusPolynomial hi) (radiusPolynomial lo) from ⟨hhi.le, hlo.le⟩)
  change radiusPolynomial x = 0 at he
  have hl : lo < x := hx.1.lt_of_ne (by rintro rfl; linarith)
  have hh : x < hi := hx.2.lt_of_ne (by rintro rfl; linarith)
  exact ⟨x, ⟨hl, hh⟩, he⟩

/-- The Neville–Bezdek radius, selected by an exact rational isolating interval. -/
def radius : ℝ := Classical.choose root_exists

theorem radius_isolated :
    0.6093828640807096546777101695986736315096819515809997683472565455467277 < radius ∧
      radius < 0.6093828640807096546777101695986736315096819515809997683472565455467278 :=
  (Classical.choose_spec root_exists).1

theorem radius_isRoot : radiusPolynomial radius = 0 :=
  (Classical.choose_spec root_exists).2

/-- The exact radius polynomial vanishes at the isolated Neville–Bezdek root. -/
theorem radius_is_root :
    1296*radius^8 + 2112*radius^7 - 3480*radius^6 + 1360*radius^5 + 1665*radius^4
      - 1776*radius^3 + 22*radius^2 - 800*radius + 625 = 0 :=
  (radiusPolynomial_expand radius).symm.trans radius_isRoot

private theorem derivative_neg {x : ℝ} (hx : x ∈ Set.Icc (0.609 : ℝ) 0.610) :
    deriv radiusPolynomial x < 0 := by
  change deriv (Exact.Interval.IntervalHorner.eval radiusPolynomialCoefficients) x < 0
  rw [(Exact.Interval.IntervalHorner.hasDerivAt_eval radiusPolynomialCoefficients x).deriv]
  have h := Exact.Interval.IntervalHorner.check_sound
    (D := 1000000000) (L := 609000000) (U := 610000000)
    (by decide +kernel) (Exact.Interval.IntervalHorner.derivativeCoeffs radiusPolynomialCoefficients) ⟨-984154970782, -976765181023⟩
    [⟨-301893394724, -290254812847⟩,
      ⟨-567038352006, -548858477582⟩,
      ⟨7817671014769, 7834658233472⟩,
      ⟨1900937626880, 1925669235200⟩,
      ⟨-8031249792000, -8003827200000⟩,
      ⟨21098112000000, 21108480000000⟩,
      ⟨10368000000000, 10368000000000⟩,
      ⟨0, 0⟩]
    (by decide +kernel) (x := x) (by
      have hl := hx.1
      have hu := hx.2
      norm_num at hl hu ⊢
      constructor <;> linarith only [hl, hu])
  norm_num at h
  linarith [h.2]

theorem eq_radius_of_root {x : ℝ} (hx : x ∈ Set.Icc (0.609 : ℝ) 0.610)
    (hr : radiusPolynomial x = 0) : x = radius := by
  have hm : StrictAntiOn radiusPolynomial (Set.Icc (0.609 : ℝ) 0.610) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (Exact.Interval.IntervalHorner.continuous_eval radiusPolynomialCoefficients).continuousOn
      (fun _ hx => derivative_neg (interior_subset hx))
  have hb : radius ∈ Set.Icc (0.609 : ℝ) 0.610 := by
    constructor <;> linarith [radius_isolated.1, radius_isolated.2]
  exact hm.injOn hx hb (hr.trans radius_isRoot.symm)

def halfChordCoefficients : List ℤ :=
  [2942175819825, 1405172373873, 3336162793991, -1592777730665,
    3928696580440, 310197820680, 1445060444208, 712378746864]

def halfChordAt (r : ℝ) : ℝ :=
  Exact.Interval.IntervalHorner.eval halfChordCoefficients r / 10995822625600

/-- The exact rational recovery of the half-chord parameter from the radius. -/
def halfChord : ℝ := halfChordAt radius

theorem halfChord_bounds :
    0.48572671379333148241655237988544378111320989719038130370475854 < halfChord ∧
      halfChord < 0.48572671379333148241655237988544378111320989719038130370475855 := by
  let x := radius
  have hx := radius_isolated
  change _ < x ∧ x < _ at hx
  have h := Exact.Interval.IntervalHorner.check_sound
    (D := 1000000000000000000000000000000000000000000000000000000000000000000000000000) (L := 609382864080709654677710169598673631509681951580999768347256545546727700000) (U := 609382864080709654677710169598673631509681951580999768347256545546727800000)
    (by decide +kernel) halfChordCoefficients ⟨5340964789387049916756715222691889064461447342567844609968009095845711213887816463452954, 5340964789387049916756715222691889064461447342567844609968009095845712058960938228533436⟩
    [⟨3936423406294441753402234218978049139162991990259189473278697444059758654069827668861878, 3936423406294441753402234218978049139162991990259189473278697444059759394869754520507970⟩,
      ⟨4153794242704846479685824304337498768531284217158299307340460040634205783783956658904207, 4153794242704846479685824304337498768531284217158299307340460040634206317800453942722079⟩,
      ⟨1341736856922112862850840448586000241603509537925524613679079029318972233557135991597735, 1341736856922112862850840448586000241603509537925524613679079029318972889700974553243673⟩,
      ⟨4815551536740375688079420937402048132274439214782515435951736669665604882657566768763562, 4815551536740375688079420937402048132274439214782515435951736669665605169158377964014020⟩,
      ⟨1455332941857906048537940653695482971020385577102977835226485713385173257148818472118449, 1455332941857906048537940653695482971020385577102977835226485713385173488477143107760686⟩,
      ⟨1879171845282211181155133346411692031411387333150470538567492910308899418681836932800000, 1879171845282211181155133346411692031411387333150470538567492910308899489919711619200000⟩,
      ⟨712378746864000000000000000000000000000000000000000000000000000000000000000000000000000, 712378746864000000000000000000000000000000000000000000000000000000000000000000000000000⟩,
      ⟨0, 0⟩]
    (by decide +kernel) (x := x) (by
      have hl := hx.1
      have hu := hx.2
      norm_num at hl hu ⊢
      constructor <;> linarith only [hl, hu])
  unfold halfChord halfChordAt
  change _ < Exact.Interval.IntervalHorner.eval halfChordCoefficients x / _ ∧
    Exact.Interval.IntervalHorner.eval halfChordCoefficients x / _ < _
  norm_num at h
  constructor <;> linarith [h.1, h.2]

end
end DiskCovering.N5.Root
