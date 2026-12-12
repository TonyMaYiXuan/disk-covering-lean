module

public import DiskCovering.N27.Root.Constants
public import DiskCovering.Geometry.Basic.PreparedCover
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import Mathlib.Data.Nat.Find
public import DiskCovering.N27.Lower.Classification.SupportPriceData
public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Mathlib.Data.Fintype.Fin
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import Mathlib.Data.Fin.Tuple.Basic
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.N27.Lower.Classification.BoundaryCount
public import DiskCovering.N27.Lower.Classification.ParentDomains
public import DiskCovering.Geometry.Basic.QuadrilateralFiveDisks
public import DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnyEdgeScreen
public import DiskCovering.Geometry.Circle.EmptyQuadrilateral

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one upperRadius)

section
namespace DiskCovering.N27.Lower.Classification
open Geometry.Basic (PreparedRadialCover prepare_strict_radial_cover)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount

noncomputable section

/-- An actual prepared competitor below the specified candidate radius.
`below_upper` is derived during preparation, never requested of the original
centers independently of their covering radius. -/
structure ActualCompetitor (R : ℝ) where
  coveringRadius : ℝ
  prepared : PreparedRadialCover 27 coveringRadius
  below_candidate : coveringRadius < R
  below_upper : coveringRadius < upperRadius
  minimum_disks : ∀ {n : ℕ} {c : Fin n → Point} {s : ℝ},
    covers n c s → s < R → prepared.m ≤ n

theorem actualCompetitor_of_strict_cover
    {c : Fin 27 → Point} {r R : ℝ}
    (hc : covers 27 c r) (hr : r < R) (hR : R ≤ upperRadius) :
    ∃ C : ActualCompetitor R, r < C.coveringRadius := by
  classical
  let feasibleBelow : ℕ → Prop := fun n =>
    ∃ s : ℝ, s < R ∧ ∃ d : Fin n → Point, covers n d s
  have hex : ∃ n, feasibleBelow n := ⟨27, r, hr, c, hc⟩
  let m : ℕ := Nat.find hex
  have hm27 : m ≤ 27 := Nat.find_min' hex ⟨r, hr, c, hc⟩
  obtain ⟨s, hsR, d, hd⟩ : feasibleBelow m := Nat.find_spec hex
  -- Starting preparation above both radii preserves the original strict
  -- comparison `r < C.coveringRadius`, even when the minimum uses another cover.
  have hmax : covers m d (max r s) :=
    Geometry.Radial.RadialNormalization.covers_mono_radius hd (le_max_right r s)
  obtain ⟨ρ, hmaxρ, hρR, ⟨P⟩⟩ :=
    prepare_strict_radial_cover hmax (max_lt hr hsR)
      (hR.trans_lt upperRadius_lt_one)
  have hminimum : ∀ {n : ℕ} {c' : Fin n → Point} {s' : ℝ},
      covers n c' s' → s' < R → P.m ≤ n := by
    intro n c' s' hc' hs'
    exact P.within_budget.trans (Nat.find_min' hex ⟨s', hs', c', hc'⟩)
  let Q : PreparedRadialCover 27 ρ := {
    m := P.m
    positive := P.positive
    within_budget := P.within_budget.trans hm27
    center := P.center
    cover := P.cover
    private_points := P.private_points
    normalized := P.normalized
    general_position := P.general_position
    radial_wall := P.radial_wall
  }
  refine ⟨{
    coveringRadius := ρ
    prepared := Q
    below_candidate := hρR
    below_upper := hρR.trans_le hR
    minimum_disks := hminimum
  }, ?_⟩
  exact (le_max_left r s).trans_lt hmaxρ

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

abbrev siteCount : ℕ := C.prepared.m
abbrev centers : Fin C.siteCount → Point := C.prepared.center

def owners : Finset (Fin C.siteCount) := unitBoundaryCells C.centers
def nonowners : Finset (Fin C.siteCount) := interiorSites C.centers

theorem radius_nonneg : 0 ≤ C.coveringRadius := C.prepared.cover.1

theorem radius_lt_quarter : C.coveringRadius < 1 / 4 :=
  C.below_upper.trans upperRadius_lt_quarter

theorem radius_lt_half : C.coveringRadius < 1 / 2 := by
  linarith [C.radius_lt_quarter]

theorem covers_actual : covers C.siteCount C.centers C.coveringRadius :=
  C.prepared.cover

/-- The minimization allows arbitrary new centers and any smaller radius
below the same ceiling.  This is the hypothesis required by replacement
arguments such as filling a true quadrilateral with one new disk. -/
theorem minimum_feasible {n : ℕ} {s : ℝ} (h : feasible n s) (hs : s < R) :
    C.siteCount ≤ n := by
  obtain ⟨c, hc⟩ := h
  exact C.minimum_disks hc hs

theorem no_cover_of_fewer {n : ℕ} (hn : n < C.siteCount)
    {c : Fin n → Point} {s : ℝ} (hs : s < R) : ¬ covers n c s := by
  intro hc
  exact (not_le_of_gt hn) (C.minimum_disks hc hs)

theorem no_replacement_cover_of_fewer {n : ℕ} (hn : n < C.siteCount)
    (c : Fin n → Point) : ¬ covers n c C.coveringRadius :=
  C.no_cover_of_fewer hn C.below_candidate

abbrev Face := C.prepared.toPreparedCover.Face

def faceWitness (f : C.Face) : Point := C.prepared.toPreparedCover.faceWitness f

theorem faceWitness_nearest (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val) :
    VoronoiCell C.centers i (C.faceWitness f) :=
  C.prepared.toPreparedCover.faceWitness_nearest f hi

theorem faceWitness_rods (f : C.Face) {i : Fin C.siteCount} (hi : i ∈ f.val) :
    sqDist (C.faceWitness f) (C.centers i) ≤ C.coveringRadius ^ 2 :=
  C.prepared.toPreparedCover.faceWitness_rods f hi

theorem faceWitness_equal_distance (f : C.Face) {i j : Fin C.siteCount}
    (hi : i ∈ f.val) (hj : j ∈ f.val) :
    sqDist (C.faceWitness f) (C.centers i) =
      sqDist (C.faceWitness f) (C.centers j) :=
  C.prepared.toPreparedCover.faceWitness_equal_distance f hi hj

theorem actual_euler :
    (C.siteCount : ℤ) - ((voronoiEdges C.centers).card : ℤ) +
      ((voronoiFaces C.centers).card : ℤ) = 1 :=
  C.prepared.toPreparedCover.euler

end ActualCompetitor
end
end DiskCovering.N27.Lower.Classification
end

section
namespace DiskCovering.N27.Lower.Classification
namespace SupportPrices

open DiskCovering.N27.Lower.Classification.SupportPriceData Geometry.Wheel.RelativeBoundaryAngle Geometry.Circle.CircleArcConvexity
open scoped BigOperators
noncomputable section

def singleCapacity (d : ℝ) : ℝ := Real.arcsin (upperRadius/(d-upperRadius))
def multipleCapacity (d : ℝ) : ℝ := Real.arcsin (2*upperRadius/d)
def footprintCos (d : ℝ) : ℝ := (1-upperRadius^2+d^2)/(2*d)
def footprint (d : ℝ) : ℝ := Real.arccos (footprintCos d)

/-- A finite sequence of closed adjacent cells covers its whole interval,
including both outer endpoints and every common cell endpoint. -/
theorem uniform_closed_cover (n : ℕ) (a h : ℝ) :
    ∀ x : ℝ, a ≤ x → x ≤ a+(n+1:ℕ)*h →
      ∃ i : Fin (n+1), a+(i.val:ℝ)*h ≤ x ∧
        x ≤ a+((i.val:ℝ)+1)*h := by
  induction n with
  | zero =>
      intro x hx0 hx1
      refine ⟨0, ?_, ?_⟩
      · simpa using hx0
      · simpa using hx1
  | succ n ih =>
      intro x hx0 hx1
      by_cases hx : x ≤ a+(n+1:ℕ)*h
      · obtain ⟨i,hi0,hi1⟩ := ih x hx0 hx
        exact ⟨i.castSucc,hi0,hi1⟩
      · refine ⟨Fin.last (n+1),?_,?_⟩
        · simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one] using (lt_of_not_ge hx).le
        · simpa only [Fin.val_last,Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one] using hx1

theorem exists_cell {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    ∃ i : Fin 512, (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ) := by
  have he : (1-upperRadius)+(511+1:ℕ)*(upperRadius/512) = 1 := by norm_num ; ring
  obtain ⟨i,hi0,hi1⟩ := uniform_closed_cover 511 (1-upperRadius)
    (upperRadius/512) d hd.1 (by rw [he]; exact hd.2)
  refine ⟨i,?_,?_⟩
  · norm_num [cellLo, upperRadius, div_eq_mul_inv] at hi0 ⊢
    simpa [mul_assoc] using hi0
  · norm_num [cellHi, upperRadius, div_eq_mul_inv] at hi1 ⊢
    simpa [mul_assoc] using hi1

theorem footprintCos_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b^2 ≤ 1-upperRadius^2) : footprintCos b ≤ footprintCos a := by
  have hb0 : 0 < b := ha.trans_le hab
  have habk : a*b ≤ 1-upperRadius^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hab hb0.le]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr habk)
  unfold footprintCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*b) (by positivity : 0 < 2*a)).2
  nlinarith

theorem footprintCos_monotone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (haSq : 1-upperRadius^2 ≤ a^2) : footprintCos a ≤ footprintCos b := by
  have hb0 : 0 < b := ha.trans_le hab
  have habk : 1-upperRadius^2 ≤ a*b := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha.le]
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr habk)
  unfold footprintCos
  apply (div_le_div_iff₀ (by positivity : 0 < 2*a) (by positivity : 0 < 2*b)).2
  nlinarith

theorem peak_lower {d : ℝ} (hd : 0 < d) : (peakLower : ℝ) ≤ footprintCos d := by
  have hs : (peakLower : ℝ)^2 ≤ 1-upperRadius^2 := by
    simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
      (by exact_mod_cast peakLower_sq : (peakLower : ℝ)^2 ≤ (peakSquare : ℝ))
  unfold footprintCos
  apply (le_div_iff₀ (by positivity : 0 < 2*d)).2
  nlinarith [sq_nonneg (d-(peakLower : ℝ))]

theorem betaCosLower_le {i : Fin 512} {d : ℝ}
    (hd : (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ)) :
    (betaCosLower i : ℝ) ≤ footprintCos d := by
  have hb := cells_basic i
  have hlo : 1-upperRadius ≤ (cellLo i : ℝ) := by
    simpa only [Rat.cast_sub,Rat.cast_one,upperRadius] using
      (by exact_mod_cast hb.1 : ((1-upperRadiusQ : ℚ) : ℝ) ≤ (cellLo i : ℝ))
  have hpos : 0 < (cellLo i : ℝ) := by linarith [upperRadius_lt_one]
  have hdpos : 0 < d := hpos.trans_le hd.1
  unfold betaCosLower
  split_ifs with hhi hloSq
  · have hhiR : (cellHi i : ℝ)^2 ≤ 1-upperRadius^2 := by
      simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
        (by exact_mod_cast hhi : (cellHi i : ℝ)^2 ≤ (peakSquare : ℝ))
    simpa only [footprintCos,peakSquare,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,upperRadius] using
      footprintCos_antitone hdpos hd.2 hhiR
  · have hloR : 1-upperRadius^2 ≤ (cellLo i : ℝ)^2 := by
      simpa only [peakSquare,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,upperRadius] using
        (by exact_mod_cast hloSq : (peakSquare : ℝ) ≤ (cellLo i : ℝ)^2)
    simpa only [footprintCos,peakSquare,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,upperRadius] using
      footprintCos_monotone hpos hd.1 hloR
  · exact peak_lower hdpos

/-- The accepted sine and cosine values bound the real inverse functions
uniformly on a whole closed radial cell. -/
theorem cell_enclosures {i : Fin 512} {d : ℝ}
    (hd : (cellLo i : ℝ) ≤ d ∧ d ≤ (cellHi i : ℝ)) :
    singleCapacity d ≤ ((angles i).single : ℝ) ∧
      multipleCapacity d ≤ ((angles i).multiple : ℝ) ∧
      footprint d ≤ ((angles i).beta : ℝ) := by
  rcases valid i with ⟨hq0,hq1,hg0,hg1,hb0,hb1,hsq,hsg,hcb,_hsp,_hmp⟩
  have hlo : 1-upperRadius ≤ (cellLo i : ℝ) := by
    change 1-(upperRadiusQ : ℝ) ≤ (cellLo i : ℝ)
    exact_mod_cast (cells_basic i).1
  have hden : 0 < (cellLo i : ℝ)-upperRadius := by linarith [upperRadius_lt_quarter]
  have hdDen : 0 < d-upperRadius := hden.trans_le (sub_le_sub_right hd.1 _)
  have hcell : 0 < (cellLo i : ℝ) := by linarith [upperRadius_pos]
  have hdpos : 0 < d := hcell.trans_le hd.1
  have hqarg : upperRadius/(d-upperRadius) ≤
      upperRadius/((cellLo i : ℝ)-upperRadius) := by
    apply (div_le_div_iff₀ hdDen hden).2
    nlinarith [upperRadius_pos,hd.1]
  have hgarg : 2*upperRadius/d ≤ 2*upperRadius/(cellLo i : ℝ) := by
    apply (div_le_div_iff₀ hdpos hcell).2
    nlinarith [upperRadius_pos,hd.1]
  have hqs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hsq).1
  have hgs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ hsg).1
  have hbcos := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ hcb).2
  have hq0R : (0 : ℝ) ≤ (angles i).single := by exact_mod_cast hq0
  have hq1R : ((angles i).single : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hg0R : (0 : ℝ) ≤ (angles i).multiple := by exact_mod_cast hg0
  have hg1R : ((angles i).multiple : ℝ) ≤ 1 := by exact_mod_cast hg1
  have hb0R : (0 : ℝ) ≤ (angles i).beta := by exact_mod_cast hb0
  have hb1R : ((angles i).beta : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hqSin : upperRadius/(d-upperRadius) ≤ Real.sin ((angles i).single : ℝ) :=
    hqarg.trans (by simpa only [Rat.cast_div,Rat.cast_sub,upperRadius] using hqs)
  have hgSin : 2*upperRadius/d ≤ Real.sin ((angles i).multiple : ℝ) :=
    hgarg.trans (by simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,upperRadius] using hgs)
  constructor
  · have h := Real.arcsin_le_arcsin hqSin
    rw [Real.arcsin_sin (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])] at h
    exact h
  constructor
  · have h := Real.arcsin_le_arcsin hgSin
    rw [Real.arcsin_sin (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])] at h
    exact h
  · have h := Real.antitone_arccos (hbcos.trans (betaCosLower_le hd))
    rw [Real.arccos_cos hb0R (by linarith [Real.pi_gt_three])] at h
    exact h

theorem single_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    singleCapacity d+(4/5)*footprint d < 107/200 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨hq,_hg,hb⟩ := cell_enclosures hi
  have hp := (valid i).2.2.2.2.2.2.2.2.2.1
  have hpR : ((angles i).single : ℝ)+(4/5)*((angles i).beta : ℝ) < 107/200 := by
    have hp' : (((angles i).single + (4/5)*(angles i).beta : ℚ) : ℝ) <
        ((107/200 : ℚ) : ℝ) := by exact_mod_cast hp
    norm_num at hp' ⊢
    exact hp'
  linarith

theorem multiple_price {d : ℝ} (hd : d ∈ Set.Icc (1-upperRadius) 1) :
    multipleCapacity d+(4/5)*footprint d < 73/100 := by
  obtain ⟨i,hi⟩ := exists_cell hd
  obtain ⟨_hq,hg,hb⟩ := cell_enclosures hi
  have hp := (valid i).2.2.2.2.2.2.2.2.2.2
  have hpR : ((angles i).multiple : ℝ)+(4/5)*((angles i).beta : ℝ) < 73/100 := by
    have hp' : (((angles i).multiple + (4/5)*(angles i).beta : ℚ) : ℝ) <
        ((73/100 : ℚ) : ℝ) := by exact_mod_cast hp
    norm_num at hp' ⊢
    exact hp'
  linarith

end
end SupportPrices
end DiskCovering.N27.Lower.Classification
end

section
/-!
# One charge per physical owner

An edge-to-owner assignment is a function on the original labels.  Its
fibers account for all repeated, including nonadjacent, supporting edges.
The elementary price algebra is proved separately from the missing angular
coverage and scalar interval inequalities; no price is imported as an axiom.
-/

namespace DiskCovering.N27.Lower.Classification.SupportAccounting

open scoped BigOperators

def used {k b : ℕ} (owner : Fin k → Fin b) : Finset (Fin b) :=
  Finset.univ.image owner

def multiplicity {k b : ℕ} (owner : Fin k → Fin b) (o : Fin b) : ℕ :=
  (Finset.univ.filter fun i => owner i = o).card

def repeated {k b : ℕ} (owner : Fin k → Fin b) : Finset (Fin b) :=
  (used owner).filter fun o => 2 ≤ multiplicity owner o

theorem multiplicity_pos {k b : ℕ} (owner : Fin k → Fin b) {o : Fin b}
    (ho : o ∈ used owner) : 1 ≤ multiplicity owner o := by
  obtain ⟨i, _hi, hie⟩ := Finset.mem_image.mp ho
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hie⟩⟩

theorem multiplicity_zero_of_not_used {k b : ℕ} (owner : Fin k → Fin b) {o : Fin b}
    (ho : o ∉ used owner) : multiplicity owner o = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact ho (Finset.mem_image.mpr
    ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)

theorem multiplicity_sum {k b : ℕ} (owner : Fin k → Fin b) :
    (∑ o ∈ used owner, multiplicity owner o) = k := by
  have hsum : (∑ o : Fin b, multiplicity owner o) = k := by
    calc
      _ = ∑ o : Fin b, ∑ i : Fin k, if owner i = o then 1 else 0 := by
        simp [multiplicity]
      _ = ∑ i : Fin k, ∑ o : Fin b, if owner i = o then 1 else 0 :=
        Finset.sum_comm
      _ = k := by simp
  have hrestrict : (∑ o ∈ used owner, multiplicity owner o) =
      ∑ o : Fin b, multiplicity owner o := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro o _ho hout
    exact multiplicity_zero_of_not_used owner hout
  exact hrestrict.trans hsum

/-- A repeated physical owner consumes at least one edge in addition to
the first edge charged to each used owner.  No adjacency of its occurrences
is required. -/
theorem used_add_repeated_le {k b : ℕ} (owner : Fin k → Fin b) :
    (used owner).card + (repeated owner).card ≤ k := by
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      1 + (if 2 ≤ multiplicity owner o then 1 else 0) ≤ multiplicity owner o := by
    have hpos := multiplicity_pos owner ho
    split_ifs <;> omega
  have hsum := Finset.sum_le_sum hlocal
  rw [multiplicity_sum owner] at hsum
  simpa [repeated, Finset.sum_add_distrib] using hsum

theorem used_le_owners {k b : ℕ} (owner : Fin k → Fin b) :
    (used owner).card ≤ b := by
  simpa using Finset.card_le_card (Finset.subset_univ (used owner))

theorem repeated_le_used {k b : ℕ} (owner : Fin k → Fin b) :
    (repeated owner).card ≤ (used owner).card := Finset.card_filter_le _ _

/-- The full finite charging calculation.  `beta` is charged once on the
whole physical owner set.  An owner with several supporting edges receives
one multi-support price, independently of where those edges occur. -/
theorem paid_bound_of_pointwise {k b : ℕ} (owner : Fin k → Fin b)
    (charge beta : Fin b → ℝ)
    (hcentral : Real.pi ≤ ∑ o ∈ used owner, charge o)
    (houter : Real.pi ≤ ∑ o : Fin b, beta o)
    (hcap : ∀ o, beta o ≤ 233 / 1000)
    (hsingle : ∀ o ∈ used owner, multiplicity owner o = 1 →
      charge o + (4 / 5) * beta o < 107 / 200)
    (hmultiple : ∀ o ∈ used owner, 2 ≤ multiplicity owner o →
      charge o + (4 / 5) * beta o < 73 / 100) :
    (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000) := by
  classical
  have hused : (used owner).Nonempty := by
    by_contra hnot
    have he : used owner = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [he, Finset.sum_empty] at hcentral
    linarith [Real.pi_pos]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      charge o + (4 / 5) * beta o < (107 / 200 : ℝ) +
        (if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) := by
    by_cases hm : 2 ≤ multiplicity owner o
    · rw [ite_eq_left hm]
      linarith [hmultiple o ho hm]
    · rw [ite_eq_right hm, add_zero]
      exact hsingle o ho (by have := multiplicity_pos owner ho; omega)
  have hlt : (∑ o ∈ used owner, (charge o + (4 / 5) * beta o)) <
      ∑ o ∈ used owner, ((107 / 200 : ℝ) +
        if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) := by
    apply Finset.sum_lt_sum
    · intro o ho
      exact (hlocal o ho).le
    · obtain ⟨o, ho⟩ := hused
      exact ⟨o, ho, hlocal o ho⟩
  have hrepeat : (∑ o ∈ used owner,
      if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0) =
      ((repeated owner).card : ℝ) * (73 / 100 - 107 / 200) := by
    rw [← Finset.sum_filter]
    simp [repeated, mul_sub]
  have hright : (∑ o ∈ used owner, ((107 / 200 : ℝ) +
      if 2 ≤ multiplicity owner o then (73 / 100 - 107 / 200 : ℝ) else 0)) =
      ((used owner).card : ℝ) * (107 / 200) +
        ((repeated owner).card : ℝ) * (73 / 100 - 107 / 200) := by
    rw [Finset.sum_add_distrib, hrepeat]
    simp
  have hleft : (∑ o ∈ used owner, (charge o + (4 / 5) * beta o)) =
      (∑ o ∈ used owner, charge o) + (4 / 5) * ∑ o ∈ used owner, beta o := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hright, hleft] at hlt
  have hout : (∑ o ∈ (Finset.univ \ used owner), beta o) ≤
      (((Finset.univ \ used owner).card : ℕ) : ℝ) * (233 / 1000) := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ \ used owner), (233 / 1000 : ℝ) :=
        Finset.sum_le_sum (fun o _ => hcap o)
      _ = _ := by simp
  have hsplit : (∑ o ∈ (Finset.univ \ used owner), beta o) =
      (∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  have hcard : (Finset.univ \ used owner).card + (used owner).card = b := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : (((Finset.univ \ used owner).card : ℕ) : ℝ) +
      ((used owner).card : ℝ) = b := by exact_mod_cast hcard
  rw [hsplit] at hout
  nlinarith

/-- The exact common-support-line elimination in central §4.  All casts
occur before subtraction, so no truncated natural subtraction is used. -/
theorem priced_sum_le_shell {b k K m : ℕ} (hcount : K + m ≤ k) :
    ((K : ℝ) - m) * (107 / 200) + m * (73 / 100) +
        (4 / 5) * ((b : ℝ) - K) * (233 / 1000) ≤
      k * (107 / 200) + (4 / 5) * ((b : ℝ) - k) * (233 / 1000) := by
  have hc : (K : ℝ) + m ≤ k := by exact_mod_cast hcount
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

theorem low_owner_price_contradiction {b k K m : ℕ}
    (hb : b ≤ 15) (hk : k ≤ 8) (hcount : K + m ≤ k)
    (hpaid : (9 / 5) * Real.pi <
      ((K : ℝ) - m) * (107 / 200) + m * (73 / 100) +
        (4 / 5) * ((b : ℝ) - K) * (233 / 1000)) : False := by
  have hupper := priced_sum_le_shell (b := b) hcount
  have hbR : (b : ℝ) ≤ 15 := by exact_mod_cast hb
  have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  nlinarith

/-- Once the actual direction cover and pointwise support prices have
provided the displayed paid inequality, the physical assignment itself
forces nine shell edges for B ≤ 15.  The geometric inequality is explicit
here and is not asserted to follow merely from a count or an external PASS. -/
theorem nine_edges_of_paid_bound {k b : ℕ} (owner : Fin k → Fin b)
    (hb : b ≤ 15)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000)) : 9 ≤ k := by
  by_contra hnot
  exact low_owner_price_contradiction hb (by omega) (used_add_repeated_le owner) hpaid


end DiskCovering.N27.Lower.Classification.SupportAccounting
end

section
/-! Complete original support-word tables, generated by
the offline certificate generator.
The arrays preserve original indices. Fixed-length big-endian radix
is 5 for B16 and 6 for B17; it is a representation, not a pruning. -/
namespace DiskCovering.N27.Lower.Classification.SupportWordData

open DiskCovering.Exact.Certificate

def b16k9Payload : CompactStream.Payload := ⟨3522, r"3jtF=0s$Ms1?5T(3J3,S6Aujxc4b5~a0NkNHAApJ7Xx8(jgk%)u&=^hg9]5Wx(*f.76RZB0mS4UU.#1lfFeW&Bml.?0IMMAKv;0Xi3mLe&-ZB.umNbG!o~,Yv:FY72S?W*4WQ6%$Uh)Dz,SfOpxOv88W%+eR1OtDKnVaMpb8o?1^SANQ~[CqIu0NXZNMe1d@W&CWu*o]HNjv73UUs:5v~GYI9Ll]077s03xErN0Bj9m9.u-a1Ov^jegnV-z_VpuL_,8+AqzkTuprks3=MT8705vN-e%8g!KMWYKzsyM.%2QvxBv=gj2](%AohR.ECs*,AZ=@52LXT;ga9kGG%ZF32cW.c(ZaNVu:doI5PSqEOtS&fg%Hz$4WNh!Y/9;z4gpwz-Qj;lsu&U.?DhB@sSpGVAD00T04XjIFdcMiLSP?UCkO#tm:;*igYq=NtiU_j6N6z=U=2R50Hg-%FlGSZBybA7kqQprpx6o#7z3q)AOs*2SS~]dfePeeh!&6m5fz]WL10!)E?H2j7(fhQ9ReW=dc+Y,K/wEhCKezBms^z#q7JG+tUwI$0a75+2#ym0tQVlj5HKh(gF!$LXbK!2R9li13=pabF,8w+Q+PZO0[CprE1@5.LEs)3fbuqjD&@,3d4O.$U?Y,OAOt=K!SEm;2eO2z39ZmFC14sL!YCcUr0ZrC3q_WlARq)Vp=aEBR&d%15K[7)+71CR7$68pHimdWE(2o&umR9$mrdv_z-pnx39K&2ynwn0LxBY#u:gRCk*I*QK^,eozJL_G27?JMZr9O$GGU3z11JiHXaL^OOyEcXdI^9%4j:R%A%TiQ1SLTQv?^6b!h,$/(0q,60LC4gkg@8GYgP^^fFOvo1ItVf2Vw%4a1-.Vfz.$Y3ot+=fFPK8L;AP+b[TN[C-/Mu3jq:rfSJY30fhKDq!.MX@fnJ)R00M81Mo~hC8!1wdW~cPdIBPe5.F]zc@IfeY7s!d0f1-/6PymO0ZRd:4-V#+W%dtHstJVxN(l/wq#XnV0q7t&ix37,GuFr[1d/rnt1w;UK!AW5AP9mFRRzL4Mh~SE5DT:4Z9%X*!,VL-fCX?=0.gerWC4l[h9EzHC6TBBX#p7v17I6C6B_8faBv;J0EOUp=E=Sk5C&.0z,*vWkPEUj0syuf2*4O7Ca?#UXf-3_0*/AZ2AC;Cy:kUMVBkI[2pu6;ARu5FFcn;~fEXao!nL=(0sM[ifN;qpfF4[~1a8Ch5Ck9#A@%FCe*.A)p!I:k0n9[%2=Gw,63R_.4,nRgU@6bW2qJ+I5ED6Z1n3+.:c~9-8-~0Sx_fm05MKxc1L1xHgkK9dkq[;Q4eAXsKfrLP.N(gF[NSRr0_CZ07x)E2T#^f097+H@k+cwB?chSaaQ@Si4p@LB5(3~T6mTIvs]m0(E]Y5bh[FdD41kb-e]3DZfI;%j5dgt,q?JZUXru&OERX_BDS^XWax#&GfHWWr=Hr*1U;Lz5FUSugFmSPm=edR(jvvi]G]AgY1MFbv41*%%U,Sp~!q8?;0MCb"⟩
def b16k10Payload : CompactStream.Payload := ⟨16661, r"3jtF=0Re)Qpa.v%=C1Mc*ai3n2nGZM5Dg3pR8&P3g)vZeL$E)98w.$Mjl$u0EH5KuE=NSE!q[^[30)h794,ZL,T_nq7GMgHK#dG-APE]aR~rxmE(P!r9gJukcf=R.gW.FR!r)&4HUNVLz&RYaz=iULM%)L5sBa)TfD!.:kW~jzUk!):1C-./Sf=dV5aC.[N-bfJg.u6;$lZWzFe!j3z?#BrB:x+Q0Js1Ipw/OpU.yDsJn#^X8~^WI#^V;~gaFP42tcUk@5:KtQvwr)5s,o4E?$-F03SJ?Km!6GZ~zE7xEA37umdCw6WWcyBLhMJU.sN,T0jG#8Nq1b0SgF#fawU^EZ^cKp,hC,fF_M80a$/+]0fvV5CWf^q6M(5Q3^uAVFCbPKac=Xkq]e5S[BCdfr:%sQlXS993T]6pG.7PxCtBr5[3XS%:bGJBtXcpFi8afNpL.zU/fUx7,4WK0(f/@3DJR48X)qd]74?-2n&,2U[&9ZARKfyC^FwxKovMNKqx:11,L*UXjK?GG%PM,4~~HrifA!_qChZk6dJe$5E2L$S[E-P!dZvtyi!5]5CsVZFb+Q(!1W+33UGih1i~9Z0#*k6P*9,UiH6t#2mu=hVIWW&0J;(sgEBBGd9Vq]u=DF,fHX[Hg~I=h3-@U8%7Y:,2n&b=2oVs-0$;m)z*v^NNgxP;ApmiV3qiOLZbHJnK420Mjz+22AlhR#&;^s;2)LX@4u!A_APq(~5Ga7k2pu$cAPNu&fN:Cv07PsX+JHV0NM#F]1Q3DQfMNn9w18GQjE)bHcpo5s+JGI3BmjX_2oRwF3P=,I0*C.,1wx0NQh*MN0CAsG1z,;B(*i)KLF8Z*6oUaOGyoeHLIFfDnBh21FG2?f4k8-+R02V-Pz34;F~ejbF#*B/$N;xAp#q#BQG0#]z$m~j#UKxa0NDT@S~5U9g/]edqKpLz127CR035kR1dRa]SSic_5fB3a109X]h2Y~L!r*X*?fWGlg&j^T6qj%jpss*0j2OZKA%Tbmfe0[hgyVS^hys/Za6:RI1DK$/1+-*.1Bl/]BTiJt7l;qn?9VcOh=e5i2SfsLCM*s]cQ6ZBSTX/WA^P([PBwrCTMFPRGENT&84H1AW&rEMLIMm978TS56XPz*9S8?I!girV0n,6QAEN~X/:VQ6/v.8w7!Z=,Vay-(KG+3ffFTpCfF&Se!~ntEc%%je0fgH;2uRljZUI~%k$?0SEeT[*P#D4i2iyRl$ZMsE(MHe!AQY4V-Cc[~WNd&iLJdG2iLePqf&hX8ND9On-MD+V1JDLGfDpqo69AE48z2KH1z,#-08o+I9q3AEkboP&1[FZ/I5VgPMguSo!Wf@[ZEzDsU@cn4nh4(laZ&;,GFDfK%mO7S5OD+&AV#1ug6M$2*fs+3fuaG41%cidAfN&GG/L1CC?(g]aJ&sbkZ[^)!^Vsj=vtihXf;nPP(fayp/dS$2t/Ut1F-1$0EA()280Bqf(Q_:Xn-l#00KNh:jRJvz~WbrEHDpZ3/1eg5&&9&qy#^(1LX;w=IV6cH~@r:=*hw+28abP01H$tyi1S*9],32faBN#oI$^2fa=Cv0P;6F0AkU!x[m+ALeOadiVQ(Pv;:5H$k1-/0I2PQ7nqzrKgiPn$k6L3qC@GFK!*4gpb.?_nM7+3ST):HgaAq^-dniO0SS4^kOBcXgTX-[A!N6JVQ:;P0EDnw0Fgt.e-4RAFaae1P&k.q1OSPEKnNf@PGV,lsR;4LR7xdY3xQAo=Bvx#YXP(Z$[~952%rEs.L,t~6(^r$5J:=a3qV]TEDS72z~BRg-2usrYJlnm5.r+xlR#J;5D9tJWJm$g765FZ6V3xj6c[4G47EzYQH%uu*xLdU0wDk)]3,%O31A(J6((2_RzOP#$7i%Hv27BzFi0xgLyW*6R49TV5[@/~U:X(5fmr_VvBUt,6A%H&.k%080C1HtNbvw67y(]D5C]?nkp@zN00/,3tP59hBSBMuKarx_&PK7E2!H~qhT.;NtOWu(4k5ZgaKKz(MI8WuPyotoxD*EXh7j;1UkL^d2mufP0uoUaUyVi%Xa(^MNy0/2L0%4nzyjcbNKg0#31AB*aExLIA?@^Jizcf!fH#0K2m[PbARge5&~5,Qs9*rz21DKepa5FQR0q%ycE,Zsz[YXyz,$IcQ@KO+=FRJEs0M.60v?FQq!mFBisT95%uo(R3xEL@fB]:[5gSl8=wY,c6!QRgW[[tT2#?4@#3ks&yveXI2#rUGd.uYG0kaCAixCEPq#$?J8;1-1z.[VZEj-/Q27sOb07C.%00dhiv1_kP(E)ZMSGZJOTmXPUOT/SDa20ug7qTD=q68oSB:2!v0P.9MI[jxU1V9^%3bG(cF%TGk-VgIu0SG[L!Tt$Wu_mzQU.)7s0v]CyoQehtS?#)P9Ww_UumNC/u%,hr5l&tOfP?_#0C9dv]3HQE$RKP20!Tyw5XjCqpk5OJ1)K/s0NH;YF!/x=0TFVqFR_xGC.1T,=UaI).@!vB02BzXArI*cK]gQp9:B35E*OHoi1P$O5I#fzpg:Ci0$=/AKt[i(h;/^!!oCpjAjP@fLUEAP1EA67&^ol=$%DGU4d4LKpaCh!I8bN@5+DRH0/NJc9jG=VaR#ba1OY(+ABt2HzCcs_KtTWrkxfS.1IXGHLLef60qHmi77UCN:=+F:OJME*D^uiLj]:]?3h_0JCuT6+NCof!fcA.Bz)5b6f&l6Ppd^.bq5wlYAOrw@0;**DEP,4iuqlK]%m%/!Py&#KayEs5C-=h$W&k(1a1:4k1Dpzou=EB&k%O!Uc1!]BK:$S]cncy0pbn;t(5wpJ2JooK(NK3Vpjwn5U?I9(fS5oXcZ30uBt!s*i!=]iW&zYh#@0wG444i[gMmnRum?EN2@d.K2Lj+L7)Sx.8?AS;48;:D/vo%Q6tq4C]*Ca5Kpfx=EDQ(m3jvcLh/6tySbdZcVB^0@Jcc:@-vin&hR(_=Ee7Bha32EnHz*VsFd%,y,2~zQun7gQ0FZ!j7)oXl1Hmgoz)&!@KqMeCIp,wB+6o^m#6SpmU=69iH35M?z@tSB3.FB/oC(n&6GNMHx&awLK@w3aXe:ku4MD,/@y!R$B;AHl.O@r%APG)=5DS8TP!WNwG$4F,5QuC+2m;Go8V!I2c+grtzJLyeP-p/rMI~W+76^^o%MPOeaCw3b(BKw.2!S$$G%7&yOH@l#X97TN5)/n-B-nf#Y/!h7#K0L87]oaUkbrRjt@(o]ASjryV7MSf0:H*$2E[N])W9Vhz#fI5E/B?186kmG0,*e-K#bTRz).vU!01]RKad3;ivYkO0enyikZ&VpfmlFPC@NAWvLXZ_m0V1KpqB?)7gPkX5(?+0C[?g~;GpgdVyggT*a8-NK)AI*ARS&B130*=!l]A8fDuB,3PFir9tcn3L.fWb$;[Z9BXB1]4_p3YP!1WP4~BIlg[$Co1PdeBUZ7bM954qLGXQ,CApkT2=Ib5]Lm.qMKop1-6U9-tj12LBA@%VULeOe_KzU9FNIi@RYKRNg1rP#hU*wA@fM/N!NELzx2cT^)M8H]8$Q3X.0oWt_Ly!lI16%,zfz%KQ31X=T*bNGpKp%+~h%p/!YAyrDoCU$pcLT8O3M#E51Z56XZUCYp08BGLK,ZQi0o,?A(7p!RAAv4ddx(LALeOpKAd()#QJ@YEXOxYZhXL3X7z*eFX+%@=U^3j:W5cJ29sq&:0wFBU1lO[OjvI?**tP)(FbV=k1qxyYW+nmw6bQ;JPzVUObD_?r07Za/PA),$5Cg&jdxO_+DVKT^.&-Dah9]v&B7jt2Ay]~$:G2v3s2U(p3:5:XdIDhS0sx6aZlgpDJl6,HX=~HD1tN]qg+X^=a4-[Ii3A]9z2:tI8UI9qGzs?@@&1;wKyl#k#lUxjfDqJ&1G+FMhur)+lfcjpFbyae9sMVb0k_*G[WAz91PXzAw4mJwF0/^F-)S5ofdIn-Q2SmCY*YYjC&1wWVEt$eM!29JgV1a(5Wro12n;[*es5Gv,2sryF(5K*BluJj8o&f10mWl.O*Amd7bwBFPy=j*0N,LdxUdZn9Y(qWy8%=Eq5!l(iBYNnH=*#kVR**sE?Hqocpd_-Fc$[+3N7k205b!0J^+T*ObtkY5deB)jSF=G06L8$B2olu8xRVR5NwSgk*&k#W&z?;06aUeQ_Ki75,ef[X1H+^2;??0ZX/EmVFRGh@kstH0+acm0&xYIz~A5*b_.ltfI#BF0v-L[.O2ps0J#7Ou.Z*9CISHfkYO@t3/9Yp3a~0D4S/A6+JI8LX=IK8KuJQ,-CaLxLZBBsUxW)?bQ;m53/mtu6xvua)EYn%:)?ySgSfjR8$yT%2Tdb%Y0typ3UxuyJ[CD0bPur9V+TRAkO^Nm91oZbAR,_V3JpOKUH^R@5Em#^U/ScUJ^FM;l7RS0VEsTKE=MTS]Qz@.NEAVhK+vKVHG@q9VW55&2fY]]q#PHRPEN%8ZeT!x0?^UJ-2xa/=,#rehyp%.1IZ%~!npuMAR&Fm96yDSq5-6S4YebIQ2gKy/tzFUa&d:=ApAhQEJE+5V4/1VDkJbf$Xt(5k%2*Ad:b0[060T-Y(BX^SpjK_LKwi.1F,=ic9VcQff]2:i(3DR0Dw8g8^T5Z3Lp?i&J@g&BmlsFp.r7gm/B06C[1X!!Vkf/iU9yEM7X*mh(he4=PLRx#;IjZeg;z/$N[.8qQE[]1AGmISO*YA((ADPh(1Qb0J"⟩
def b17k8Payload : CompactStream.Payload := ⟨2994, r"0^8S*1OXSa3knGaL/zAV0Ch!FKX7D0A0*osXlQbplK=k3lqcwD:2L[pEeL/a5nvidgamAW5DZuc1JTt79^a5SMV#1run=oi2($1u76K3e0Q7zw0mNZ++HI[Tz=Y#H0w]GslHhx?kn8~lV~[BHBui)qGNXtM0.owJ-Ves3ND77kHrs8XApioUF9:=-6ze0n0Du4j,N#?^I2r&IiF_)YK-BIZCCC%J!T=0&9;+r$3@vNft!f^(P/Say$Oi_%0I[(a0BQ+F0ie(W2Sb#)fgunt1YrTw3LGv=2~kVfLl5n6ET+Nf#0b@8cO(Ls44@1yRRIV/90FqpwiVzV]O5/PYKL4jfG_YH1.,&wd+,IZ9PD=k7Vbbhxa?^PK,*FQ3r8b*P_i0K1H&O2l+z4^de+d@UBDUxM^U02gaa=QR52Z)9;,IY&@Fe~29Ym,V27X_xP)u~p%~CZNClJ&-BFBh0Bg+,E&xn4F0h1oQHiL4(k8P23.wgeE##-aaSW0Ha0w-;!&eH(MxutH3@wVLRC;eM2*Z9[3MdpnYygXZ1Of-F;_MNtWJ&/zMuIF5gi%ljURePE8LlrwT&pzzFdHZcK$Rf8Cy]@SWMUu%sP)tU5adV(4jLc[0VNi,%%lRNktzT&K%hV=H*1JlMuY+HK^~Ya,wg5q073_Xily:MLzz$k.OD(h@yO(cPyyN+cF:[lN;.PY=[wSXt%Z6T(BY&26$wORWkB%/==.wL.jWVyc4h4g/1h.BovF&lZdxgUkQ^prJh4z2L8@00K@L.)76yEH(7h-/J2Lg.tD[3Q(Q/dl3G=JR)_Rdohyz*:qJ=^Q3BWZN49s+Ifta)(r58*tFdCo?9Wem96eI=34S95#fP1Vx2dW^:jb$@:4dE9N6vp_Q(C@QZ1IuLRP)boIY=ioofQ_%*!Up6g2/*8nvc(cGC+K_u0g]D4R.A5ofzbd,1%U;-(%2#hGZ+AXovnERO$=PeR0I,P=^m)+hy$rbGMXDgDhGg8Lx9Bd@.!vS33P&"⟩
def b17k9Payload : CompactStream.Payload := ⟨17551, r"3jtF=0Rf4Rgb;rp1P+J;3/0VcMHLYaaE4YyuYhDRkK*l%X!LxRQvg$QXiw4T%HR=9v~d74MSy7-5D~HfKrvt*2coJB]t6e?iz%;?U;G422(#dA76K3e0D3+g0OB#aZ97.bU]HVp0E!h*rMMpLavK0a:^@Hiq:F6-gDNorKr0mi4idz*G/QjJQ;^$20uTTyg7Am55T#ig2m_BCt#/y*0N@vn=,6Xh-s)@(=h(7_CJ+M%%yx^sEFu9$[qAisQ9/eFcOV/f7y[yq1?_ofx&fe^F9wg2(_5unP6S~A*a]pjxCE%7r5z9JJhEE]F%TnIK.,Edf*C,G4ypnWIyeNz0k#pqN%@_?];!h+a]yq$Vhf/F1oz+zI~442&/&4M0NiY%y&!F/fCABxjVSf)A?[A?@3bpn0rjKk/q_(515sVZXkh=%Pzr/cn_OOk=EQmP1OU/4fD91yA/)7q4bY5ekR$=iLvS^-3IH]-9xH$oAPcM?z!YL;R$Pg!6buLn0WIRF0&xtIWH1RPTnFog5D3aB0T74=i)xpy5CSmY,~x&b09ybe2*Ch;Cl&B$f((g30CZ4A5C_yT//JT8&-gp=0v45JFAN6C4iF@s0ZHUwfDDL-fNGB#0D%rfEnElU3XBAb0LM0v0J24:A!P!A9(lU%UIb[B$N:~Vjb[^36o3RE02r#=AOtzJZ$:~w(8qutGai5rJl%Rc(k(C,J$pm^09L]_BQ68,#2]39EMJuc,xtMOv~P.nFXHUOnsWS?bto0wR0W%Pek#*?[~xJgH(+QJMZgXeC_]v85.meVCTJQ!z()W97lc5nXn/@T00p?%#jOEghy.(,X/s9dnAiqEdjOaqy9ObGKqNp$L$*LTAPBHv5]3p/T;hs&CIS24-8A7*0BFH%qBk(4r4tNOg,#WL2ct?Y9u8L6C;c:h0b7v28G!k:0TciQU]PjGQH*bkAcDXJf+B!~KDh,jBqE]?O-t5O4X%ZtZQw2hECBHUU[cEVp2[MjU:eA2fMNig0ptP@sQ@#!/sy,&3wQ)u7XTC:&-lL,0@@6walxMSy8zOF0Ic8(0SIf[0KvOwKqRW#08oZW0I8bN*lygG2Co);0).CXfX$MKmS_(/7j;JA0Dv?G-:$LbfLN6I]x^@4lAr[$G671Ddahvs0AL]%1Oy&!5)cX;p=7ujN0w/VoA7Q+7@]C1qr5c$@/965FrX9#nLIQ/4bp/p+m:knX+ZK:0zjYf0]+paOHB^76@C?enx([9RD]J52!Q+1nJ:ZH0M@KN8w-9&ha1Gf6j;$CAORT]c1RV[H3V2.4]-TEiGu/3)G8ojjqzL%hvN9B8Xy)!Pymo#4k[rD05m+9gN/aVgFS=*3[t~ZfdM/K1)Ed[3Ah47kN@Iy,P&*l100Mf$pF3poVkN(fU*D%qyQ0oIBVvE00jpu#gKp[hvnvWv:V@6/=F=60TcisBB.@dEfO6WLttlo0PPS.0]2mlfCQ61fdU]RsSIE!2C1X;*a1ucD-&2$EdT(-bW~Ho4VXL!0nuPHm:t0xqfi5(0e_/Y=8eJci?~9YkO;3FL3tVm!6HDVAR:SOznB8.(BLr(E=r3*ED3=FAPg8B/5PaX@&?.?dXydjRD!-MPXHHY03lXDL@k1r=5YAr1@*os$k+&w5IG)*09oMnN5C2d0x=8.,~ca7MIo:VtZ^V3Rg%u7@~.FL02nC+9-pG8nF1I90cZdQ34__$0U!VdOaM$7+Bd_k2AW:+2LNOM2^t!G0Z0G@(s(~1nm:ww6hHuI00IV(7JN@~Kt%uuqeV/:HA7*IU4k^PKs!JRpa2^cDc_(S8~@G+ivx,Q00c(QL::qT!W9$)mO36mf,nhzfMhR&0MHlc10e$;HokOlZwNa-fm$K_DT1-,wj-ojf~,CO2;%b=2+7FMpdKI#B7h?_1@BDg!T]Fr1w3F20+h(uH?s;NLmo%kIwJ5KQh@u:6a;ac2B25qbW1TDF:gNu0BcY#wju![1T+nSa38pBA!9M?5%dBZM[Ga?n1X.)&6ke/fsug-COHEFSRMe#Q7CA9Bx)F#2NY8SXed,#!*2m,L*fDh1e6xcC-_*&1VJDREgvOB29D9bf@#7_$P?eG?5P%]02WGe6aw(lY5:$50N2Tb1uzT%8io)P3y#6BZbUW[fIt8N9(a(oR1J[#V[30Nu?5%Y*Kdu0Obm.yQUC?)cq+)i10?W]FMuHcXBiYkIBo%8h:w:BZv-S31OUVVQ$7e9F/8MR6+p1;9Bu@@@[Cv#*zFtQz#pjnRBj2F$bh@1ZW.N=-R*0uKo+0[f=nYtVxW@aA@Pll!L5Pr0?Wg3rU5vJ(WD6Y$Cv]ugn;-Nfgunsk]~:YqzXg-j]$Qv1&07zEY/g~5fYr72076nz.wYKb4SJ@0yqE*-4GZl6Yfgu4]&1[KyHDMYDiOYm%vOQ.?g0JK~/H/%BpJsD2)q%Kqv@70m1/9+8h(eg&+h,3t0h59f(he4p_QeH3+JhVq;xwM!.jsfMtG+1%U!+35*w[iGr+5IcA@3vjF43!2&//fS5t_f=(Q03xp05I*~L8uqML5x[hEjQUQ]%cm&K70FWRH)).MiG/6_AEKCd12nsC(fDT^,f(.:Q0uhi0dI*3SBn9&TL.R-ht55?Xa^i,QcQ6OSkHgeJ4g_)9:.geV-1h?di4g])DG;U]LHd9_yaHh502&z.S,uGbD!2kV+W:S^K=Ee^0)5xD0D_)v!m4DVBBEeI#7!uOfEfTM0FKgVfsqc41^a~276:$04Exxi(c@RBEHA~Q$B+e#;uscY$S4p1-ss_h1i^PNfq~F10B8nc6A&!IF._2VA!/X)xDY;u$I1;v*g(N+5&=(IE)=V,fFlvE5,u+mJt%-DCTL-e2f$J/kORS+Ov40,UBFx&NCFU~=BnqA#WIy=KrEoz6Ii+xWtu:4R7@fsfS&lEthw3-z-=hhBm]wzUSza;#ULILfdHsNCwLJ6gaiQM5ikaX.bx@eEP@IS1C$Zj!4WD5phgKC0T[fs2-~D5$xI9aisGPN1VA7STs-uOE:H_(5eL]]7a$=59uVxuVgN#^0QPO-8Gs*hIikh?$Z5?Q5&+czG-(KZk^a++weTTLn=9w_9^i$47)0+9kOcy/$AdPoU@dE#6D5FvzYu3j*m6-99NSEsK!7Rv/Oq#Yg5n0C(f_KOJRV-xQ~)Fysar.=wm6@9b?;f)E5VVM4M1K6=DvBhWKc,1$Pj]fAdZ5y#g/S90r4f.ST:!fzD#HUAO=fl3&zPnVE[Fa)&b!f1qMU]/)lMT0B9?o9NSw35[by+/mMraFbzggBZEQmPH4k$3~j*#C-.ROWStm9Nur/YC_!J$8ZIIPfGFV!=Zq!u5%X-cP6Mda9bqsvcfeo/fLtN~NC8GGGG!D8KO.l#&TTLYFbISIm)Ag?=d?4mIwME^fHXiCk^+RHUeT;9hA25,;)]RGLbQN=P#dBJTIdV^O6Xvq6iu8$cr,k~5Ctg7!K?;$1+-r=NAQdYH6L7sTKG8,5DQ/i2crWFgv3..4=J.QNL=wHJ_rSE3&X.lhmZ$?0)CH2!-+]eorZzIfy[hUVz4BJTvRJR0k9]-G!@w,0LBymF,GjipO?.A7#_Rq3Hb$.z_,O7FOL~QKtT$;17i?qWJm^XpgxCS0O4nANa+LN5)/bN#egw5.(ttDfJFqQfHk3vvp=o=7C,2[kbsj2$zNLl3.~:k[aqRIBm#m7U:EcTVMP&vL:bltAk!o9o8pJ7iQ6z[=L3/w5&?)U#Isx%hc~Sg$PthRjiSm_ARZ_3Hi!j;JcI!!F2/*aAqlWRR(NQWpbH_T3W$L42q6T5nHcz]mrzOqpb,k!$,2uLfpY/;4jY;8]HQKKekm[)f&~X0uo93)m/Y_k0_Z?u@#iSMSb#wRP*=Cul!Ch=uHkkECgdZMgE=d;U/#,OGJ?0n$#eyxvH/jhGpxE7BQB$m2qxbm(rlFg05Mgx%BcA&EF6gr37p!XvRBraqN9jj6~KNY9~O;i1i*JZqr=D.rLRYVS:_=bKr0Xq!8jlUis1p#*e?0#6A]4JR0u&ZA/):?fe-Fkkia;+-(*xgN&([kFi*rHC=FCOU]+u#0Iq:hHxLtqSeoo09D,/TYyfht/!Zv.W$5xPG(aT1CP67n#sH*1W-^Xgq2ly,AU41d.IIKN6ct7UFbNqE9b&;ADgZ/3oH@~uUe?JDAPU$/6c,Od[A_Sd1BAZ;2ZVD9K=r3V*#8%a0Z%Y1?85;T97I=8u$BHT073;ZxS58;0vU1M#0!Q2KrKQw7+8%FR1gaQ[~c7)-+DuUARp_-.,8O]E:O8]+CZF.2VE&Ew/G,]DjNm=AZ#IXp,Z13p)wDcWV^yT2TQ;_Xa!Lacag(Kb+3Km?$i?YVHl8nSV)2aR:AG8(1Qs8tGMP0i-bd18K9jjIz3f%z6_pBz,X/B1CoQ,O.?L^Wr%[k5(IRhAQKR43/kv$/^oTjE$h+6H3a.~qC]j6K#,?(0Cw4o$$&H=n97*6hyk[;fO*ji0Ko*&0IEf#a#IX((Y[FRdq#x*AO%jrWvkCGqpxWI7$5~z*gy~?Ge]VP9+qf-+CEAJN8iV2f0x=^3.P.WlBgpH0_zXC0O1Q@@$HxdSj#ko]tJMG3Hbr3jlCML!vSFcqax$W0)8McHcr&"⟩

def b16k9 : Array Nat := (b16k9Payload.decode.getD #[]).map Int.toNat
def b16k10 : Array Nat := (b16k10Payload.decode.getD #[]).map Int.toNat
def b17k8 : Array Nat := (b17k8Payload.decode.getD #[]).map Int.toNat
def b17k9 : Array Nat := (b17k9Payload.decode.getD #[]).map Int.toNat

def table (b k : Nat) : Array Nat :=
  match b, k with
  | 16, 9 => b16k9
  | 16, 10 => b16k10
  | 17, 8 => b17k8
  | 17, 9 => b17k9
  | _, _ => #[]

end DiskCovering.N27.Lower.Classification.SupportWordData
end

section
/-!
# The autonomous block on actual nonowner labels

The closed central disk is covered by original disks in the root block.
Cut-branch replacement introduces no new center.  The interface shell below
is `block ∩ shellSites`; this file does not identify it with a simple polygon
or with the shell of the later owner-central triangulation.
-/

namespace DiskCovering.N27.Lower.Classification
open Geometry.Basic (length restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBarrier

noncomputable section

def centralRadius : ℝ := 1 - 2 * upperRadius

theorem centralRadius_pos : 0 < centralRadius := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

theorem centralRadius_le_one : centralRadius ≤ 1 := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

theorem upperRatio_lt : upperRadius / centralRadius < 43 / 100 := by
  norm_num [centralRadius, upperRadius, upperRadiusQ]

/-- Every point in the barrier region is served by an ORIGINAL block disk.
In particular, the auxiliary pieces used in the barrier proof do not enlarge
the family of centers. -/
theorem region_subset_original_disks {n : ℕ} {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r) :
    D.region r L ⊆ diskUnion c r D.block := by
  intro x hx
  rcases hx with hcell | hextra
  · obtain ⟨i, hi, hxi⟩ := hcell
    exact ⟨i, hi, cell_distance_le hc hxi⟩
  · obtain ⟨i, hi, hdist⟩ := hextra.2
    exact ⟨i, (Finset.mem_inter.mp hi).1, hdist⟩

theorem centralDisk_subset_original_disks {n : ℕ} [NeZero n]
    {c : Fin n → Point} (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L + 2 * r < 1)
    (hshell : ∀ s ∈ shellSites c, r < length (c s)) :
    centralDisk L ⊆ diskUnion c r D.block :=
  (centralDisk_subset_region D hc hL0 hL1 hmargin hshell).trans
    (region_subset_original_disks D hc)

def blockCenters {n : ℕ} {c : Fin n → Point} (D : CutData c) (L : ℝ) :
    Fin D.block.card → Point :=
  fun i => vsmul (1 / L) (restrictCenters c D.block i)

/-- An autonomous cover of the entire closed central disk, expressed at
unit scale.  The restriction map is a bijection with the original block labels. -/
theorem original_block_cover {n : ℕ} [NeZero n] {c : Fin n → Point}
    (D : CutData c) {r L : ℝ} (hc : covers n c r)
    (hL0 : 0 < L) (hL1 : L ≤ 1) (hmargin : L + 2 * r < 1)
    (hshell : ∀ s ∈ shellSites c, r < length (c s)) :
    covers D.block.card (blockCenters D L) (r / L) := by
  classical
  refine ⟨div_nonneg hc.1 hL0.le, ?_⟩
  intro p hp
  let x := vsmul L p
  have hx : x ∈ centralDisk L := by
    change sqNorm (vsmul L p) ≤ L ^ 2
    rw [sqNorm_scale]
    have hpNorm := (unitDisk_iff p).mp hp
    nlinarith [mul_le_mul_of_nonneg_left hpNorm (sq_nonneg L)]
  obtain ⟨i, hi, hdist⟩ :=
    centralDisk_subset_original_disks D hc hL0 hL1 hmargin hshell hx
  let j : Fin D.block.card := D.block.equivFin ⟨i, hi⟩
  have hj : blockCenters D L j = vsmul (1 / L) (c i) := by
    simp [blockCenters, restrictCenters, j]
  refine ⟨j, ?_⟩
  rw [hj]
  have heq : sqDist p (vsmul (1 / L) (c i)) = sqDist x (c i) / L ^ 2 := by
    dsimp [x, sqDist, vsmul]
    field_simp [ne_of_gt hL0]
  rw [heq, div_pow]
  exact div_le_div_of_nonneg_right hdist (sq_nonneg L)

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

theorem central_margin : centralRadius + 2 * C.coveringRadius < 1 := by
  dsimp [centralRadius]
  linarith [C.below_upper]

theorem central_ratio_lt : C.coveringRadius / centralRadius < 43 / 100 := by
  exact (div_lt_div_of_pos_right C.below_upper centralRadius_pos).trans upperRatio_lt

theorem shell_farther_than_radius (i : Fin C.siteCount)
    (hi : i ∈ shellSites C.centers) : C.coveringRadius < length (C.centers i) := by
  have hfar := shell_far C.prepared.cover hi
  linarith [C.radius_lt_quarter]

theorem deep_origin_exists :
    ∃ i ∈ deepSites C.centers, VoronoiCell C.centers i (0, 0) := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact deep_contains_origin C.prepared.cover C.radius_lt_quarter
    centralRadius_pos centralRadius_le_one C.central_margin

def originLabel : Fin C.siteCount := C.deep_origin_exists.choose

theorem originLabel_deep : C.originLabel ∈ deepSites C.centers :=
  C.deep_origin_exists.choose_spec.1

theorem originLabel_cell : VoronoiCell C.centers C.originLabel (0, 0) :=
  C.deep_origin_exists.choose_spec.2

def root : Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers :=
  ⟨C.originLabel, (Finset.mem_sdiff.mp C.originLabel_deep).1⟩

def cutData : CutData C.centers :=
  Geometry.CentralPatch.CentralRootBlock.cutData C.root C.originLabel_cell
    (Geometry.CentralPatch.CentralRootBlock.deep_bypass C.prepared.normalizedCover)

def block : Finset (Fin C.siteCount) := C.cutData.block
def interfaceShell : Finset (Fin C.siteCount) := C.cutData.blockShell
def blockDeep : Finset (Fin C.siteCount) := C.block \ shellSites C.centers
def outsideBlock : Finset (Fin C.siteCount) := C.nonowners \ C.block

theorem block_eq_original : C.block = Geometry.CentralPatch.CentralRootBlock.originalBlock C.root := rfl

theorem block_subset_nonowners : C.block ⊆ C.nonowners := C.cutData.interior

theorem originLabel_mem_block : C.originLabel ∈ C.block := C.cutData.origin_mem

theorem originLabel_mem_blockDeep : C.originLabel ∈ C.blockDeep := by
  exact Finset.mem_sdiff.mpr
    ⟨C.originLabel_mem_block, (Finset.mem_sdiff.mp C.originLabel_deep).2⟩

theorem blockDeep_pos : 1 ≤ C.blockDeep.card := by
  exact Finset.card_pos.mpr ⟨C.originLabel, C.originLabel_mem_blockDeep⟩

theorem autonomous_block_cover :
    covers C.block.card (blockCenters C.cutData centralRadius)
      (C.coveringRadius / centralRadius) := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact original_block_cover C.cutData C.prepared.cover centralRadius_pos
    centralRadius_le_one C.central_margin C.shell_farther_than_radius

theorem interfaceShell_add_deep :
    C.interfaceShell.card + C.blockDeep.card = C.block.card := by
  classical
  have hsd : C.blockDeep = C.block \ C.interfaceShell := by
    ext i
    simp [blockDeep, interfaceShell, Geometry.CentralPatch.CentralPatchBarrier.CutData.blockShell, block]
  rw [hsd]
  have hsub : C.interfaceShell ⊆ C.block := Finset.inter_subset_left
  simpa [Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hsub

theorem block_add_outside :
    C.block.card + C.outsideBlock.card = C.nonowners.card := by
  classical
  simpa [outsideBlock, Nat.add_comm] using
    Finset.card_sdiff_add_card_eq_card C.block_subset_nonowners

theorem actual_four_part_budget :
    C.owners.card + C.interfaceShell.card + C.blockDeep.card +
      C.outsideBlock.card ≤ 27 := by
  have hparts := C.interfaceShell_add_deep
  have hout := C.block_add_outside
  have hbudget : C.owners.card + C.nonowners.card ≤ 27 := by
    change (unitBoundaryCells C.centers).card + (interiorSites C.centers).card ≤ 27
    rw [boundary_card_add_interior_card C.centers]
    exact C.prepared.within_budget
  omega

/-- The current public barrier proves seven interface labels.  This is kept
under its correct name and is not substituted for the sharp 8/9 shell bounds
required by the owner-central parent-domain proof. -/
theorem interfaceShell_ge_seven : 7 ≤ C.interfaceShell.card := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  apply seven_block_shell C.cutData C.prepared.cover centralRadius_pos
    centralRadius_le_one C.central_margin C.shell_farther_than_radius
  have hr0 : 0 ≤ C.coveringRadius / centralRadius :=
    div_nonneg C.radius_nonneg centralRadius_pos.le
  have hr := C.central_ratio_lt
  nlinarith

end ActualCompetitor




end
end DiskCovering.N27.Lower.Classification
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open Geometry.UnitDiskVoronoi
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- Each triangle of actual adjacencies has a face on the same three site labels. -/
theorem clique_has_actual_face {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) :
    ∃ f : C.Face, f.val = {i, j, k} :=
  Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    C.prepared.normalizedCover C.prepared.private_points hij hjk hki

/-- The phase source uses the witness of this original face for all three rods. -/
def cliqueFace {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) : C.Face :=
  (C.clique_has_actual_face hij hjk hki).choose

theorem cliqueFace_labels {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) :
    (C.cliqueFace hij hjk hki).val = {i, j, k} :=
  (C.clique_has_actual_face hij hjk hki).choose_spec

theorem cliqueFace_rods {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i)
    {z : Fin C.siteCount} (hz : z ∈ ({i, j, k} : Finset (Fin C.siteCount))) :
    sqDist (C.faceWitness (C.cliqueFace hij hjk hki)) (C.centers z) ≤ C.coveringRadius ^ 2 := by
  apply C.faceWitness_rods
  rwa [C.cliqueFace_labels]

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def ownerCycle : Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle C.centers :=
  C.prepared.boundaryCycle C.radius_lt_half

theorem ownerCycle_count : C.ownerCycle.count = C.owners.card :=
  C.ownerCycle.count_eq_boundary_card

theorem ownerCycle_exact (i : Fin C.siteCount) :
    i ∈ C.owners ↔ ∃ k, C.ownerCycle.owner k = i :=
  C.ownerCycle.owner_range i

def responsibilityAngle (i : Fin C.ownerCycle.count) : ℝ :=
  2 * C.ownerCycle.halfArc i

theorem responsibilityAngle_pos (i : Fin C.ownerCycle.count) :
    0 < C.responsibilityAngle i := by
  exact mul_pos (by norm_num) (C.ownerCycle.halfArc_pos i)

theorem responsibilityAngle_sum :
    (∑ i : Fin C.ownerCycle.count, C.responsibilityAngle i) = 2 * Real.pi := by
  simp only [responsibilityAngle, ← Finset.mul_sum, C.ownerCycle.halfArc_sum]

theorem responsibilityAngle_le (i : Fin C.ownerCycle.count) :
    C.responsibilityAngle i ≤ 2 * Real.arcsin C.coveringRadius := by
  exact mul_le_mul_of_nonneg_left
    (C.ownerCycle.halfArc_le_arcsin C.prepared.normalizedCover C.radius_lt_half i)
    (by norm_num)

theorem responsibility_arc_rods (i : Fin C.ownerCycle.count) (u : ℝ)
    (hu : u ∈ Set.Icc (C.ownerCycle.turns i.castSucc) (C.ownerCycle.turns i.succ)) :
    sqDist (boundaryPoint u) (C.centers (C.ownerCycle.owner i)) ≤
      C.coveringRadius ^ 2 :=
  cell_distance_le C.prepared.cover (C.ownerCycle.owns_arc i u hu)

theorem owner_far {i : Fin C.siteCount} (hi : i ∈ C.owners) :
    1 - C.coveringRadius ≤ length (C.centers i) :=
  boundary_center_far C.prepared.cover hi


end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-!
# Actual deletion and replacement budgets

The minimum-cardinality competitor gives a counting bound once the retained
and added disks cover the cells of the deleted sites at its original radius.
-/

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (restrictCenters)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le closest_cell_exists)

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def retainedLabels (deleted : Finset (Fin C.siteCount)) : Finset (Fin C.siteCount) :=
  Finset.univ \ deleted

def replacementCenters (deleted : Finset (Fin C.siteCount)) {k : ℕ}
    (added : Fin k → Point) : Fin ((C.retainedLabels deleted).card + k) → Point :=
  Fin.addCases (restrictCenters C.centers (C.retainedLabels deleted)) added

private theorem retained_distance {deleted : Finset (Fin C.siteCount)}
    {k : ℕ} (added : Fin k → Point) {i : Fin C.siteCount} (hi : i ∉ deleted)
    {p : Point} (hp : sqDist p (C.centers i) ≤ C.coveringRadius ^ 2) :
    ∃ j, sqDist p (C.replacementCenters deleted added j) ≤ C.coveringRadius ^ 2 := by
  classical
  have hmem : i ∈ C.retainedLabels deleted := by
    simp only [retainedLabels, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact hi
  let j := (C.retainedLabels deleted).equivFin ⟨i, hmem⟩
  refine ⟨Fin.castAdd k j, ?_⟩
  simpa [replacementCenters, restrictCenters, j] using hp

/-- Repair is stated only on actual nearest cells of the deleted labels.
The other cells keep their original serving center.  All occurrences of a
retained or added center therefore refer to a single physical point. -/
theorem replacement_covers_of_cells (deleted : Finset (Fin C.siteCount))
    {k : ℕ} (added : Fin k → Point)
    (hrepair : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      (∃ j, sqDist p (added j) ≤ C.coveringRadius ^ 2)) :
    covers ((C.retainedLabels deleted).card + k)
      (C.replacementCenters deleted added) C.coveringRadius := by
  classical
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  refine ⟨C.radius_nonneg, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := closest_cell_exists C.centers p hp
  by_cases hid : i ∈ deleted
  · rcases hrepair i hid p hi with hret | hadd
    · obtain ⟨j, hj, hd⟩ := hret
      exact C.retained_distance added hj hd
    · obtain ⟨j, hj⟩ := hadd
      refine ⟨Fin.natAdd (C.retainedLabels deleted).card j, ?_⟩
      simpa only [replacementCenters, Fin.addCases_right] using hj
  · exact C.retained_distance added hid (cell_distance_le C.covers_actual hi)

/-- The radius ceiling and global minimum are consumed here, after the
replacement has been constructed as a genuine cover of the whole disk. -/
theorem deleted_card_le_added (deleted : Finset (Fin C.siteCount))
    {k : ℕ} (added : Fin k → Point)
    (hrepair : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      (∃ j, sqDist p (added j) ≤ C.coveringRadius ^ 2)) :
    deleted.card ≤ k := by
  classical
  have hcover := C.replacement_covers_of_cells deleted added hrepair
  have hmin : C.siteCount ≤ (C.retainedLabels deleted).card + k :=
    C.minimum_disks hcover C.below_candidate
  have hcard : (C.retainedLabels deleted).card + deleted.card = C.siteCount := by
    simpa [retainedLabels] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ deleted)
  omega

/-- Outside the region retained centers keep responsibility. Inside the
region they can share responsibility with one new center. -/
theorem deleted_card_le_one_of_region (deleted : Finset (Fin C.siteCount))
    (region : Set Point) (newCenter : Point)
    (hscreen : ∀ i ∈ deleted, ∀ p, VoronoiCell C.centers i p → p ∉ region →
      ∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2)
    (hfill : ∀ p ∈ region, inUnitDisk p →
      (∃ j, j ∉ deleted ∧ sqDist p (C.centers j) ≤ C.coveringRadius ^ 2) ∨
      sqDist p newCenter ≤ C.coveringRadius ^ 2) : deleted.card ≤ 1 := by
  apply C.deleted_card_le_added deleted (fun _ : Fin 1 => newCenter)
  intro i hi p hp
  by_cases hregion : p ∈ region
  · rcases hfill p hregion hp.1 with hret | hnew
    · exact Or.inl hret
    · exact Or.inr ⟨0, hnew⟩
  · exact Or.inl (hscreen i hi p hp hregion)
end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.SupportPrices
open Geometry.Basic (dot dot_comm dot_le_length_mul length length_sq sqDist_eq sqNorm vadd vsmul)

open DiskCovering.N27.Lower.Classification.SupportPriceData Geometry.Wheel.RelativeBoundaryAngle Geometry.Circle.CircleArcConvexity
open scoped BigOperators
noncomputable section

theorem halfArc_le_footprint {c : Point} {a b : ℝ}
    (hc : 0 < length c) (hab : a ≤ b) (hspan : b-a ≤ Real.pi)
    (ha : sqDist (unitPoint a) c ≤ upperRadius^2)
    (hb : sqDist (unitPoint b) c ≤ upperRadius^2) :
    (b-a)/2 ≤ footprint (length c) := by
  let H := (b-a)/2
  let M := unitPoint ((a+b)/2)
  have hH0 : 0 ≤ H := by dsimp [H]; linarith
  have hHpi : H ≤ Real.pi/2 := by dsimp [H]; linarith
  have hcos : 0 ≤ Real.cos H := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],hHpi⟩
  have hdots : dot c (unitPoint a)+dot c (unitPoint b) =
      2*Real.cos H*dot c M := by
    calc
      _ = dot c (vadd (unitPoint a) (unitPoint b)) := by unfold dot vadd; ring
      _ = _ := by rw [unit_pair_sum]; dsimp [H,M,dot,vsmul]; ring
  have hA : 1+sqNorm c-2*dot c (unitPoint a) ≤ upperRadius^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint a) c] using ha
  have hB : 1+sqNorm c-2*dot c (unitPoint b) ≤ upperRadius^2 := by
    simpa only [sqDist_eq,unitPoint_sqNorm,dot_comm (unitPoint b) c] using hb
  have hdot : dot c M ≤ length c := by
    simpa only [M,unitPoint_length,mul_one] using dot_le_length_mul c M
  have hm := mul_le_mul_of_nonneg_left hdot (show 0 ≤ 2*Real.cos H by positivity)
  have hparameter : footprintCos (length c) ≤ Real.cos H := by
    unfold footprintCos
    apply (div_le_iff₀ (by positivity : 0 < 2*length c)).2
    nlinarith [length_sq c]
  have h := Real.antitone_arccos hparameter
  rw [Real.arccos_cos hH0 (by linarith [Real.pi_pos])] at h
  exact h

end
end DiskCovering.N27.Lower.Classification.SupportPrices
end

section
namespace DiskCovering.N27.Lower.Classification.SupportAccounting

private theorem nine_used_of_price (K M : ℕ) (hcount : K + M ≤ 9)
    (hpaid : (9 / 5) * Real.pi <
      ((K : ℝ) - M) * (107 / 200) + M * (73 / 100) +
        (4 / 5) * (14 - K) * (233 / 1000)) : 9 ≤ K := by
  by_contra hnot
  have hk : K ≤ 8 := by omega
  have hcountR : (K : ℝ) + M ≤ 9 := by exact_mod_cast hcount
  have hkR : (K : ℝ) ≤ 8 := by exact_mod_cast hk
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  linarith

/-- The common physical-owner price forces all nine support labels to be
distinct in the fourteen-owner, nine-shell branch. -/
theorem nine_shell_support_injective (owner : Fin 9 → Fin 14)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * (14 - (used owner).card) * (233 / 1000)) :
    Function.Injective owner := by
  have hused : 9 ≤ (used owner).card :=
    nine_used_of_price _ _ (used_add_repeated_le owner) hpaid
  have hupper : (used owner).card ≤ 9 := by
    have h := used_add_repeated_le owner
    omega
  have heq : (Finset.univ.image owner).card = (Finset.univ : Finset (Fin 9)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.le_antisymm hupper hused
  intro i j hij
  exact Finset.card_image_iff.mp heq (Finset.mem_univ i) (Finset.mem_univ j) hij


theorem nine_shell_support_injective_of_card {k b : ℕ} (owner : Fin k → Fin b)
    (hk : k = 9) (hb : b = 14)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * ((b : ℝ) - (used owner).card) * (233 / 1000)) :
    Function.Injective owner := by
  subst k
  subst b
  exact nine_shell_support_injective owner hpaid

end DiskCovering.N27.Lower.Classification.SupportAccounting
end

section
/-! The common support-price summation with arbitrary nonnegative outer
price. This permits the actual first and second lines to share one proof. -/
namespace DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators

theorem paid_bound_general {k b : ℕ} (owner : Fin k → Fin b)
    (charge beta : Fin b → ℝ) (p single multiple cap : ℝ) (hp : 0 ≤ p)
    (hcentral : Real.pi ≤ ∑ o ∈ used owner, charge o)
    (houter : Real.pi ≤ ∑ o : Fin b, beta o)
    (hcap : ∀ o, beta o ≤ cap)
    (hsingle : ∀ o ∈ used owner, multiplicity owner o = 1 →
      charge o + p * beta o < single)
    (hmultiple : ∀ o ∈ used owner, 2 ≤ multiplicity owner o →
      charge o + p * beta o < multiple) :
    (1 + p) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * single +
        (repeated owner).card * multiple +
        p * ((b : ℝ) - (used owner).card) * cap := by
  classical
  have hused : (used owner).Nonempty := by
    by_contra hnot
    have he : used owner = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    rw [he, Finset.sum_empty] at hcentral
    linarith [Real.pi_pos]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      charge o + p * beta o < (single : ℝ) +
        (if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) := by
    by_cases hm : 2 ≤ multiplicity owner o
    · rw [ite_eq_left hm]
      linarith [hmultiple o ho hm]
    · rw [ite_eq_right hm, add_zero]
      exact hsingle o ho (by have := multiplicity_pos owner ho; omega)
  have hlt : (∑ o ∈ used owner, (charge o + p * beta o)) <
      ∑ o ∈ used owner, ((single : ℝ) +
        if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) := by
    apply Finset.sum_lt_sum
    · intro o ho
      exact (hlocal o ho).le
    · obtain ⟨o, ho⟩ := hused
      exact ⟨o, ho, hlocal o ho⟩
  have hrepeat : (∑ o ∈ used owner,
      if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0) =
      ((repeated owner).card : ℝ) * (multiple - single) := by
    rw [← Finset.sum_filter]
    simp [repeated, mul_sub]
  have hright : (∑ o ∈ used owner, ((single : ℝ) +
      if 2 ≤ multiplicity owner o then (multiple - single : ℝ) else 0)) =
      ((used owner).card : ℝ) * single +
        ((repeated owner).card : ℝ) * (multiple - single) := by
    rw [Finset.sum_add_distrib, hrepeat]
    simp
  have hleft : (∑ o ∈ used owner, (charge o + p * beta o)) =
      (∑ o ∈ used owner, charge o) + p * ∑ o ∈ used owner, beta o := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hright, hleft] at hlt
  have hout : (∑ o ∈ (Finset.univ \ used owner), beta o) ≤
      (((Finset.univ \ used owner).card : ℕ) : ℝ) * cap := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ \ used owner), (cap : ℝ) :=
        Finset.sum_le_sum (fun o _ => hcap o)
      _ = _ := by simp
  have hsplit : (∑ o ∈ (Finset.univ \ used owner), beta o) =
      (∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ _)
  have hcard : (Finset.univ \ used owner).card + (used owner).card = b := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
  have hcardR : (((Finset.univ \ used owner).card : ℕ) : ℝ) +
      ((used owner).card : ℝ) = b := by exact_mod_cast hcard
  have hcardEq : (((Finset.univ \ used owner).card : ℕ) : ℝ) =
      (b : ℝ) - (used owner).card := by linarith
  rw [hsplit, hcardEq] at hout
  have houtP := mul_le_mul_of_nonneg_left hout hp
  calc
    (1 + p) * Real.pi = Real.pi + p * Real.pi := by ring
    _ ≤ (∑ o ∈ used owner, charge o) + p * ∑ o : Fin b, beta o :=
      add_le_add hcentral (mul_le_mul_of_nonneg_left houter hp)
    _ = ((∑ o ∈ used owner, charge o) + p * ∑ o ∈ used owner, beta o) +
        p * ((∑ o : Fin b, beta o) - ∑ o ∈ used owner, beta o) := by ring
    _ < (((used owner).card : ℝ) * single +
        ((repeated owner).card : ℝ) * (multiple - single)) +
        p * (((b : ℝ) - (used owner).card) * cap) :=
      add_lt_add_of_lt_of_le hlt houtP
    _ = _ := by ring


end DiskCovering.N27.Lower.Classification.SupportAccounting
end

section
/-! Reindexing a support assignment changes neither its physical fibers
nor the numbers of used and repeated owners. Both index maps are global
equivalences, independent of the individual face or rod. -/
namespace DiskCovering.N27.Lower.Classification.SupportAccounting

open scoped BigOperators

def reindex {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') : Fin k' → Fin b' :=
  fun j => outer (owner (shell j))

theorem reindex_injective_iff {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    Function.Injective (reindex owner shell outer) ↔ Function.Injective owner := by
  constructor
  · intro h i j hij
    apply shell.symm.injective
    apply h
    simp only [reindex,Equiv.apply_symm_apply,hij]
  · intro h i j hij
    exact shell.injective (h (outer.injective hij))

theorem reindex_multiplicity {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') (o : Fin b) :
    multiplicity (reindex owner shell outer) (outer o) = multiplicity owner o := by
  classical
  have heq : (fun j : Fin k' => if reindex owner shell outer j = outer o then (1 : ℕ) else 0) =
      (fun j : Fin k' => if owner (shell j) = o then 1 else 0) := by
    funext j
    simp only [reindex, outer.injective.eq_iff]
  calc
    _ = ∑ j : Fin k', if reindex owner shell outer j = outer o then (1 : ℕ) else 0 := by
      simp [multiplicity]
    _ = ∑ j : Fin k', if owner (shell j) = o then (1 : ℕ) else 0 := by rw [heq]
    _ = ∑ j : Fin k, if owner j = o then (1 : ℕ) else 0 :=
      Equiv.sum_comp shell (fun j => if owner j = o then (1 : ℕ) else 0)
    _ = multiplicity owner o := by simp [multiplicity]

theorem reindex_used {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    used (reindex owner shell outer) = (used owner).image outer := by
  classical
  ext o
  constructor
  · intro ho
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨owner (shell j),
      Finset.mem_image.mpr ⟨shell j, Finset.mem_univ _, rfl⟩, hj⟩
  · intro ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨shell.symm j, Finset.mem_univ _, ?_⟩
    simp only [reindex, Equiv.apply_symm_apply, hj]

theorem reindex_used_card {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    (used (reindex owner shell outer)).card = (used owner).card := by
  rw [reindex_used, Finset.card_image_of_injective _ outer.injective]

theorem reindex_repeated {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    repeated (reindex owner shell outer) = (repeated owner).image outer := by
  classical
  ext o
  constructor
  · intro ho
    have h := Finset.mem_filter.mp ho
    rw [reindex_used] at h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h.1
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    simpa only [reindex_multiplicity] using h.2
  · intro ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    have h := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · rw [reindex_used]
      exact Finset.mem_image.mpr ⟨p, h.1, rfl⟩
    · simpa only [reindex_multiplicity] using h.2

theorem reindex_repeated_card {k b k' b' : ℕ} (owner : Fin k → Fin b)
    (shell : Fin k' ≃ Fin k) (outer : Fin b ≃ Fin b') :
    (repeated (reindex owner shell outer)).card = (repeated owner).card := by
  rw [reindex_repeated, Finset.card_image_of_injective _ outer.injective]

end DiskCovering.N27.Lower.Classification.SupportAccounting
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.CentralPatch.CentralPatchBoundary

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The actual root block has at least three sites. -/
theorem block_card_ge_three : 3 ≤ C.block.card := by
  have hsubset : C.interfaceShell ⊆ C.block := Finset.inter_subset_left
  have hcard := Finset.card_le_card hsubset
  have hshell := C.interfaceShell_ge_seven
  omega

/-- Once every actual deep site has been shown to lie in the root block,
the common boundary construction supplies the complete rim on those labels. -/
def centralBoundary (hdeep : deepSites C.centers ⊆ C.block) :
    Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block := by
  apply Geometry.CentralPatch.CentralPatchBoundary.of_normalizedCover C.prepared.normalizedCover C.root
  · exact (Finset.mem_sdiff.mp C.originLabel_deep).2
  · simpa [C.block_eq_original] using hdeep
  · simpa [C.block_eq_original] using C.block_card_ge_three

theorem pair_card_le_two (Q : Finset (Fin C.siteCount)) {a b : Fin C.siteCount} (hab : a ≠ b) :
    (Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.centers Q a b).card ≤ 2 :=
  Geometry.CentralPatch.CentralPatchIncidence.pair_card_le_two C.prepared.normalizedCover Q hab

theorem rim_of_pair_card_one {Q : Finset (Fin C.siteCount)} {a b : Fin C.siteCount}
    (hab : a ≠ b) (hc : (Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.centers Q a b).card = 1) :
    (a, b) ∈ rim C.centers Q ∨ (b, a) ∈ rim C.centers Q :=
  Geometry.CentralPatch.CentralPatchIncidence.rim_of_pair_card_one C.prepared.normalizedCover hab hc

theorem pair_card {Q : Finset (Fin C.siteCount)} {a b : Fin C.siteCount}
    (hab : a ≠ b) (hne : (Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.centers Q a b).Nonempty) :
    (Geometry.CentralPatch.CentralPatchIncidence.pairFaces C.centers Q a b).card =
      if (a, b) ∈ rim C.centers Q ∨ (b, a) ∈ rim C.centers Q then 1 else 2 :=
  Geometry.CentralPatch.CentralPatchIncidence.pair_card C.prepared.normalizedCover hab hne

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

theorem owners_range : 14 ≤ C.owners.card ∧ C.owners.card ≤ 18 := by
  let _ : NeZero C.siteCount := ⟨ne_of_gt C.prepared.positive⟩
  exact DiskCovering.N27.Lower.Classification.BoundaryCount.boundaryOwners_range C.prepared.within_budget
    C.prepared.cover C.below_upper

theorem nonowners_ge_nine : 9 ≤ C.nonowners.card :=
  DiskCovering.N27.Lower.Classification.BoundaryCount.interiorSites_ge_nine C.prepared.cover C.below_upper

theorem block_card_ge_nine : 9 ≤ C.block.card :=
  DiskCovering.N27.Lower.Classification.BoundaryCount.nine_le_of_cover_lt_43_div_100 C.autonomous_block_cover
    C.central_ratio_lt

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification

/-- The four original sets of labels determine the parent of the actual competitor. -/
noncomputable def ActualCompetitor.interfaceCounts {R : ℝ} (C : ActualCompetitor R) :
    ParentDomain :=
  ⟨C.owners.card, C.interfaceShell.card, C.blockDeep.card, C.outsideBlock.card⟩

/-- The parent and intermediate radius refer to the competitor consumed by exclusion. -/
def ParentRealization (R ρ : ℝ) (p : ↥parents) (C : ActualCompetitor R) : Prop :=
  C.coveringRadius = ρ ∧ C.interfaceCounts = p.val

end DiskCovering.N27.Lower.Classification
end

section
/-! Delete the sites in an actual four-edge enclosure and add one disk.
The region uses the two closed triangles of the chosen interior diagonal. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (InTriangle dot_comm sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Rod (orient orient_first)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiEdgeScreen Geometry.UnitDiskVoronoi.QuadrilateralWinding
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The retained cycle need only be positively triangulated along one diagonal.
The two diagonal triangles may form a nonconvex quadrilateral. -/
theorem fourCycle_deleted_card_le_one
    (deleted : Finset (Fin C.siteCount)) (boundary : Fin 4 → Fin C.siteCount)
    (hkeep : ∀ i, boundary i ∉ deleted)
    (hinterior : ∀ i, boundary i ∉ C.owners)
    (hedge : ∀ i, (siteGraph C.centers).Adj (boundary i) (boundary (finRotate 4 i)))
    (hABC : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 1))
      (C.centers (boundary 2)))
    (hACD : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 2))
      (C.centers (boundary 3)))
    (hinside : ∀ i ∈ deleted,
      InTriangle (C.centers (boundary 0)) (C.centers (boundary 1))
          (C.centers (boundary 2)) (C.centers i) ∨
        InTriangle (C.centers (boundary 0)) (C.centers (boundary 2))
          (C.centers (boundary 3)) (C.centers i)) :
    deleted.card ≤ 1 := by
  classical
  let a := C.centers ∘ boundary
  let region : Set Point := {p | InTriangle (a 0) (a 1) (a 2) p ∨ InTriangle (a 0) (a 2) (a 3) p}
  have hdiag : boundary 0 ≠ boundary 2 := by
    intro he
    rw [he, orient_first] at hABC
    exact (lt_irrefl _ hABC)
  let r := C.coveringRadius
  have hnormal := C.prepared.normalizedCover
  choose w hleft hright hstrict using fun j =>
    exists_strict_edge_witness hnormal (hinterior j) (hedge j)
  have hleft' (j : Fin 4) : sqDist (w j) (a j) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hleft j)
  have hright' (j : Fin 4) : sqDist (w j) (a (finRotate 4 j)) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hright j)
  have hside (j : Fin 4) : sqDist (a j) (a (finRotate 4 j)) ≤ 4 * r ^ 2 := by
    have hs (p q : Point) : sqDist p q = sqDist q p := by
      rw [sqDist_eq, sqDist_eq, dot_comm p q, add_comm (sqNorm p)]
    exact Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (by rw [hs]; exact hleft' j) (by rw [hs]; exact hright' j)
  apply C.deleted_card_le_one_of_region deleted region (Geometry.Basic.QuadrilateralFiveDisks.mid (a 0) (a 2))
  · intro i hi p hp houtside
    by_contra! hmiss
    have hne (j : Fin 4) : i ≠ boundary j := fun he => hkeep j (he ▸ hi)
    have hnoncollinear {j k : Fin 4} (hjk : boundary j ≠ boundary k) :
        orient (a j) (a k) (C.centers i) ≠ 0 :=
      hnormal.no_three_collinear _ _ _ hjk (hne k).symm (hne j).symm
    have hturn := cycleTurn_eq_of_uncovered (finRotate 4)
      (fun j => le_antisymm ((hleft j).2 _) ((hright j).2 _)) hleft'
      (fun j => hstrict j i (hne j) (hne (finRotate 4 j))) (fun j => hp.2 (boundary j))
      (fun j => hmiss (boundary j) (hkeep j))
    rw [cycleTurn_four, cycleTurn_four] at hturn
    have hzero := turn_zero_outside hABC hACD houtside
    have hpos := turn_pos_inside hABC hACD (hinside i hi)
      (hnoncollinear (hedge 0).1) (hnoncollinear (hedge 1).1) (hnoncollinear hdiag)
      (hnoncollinear (hedge 2).1) (hnoncollinear (hedge 3).1)
    linarith only [hturn, hzero, hpos]
  · intro p hp _
    rcases Geometry.Basic.QuadrilateralFiveDisks.five_disks_cover_diagonal_triangles
      (hside 0) (hside 1) (hside 2) (hside 3) hp with h | h | h | h | h
    · exact Or.inl ⟨boundary 0, hkeep 0, h⟩
    · exact Or.inl ⟨boundary 1, hkeep 1, h⟩
    · exact Or.inl ⟨boundary 2, hkeep 2, h⟩
    · exact Or.inl ⟨boundary 3, hkeep 3, h⟩
    · exact Or.inr h

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Extend the accepted four-cycle replacement to retained owner labels.
Only the strict edge-witness provider changes; the same original coverage,
SCREEN calculation, two diagonal triangles, and five-disks estimate remain.
This is needed by the ORIGINAL frontier's arbitrary nonowner degree filter. -/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (InTriangle dot_comm sqDist_eq sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Rod (orient orient_first)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiEdgeScreen Geometry.UnitDiskVoronoi.QuadrilateralWinding
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The retained cycle need only be positively triangulated along one diagonal.
The two diagonal triangles may form a nonconvex quadrilateral. -/
theorem fourCycle_deleted_card_le_one_any
    (deleted : Finset (Fin C.siteCount)) (boundary : Fin 4 → Fin C.siteCount)
    (hkeep : ∀ i, boundary i ∉ deleted)
    (hedge : ∀ i, (siteGraph C.centers).Adj (boundary i) (boundary (finRotate 4 i)))
    (hABC : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 1))
      (C.centers (boundary 2)))
    (hACD : 0 < orient (C.centers (boundary 0)) (C.centers (boundary 2))
      (C.centers (boundary 3)))
    (hinside : ∀ i ∈ deleted,
      InTriangle (C.centers (boundary 0)) (C.centers (boundary 1))
          (C.centers (boundary 2)) (C.centers i) ∨
        InTriangle (C.centers (boundary 0)) (C.centers (boundary 2))
          (C.centers (boundary 3)) (C.centers i)) :
    deleted.card ≤ 1 := by
  classical
  let a := C.centers ∘ boundary
  let region : Set Point := {p | InTriangle (a 0) (a 1) (a 2) p ∨ InTriangle (a 0) (a 2) (a 3) p}
  have hdiag : boundary 0 ≠ boundary 2 := by
    intro he
    rw [he, orient_first] at hABC
    exact (lt_irrefl _ hABC)
  let r := C.coveringRadius
  have hnormal := C.prepared.normalizedCover
  choose w hleft hright hstrict using fun j =>
    exists_strict_pair_witness hnormal (hedge j)
  have hleft' (j : Fin 4) : sqDist (w j) (a j) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hleft j)
  have hright' (j : Fin 4) : sqDist (w j) (a (finRotate 4 j)) ≤ r ^ 2 :=
    cell_distance_le C.covers_actual (hright j)
  have hside (j : Fin 4) : sqDist (a j) (a (finRotate 4 j)) ≤ 4 * r ^ 2 := by
    have hs (p q : Point) : sqDist p q = sqDist q p := by
      rw [sqDist_eq, sqDist_eq, dot_comm p q, add_comm (sqNorm p)]
    exact Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      (by rw [hs]; exact hleft' j) (by rw [hs]; exact hright' j)
  apply C.deleted_card_le_one_of_region deleted region (Geometry.Basic.QuadrilateralFiveDisks.mid (a 0) (a 2))
  · intro i hi p hp houtside
    by_contra! hmiss
    have hne (j : Fin 4) : i ≠ boundary j := fun he => hkeep j (he ▸ hi)
    have hnoncollinear {j k : Fin 4} (hjk : boundary j ≠ boundary k) :
        orient (a j) (a k) (C.centers i) ≠ 0 :=
      hnormal.no_three_collinear _ _ _ hjk (hne k).symm (hne j).symm
    have hturn := cycleTurn_eq_of_uncovered (finRotate 4)
      (fun j => le_antisymm ((hleft j).2 _) ((hright j).2 _)) hleft'
      (fun j => hstrict j i (hne j) (hne (finRotate 4 j))) (fun j => hp.2 (boundary j))
      (fun j => hmiss (boundary j) (hkeep j))
    rw [cycleTurn_four, cycleTurn_four] at hturn
    have hzero := turn_zero_outside hABC hACD houtside
    have hpos := turn_pos_inside hABC hACD (hinside i hi)
      (hnoncollinear (hedge 0).1) (hnoncollinear (hedge 1).1) (hnoncollinear hdiag)
      (hnoncollinear (hedge 2).1) (hnoncollinear (hedge 3).1)
    linarith only [hturn, hzero, hpos]
  · intro p hp _
    rcases Geometry.Basic.QuadrilateralFiveDisks.five_disks_cover_diagonal_triangles
      (hside 0) (hside 1) (hside 2) (hside 3) hp with h | h | h | h | h
    · exact Or.inl ⟨boundary 0, hkeep 0, h⟩
    · exact Or.inl ⟨boundary 1, hkeep 1, h⟩
    · exact Or.inl ⟨boundary 2, hkeep 2, h⟩
    · exact Or.inl ⟨boundary 3, hkeep 3, h⟩
    · exact Or.inr h

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (blend)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi Geometry.Circle.EmptyTriangle Geometry.Circle.EmptyEdgeScreen
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- Interior labels of the actual quadrilateral triangulated along i-k.
General position later identifies this with all sites in its topological
interior: no other actual site lies on its diagonal or any boundary edge. -/
def quadrilateralInterior (i j k l : Fin C.siteCount) : Finset (Fin C.siteCount) :=
  Finset.univ.filter fun z => C.centers z∈Geometry.Circle.EmptyQuadrilateral.strictRegion
    (C.centers i) (C.centers j) (C.centers k) (C.centers l)

theorem mem_quadrilateralInterior {i j k l z : Fin C.siteCount} :
    z ∈ C.quadrilateralInterior i j k l ↔
      C.centers z ∈ Geometry.Circle.EmptyQuadrilateral.strictRegion
        (C.centers i) (C.centers j) (C.centers k) (C.centers l) := by
  simp only [quadrilateralInterior,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A genuine four-cycle can contain at most one actual interior center.
The only geometric choice is an internal diagonal, expressed by the two
positive oriented triangle areas. All four edges and all deleted labels
belong to the SAME minimum-cardinality covering. -/
theorem quadrilateral_interior_card_le_one {i j k l : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l)) :
    (C.quadrilateralInterior i j k l).card≤1 := by
  classical
  obtain ⟨Wab⟩ := strictPair_of_adjacent C.prepared.normalizedCover hij
  obtain ⟨Wbc⟩ := strictPair_of_adjacent C.prepared.normalizedCover hjk
  obtain ⟨Wcd⟩ := strictPair_of_adjacent C.prepared.normalizedCover hkl
  obtain ⟨Wda⟩ := strictPair_of_adjacent C.prepared.normalizedCover hli
  let region := Geometry.Circle.EmptyQuadrilateral.region (C.centers i) (C.centers j)
    (C.centers k) (C.centers l)
  let midpoint := blend (1/2) (C.centers i) (C.centers k)
  have hretained : i∉C.quadrilateralInterior i j k l ∧
      j∉C.quadrilateralInterior i j k l ∧
      k∉C.quadrilateralInterior i j k l ∧
      l∉C.quadrilateralInterior i j k l := by
    have hne (z : Fin C.siteCount) (hz : z∈C.quadrilateralInterior i j k l) :=
      Geometry.Circle.EmptyQuadrilateral.strict_ne_vertices habc hacd (C.mem_quadrilateralInterior.mp hz)
    exact ⟨fun hi => (hne i hi).1 rfl,
      fun hj => (hne j hj).2.1 rfl,
      fun hk => (hne k hk).2.2.1 rfl,
      fun hl => (hne l hl).2.2.2 rfl⟩
  apply C.deleted_card_le_one_of_region (C.quadrilateralInterior i j k l) region midpoint
  · intro z hz p hp hout
    have hz' := C.mem_quadrilateralInterior.mp hz
    rcases Geometry.Circle.EmptyQuadrilateral.screen habc hacd hz' Wab Wbc Wcd Wda hp.2 hout with
      hi | hj | hk | hl
    · exact ⟨i,hretained.1,hi⟩
    · exact ⟨j,hretained.2.1,hj⟩
    · exact ⟨k,hretained.2.2.1,hk⟩
    · exact ⟨l,hretained.2.2.2,hl⟩
  · intro p hp _
    rcases Geometry.Circle.EmptyQuadrilateral.fill
      (Geometry.Circle.EmptyQuadrilateral.pair_length_le Wab.toPairWitness)
      (Geometry.Circle.EmptyQuadrilateral.pair_length_le Wbc.toPairWitness)
      (Geometry.Circle.EmptyQuadrilateral.pair_length_le Wcd.toPairWitness)
      (Geometry.Circle.EmptyQuadrilateral.pair_length_le Wda.toPairWitness) hp with
      hi | hj | hk | hl | hm
    · exact Or.inl ⟨i,hretained.1,hi⟩
    · exact Or.inl ⟨j,hretained.2.1,hj⟩
    · exact Or.inl ⟨k,hretained.2.2.1,hk⟩
    · exact Or.inl ⟨l,hretained.2.2.2,hl⟩
    · exact Or.inr hm

/-- Directly consumable prohibition of two different interior labels. -/
theorem quadrilateral_two_interior_excluded {i j k l z w : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hkl : VoronoiAdjacent C.centers k l)
    (hli : VoronoiAdjacent C.centers l i)
    (habc : 0<orient (C.centers i) (C.centers j) (C.centers k))
    (hacd : 0<orient (C.centers i) (C.centers k) (C.centers l))
    (hz : C.centers z∈Geometry.Circle.EmptyQuadrilateral.strictRegion
      (C.centers i) (C.centers j) (C.centers k) (C.centers l))
    (hw : C.centers w∈Geometry.Circle.EmptyQuadrilateral.strictRegion
      (C.centers i) (C.centers j) (C.centers k) (C.centers l))
    (hzw : z≠w) : False := by
  classical
  have hcard := C.quadrilateral_interior_card_le_one hij hjk hkl hli habc hacd
  have hz' : z∈C.quadrilateralInterior i j k l := C.mem_quadrilateralInterior.mpr hz
  have hw' : w∈C.quadrilateralInterior i j k l := C.mem_quadrilateralInterior.mpr hw
  have hsub : ({z,w} : Finset (Fin C.siteCount))⊆C.quadrilateralInterior i j k l := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hh := Finset.card_le_card hsub
  have htwo : ({z,w} : Finset (Fin C.siteCount)).card=2 := by simp [hzw]
  omega

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end
