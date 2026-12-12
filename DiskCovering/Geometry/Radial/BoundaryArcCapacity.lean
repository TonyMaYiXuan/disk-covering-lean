module

public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking

@[expose] public section

/-!
A common-point cluster occupies one angular cap.

This is a finite geometric capacity argument for three actual disjoint
boundary arcs. Pairwise angular diameter alone is deliberately insufficient:
the common point supplies one common direction, and each real short arc is
translated into that direction's cap. Translation preserves its length.
Disjointness is transported through equality of actual unit-circle points;
three real intervals are then packed by linear arithmetic. No grid, measure,
equal arc lengths, or ordering of the three selected owners is assumed.
-/

namespace DiskCovering.Geometry.Radial.BoundaryArcCapacity
open DiskCovering.Geometry.Basic (length length_nonneg)

open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryDirectionCap
noncomputable section

/-- The open portions of the actual circular arcs have no common point. -/
def CircleInteriorsDisjoint (lo hi lo' hi' : ℝ) : Prop :=
  ∀ u, u ∈ Set.Ioo lo hi → ∀ v, v ∈ Set.Ioo lo' hi' →
    unitPoint u ≠ unitPoint v

/-- Three positive intervals inside one interval have total length at most
its length when their interiors are pairwise disjoint. -/
theorem three_interval_lengths_le {L H l0 h0 l1 h1 l2 h2 : ℝ}
    (hc0 : L ≤ l0 ∧ l0 ≤ h0 ∧ h0 ≤ H)
    (hc1 : L ≤ l1 ∧ l1 ≤ h1 ∧ h1 ≤ H)
    (hc2 : L ≤ l2 ∧ l2 ≤ h2 ∧ h2 ≤ H)
    (h01 : h0 ≤ l1 ∨ h1 ≤ l0)
    (h02 : h0 ≤ l2 ∨ h2 ≤ l0)
    (h12 : h1 ≤ l2 ∨ h2 ≤ l1) :
    (h0-l0)+(h1-l1)+(h2-l2) ≤ H-L := by
  rcases hc0 with ⟨h0L, h0ord, h0H⟩
  rcases hc1 with ⟨h1L, h1ord, h1H⟩
  rcases hc2 with ⟨h2L, h2ord, h2H⟩
  rcases h01 with h01 | h01 <;>
    rcases h02 with h02 | h02 <;>
    rcases h12 with h12 | h12 <;> linarith

private theorem unitPoint_eq_of_polar_eq {p : Point} {R phi psi : ℝ}
    (hR : R ≠ 0) (hp : p = polarPoint R phi)
    (hq : p = polarPoint R psi) : unitPoint phi = unitPoint psi := by
  have h := hp.symm.trans hq
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change R * Real.cos phi = R * Real.cos psi at hx
  change R * Real.sin phi = R * Real.sin psi at hy
  have hx' := mul_left_cancel₀ hR hx
  have hy' := mul_left_cancel₀ hR hy
  apply Prod.ext
  · simpa [unitPoint, polarPoint] using hx'
  · simpa [unitPoint, polarPoint] using hy'

private theorem unitPoint_add_eq {phi psi : ℝ}
    (heq : unitPoint phi = unitPoint psi) (x : ℝ) :
    unitPoint (x+phi) = unitPoint (x+psi) := by
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [unitPoint, polarPoint, one_mul] at hx hy
  apply Prod.ext <;>
    simp [unitPoint, polarPoint, Real.cos_add, Real.sin_add, hx, hy]

/-- Both endpoints of a genuine short arc lie in one sharp common-point
cap, in the same angular lift. The length bound is the physical boundary
cell bound; it prevents accidentally choosing the complementary arc. -/
theorem endpoint_cap_same_lift {p : Point} {lo hi r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hord : lo ≤ hi) (hshort : hi-lo ≤ Real.pi/3)
    (hlo : sqDist p (unitPoint lo) ≤ 4*r^2)
    (hhi : sqDist p (unitPoint hi) ≤ 4*r^2) :
    -Real.arcsin (2*r) ≤ lo-angleLift p lo ∧
    hi-angleLift p lo ≤ Real.arcsin (2*r) := by
  have hp := angleLift_represents (projection_pos_of_close hr0 hrhalf hlo)
  have hlow := angleLift_cap hr0 hrhalf hlo
  have hmem := angleLift_mem p lo
  have heta : angleLift p lo-hi ∈ Set.Icc (-Real.pi) Real.pi := by
    constructor <;> linarith [hmem.1, hmem.2, Real.pi_pos]
  have hcos : Real.cos (angleLift p lo-hi) = Real.cos (hi-angleLift p lo) := by
    rw [show angleLift p lo-hi = -(hi-angleLift p lo) by ring, Real.cos_neg]
  have hhigh := angle_abs_le_arcsin_two_mul hp rfl hcos
    (length_nonneg p) hr0 hrhalf heta hhi
  have hlo' := (abs_le.mp hlow).2
  have hhi' := (abs_le.mp hhigh).1
  constructor <;> linarith

/-- If both endpoints belong to one common-point cap and the chosen
oriented arc is shorter than that cap's complementary arc, the entire
chosen span is at most the cap width. This is the numerical source of the
nine-boundary nonlocal-neighbor exclusion; no circular order is guessed. -/
theorem span_le_cap_of_lt_complement {p : Point} {lo hi r : ℝ}
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hord : lo ≤ hi)
    (hshort : hi-lo < 2*Real.pi-2*Real.arcsin (2*r))
    (hlo : sqDist p (unitPoint lo) ≤ 4*r^2)
    (hhi : sqDist p (unitPoint hi) ≤ 4*r^2) :
    hi-lo ≤ 2*Real.arcsin (2*r) := by
  let phi := angleLift p lo
  let b := Real.arcsin (2*r)
  let eta := hi-phi
  have hp : p = polarPoint (length p) phi :=
    angleLift_represents (projection_pos_of_close hr0 hrhalf hlo)
  have hbase : |phi-lo| ≤ b := angleLift_cap hr0 hrhalf hlo
  have hbase' := abs_le.mp hbase
  have hb0 : 0 ≤ b := (abs_nonneg (phi-lo)).trans hbase
  have hbpi : b ≤ Real.pi/2 := (Real.arcsin_mem_Icc (2*r)).2
  have hetaLow : -Real.pi ≤ eta := by
    dsimp [eta]
    linarith [hbase'.2, Real.pi_pos]
  have hetaHigh : eta < 2*Real.pi-b := by
    dsimp [eta]
    change hi-lo < 2*Real.pi-2*b at hshort
    linarith [hbase'.1]
  have hsmall : eta ≤ b := by
    by_cases hepi : eta ≤ Real.pi
    · have hc := angle_abs_le_arcsin_two_mul hp rfl (by rfl)
        (length_nonneg p) hr0 hrhalf ⟨hetaLow, hepi⟩ hhi
      exact (abs_le.mp hc).2
    · have hprincipal : eta-2*Real.pi ∈ Set.Icc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos]
      have hcos : Real.cos (eta-2*Real.pi) = Real.cos (hi-phi) := by
        dsimp [eta]
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
        ring
      have hc := angle_abs_le_arcsin_two_mul hp rfl hcos
        (length_nonneg p) hr0 hrhalf hprincipal hhi
      have hclow := (abs_le.mp hc).1
      change -b ≤ eta-2*Real.pi at hclow
      linarith
  dsimp [eta] at hsmall
  change hi-lo ≤ 2*b
  linarith [hbase'.2]

/-- The three-cap estimate is derived from actual endpoint distances and
actual circular interior disjointness. It is not a scalar budget premise. -/
theorem three_arc_half_lengths_le {p : Point} {r : ℝ}
    (lo hi : Fin 3 → ℝ)
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hord : ∀ i, lo i < hi i)
    (hshort : ∀ i, hi i-lo i ≤ Real.pi/3)
    (hlo : ∀ i, sqDist p (unitPoint (lo i)) ≤ 4*r^2)
    (hhi : ∀ i, sqDist p (unitPoint (hi i)) ≤ 4*r^2)
    (hdisjoint : ∀ i j, i ≠ j →
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    ((hi 0-lo 0)+(hi 1-lo 1)+(hi 2-lo 2))/2 ≤ Real.arcsin (2*r) := by
  let phi : Fin 3 → ℝ := fun i => angleLift p (lo i)
  let l : Fin 3 → ℝ := fun i => lo i-phi i
  let h : Fin 3 → ℝ := fun i => hi i-phi i
  have hR : 0 < length p :=
    length_pos_of_projection (projection_pos_of_close hr0 hrhalf (hlo 0))
  have hrep (i : Fin 3) : p = polarPoint (length p) (phi i) :=
    angleLift_represents (projection_pos_of_close hr0 hrhalf (hlo i))
  have hcap (i : Fin 3) :
      -Real.arcsin (2*r) ≤ l i ∧ l i ≤ h i ∧ h i ≤ Real.arcsin (2*r) := by
    obtain ⟨hL, hH⟩ := endpoint_cap_same_lift hr0 hrhalf (hord i).le
      (hshort i) (hlo i) (hhi i)
    exact ⟨hL, by dsimp [l, h]; linarith [hord i], hH⟩
  have horder (i j : Fin 3) (hij : i ≠ j) : h i ≤ l j ∨ h j ≤ l i := by
    apply FiniteComplex.FiniteIntervalPacking.interval_order_of_disjoint
      (by dsimp [l, h]; linarith [hord i])
      (by dsimp [l, h]; linarith [hord j])
    intro x hxi hxj
    have heq := unitPoint_eq_of_polar_eq (ne_of_gt hR) (hrep i) (hrep j)
    have hpEq := unitPoint_add_eq heq x
    apply hdisjoint i j hij (x+phi i) ?_ (x+phi j) ?_ hpEq
    · rcases hxi with ⟨hL, hH⟩
      constructor <;> dsimp [l, h] at hL hH <;> linarith
    · rcases hxj with ⟨hL, hH⟩
      constructor <;> dsimp [l, h] at hL hH <;> linarith
  have hpacked := three_interval_lengths_le (hcap 0) (hcap 1) (hcap 2)
    (horder 0 1 (by decide)) (horder 0 2 (by decide)) (horder 1 2 (by decide))
  dsimp [l, h] at hpacked
  linarith

/-- One actual disk for each selected arc and a common point in all three
disks discharge all six endpoint distance inputs of the cap estimate. -/
theorem three_disk_cluster_half_lengths_le {p : Point} {r : ℝ}
    (centers : Fin 3 → Point) (lo hi : Fin 3 → ℝ)
    (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hord : ∀ i, lo i < hi i)
    (hshort : ∀ i, hi i-lo i ≤ Real.pi/3)
    (hp : ∀ i, sqDist p (centers i) ≤ r^2)
    (hlo : ∀ i, sqDist (unitPoint (lo i)) (centers i) ≤ r^2)
    (hhi : ∀ i, sqDist (unitPoint (hi i)) (centers i) ≤ r^2)
    (hdisjoint : ∀ i j, i ≠ j →
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    ((hi 0-lo 0)+(hi 1-lo 1)+(hi 2-lo 2))/2 ≤ Real.arcsin (2*r) := by
  exact three_arc_half_lengths_le lo hi hr0 hrhalf hord hshort
    (fun i => Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (hp i) (hlo i))
    (fun i => Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (hp i) (hhi i)) hdisjoint

end
end DiskCovering.Geometry.Radial.BoundaryArcCapacity
