module

public import DiskCovering.N19.Lower.Energy.Scalar.RawSupport
public import DiskCovering.Energy.SupportCapacity.PolygonRayCover

@[expose] public section

/-!
Joint capacity for RawCircle, before filling or owner-block continuity.
One used owner receives one disk: a singleton uses its original face
witness and radius r; a repeated owner uses its actual boundary center and
radius 2r.  The positive winding meets every ray, so a repeated owner's
directional footprint is charged only once, regardless of edge multiplicity.
Unused owners receive radius zero and contribute zero capacity.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.JointCapacity
open Root (radius radius_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (length)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.RawSupport DiskCovering.Energy.SupportCapacity.AngleIncrement DiskCovering.Geometry.Basic.AngleIncrement
open scoped BigOperators
noncomputable section

theorem multiplicity_pos {ρ : ℝ} (raw : RawCircle ρ) {i : Fin raw.B}
    (j : Fin raw.k) (hj : raw.supportOwner j = i) : 0 < raw.supportMultiplicity i := by
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

theorem owner_exists {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B)
    (h : raw.supportMultiplicity i ≠ 0) : ∃ j, raw.supportOwner j = i := by
  have hc : 0 < (Finset.univ.filter fun j : Fin raw.k => raw.supportOwner j = i).card :=
    Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

def chosen {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : Fin raw.k :=
  if h : ∃ j, raw.supportOwner j = i then Classical.choose h
  else ⟨0, by have := raw.cycle_min; omega⟩

theorem chosen_owner {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B)
    (h : raw.supportMultiplicity i ≠ 0) : raw.supportOwner (chosen raw i) = i := by
  have he := owner_exists raw i h
  simp only [chosen, dite_eq_left he]
  exact Classical.choose_spec he

theorem singleton_edge {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B)
    (h : raw.supportMultiplicity i = 1) (j : Fin raw.k) (hj : raw.supportOwner j = i) :
    j = chosen raw i := by
  have hc : (Finset.univ.filter fun t : Fin raw.k => raw.supportOwner t = i).card ≤ 1 :=
    h.le
  exact Finset.card_le_one.mp hc j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) (chosen raw i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, chosen_owner raw i (by omega)⟩)

def diskCenter {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : Point :=
  if raw.supportMultiplicity i = 1 then witness raw (chosen raw i)
  else raw.boundarySite i

def diskRadius {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : ℝ :=
  if raw.supportMultiplicity i = 0 then 0
  else if raw.supportMultiplicity i = 1 then radius else 2 * radius

def capacity {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) : ℝ :=
  if raw.supportMultiplicity i = 0 then 0
  else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i)

theorem diskRadius_nonneg {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    0 ≤ diskRadius raw i := by
  have hr := radius_pos
  unfold diskRadius
  split_ifs <;> positivity

theorem disk_far {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    diskRadius raw i < length (diskCenter raw i) := by
  by_cases h0 : raw.supportMultiplicity i = 0
  · simp only [diskRadius, diskCenter, h0, ite_eq_left, Nat.zero_ne_one, ite_false]
    have h := boundary_far raw i
    linarith [radius_pos]
  · by_cases h1 : raw.supportMultiplicity i = 1
    · simpa only [diskRadius, diskCenter, ite_eq_right h0, ite_eq_left h1] using
        witness_far raw (chosen raw i)
    · simpa only [diskRadius, diskCenter, ite_eq_right h0, ite_eq_right h1] using boundary_far raw i

theorem disk_rods {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    sqDist (raw.cycleNode j) (diskCenter raw (raw.supportOwner j)) ≤
        (diskRadius raw (raw.supportOwner j)) ^ 2 ∧
      sqDist (raw.cycleNode (raw.next j)) (diskCenter raw (raw.supportOwner j)) ≤
        (diskRadius raw (raw.supportOwner j)) ^ 2 := by
  have h0 : raw.supportMultiplicity (raw.supportOwner j) ≠ 0 :=
    ne_of_gt (multiplicity_pos raw j rfl)
  by_cases h1 : raw.supportMultiplicity (raw.supportOwner j) = 1
  · have hj := singleton_edge raw (raw.supportOwner j) h1 j rfl
    simp only [diskRadius, diskCenter, ite_eq_right h0, ite_eq_left h1]
    rw [← hj]
    have h := witness_rods raw j
    exact ⟨by simpa only [sqDist_swap] using h.2.1,
      by simpa only [sqDist_swap] using h.2.2⟩
  · simpa only [diskRadius, diskCenter, ite_eq_right h0, ite_eq_right h1] using
      endpoint_owner_rods raw j

theorem width_le_capacity {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.B) :
    DiskCovering.Geometry.CentralPatch.DiskRayCone.width (diskCenter raw i) (diskRadius raw i) ≤ capacity raw i := by
  by_cases h0 : raw.supportMultiplicity i = 0
  · simp [diskRadius, diskCenter, capacity, h0, DiskCovering.Geometry.CentralPatch.DiskRayCone.width, DiskCovering.Geometry.CentralPatch.DiskRayCone.aperture]
  · have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw i)).1
    by_cases h1 : raw.supportMultiplicity i = 1
    · have hlow := witness_length_lower raw (chosen raw i)
      rw [chosen_owner raw i h0] at hlow
      have hratio := DiskCovering.N19.Lower.Geometry.SupportCapacityWitness.ratio_le radius_pos
        (show 1 < T (raw.arc i) by linarith) hlow
      simp only [diskRadius, diskCenter, capacity, ite_eq_right h0, ite_eq_left h1]
      exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le
    · have hlen : 0 < length (raw.boundarySite i) := by
        have h := boundary_far raw i
        linarith [radius_pos]
      have hTpos : 0 < T (raw.arc i) := by linarith
      have hlow := boundary_length_lower raw i
      have hratio : (2 * radius) / length (raw.boundarySite i) ≤ 2 / T (raw.arc i) := by
        apply (div_le_div_iff₀ hlen hTpos).mpr
        nlinarith
      simp only [diskRadius, diskCenter, capacity, ite_eq_right h0, ite_eq_right h1]
      exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le

/-- This modulo operation is the proved periodic extension of the actual
cycle, not a decoder for certificate indices.  On the source Fin indices it
is the identity, and its successor is exactly raw.next. -/
def index {ρ : ℝ} (raw : RawCircle ρ) (i : ℕ) : Fin raw.k :=
  ⟨i % raw.k, Nat.mod_lt _ (by have := raw.cycle_min; omega)⟩

theorem index_val {ρ : ℝ} (raw : RawCircle ρ) (i : Fin raw.k) : index raw i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem index_succ {ρ : ℝ} (raw : RawCircle ρ) (i : ℕ) :
    index raw (i + 1) = raw.next (index raw i) := by
  apply Fin.ext
  change (i + 1) % raw.k = (i % raw.k + 1) % raw.k
  simp only [Nat.add_mod, Nat.mod_mod]

theorem joint_capacity {ρ : ℝ} (raw : RawCircle ρ) :
    1 ≤ ∑ i : Fin raw.B,
      if raw.supportMultiplicity i = 0 then 0
      else if raw.supportMultiplicity i = 1 then F (raw.arc i) else G (raw.arc i) := by
  let p : ℕ → Point := fun i => raw.cycleNode (index raw i)
  let owner : ℕ → Fin raw.B := fun i => raw.supportOwner (index raw i)
  have hsum : (∑ i ∈ Finset.range raw.k, signedIncrement (p i) (p (i + 1))) =
      2 * Real.pi * (raw.winding : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [p, index_succ, index_val]
    exact raw.cycle_turn
  have hwN : 1 ≤ raw.winding := raw.winding_pos
  have hwR : (1 : ℝ) ≤ raw.winding := by exact_mod_cast hwN
  have hturn : 2 * Real.pi ≤ ∑ i ∈ Finset.range raw.k,
      signedIncrement (p i) (p (i + 1)) := by
    rw [hsum]
    nlinarith [Real.pi_pos]
  have h := DiskCovering.Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths p owner (diskCenter raw) (diskRadius raw)
    raw.k (by have := raw.cycle_min; omega)
    (fun i _ => cycleNode_pos raw (index raw i)) hturn
    (fun i _ => by simpa only [p, index_succ] using increment_lt_pi raw (index raw i))
    (diskRadius_nonneg raw) (disk_far raw)
    (fun i _ => (disk_rods raw (index raw i)).1)
    (fun i _ => by simpa only [p, owner, index_succ] using
      (disk_rods raw (index raw i)).2)
  exact h.trans (Finset.sum_le_sum (fun i _ => width_le_capacity raw i))

end
end DiskCovering.N19.Lower.Energy.Scalar.JointCapacity
