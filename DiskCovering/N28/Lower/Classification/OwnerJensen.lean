module

public import DiskCovering.N28.Lower.Classification.OwnerPositive
public import DiskCovering.N28.Lower.Classification.OwnerConvexity
public import DiskCovering.N28.Lower.Classification.FaceBudget
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerJensen
open Geometry.Basic (cross length length_le_of_sq_le length_nonneg)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryCenterWinding Energy.SupportCapacity DiskCovering.N28.Lower.Classification.OwnerConvexity
noncomputable section

def edgeTurn {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c) (i : Fin C.count) :=
  Geometry.Basic.SignedAngle.turn (c (C.owner i)) (c (C.owner (C.next i)))

def footprint {n : ℕ} {c : Fin n → Point} (r : ℝ) (C : BoundaryCycle c) (i : Fin C.count) :=
  Energy.SupportCapacity.UnitCircleFootprint.share r (c (C.owner i))

theorem owner_bounds {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (hhalf : r < 1/2) (i : Fin C.count) :
    0 < length (c (C.owner i)) ∧ |length (c (C.owner i))-1| ≤ r := by
  have hf := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary i)
  have hlen : length (c (C.owner i)) ≤ 1 := length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner i), sq_nonneg r])
  exact ⟨by linarith [hhalf], abs_le.mpr ⟨by linarith, by linarith [hr]⟩⟩

theorem domain {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (hhalf : r < 1/2) (i : Fin C.count) : footprint r C i ∈ physicalDomain r :=
  Energy.SupportCapacity.UnitCircleFootprint.physical hr.le (by linarith [hhalf])
    (owner_bounds C hn hr hhalf i).1 (owner_bounds C hn hr hhalf i).2

theorem edge_le_mean {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (hhalf : r < 1/2) (i : Fin C.count) :
    edgeTurn C i ≤ (footprint r C i + footprint r C (C.next i))/2 := by
  have ends := C.switch_cells i
  have hA := Energy.SupportCapacity.UnitCircleFootprint.covered_turn hr.le (by linarith [hhalf])
    (owner_bounds C hn hr hhalf i).1 (owner_bounds C hn hr hhalf i).2 (C.switch_unit i)
    (cell_distance_le hn.covering ends.1)
  have hB := Energy.SupportCapacity.UnitCircleFootprint.covered_turn hr.le (by linarith [hhalf])
    (owner_bounds C hn hr hhalf (C.next i)).1 (owner_bounds C hn hr hhalf (C.next i)).2 (C.switch_unit i)
    (cell_distance_le hn.covering ends.2)
  have hB' : |Geometry.Basic.SignedAngle.turn (C.switch i) (c (C.owner (C.next i)))| ≤
      footprint r C (C.next i)/2 := by
    rw [Geometry.Basic.SignedAngle.abs_turn, Geometry.Basic.VectorAngle.angle_symm, ← Geometry.Basic.SignedAngle.abs_turn]
    exact hB
  rw [edgeTurn, center_edge_turn C hn hhalf]
  change _ ≤ (Energy.SupportCapacity.UnitCircleFootprint.share r (c (C.owner i)) + footprint r C (C.next i))/2
  linarith [le_abs_self (Geometry.Basic.SignedAngle.turn (c (C.owner i)) (C.switch i)),
    le_abs_self (Geometry.Basic.SignedAngle.turn (C.switch i) (c (C.owner (C.next i))))]

theorem edge_domain {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (hhalf : r < 1/2) (i : Fin C.count) :
    edgeTurn C i ∈ physicalDomain r := by
  refine ⟨(DiskCovering.N28.Lower.Classification.OwnerPositive.turn_pos C hn hhalf i).le,?_⟩
  linarith [edge_le_mean C hn hr hhalf i,(domain C hn hr hhalf i).2,
    (domain C hn hr hhalf (C.next i)).2]

theorem edge_lower {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4) (i : Fin C.count) :
    r^2 * areaTerm r (edgeTurn C i) ≤ cross (c (C.owner i)) (c (C.owner (C.next i))) := by
  have hhalf : r < 1/2 := by linarith
  let x := footprint r C i
  let y := footprint r C (C.next i)
  let z := edgeTurn C i
  have hx : x ∈ physicalDomain r := domain C hn hr hhalf i
  have hy : y ∈ physicalDomain r := domain C hn hr hhalf (C.next i)
  have hz : z ∈ physicalDomain r := edge_domain C hn hr hhalf i
  have hmid : (x+y)/2 ∈ physicalDomain r :=
    ⟨by linarith [hx.1,hy.1], by linarith [hx.2,hy.2]⟩
  have hmono := radial_monotone hr h17 hz hmid (edge_le_mean C hn hr hhalf i)
  have htwo := pow_le_pow_left₀ (radial_bounds hr h17 hz).1.le hmono 2
  have hprod := htwo.trans (midpoint_product hr h17 hsmall hx hy)
  have hlen (j) : r * radialT r (footprint r C j) ≤ length (c (C.owner j)) :=
    Energy.SupportCapacity.UnitCircleFootprint.radial_lower hr (by linarith [hhalf])
      (owner_bounds C hn hr hhalf j).1 (owner_bounds C hn hr hhalf j).2
  have hlenprod := mul_le_mul (hlen i) (hlen (C.next i))
    (mul_nonneg hr.le (radial_bounds hr h17 hy).1.le) (length_nonneg _)
  have hscaled : r^2 * radialT r z ^ 2 ≤ length (c (C.owner i))*length (c (C.owner (C.next i))) := by
    nlinarith only [mul_le_mul_of_nonneg_left hprod (sq_nonneg r), hlenprod]
  have hangle : 2*Real.pi*z = Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i))) := by
    dsimp [z,edgeTurn,Geometry.Basic.SignedAngle.turn]
    field_simp [Real.pi_ne_zero]
  have hs : 0 ≤ Real.sin (2*Real.pi*z) := by
    have ha := angle_bounds hr h17 hz
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [ha.1,ha.2.2]
  rw [Geometry.Basic.SignedAngle.cross_value,← hangle]
  change r^2*(radialT r z^2*Real.sin (2*Real.pi*z)) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hscaled hs]


/-- The regular-profile lower area and the actual face census are evaluated
at the same working radius for every actual oriented owner cycle. -/
theorem lower_le_owner {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4) :
    r^2*((C.count : ℝ)*areaTerm r (1/(C.count : ℝ))) ≤
      ∑ i, cross (c (C.owner i)) (c (C.owner (C.next i))) := by
  have hhalf : r < 1/2 := by linarith
  have hB : (0 : ℝ) < (C.count : ℝ) := by exact_mod_cast C.count_pos
  have hw : ∑ i, edgeTurn C i = 1 := boundary_centers_turn_one C hn hhalf
  have hsum : (∑ _i : Fin C.count, (1/(C.count : ℝ))) = 1 := by
    simp [nsmul_eq_mul,hB.ne',div_eq_mul_inv]
  have hj := (area_convex hr h17 hsmall).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin C.count => (1/(C.count : ℝ)))
    (fun _ _ => by positivity) hsum (fun i _ => edge_domain C hn hr hhalf i)
  simp only [smul_eq_mul,← Finset.mul_sum,hw,mul_one] at hj
  have hj' : (C.count : ℝ)*areaTerm r (1/(C.count : ℝ)) ≤
      ∑ i, areaTerm r (edgeTurn C i) := by
    calc
      _ ≤ (C.count : ℝ) * ((1/(C.count : ℝ))*∑ i, areaTerm r (edgeTurn C i)) :=
        mul_le_mul_of_nonneg_left hj hB.le
      _ = _ := by field_simp [hB.ne']
  have hedges := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_lower C hn hr h17 hsmall i)
  rw [← Finset.mul_sum] at hedges
  exact (mul_le_mul_of_nonneg_left hj' (sq_nonneg r)).trans hedges

theorem area_le_faces {n : ℕ} {c : Fin n → Point} {r : ℝ} (C : BoundaryCycle c)
    (hn : NormalizedCover c r) (hr : 0 < r) (h17 : 17*r^2 ≤ 1) (hsmall : r ≤ 1/4) :
    (C.count : ℝ)/2 * areaTerm r (1/(C.count : ℝ)) ≤
      ((voronoiFaces c).card : ℝ) * (3 * Real.sqrt 3 / 4) := by
  have h := (lower_le_owner C hn hr h17 hsmall).trans (DiskCovering.N28.Lower.Classification.FaceBudget.budget C hn (by linarith))
  have hc : r^2*((C.count:ℝ)*areaTerm r (1/(C.count:ℝ))) ≤
      r^2*(((voronoiFaces c).card:ℝ)*(3*Real.sqrt 3/2)) := by
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have h' := le_of_mul_le_mul_left hc (sq_pos_of_pos hr)
  linarith only [h']

end
end DiskCovering.N28.Lower.Classification.OwnerJensen
