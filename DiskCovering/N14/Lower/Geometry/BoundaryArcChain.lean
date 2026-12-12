module

public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-! A finite chain of genuine short boundary arcs in one disk has one
compatible polar-angle lift. The proof joins adjacent lifts by uniqueness;
it does not mistake a small chord for a small oriented circular arc. -/
namespace DiskCovering.N14.Lower.Geometry.BoundaryArcChain
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryArcCapacity DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

theorem adjacent_lifts_eq {p : Point} {lo hi r : ℝ}
    (hr0 : 0≤r) (hr : r<1/2) (hord : lo≤hi) (hshort : hi-lo≤Real.pi/3)
    (hlo : sqDist p (unitPoint lo)≤4*r^2)
    (hhi : sqDist p (unitPoint hi)≤4*r^2) :
    angleLift p lo=angleLift p hi := by
  have hp := projection_pos_of_close hr0 hr hlo
  have hR := length_pos_of_projection hp
  have hrep := angleLift_represents hp
  have hbase := abs_le.mp (angleLift_cap hr0 hr hlo)
  have hnext := endpoint_cap_same_lift hr0 hr hord hshort hlo hhi
  have hpi := (Real.arcsin_mem_Icc (2*r)).2
  apply angleLift_unique hR hrep
  constructor <;> linarith

theorem common_lift {p : Point} {r : ℝ} (q : ℕ→ℝ) (n : ℕ)
    (hr0 : 0≤r) (hr : r<1/2)
    (hstep : ∀i<n,0≤q (i+1)-q i ∧ q (i+1)-q i≤Real.pi/3)
    (hd : ∀i≤n,sqDist p (unitPoint (q i))≤4*r^2) :
    ∀i≤n,angleLift p (q 0)=angleLift p (q i) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
      exact (ih (by omega)).trans (adjacent_lifts_eq hr0 hr
        (by linarith [(hstep i (by omega)).1]) (hstep i (by omega)).2
        (hd i (by omega)) (hd (i+1) hi))

theorem span_le {p : Point} {r : ℝ} (q : ℕ→ℝ) (n : ℕ)
    (hr0 : 0≤r) (hr : r<1/2)
    (hstep : ∀i<n,0≤q (i+1)-q i ∧ q (i+1)-q i≤Real.pi/3)
    (hd : ∀i≤n,sqDist p (unitPoint (q i))≤4*r^2) :
    q n-q 0≤2*Real.arcsin (2*r) := by
  have hfirst := abs_le.mp (angleLift_cap hr0 hr (hd 0 (Nat.zero_le n)))
  have hlast := abs_le.mp (angleLift_cap hr0 hr (hd n le_rfl))
  rw [← common_lift q n hr0 hr hstep hd n le_rfl] at hlast
  linarith

end
end DiskCovering.N14.Lower.Geometry.BoundaryArcChain
