module

public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Geometry.Rod.ActualVoronoiRods

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14Exclusion
open Geometry.UnitDiskVoronoi (cell_distance_le)
open scoped BigOperators
open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi

/-- Signed prices within one original face may be combined because all its
incident centers are at the same squared distance from that face's witness. -/
theorem face_price_bound {ρ : ℝ} (C : Prepared25 ρ) {k : ℕ}
    (f : VoronoiFace C.center) (site : Fin (k+1) → Fin C.m)
    (hf : ∀ a, site a ∈ f.val) (price : Fin (k+1) → ℝ) (ht : 0 ≤ ∑ a, price a) :
    ∑ a, price a * sqDist f.witness (C.center (site a)) ≤ (∑ a, price a) * ρ^2 := by
  have hc := fun a => f.witness_mem C.general_position.no_three (site a) (hf a)
  have hsame (a : Fin (k+1)) :
      sqDist f.witness (C.center (site a)) = sqDist f.witness (C.center (site 0)) :=
    le_antisymm ((hc a).2 (site 0)) ((hc 0).2 (site a))
  calc
    _ = ∑ a, price a * sqDist f.witness (C.center (site 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hsame a]
    _ = (∑ a, price a) * sqDist f.witness (C.center (site 0)) := by rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ht
      exact (Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three (hf 0)

/-- Eliminate the shared face witness in physical coordinates. Individual
raw prices can have either sign. The denominator is the positive face total. -/
theorem face_pair_budget {ρ : ℝ} (C : Prepared25 ρ) (f : VoronoiFace C.center)
    (site : Fin 3 → Fin C.m) (hf : ∀ i, site i ∈ f.val) (p : Fin 3 → ℝ)
    (ht : 0 < p 0 + p 1 + p 2) :
    (p 0 * p 1 * sqDist (C.center (site 0)) (C.center (site 1)) +
     p 1 * p 2 * sqDist (C.center (site 1)) (C.center (site 2)) +
     p 0 * p 2 * sqDist (C.center (site 0)) (C.center (site 2))) /
      (p 0 + p 1 + p 2) ≤ (p 0 + p 1 + p 2) * ρ ^ 2 := by
  let u := C.center (site 0)
  let v := C.center (site 1)
  let t := C.center (site 2)
  let w := f.witness
  have hsum : 0 ≤ ∑ a, p a := by
    simpa [Fin.sum_univ_succ, add_assoc] using ht.le
  have hp := face_price_bound C (k := 2) f site hf p hsum
  simp [Fin.sum_univ_succ] at hp
  change p 0 * sqDist w u + (p 1 * sqDist w v + p 2 * sqDist w t) ≤
    (p 0 + (p 1 + p 2)) * ρ ^ 2 at hp
  have hs := mul_le_mul_of_nonneg_left hp ht.le
  apply (div_le_iff₀ ht).2
  change p 0*p 1*sqDist u v + p 1*p 2*sqDist v t + p 0*p 2*sqDist u t ≤ _
  simp only [sqDist] at hs ⊢
  nlinarith only [hs,
    sq_nonneg (p 0*(u.1-w.1)+p 1*(v.1-w.1)+p 2*(t.1-w.1)),
    sq_nonneg (p 0*(u.2-w.2)+p 1*(v.2-w.2)+p 2*(t.2-w.2))]

/-- Both rods at a true boundary switch have one common squared length. -/
theorem switch_price_bound {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.boundary.count)
    (a b : ℝ) (ht : 0 ≤ a+b) :
    a * sqDist (C.boundary.switch i) (C.center (C.boundary.owner i)) +
    b * sqDist (C.boundary.switch i) (C.center (C.boundary.owner (C.boundary.next i))) ≤
    (a+b) * ρ^2 := by
  obtain ⟨hi,hj⟩ := C.boundary.switch_cells i
  have he := le_antisymm (hj.2 (C.boundary.owner i)) (hi.2 (C.boundary.owner (C.boundary.next i)))
  rw [he, ← add_mul]
  exact mul_le_mul_of_nonneg_left (cell_distance_le C.cover hi) ht

end DiskCovering.N25.Lower.Classification.B14Exclusion
