module

public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.UnitDiskVoronoi
def totalPrice {α : Type*} : List (α × ℚ) → ℚ
  | [] => 0
  | (_,p) :: xs => p + totalPrice xs

noncomputable section

/-- Each list belongs to a single original witness. Prices of individual
rods may be negative, including at a boundary switch. -/
def rodPrice {n : ℕ} (z : Fin n → Point) (w : Point) :
    List (Fin n × ℚ) → ℝ
  | [] => 0
  | (i,p) :: xs => (p:ℝ)*sqDist w (z i) + rodPrice z w xs

theorem rodPrice_eq {n : ℕ} (z : Fin n → Point) (w : Point) (v : ℝ)
    (xs : List (Fin n × ℚ)) (heq : ∀ i p, (i,p) ∈ xs → sqDist w (z i) = v) :
    rodPrice z w xs = (totalPrice xs : ℝ)*v := by
  induction xs with
  | nil => simp [rodPrice,totalPrice]
  | cons h xs ih =>
    rcases h with ⟨i,p⟩
    rw [rodPrice,totalPrice,heq i p (by simp),
      ih (fun j q hj => heq j q (List.mem_cons_of_mem _ hj))]
    push_cast
    ring

theorem actual_face_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) (xs : List (Fin D.m × ℚ))
    (hs : ∀ i p, (i,p) ∈ xs → i ∈ f.val) (hp : 0 ≤ totalPrice xs) :
    rodPrice D.center (D.witness f) xs ≤ (totalPrice xs : ℝ)*D.rho^2 := by
  let j := f.labels 0
  have hj : j ∈ f.val := f.labels_mem 0
  rw [rodPrice_eq _ _ (sqDist (D.witness f) (D.center j)) _
    (fun i p hi => D.witness_equal_distance f (hs i p hi) hj)]
  exact mul_le_mul_of_nonneg_left (D.witness_rods f hj) (by exact_mod_cast hp)

theorem actual_nearest_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {i : Fin D.m} (hi : i ∈ f.val) (j : Fin D.m) {w : ℝ} (hw : 0 ≤ w) :
    w*(sqDist (D.witness f) (D.center i) - sqDist (D.witness f) (D.center j)) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr (D.witness_empty_circle f hi j))

theorem actual_switch_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.B) {p q : ℝ} (hpq : 0 ≤ p+q) :
    p*sqDist (D.boundary.switch i) (D.center (D.boundary.owner i)) +
    q*sqDist (D.boundary.switch i) (D.center (D.boundary.owner (D.boundary.next i))) ≤
    (p+q)*D.rho^2 := by
  obtain ⟨hl,hr⟩ := D.boundary.switch_cells i
  have he := le_antisymm (hl.2 (D.boundary.owner (D.boundary.next i)))
    (hr.2 (D.boundary.owner i))
  rw [← he, ← add_mul]
  exact mul_le_mul_of_nonneg_left (cell_distance_le D.covering hl) hpq

/-- A row and its geometric upper budget must concern the same vector.
This permits sparse certificates with signed diagonal prices. -/
theorem schur_refutes {n : ℕ} (ts : Terms n) (z : Fin n → Point)
    {objective limit cost : ℝ} (hpos : check ts = true)
    (hbudget : eval z ts + objective ≤ cost)
    (hlower : limit ≤ objective) (hmargin : cost < limit) : False := by
  have h := check_sound ts hpos z
  linarith

end
end DiskCovering.N24.Lower.Exact.Kernels
