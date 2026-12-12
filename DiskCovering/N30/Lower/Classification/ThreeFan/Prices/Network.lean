module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Rods
public import DiskCovering.N30.Lower.Classification.TwoFan.RadialEnergy

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open Energy.Graph (edgeNetwork weightedEnergy)

open DiskCovering.Energy Energy.Graph DiskCovering.Exact Exact.Certificate Exact.Interval
open scoped BigOperators

def pairEdge (pairs : Fin 36 → Fin 9 × Fin 9) (e : Fin 36) : Fin 34 × Fin 34 :=
  (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode (pairs e).1, DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode (pairs e).2)

def net {m : ℕ} (ed : Fin m → Fin 34 × Fin 34) (w : Fin m → ℕ) :
    Energy.Graph.RoundedSchur.Matrix 34 := fun i j =>
  ∑ e, if (ed e).1 ≠ (ed e).2 then
    (if (ed e).1 = i ∧ (ed e).2 = j then w e else 0) +
    (if (ed e).1 = j ∧ (ed e).2 = i then w e else 0) else 0

theorem net_eq {m : ℕ} (ed : Fin m → Fin 34 × Fin 34) (w : Fin m → ℕ) :
    Energy.Graph.RoundedSchur.realMatrix (net ed w) = edgeNetwork ed (fun e => (w e : ℝ)) := by
  funext i j
  unfold Energy.Graph.RoundedSchur.realMatrix net edgeNetwork
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_add, Nat.cast_zero]

structure Row where
  weight : Fin 57 → ℕ
  response : Fin 36 → ℕ

def pivots := (List.range 25).map (fun i => 9+i)
def SchurValid (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row) : Prop :=
  Energy.Graph.RoundedSchur.WellFormed (net DiskCovering.N30.Lower.Classification.ThreeFan.rod r.weight) ∧
  Energy.Graph.RoundedSchur.runIndicesTable (n := 34) pivots
    (Energy.Graph.RoundedSchur.tableOfMatrix (net DiskCovering.N30.Lower.Classification.ThreeFan.rod r.weight)) =
    some (Energy.Graph.RoundedSchur.tableOfMatrix (net (pairEdge pairs) r.response))
instance (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row) : Decidable (SchurValid pairs r) := by
  unfold SchurValid
  infer_instance

theorem response_bound (pairs : Fin 36 → Fin 9 × Fin 9) (r : Row)
    (hc : SchurValid pairs r) (z : Fin 34 → Point) (T : ℝ)
    (hrod : ∀ e, sqDist (z (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).1) (z (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).2) ≤ T) :
    weightedEnergy (pairEdge pairs) (fun e => (r.response e : ℝ)) z ≤
      (∑ e, (r.weight e : ℝ)) * T := by
  have hs := (Energy.Graph.RoundedSchur.runIndicesTable_sound (n:=34) pivots _ _
    (by simpa only [Energy.Graph.RoundedSchur.tableView_ofMatrix] using hc.1) hc.2).2 z
  simp only [Energy.Graph.RoundedSchur.tableView_ofMatrix, net_eq, networkEnergy_edgeNetwork] at hs
  refine hs.trans ?_
  unfold weightedEnergy
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hrod e) (Nat.cast_nonneg _))

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
