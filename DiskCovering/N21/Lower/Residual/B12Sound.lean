module

public import DiskCovering.N21.Lower.Residual.B12Shared

@[expose] public section

/-! One physical map acts on all 41 role vertices. Repeated anchor roles
are identified before the response is consumed; the energy identity adds
parallel chords and removes only zero-length loops. No new center, owner,
face witness or independent responsibility angle is introduced. -/
namespace DiskCovering.N21.Lower.Residual.B12Sound
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B12Data

theorem response_eq (j : Fin 38) (k : Fin 66) :
    response j k = mappedMatrix j (pairs k).1 (pairs k).2 := by
  simp only [response,responseTable,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    j.isLt,k.isLt,dite_eq_left,Option.getD_some]

theorem grouped_response (j : Fin 38) :
    DiskCovering.N21.Lower.Residual.Network.edgeMatrix pairs (response j) = mappedMatrix j := by
  have hr : response j = fun k => mappedMatrix j (pairs k).1 (pairs k).2 :=
    funext (response_eq j)
  rw [hr]
  exact DiskCovering.N21.Lower.Residual.Network.reconstruct_of_pairs pairs DiskCovering.N21.Lower.Residual.B12Shared.pairs_spec.1
    DiskCovering.N21.Lower.Residual.B12Shared.pairs_spec.2 (mappedMatrix j)
    (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_symmetric _ _) (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_diagonal _ _)

theorem physical_anchor (j : Fin 38) (i : Fin 16) :
    physicalVertex j ⟨i.val,by omega⟩ = anchor (sourceAnchorIndex j i) := by
  simp only [physicalVertex,i.isLt,dite_eq_left]

theorem role_energy_le (j : Fin 38) (z : Fin 37 → Point) (t : ℝ)
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ t) :
    weightedEnergy pairs (fun k => (response j k : ℝ)) (fun i => z (anchor i)) ≤ t := by
  have upper := DiskCovering.N21.Lower.Residual.Network.sound_mapped_pairs (roleCertificate (template j))
    (DiskCovering.N21.Lower.Residual.B12Shared.role_network_check (template j)) rolePairs (roleResponse (template j))
    rfl (physicalVertex j) z t hrods
  have hmapped :
      weightedEnergy (fun k =>
        (physicalVertex j (rolePairs k).1,physicalVertex j (rolePairs k).2))
        (fun k => (roleResponse (template j) k : ℝ)) z =
      weightedEnergy (mappedPairs j) (fun k => (roleResponse (template j) k : ℝ))
        (fun i => z (anchor i)) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    simp only [rolePairs,mappedPairs,physical_anchor]
  rw [hmapped] at upper
  have heq := DiskCovering.N21.Lower.Residual.Network.weightedEnergy_eq_of_edgeMatrix_eq (mappedPairs j)
    (roleResponse (template j)) pairs (response j) (grouped_response j).symm
    (fun i => z (anchor i))
  rw [heq] at upper
  exact upper

/-- The former physical-network Schur gate is replaced by five checked
role-network gates, a parametric grouping identity and the actual key's
complete angle matrix gate. The target and its original weight budget stay
unchanged. -/
theorem sound_distances (j : Fin 38) (hc : DiskCovering.N21.Lower.Residual.B12Data.check j = true)
    (x : Fin 12 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin 37 → Point) (t : ℝ)
    (hanchor : ∀ k,
      sqDist (z (anchor (pairs k).1)) (z (anchor (pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x (pairs k).2))
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ t) :
    ((angles j).target : ℝ) < t := by
  have hangle := DiskCovering.N21.Lower.Residual.AngleEnergy.check_of_parts (angles j) (DiskCovering.N21.Lower.Residual.B12Shared.shape_check_all j) hc
  have lower := DiskCovering.N21.Lower.Residual.AngleEnergy.sound (angles j) hangle x hx hs
  have upper := role_energy_le j z t hrods
  have identity : weightedEnergy pairs (fun k => (response j k : ℝ))
      (fun i => z (anchor i)) =
      weightedEnergy pairs (fun k => (response j k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point (angles j) x) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [hanchor k]
  rw [identity] at upper
  exact lower.trans_le upper

end DiskCovering.N21.Lower.Residual.B12Sound
