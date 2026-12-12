module

public import DiskCovering.N21.Lower.Residual.B14K7Data
public import DiskCovering.N21.Lower.Residual.B14CommonChecks

@[expose] public section

/-! Transport of the original seven-ring networks. Integer responses are
read through their array identity and the shared rational response theorem;
the actual role and rod checks are supplied only at final assembly. -/
namespace DiskCovering.N21.Lower.Residual.B14K7Network
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B14K7Data B14RoleChecks.B14K7Data

/-- The numerator sum uses both orientations of every non-loop edge.
Only array reads are reduced; the encoded role table remains opaque. -/
theorem response_eq (j : Fin 19800) (k : Fin 91) :
    response j k = DiskCovering.N21.Lower.Residual.Network.edgeMatrix (mappedPairs j) (roleResponse (responseIndex j))
      (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1 (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2 := by
  have hread {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
      (Array.ofFn f).getD i.val 0 = f i := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, i.isLt,
      dite_eq_left, Option.getD_some]
  change ((Array.ofFn (responseNumerator j)).getD k.val 0 : ℚ) /
    10000000000000000 = _
  rw [hread]
  symm
  exact congrFun (congrFun
    (DiskCovering.N21.Lower.Residual.IntegerResponse.edgeMatrix_nat_div (mappedPairs j)
      (fun l => (roleResponses.getD (responseIndex j).val #[]).getD l.val 0)
      10000000000000000) (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1) (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2

theorem response_network (j : Fin 19800) :
    DiskCovering.N21.Lower.Residual.Network.edgeMatrix DiskCovering.N21.Lower.Residual.B14Common.pairs (response j) =
      DiskCovering.N21.Lower.Residual.Network.edgeMatrix (mappedPairs j) (roleResponse (responseIndex j)) := by
  have hr : response j = fun k => DiskCovering.N21.Lower.Residual.Network.edgeMatrix (mappedPairs j)
      (roleResponse (responseIndex j)) (DiskCovering.N21.Lower.Residual.B14Common.pairs k).1 (DiskCovering.N21.Lower.Residual.B14Common.pairs k).2 :=
    funext (response_eq j)
  rw [hr]
  exact DiskCovering.N21.Lower.Residual.Network.reconstruct_of_pairs DiskCovering.N21.Lower.Residual.B14Common.pairs DiskCovering.N21.Lower.Residual.B14Common.pairs_ordered
    DiskCovering.N21.Lower.Residual.B14Common.pairs_complete _ (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_symmetric _ _) (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_diagonal _ _)

theorem physical_anchor (j : Fin 19800) (i : Fin 14) :
    physicalVertex j ⟨i.val,by omega⟩ = anchor (sourceAnchorIndex j i) := by
  simp only [physicalVertex, dite_eq_left i.isLt, anchor]

/-- Numerator identity transports the entire normalized weight vector
without simplifying any of the actual source tables. -/
theorem weights_eq_of_numerators (j : Fin 19800)
    (h : roleNumerator (responseIndex j) = numerator j) :
    roleWeights (responseIndex j) = weights j := by
  exact congrArg (fun w : Fin 50 → ℕ =>
    fun k => (w k : ℚ) / ∑ l : Fin 50, (w l : ℚ)) h

/-- One physical map transports the checked role energy. It can identify
owners and anchors; no injectivity or position hypothesis is needed. -/
theorem energy_le_of_checks (j : Fin 19800)
    (hcheck : DiskCovering.N21.Lower.Residual.Network.check (roleCertificate (responseIndex j)) = true)
    (hbindings : ∀ k : Fin 50,
      (physicalVertex j (roleRods (responseIndex j) k).1,
       physicalVertex j (roleRods (responseIndex j) k).2) = rods j k)
    (z : Fin 47 → Point) (t : ℝ)
    (hrods : ∀ k, sqDist (z (rods j k).1) (z (rods j k).2) ≤ t) :
    weightedEnergy DiskCovering.N21.Lower.Residual.B14Common.pairs (fun k => (response j k : ℝ))
      (fun i => z (anchor i)) ≤ t := by
  have hr : ∀ k, sqDist
      (z (physicalVertex j ((roleCertificate (responseIndex j)).edges k).1))
      (z (physicalVertex j ((roleCertificate (responseIndex j)).edges k).2)) ≤ t := by
    intro k
    change sqDist (z (physicalVertex j (roleRods (responseIndex j) k).1))
      (z (physicalVertex j (roleRods (responseIndex j) k).2)) ≤ t
    have he := hbindings k
    rw [show physicalVertex j (roleRods (responseIndex j) k).1 = (rods j k).1 from congrArg Prod.fst he,
      show physicalVertex j (roleRods (responseIndex j) k).2 = (rods j k).2 from congrArg Prod.snd he]
    exact hrods k
  have hu := DiskCovering.N21.Lower.Residual.Network.sound_mapped_pairs (roleCertificate (responseIndex j))
    hcheck rolePairs (roleResponse (responseIndex j)) rfl
    (physicalVertex j) z t hr
  have hm : weightedEnergy (fun k =>
      (physicalVertex j (rolePairs k).1,physicalVertex j (rolePairs k).2))
      (fun k => (roleResponse (responseIndex j) k : ℝ)) z =
      weightedEnergy (mappedPairs j) (fun k => (roleResponse (responseIndex j) k : ℝ))
        (fun i => z (anchor i)) := by
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    simp only [rolePairs, mappedPairs, physical_anchor]
  rw [hm] at hu
  rw [DiskCovering.N21.Lower.Residual.Network.weightedEnergy_eq_of_edgeMatrix_eq _ _ _ _ (response_network j)]
  exact hu
end DiskCovering.N21.Lower.Residual.B14K7Network
