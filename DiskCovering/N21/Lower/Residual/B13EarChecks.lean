module

public import DiskCovering.N21.Lower.Residual.B13EarData
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

/-! Uniform role-to-physical transport and bounded evaluation chunks.
The source network is checked once. Every old key still checks its complete
closed-domain quadratic and the one physical vertex map on every rod. -/
namespace DiskCovering.N21.Lower.Residual.B13EarExclusion
open Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N21.Lower.Residual.B13EarData
open DiskCovering.N21.Lower.Residual.B13SeparatorData (U pairs)

def keyCheck (j : Fin 1113) : Bool := decide
  ((sourceIndex j).val = sourceIndices.getD j.val 62 ∧ sourceTemplate (sourceIndex j) = assignment.getD j.val 0)

def bindingCheck (j : Fin 1113) : Bool := decide
  (∀ h : Fin 38,
    (roleMap j (roleRods (sourceIndex j) h).1,
      roleMap j (roleRods (sourceIndex j) h).2) = rods j h ∧
    roleWeights (sourceIndex j) h = weights j h)

def arithmeticCheck (j : Fin 1113) : Bool :=
  let nums := responseNumerators j
  let entries := DiskCovering.N21.Lower.Residual.B13Integer.matrixArray (fun p : Fin 78 => nums.getD p.val 0)
  DiskCovering.N21.Lower.Residual.QuadraticWitness.check (witness j) (Energy.Graph.IntervalMatrixPositive.matrixRead 0 entries)
    (angles j).target (angles j).margin

def actualCheck (j : Fin 1113) : Bool :=
  ((formatCheck && witnessFormatCheck) && keyCheck j) && (bindingCheck j && arithmeticCheck j)
def sourceCheck (s : Fin 62) : Bool := formatCheck && DiskCovering.N21.Lower.Residual.Network.check (roleCertificate s)
def sourceBucket (s : Fin 62) : Fin 1 := ⟨s.val / 64,by omega⟩
def sourceBlockCheck : Fin 1 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 62) sourceBucket sourceCheck
def actualBucket (j : Fin 1113) : Fin 9 := ⟨j.val / 124,by omega⟩
def actualBlockCheck : Fin 9 → Bool :=
  Exact.Certificate.FiniteBucketCheck.check (List.finRange 1113) actualBucket actualCheck

theorem binding_of_check (j : Fin 1113) (hc : actualCheck j = true) :
    ∀ h : Fin 38,
      (roleMap j (roleRods (sourceIndex j) h).1,
        roleMap j (roleRods (sourceIndex j) h).2) = rods j h ∧
      roleWeights (sourceIndex j) h = weights j h := by
  have hb : bindingCheck j = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).1
  unfold bindingCheck at hb
  rwa [decide_eq_true_eq] at hb

theorem arithmetic_of_check (j : Fin 1113) (hc : actualCheck j = true) :
    arithmeticCheck j = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2

set_option maxRecDepth 4096 in
theorem response_eq (j : Fin 1113) (p : Fin 78) :
    response j p = physicalMatrix j (pairs p).1 (pairs p).2 := by
  have hn : responseNums j p = responseNumerator j p := by
    exact DiskCovering.N21.Lower.Residual.B13Aggregate.anchorResponse_read (sourceAnchorIndex j) rolePairs
      (roleResponseNumerator (sourceIndex j)) p
  change (responseNums j p : ℚ) / 10000000000000000 = _
  rw [hn]
  symm
  exact congrFun (congrFun
    (DiskCovering.N21.Lower.Residual.IntegerResponse.edgeMatrix_nat_div (mappedPairs j)
      (roleResponseNumerator (sourceIndex j)) 10000000000000000) (pairs p).1) (pairs p).2

theorem response_reconstruct (j : Fin 1113) :
    DiskCovering.N21.Lower.Residual.Network.edgeMatrix pairs (response j) = physicalMatrix j := by
  have hr : response j = fun p => physicalMatrix j (pairs p).1 (pairs p).2 :=
    funext (response_eq j)
  rw [hr]
  exact DiskCovering.N21.Lower.Residual.Network.reconstruct_of_pairs pairs DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs_strict
    DiskCovering.N21.Lower.Residual.B13SeparatorData.pairs_complete (physicalMatrix j)
    (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_symmetric _ _) (DiskCovering.N21.Lower.Residual.Network.edgeMatrix_diagonal _ _)

theorem roleMap_anchor (j : Fin 1113) (i : Fin 14) :
    roleMap j ⟨i.val,by omega⟩ = anchor (sourceAnchorIndex j i) := by
  simp only [roleMap, dite_eq_left i.isLt, anchor]

theorem response_upper (j : Fin 1113)
    (hc : actualCheck j = true)
    (hn : DiskCovering.N21.Lower.Residual.Network.check (roleCertificate (sourceIndex j)) = true)
    (z : Fin 41 → Point) (t : ℝ)
    (hrods : ∀ h, sqDist (z (rods j h).1) (z (rods j h).2) ≤ t) :
    weightedEnergy pairs (fun p => (response j p : ℝ))
      (fun i => z (anchor i)) ≤ t := by
  have hb := binding_of_check j hc
  have hbound : ∀ h,
      sqDist (z (roleMap j (roleRods (sourceIndex j) h).1))
        (z (roleMap j (roleRods (sourceIndex j) h).2)) ≤ t := by
    intro h
    have hfirst := congrArg Prod.fst (hb h).1
    have hsecond := congrArg Prod.snd (hb h).1
    dsimp only at hfirst hsecond
    rw [hfirst,hsecond]
    exact hrods h
  have hu := DiskCovering.N21.Lower.Residual.Network.sound_mapped_pairs (roleCertificate (sourceIndex j)) hn
    rolePairNodes (roleResponse (sourceIndex j)) rfl (roleMap j) z t hbound
  have hmap : weightedEnergy (mappedPairs j)
      (fun p => (roleResponse (sourceIndex j) p : ℝ)) (fun i => z (anchor i)) ≤ t := by
    simpa only [weightedEnergy, rolePairNodes, mappedPairs, roleMap_anchor,
      Prod.fst, Prod.snd] using hu
  have heq := DiskCovering.N21.Lower.Residual.Network.weightedEnergy_eq_of_edgeMatrix_eq
    (mappedPairs j) (roleResponse (sourceIndex j)) pairs (response j)
    (response_reconstruct j).symm (fun i => z (anchor i))
  rw [heq] at hmap
  exact hmap

end DiskCovering.N21.Lower.Residual.B13EarExclusion
