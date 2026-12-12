module

public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven

open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven
open scoped BigOperators Classical

noncomputable section

def classCount {ι : Type*} [Fintype ι] (m : ι → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun o => m o = k)).card

private theorem sum_classes {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (bounded : ∀ o, m o ≤ 3) (f : ℕ → ℝ) :
    (∑ o, f (m o)) = (classCount m 0:ℝ)*f 0 + (classCount m 1:ℝ)*f 1 +
      (classCount m 2:ℝ)*f 2 + (classCount m 3:ℝ)*f 3 := by
  have each (k : ℕ) : (classCount m k:ℝ)*f k = ∑ o, if m o = k then f k else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [each 0, each 1, each 2, each 3]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  have cases : m o = 0 ∨ m o = 1 ∨ m o = 2 ∨ m o = 3 := by
    have bound := bounded o
    omega
  rcases cases with e | e | e | e <;> simp [e]

/-- The joint prices are per actual supported rim edge. -/
def activeRate (k : ℕ) : ℝ :=
  if k = 1 then 1.6623 else if k = 2 then 1.3502 else 1.2606

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- An endpoint price of its own multiplicity suffices on the two ends of each true SSO face. -/
theorem impossible_of_endpoint_prices (hb : M.diagram.B = 17) (hk : P.size = 11)
    (winding : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1)
    {z x : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (attached : Classification.ShortCaps.annex M = {x})
    (price : ∀ i j : Fin P.size, j = i ∨ j = finRotate P.size i →
      edgeBill M P z i j ≤ activeRate (h M P (owner M.diagram P i))) : False := by
  let D := M.diagram
  let m := h M P
  let n := classCount m
  have pos : 0 < P.size := by omega
  have bounded (o : Fin D.B) : m o ≤ 3 := by
    have bound := OneDeep.MixedRim.off_owner M P hb pos winding o
    change m o + 8 ≤ P.size at bound
    omega
  have owners : n 0 + n 1 + n 2 + n 3 = 17 := by
    have eq := sum_classes m bounded (fun _ => (1:ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at eq
    have count : (D.B:ℝ) = 17 := by exact_mod_cast hb
    exact_mod_cast (eq.symm.trans count)
  have edges : n 1 + 2*n 2 + 3*n 3 = 11 := by
    have allEdges : (∑ o, m o) = 11 := (B16.OneDeep.edge_count D P).trans hk
    have total : (∑ o, (m o:ℝ)) = 11 := by exact_mod_cast allEdges
    rw [sum_classes m bounded (fun k => (k:ℝ))] at total
    norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, mul_one] at total
    exact_mod_cast (show (n 1:ℝ) + 2*(n 2:ℝ) + 3*(n 3:ℝ) = 11 by
      change (classCount m 1:ℝ) + 2*(classCount m 2:ℝ) + 3*(classCount m 3:ℝ) = 11
      linarith only [total])
  have mix := DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed.paid M P pos winding
  change (13/4:ℝ)*Real.pi ≤ ∑ o, (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed.mixedUnits (m o):ℝ)/100000 at mix
  rw [sum_classes m bounded (fun k => (DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed.mixedUnits k:ℝ)/100000)] at mix
  norm_num [DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed.mixedUnits] at mix
  have window : 13*Real.pi/4 ≤ 0.21981*(n 0:ℝ) + 0.973*(n 1:ℝ) +
      1.402*((n 2:ℝ) + n 3) := by
    dsimp only [n]
    linarith only [mix]
  have physical := physical_ledger M P single winding
  have paidEdge (i : Fin P.size) :
      (edgeBill M P z i i + edgeBill M P z i (finRotate P.size i))/2 ≤
        activeRate (m (owner D P i)) := by
    linarith only [price i i (Or.inl rfl), price i (finRotate P.size i) (Or.inr rfl)]
  have edgeTotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => paidEdge i)
  have fibers := Finset.sum_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ)
    (g := owner D P) (fun _ _ => Finset.mem_univ _) (fun o => activeRate (m o))
  have collect : (∑ i, activeRate (m (owner D P i))) = ∑ o, (m o:ℝ)*activeRate (m o) := by
    rw [← fibers]
    apply Finset.sum_congr rfl
    intro o _
    rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [collect] at edgeTotal
  have paidFree (o : Fin D.B) : free M P o ≤ if m o = 0 then (0.66735:ℝ) else 0 := by
    by_cases none : m o = 0
    · simpa only [free, m, ite_eq_left none] using free_paid M o
    · simp only [free, m, ite_eq_right none, le_refl]
  have freeTotal := Finset.sum_le_sum (s := Finset.univ) (fun o _ => paidFree o)
  have member : x ∈ Classification.ShortCaps.annex M := by rw [attached]; simp
  have attachment := attachment_paid M member single
  rw [attached, Finset.sum_singleton] at physical
  have grouped := sum_classes m bounded
    (fun k => (k:ℝ)*activeRate k + (if k = 0 then (0.66735:ℝ) else 0))
  rw [Finset.sum_add_distrib] at grouped
  conv_rhs at grouped => norm_num [activeRate]
  apply account_impossible (n 0) (n 1) (n 2) (n 3) owners edges window
  dsimp only [n]
  linarith only [physical, edgeTotal, freeTotal, attachment, grouped]

end
end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven
