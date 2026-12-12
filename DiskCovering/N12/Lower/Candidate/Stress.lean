module

public import DiskCovering.N12.Root.Contacts
public import DiskCovering.N12.Root.KKTData
public import DiskCovering.Energy.Graph.GraphEnergy
meta import DiskCovering.N12.Root.Contacts
meta import DiskCovering.N12.Root.KKTData
meta import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section
/-! The original 36 active rods, with all 18 free-node balances and all nine
anchor tangential equations bound to the original KKT system. The node order
is nine anchors, twelve centersAt, six witnesses. -/

namespace DiskCovering.N12.Lower.Candidate
open Root (KKT Params RootBox activeWitnesses active_contacts anchors boundary_contacts_left boundary_contacts_right centersAt kktResidual kkt_weight_normalization rootBox_positive)
open Energy.Graph (divergence scalarDivergence weightedEnergy weightedEnergy_le_of_harmonic weightedForce)
open Geometry.Basic (cross vsmul vsub)
open scoped BigOperators

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

def stressEdges : Fin 36 → Fin 27 × Fin 27 :=
  (fun e => match e.val with | 0 => (0,9) | 1 => (0,10) | 2 => (1,10) | 3 => (1,11) | 4 => (2,11) | 5 => (2,12) | 6 => (3,12) | 7 => (3,13) | 8 => (4,13) | 9 => (4,14) | 10 => (5,14) | 11 => (5,15) | 12 => (6,15) | 13 => (6,16) | 14 => (7,16) | 15 => (7,17) | 16 => (8,17) | 17 => (8,9) | 18 => (21,10) | 19 => (21,11) | 20 => (21,20) | 21 => (22,13) | 22 => (22,14) | 23 => (22,18) | 24 => (23,16) | 25 => (23,17) | 26 => (23,19) | 27 => (24,9) | 28 => (24,19) | 29 => (24,20) | 30 => (25,12) | 31 => (25,18) | 32 => (25,20) | 33 => (26,15) | 34 => (26,18) | _ => (26,19))

def stressSrc (e : Fin 36) : Fin 27 := (stressEdges e).1
def stressDst (e : Fin 36) : Fin 27 := (stressEdges e).2

def stressWeightIndex : Fin 36 → Fin 14 :=
  (fun e => match e.val with | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 9 | 4 => 8 | 5 => 7 | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 9 | 10 => 8 | 11 => 7 | 12 => 7 | 13 => 8 | 14 => 9 | 15 => 9 | 16 => 8 | 17 => 7 | 18 => 10 | 19 => 10 | 20 => 11 | 21 => 10 | 22 => 10 | 23 => 11 | 24 => 10 | 25 => 10 | 26 => 11 | 27 => 12 | 28 => 13 | 29 => 13 | 30 => 12 | 31 => 13 | 32 => 13 | 33 => 12 | 34 => 13 | _ => 13)

/-- The original rod-weight indices, grouped without evaluating any real expression. -/
theorem stressWeightIndex_partition :
    (List.ofFn stressWeightIndex).Perm
      (List.replicate 6 (7 : Fin 14) ++ List.replicate 6 (8 : Fin 14) ++ List.replicate 6 (9 : Fin 14) ++ List.replicate 6 (10 : Fin 14) ++ List.replicate 3 (11 : Fin 14) ++ List.replicate 3 (12 : Fin 14) ++ List.replicate 6 (13 : Fin 14)) := by
  apply List.perm_iff_count.mpr
  native_decide

def stressOutgoing : Fin 27 → Finset (Fin 36) :=
  (fun v => match v.val with | 0 => {0,1} | 1 => {2,3} | 2 => {4,5} | 3 => {6,7} | 4 => {8,9} | 5 => {10,11} | 6 => {12,13} | 7 => {14,15} | 8 => {16,17} | 9 => ∅ | 10 => ∅ | 11 => ∅ | 12 => ∅ | 13 => ∅ | 14 => ∅ | 15 => ∅ | 16 => ∅ | 17 => ∅ | 18 => ∅ | 19 => ∅ | 20 => ∅ | 21 => {18,19,20} | 22 => {21,22,23} | 23 => {24,25,26} | 24 => {27,28,29} | 25 => {30,31,32} | _ => {33,34,35})

def stressIncoming : Fin 27 → Finset (Fin 36) :=
  (fun v => match v.val with | 0 => ∅ | 1 => ∅ | 2 => ∅ | 3 => ∅ | 4 => ∅ | 5 => ∅ | 6 => ∅ | 7 => ∅ | 8 => ∅ | 9 => {0,17,27} | 10 => {1,2,18} | 11 => {3,4,19} | 12 => {5,6,30} | 13 => {7,8,21} | 14 => {9,10,22} | 15 => {11,12,33} | 16 => {13,14,24} | 17 => {15,16,25} | 18 => {23,31,34} | 19 => {26,28,35} | 20 => {20,29,32} | 21 => ∅ | 22 => ∅ | 23 => ∅ | 24 => ∅ | 25 => ∅ | _ => ∅)

/-- The sparse incidence sets contain exactly the original physical rods. -/
theorem stressIncidence_binding : ∀ v : Fin 27,
    Finset.univ.filter (fun e => stressSrc e = v) = stressOutgoing v ∧
    Finset.univ.filter (fun e => stressDst e = v) = stressIncoming v := by
  native_decide

noncomputable section

def stressWeight (x : Params) (e : Fin 36) : ℝ := x (stressWeightIndex e)

def stressPosition (x : Params) (v : Fin 27) : Point :=
  if h : v.val < 9 then anchors x ⟨v.val,h⟩
  else if h' : v.val < 21 then centersAt x ⟨v.val-9,by omega⟩
  else activeWitnesses x ⟨v.val-21,by omega⟩

def stressAnchorSet : Finset (Fin 27) := Finset.univ.filter (fun v => v.val < 9)

theorem stress_scalarDivergence (force : Fin 36 → ℝ) (v : Fin 27) :
    scalarDivergence stressSrc stressDst force v =
      (stressOutgoing v).sum force - (stressIncoming v).sum force := by
  simp only [scalarDivergence, ← Finset.sum_filter]
  rw [(stressIncidence_binding v).1, (stressIncidence_binding v).2]

theorem stress_divergence_incidence (force : Fin 36 → Point) (v : Fin 27) :
    divergence stressSrc stressDst force v =
      ((stressOutgoing v).sum (fun e => (force e).1) -
        (stressIncoming v).sum (fun e => (force e).1),
       (stressOutgoing v).sum (fun e => (force e).2) -
        (stressIncoming v).sum (fun e => (force e).2)) := by
  simp only [divergence, stress_scalarDivergence]

theorem stressWeight_positive (x : Params) (hx : RootBox x) (e : Fin 36) :
    0 < stressWeight x e := rootBox_positive hx (stressWeightIndex e)

theorem stressWeight_sum (x : Params) (hk : KKT x) :
    (∑ e,stressWeight x e) = 1 := by
  have hs := (stressWeightIndex_partition.map x).sum_eq
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_ofNat] at hs
  unfold stressWeight
  rw [hs]
  have hn := kkt_weight_normalization hk
  linear_combination hn

theorem stress_contacts (x : Params) (hk : KKT x) (e : Fin 36) :
    sqDist (stressPosition x (stressSrc e)) (stressPosition x (stressDst e)) = (x 0)^2 := by
  fin_cases e
  · exact boundary_contacts_left x hk 0
  · exact boundary_contacts_right x hk 0
  · exact boundary_contacts_left x hk 1
  · exact boundary_contacts_right x hk 1
  · exact boundary_contacts_left x hk 2
  · exact boundary_contacts_right x hk 2
  · exact boundary_contacts_left x hk 3
  · exact boundary_contacts_right x hk 3
  · exact boundary_contacts_left x hk 4
  · exact boundary_contacts_right x hk 4
  · exact boundary_contacts_left x hk 5
  · exact boundary_contacts_right x hk 5
  · exact boundary_contacts_left x hk 6
  · exact boundary_contacts_right x hk 6
  · exact boundary_contacts_left x hk 7
  · exact boundary_contacts_right x hk 7
  · exact boundary_contacts_left x hk 8
  · exact boundary_contacts_right x hk 8
  · exact active_contacts x hk 0 0
  · exact active_contacts x hk 0 1
  · exact active_contacts x hk 0 2
  · exact active_contacts x hk 1 0
  · exact active_contacts x hk 1 1
  · exact active_contacts x hk 1 2
  · exact active_contacts x hk 2 0
  · exact active_contacts x hk 2 1
  · exact active_contacts x hk 2 2
  · exact active_contacts x hk 3 0
  · exact active_contacts x hk 3 1
  · exact active_contacts x hk 3 2
  · exact active_contacts x hk 4 0
  · exact active_contacts x hk 4 1
  · exact active_contacts x hk 4 2
  · exact active_contacts x hk 5 0
  · exact active_contacts x hk 5 1
  · exact active_contacts x hk 5 2

theorem stress_energy_eq_radius_sq (x : Params) (hk : KKT x) :
    weightedEnergy stressEdges (stressWeight x) (stressPosition x) = (x 0)^2 := by
  unfold weightedEnergy
  change (∑ e,stressWeight x e * sqDist (stressPosition x (stressSrc e))
    (stressPosition x (stressDst e))) = (x 0)^2
  simp_rw [stress_contacts x hk]
  rw [← Finset.sum_mul,stressWeight_sum x hk,one_mul]

private theorem stress_identity_center_1_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 10) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 8) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 9) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 10) + (-1 / 2) * (x 3) * (x 10) + (-1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 4) ^ 2 * (x 8) + -1 * (x 4) * (x 5) * (x 6) * (x 8) + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 5) ^ 2 * (x 8) + (-1 / 2) * (x 9) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h5 h9 h10
  linear_combination ((1 / 4) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 8)) * h0 + ((-1 / 2) * (x 4) ^ 2 * (x 8) + (1 / 4) * (x 8)) * h5 + ((-1 / 2) * (x 4) ^ 2 + (-1 / 2) * (x 4) * (x 5) * (x 6) + (1 / 2)) * h9 + ((-1 / 2) * (x 4) + (-1 / 2) * (x 5) * (x 6)) * h10

private theorem stress_identity_center_1_1 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 6) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 10) + (-1 / 2) * (x 1) * (x 5) * (x 8) + (-1 / 2) * (x 1) * (x 5) * (x 9) + (-1 / 2) * (x 1) * (x 5) * (x 10) + (-1 / 2) * (x 3) * (x 6) * (x 10) + (-1 / 2) * (x 4) ^ 2 * (x 6) * (x 8) + (1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 2) * (x 4) * (x 5) * (x 8) + (1 / 2) * (x 5) ^ 2 * (x 6) * (x 8) + (-1 / 2) * (x 6) * (x 9) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h5 h9 h10
  linear_combination ((1 / 2) * (x 6) * (x 8)) * h0 + ((1 / 2) * (x 4) * (x 5) * (x 8)) * h5 + ((-1 / 2) * (x 4) ^ 2 * (x 6) + (1 / 2) * (x 4) * (x 5) + (1 / 2) * (x 6)) * h9 + ((-1 / 2) * (x 4) * (x 6) + (1 / 2) * (x 5)) * h10

private theorem stress_identity_center_2_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 10) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 8) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 9) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 10) + (-1 / 2) * (x 3) * (x 10) + (-1 / 2) * (x 4) ^ 2 * (x 8) + (x 4) * (x 5) * (x 6) * (x 8) + (1 / 2) * (x 5) ^ 2 * (x 8) + (-1 / 2) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((1 / 2) * (x 8)) * h0 + ((-1 / 2) * (x 4) ^ 2 + (1 / 2) * (x 4) * (x 5) * (x 6) + (1 / 2)) * h9 + ((-1 / 2) * (x 4) + (1 / 2) * (x 5) * (x 6)) * h10

private theorem stress_identity_center_2_1 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 6) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 6) * (x 10) + (1 / 2) * (x 1) * (x 5) * (x 8) + (1 / 2) * (x 1) * (x 5) * (x 9) + (1 / 2) * (x 1) * (x 5) * (x 10) + (-1 / 2) * (x 3) * (x 6) * (x 10) + (-1 / 2) * (x 4) ^ 2 * (x 6) * (x 8) + -1 * (x 4) * (x 5) * (x 8) + (1 / 2) * (x 5) ^ 2 * (x 6) * (x 8) + (-1 / 2) * (x 6) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((1 / 2) * (x 6) * (x 8)) * h0 + ((-1 / 2) * (x 4) ^ 2 * (x 6) + (-1 / 2) * (x 4) * (x 5) + (1 / 2) * (x 6)) * h9 + ((-1 / 2) * (x 4) * (x 6) + (-1 / 2) * (x 5)) * h10

private theorem stress_identity_center_4_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 10) + -1 * (x 1) * (x 4) * (x 8) + -1 * (x 1) * (x 4) * (x 9) + -1 * (x 1) * (x 4) * (x 10) + (x 3) * (x 10) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 4) ^ 2 * (x 8) + (-1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 5) ^ 2 * (x 8) + (x 9) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h5 h9 h10
  linear_combination ((-1 / 4) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 8)) * h0 + ((1 / 2) * (x 4) ^ 2 * (x 8) + (-1 / 4) * (x 8)) * h5 + ((x 4) ^ 2 + -1) * h9 + ((x 4)) * h10

private theorem stress_identity_center_4_1 (x : Params) (hk : KKT x) :
    (x 1) * (x 5) * (x 8) + (x 1) * (x 5) * (x 9) + (x 1) * (x 5) * (x 10) + (-1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 2) * (x 4) * (x 5) * (x 8) = 0 := by
  have h5 := hk 5
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h5 h9 h10
  linear_combination ((-1 / 2) * (x 4) * (x 5) * (x 8)) * h5 + (-1 * (x 4) * (x 5)) * h9 + (-1 * (x 5)) * h10

private theorem stress_identity_center_5_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 10) + -1 * (x 1) * (x 4) * (x 8) + -1 * (x 1) * (x 4) * (x 9) + -1 * (x 1) * (x 4) * (x 10) + (x 3) * (x 10) + (x 4) ^ 2 * (x 8) + -1 * (x 5) ^ 2 * (x 8) + (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination (-1 * (x 8)) * h0 + ((x 4) ^ 2 + -1) * h9 + ((x 4)) * h10

private theorem stress_identity_center_5_1 (x : Params) (hk : KKT x) :
    -1 * (x 1) * (x 5) * (x 8) + -1 * (x 1) * (x 5) * (x 9) + -1 * (x 1) * (x 5) * (x 10) + 2 * (x 4) * (x 5) * (x 8) = 0 := by
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h9 h10
  linear_combination ((x 4) * (x 5)) * h9 + ((x 5)) * h10

private theorem stress_identity_center_7_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 10) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 8) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 9) + (-1 / 2) * (x 1) * (x 5) * (x 6) * (x 10) + (-1 / 2) * (x 3) * (x 10) + (-1 / 2) * (x 4) ^ 2 * (x 8) + (x 4) * (x 5) * (x 6) * (x 8) + (1 / 2) * (x 5) ^ 2 * (x 8) + (-1 / 2) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((1 / 2) * (x 8)) * h0 + ((-1 / 2) * (x 4) ^ 2 + (1 / 2) * (x 4) * (x 5) * (x 6) + (1 / 2)) * h9 + ((-1 / 2) * (x 4) + (1 / 2) * (x 5) * (x 6)) * h10

private theorem stress_identity_center_7_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 6) * (x 10) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 8) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 9) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 10) + (-1 / 2) * (x 1) * (x 5) * (x 8) + (-1 / 2) * (x 1) * (x 5) * (x 9) + (-1 / 2) * (x 1) * (x 5) * (x 10) + (1 / 2) * (x 3) * (x 6) * (x 10) + (1 / 2) * (x 4) ^ 2 * (x 6) * (x 8) + (x 4) * (x 5) * (x 8) + (-1 / 2) * (x 5) ^ 2 * (x 6) * (x 8) + (1 / 2) * (x 6) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((-1 / 2) * (x 6) * (x 8)) * h0 + ((1 / 2) * (x 4) ^ 2 * (x 6) + (1 / 2) * (x 4) * (x 5) + (-1 / 2) * (x 6)) * h9 + ((1 / 2) * (x 4) * (x 6) + (1 / 2) * (x 5)) * h10

private theorem stress_identity_center_8_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 10) + (1 / 2) * (x 1) * (x 4) * (x 8) + (1 / 2) * (x 1) * (x 4) * (x 9) + (1 / 2) * (x 1) * (x 4) * (x 10) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 8) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 9) + (1 / 2) * (x 1) * (x 5) * (x 6) * (x 10) + (-1 / 2) * (x 3) * (x 10) + (-1 / 2) * (x 4) ^ 2 * (x 8) + -1 * (x 4) * (x 5) * (x 6) * (x 8) + (1 / 2) * (x 5) ^ 2 * (x 8) + (-1 / 2) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((1 / 2) * (x 8)) * h0 + ((-1 / 2) * (x 4) ^ 2 + (-1 / 2) * (x 4) * (x 5) * (x 6) + (1 / 2)) * h9 + ((-1 / 2) * (x 4) + (-1 / 2) * (x 5) * (x 6)) * h10

private theorem stress_identity_center_8_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 6) * (x 10) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 8) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 9) + (-1 / 2) * (x 1) * (x 4) * (x 6) * (x 10) + (1 / 2) * (x 1) * (x 5) * (x 8) + (1 / 2) * (x 1) * (x 5) * (x 9) + (1 / 2) * (x 1) * (x 5) * (x 10) + (1 / 2) * (x 3) * (x 6) * (x 10) + (1 / 2) * (x 4) ^ 2 * (x 6) * (x 8) + -1 * (x 4) * (x 5) * (x 8) + (-1 / 2) * (x 5) ^ 2 * (x 6) * (x 8) + (1 / 2) * (x 6) * (x 9) = 0 := by
  have h0 := hk 0
  have h9 := hk 9
  have h10 := hk 10
  norm_num [kktResidual] at h0 h9 h10
  linear_combination ((-1 / 2) * (x 6) * (x 8)) * h0 + ((1 / 2) * (x 4) ^ 2 * (x 6) + (-1 / 2) * (x 4) * (x 5) + (-1 / 2) * (x 6)) * h9 + ((1 / 2) * (x 4) * (x 6) + (-1 / 2) * (x 5)) * h10

private theorem stress_identity_center_0_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 12) + 2 * (x 2) * (x 7) + (-1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 * (x 7) + (-1 / 4) * (x 4) ^ 2 * (x 7) + -2 * (x 4) * (x 5) * (x 6) * (x 7) + (1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) + (1 / 4) * (x 5) ^ 2 * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h8 := hk 8
  norm_num [kktResidual] at h0 h5 h8
  linear_combination ((1 / 4) * (x 6) ^ 2 * (x 7) + (-3 / 4) * (x 7)) * h0 + ((-1 / 2) * (x 4) ^ 2 * (x 7) + (1 / 4) * (x 7)) * h5 + (-1) * h8

private theorem stress_identity_center_0_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (-3 / 2) * (x 4) * (x 5) * (x 7) = 0 := by
  have h5 := hk 5
  norm_num [kktResidual] at h5
  linear_combination ((1 / 2) * (x 4) * (x 5) * (x 7)) * h5

private theorem stress_identity_center_3_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 12) + -1 * (x 2) * (x 7) + (1 / 4) * (x 4) ^ 2 * (x 6) ^ 2 * (x 7) + (-1 / 4) * (x 4) ^ 2 * (x 7) + (x 4) * (x 5) * (x 6) * (x 7) + (-1 / 4) * (x 5) ^ 2 * (x 6) ^ 2 * (x 7) + (1 / 4) * (x 5) ^ 2 * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h8 := hk 8
  norm_num [kktResidual] at h0 h5 h8
  linear_combination ((-1 / 4) * (x 6) ^ 2 * (x 7) + (3 / 4) * (x 7)) * h0 + ((1 / 2) * (x 4) ^ 2 * (x 7) + (-1 / 4) * (x 7)) * h5 + ((1 / 2)) * h8

private theorem stress_identity_center_3_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 6) * (x 12) + (x 2) * (x 6) * (x 7) + (-1 / 2) * (x 4) ^ 2 * (x 6) * (x 7) + (-1 / 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (-3 / 2) * (x 4) * (x 5) * (x 7) + (1 / 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h5 := hk 5
  have h8 := hk 8
  norm_num [kktResidual] at h5 h8
  linear_combination ((1 / 2) * (x 4) * (x 5) * (x 7)) * h5 + ((-1 / 2) * (x 6)) * h8

private theorem stress_identity_center_6_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 12) + -1 * (x 2) * (x 7) + (1 / 2) * (x 4) ^ 2 * (x 7) + (x 4) * (x 5) * (x 6) * (x 7) + (-1 / 2) * (x 5) ^ 2 * (x 7) = 0 := by
  have h8 := hk 8
  norm_num [kktResidual] at h8
  linear_combination ((1 / 2)) * h8

private theorem stress_identity_center_6_1 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 6) * (x 12) + -1 * (x 2) * (x 6) * (x 7) + (1 / 2) * (x 4) ^ 2 * (x 6) * (x 7) + 3 * (x 4) * (x 5) * (x 7) + (-1 / 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h5 := hk 5
  have h8 := hk 8
  norm_num [kktResidual] at h5 h8
  linear_combination (-1 * (x 4) * (x 5) * (x 7)) * h5 + ((1 / 2) * (x 6)) * h8

private theorem stress_identity_center_9_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 11) + -1 * (x 0) * (x 13) + (x 2) * (x 13) + -2 * (x 3) * (x 13) = 0 := by
  have h11 := hk 11
  norm_num [kktResidual] at h11
  linear_combination (1) * h11

private theorem stress_identity_center_9_1 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_center_10_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 11) + (1 / 2) * (x 0) * (x 13) + (-1 / 2) * (x 2) * (x 13) + (x 3) * (x 13) = 0 := by
  have h11 := hk 11
  norm_num [kktResidual] at h11
  linear_combination ((-1 / 2)) * h11

private theorem stress_identity_center_10_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 6) * (x 11) + (-1 / 2) * (x 0) * (x 6) * (x 13) + (1 / 2) * (x 2) * (x 6) * (x 13) + -1 * (x 3) * (x 6) * (x 13) = 0 := by
  have h11 := hk 11
  norm_num [kktResidual] at h11
  linear_combination ((1 / 2) * (x 6)) * h11

private theorem stress_identity_center_11_0 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 11) + (1 / 2) * (x 0) * (x 13) + (-1 / 2) * (x 2) * (x 13) + (x 3) * (x 13) = 0 := by
  have h11 := hk 11
  norm_num [kktResidual] at h11
  linear_combination ((-1 / 2)) * h11

private theorem stress_identity_center_11_1 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 6) * (x 11) + (1 / 2) * (x 0) * (x 6) * (x 13) + (-1 / 2) * (x 2) * (x 6) * (x 13) + (x 3) * (x 6) * (x 13) = 0 := by
  have h11 := hk 11
  norm_num [kktResidual] at h11
  linear_combination ((-1 / 2) * (x 6)) * h11

private theorem stress_identity_witness_0_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 10) + (1 / 2) * (x 0) * (x 11) + -1 * (x 1) * (x 4) * (x 10) + (x 3) * (x 10) = 0 := by
  have h6 := hk 6
  norm_num [kktResidual] at h6
  linear_combination ((-1 / 2)) * h6

private theorem stress_identity_witness_0_1 (x : Params) (hk : KKT x) :
    (x 0) * (x 6) * (x 10) + (1 / 2) * (x 0) * (x 6) * (x 11) + -1 * (x 1) * (x 4) * (x 6) * (x 10) + (x 3) * (x 6) * (x 10) = 0 := by
  have h6 := hk 6
  norm_num [kktResidual] at h6
  linear_combination ((-1 / 2) * (x 6)) * h6

private theorem stress_identity_witness_1_0 (x : Params) (hk : KKT x) :
    -2 * (x 0) * (x 10) + -1 * (x 0) * (x 11) + 2 * (x 1) * (x 4) * (x 10) + -2 * (x 3) * (x 10) = 0 := by
  have h6 := hk 6
  norm_num [kktResidual] at h6
  linear_combination (1) * h6

private theorem stress_identity_witness_1_1 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_witness_2_0 (x : Params) (hk : KKT x) :
    (x 0) * (x 10) + (1 / 2) * (x 0) * (x 11) + -1 * (x 1) * (x 4) * (x 10) + (x 3) * (x 10) = 0 := by
  have h6 := hk 6
  norm_num [kktResidual] at h6
  linear_combination ((-1 / 2)) * h6

private theorem stress_identity_witness_2_1 (x : Params) (hk : KKT x) :
    -1 * (x 0) * (x 6) * (x 10) + (-1 / 2) * (x 0) * (x 6) * (x 11) + (x 1) * (x 4) * (x 6) * (x 10) + -1 * (x 3) * (x 6) * (x 10) = 0 := by
  have h6 := hk 6
  norm_num [kktResidual] at h6
  linear_combination ((1 / 2) * (x 6)) * h6

private theorem stress_identity_witness_3_0 (x : Params) (hk : KKT x) :
    -1 * (x 0) * (x 12) + -2 * (x 0) * (x 13) + 2 * (x 2) * (x 13) + -1 * (x 3) * (x 13) = 0 := by
  have h7 := hk 7
  norm_num [kktResidual] at h7
  linear_combination (-1) * h7

private theorem stress_identity_witness_3_1 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_witness_4_0 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 12) + (x 0) * (x 13) + -1 * (x 2) * (x 13) + (1 / 2) * (x 3) * (x 13) = 0 := by
  have h7 := hk 7
  norm_num [kktResidual] at h7
  linear_combination ((1 / 2)) * h7

private theorem stress_identity_witness_4_1 (x : Params) (hk : KKT x) :
    (-1 / 2) * (x 0) * (x 6) * (x 12) + -1 * (x 0) * (x 6) * (x 13) + (x 2) * (x 6) * (x 13) + (-1 / 2) * (x 3) * (x 6) * (x 13) = 0 := by
  have h7 := hk 7
  norm_num [kktResidual] at h7
  linear_combination ((-1 / 2) * (x 6)) * h7

private theorem stress_identity_witness_5_0 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 12) + (x 0) * (x 13) + -1 * (x 2) * (x 13) + (1 / 2) * (x 3) * (x 13) = 0 := by
  have h7 := hk 7
  norm_num [kktResidual] at h7
  linear_combination ((1 / 2)) * h7

private theorem stress_identity_witness_5_1 (x : Params) (hk : KKT x) :
    (1 / 2) * (x 0) * (x 6) * (x 12) + (x 0) * (x 6) * (x 13) + -1 * (x 2) * (x 6) * (x 13) + (1 / 2) * (x 3) * (x 6) * (x 13) = 0 := by
  have h7 := hk 7
  norm_num [kktResidual] at h7
  linear_combination ((1 / 2) * (x 6)) * h7

private theorem stress_identity_tangent_0_0 (x : Params) (hk : KKT x) :
    (-1 / 8) * (x 1) * (x 4) ^ 3 * (x 6) ^ 3 * (x 8) + (3 / 8) * (x 1) * (x 4) ^ 3 * (x 6) * (x 8) + (-3 / 8) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 8) * (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (-1 / 8) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) ^ 3 * (x 8) + (3 / 8) * (x 1) * (x 4) * (x 5) ^ 2 * (x 6) * (x 8) + (-3 / 8) * (x 1) * (x 5) ^ 3 * (x 6) ^ 2 * (x 8) + (1 / 8) * (x 1) * (x 5) ^ 3 * (x 8) + (1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (1 / 2) * (x 2) * (x 4) * (x 5) * (x 7) + (-1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h12 := hk 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination ((-1 / 8) * (x 1) * (x 4) * (x 6) ^ 3 * (x 8) + (3 / 8) * (x 1) * (x 4) * (x 6) * (x 8) + (-3 / 8) * (x 1) * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 8) * (x 1) * (x 5) * (x 8)) * h0 + ((-1 / 8) * (x 1) * (x 4) * (x 6) * (x 8) + (-3 / 8) * (x 1) * (x 5) * (x 8) + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 7)) * h5 + (-1) * h12

private theorem stress_identity_tangent_1_0 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_tangent_2_0 (x : Params) (hk : KKT x) :
    (1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (1 / 4) * (x 1) * (x 5) ^ 3 * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 5) ^ 3 * (x 8) + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (1 / 2) * (x 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 7) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h12 := hk 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination ((1 / 4) * (x 1) * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 5) * (x 8)) * h0 + ((1 / 4) * (x 1) * (x 5) * (x 8) + (1 / 2) * (x 2) * (x 4) * (x 5) * (x 7)) * h5 + (1) * h12

private theorem stress_identity_tangent_3_0 (x : Params) (hk : KKT x) :
    (-1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (-1 / 4) * (x 1) * (x 5) ^ 3 * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 5) ^ 3 * (x 8) + (1 / 8) * (x 2) * (x 4) ^ 2 * (x 6) ^ 3 * (x 7) + (1 / 8) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (-1 / 4) * (x 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (-1 / 4) * (x 2) * (x 4) * (x 5) * (x 7) + (-1 / 8) * (x 2) * (x 5) ^ 2 * (x 6) ^ 3 * (x 7) + (-1 / 8) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h12 := hk 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination ((-1 / 4) * (x 1) * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 5) * (x 8) + (-1 / 8) * (x 2) * (x 6) ^ 3 * (x 7) + (3 / 8) * (x 2) * (x 6) * (x 7)) * h0 + ((-1 / 4) * (x 1) * (x 5) * (x 8) + (1 / 4) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (-1 / 4) * (x 2) * (x 4) * (x 5) * (x 7) + (-1 / 8) * (x 2) * (x 6) * (x 7)) * h5 + (-1) * h12

private theorem stress_identity_tangent_4_0 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_tangent_5_0 (x : Params) (hk : KKT x) :
    (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (x 1) * (x 5) ^ 3 * (x 8) + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (x 2) * (x 4) * (x 5) * (x 7) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h12 := hk 12
  norm_num [kktResidual] at h0 h12
  linear_combination ((x 1) * (x 5) * (x 8)) * h0 + (1) * h12

private theorem stress_identity_tangent_6_0 (x : Params) (hk : KKT x) :
    (-1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (-1 / 4) * (x 1) * (x 5) ^ 3 * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 5) ^ 3 * (x 8) + (1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 6) ^ 2 * (x 7) + (1 / 2) * (x 2) * (x 4) * (x 5) * (x 7) + (-1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h12 := hk 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination ((-1 / 4) * (x 1) * (x 5) * (x 6) ^ 2 * (x 8) + (-1 / 4) * (x 1) * (x 5) * (x 8)) * h0 + ((-1 / 4) * (x 1) * (x 5) * (x 8) + (-1 / 2) * (x 2) * (x 4) * (x 5) * (x 7)) * h5 + (-1) * h12

private theorem stress_identity_tangent_7_0 (x : Params) (_hk : KKT x) :
    0 = 0 := by
  ring

private theorem stress_identity_tangent_8_0 (x : Params) (hk : KKT x) :
    (1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 4) ^ 2 * (x 5) * (x 8) + (1 / 4) * (x 1) * (x 5) ^ 3 * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 5) ^ 3 * (x 8) + (-1 / 2) * (x 2) * (x 4) ^ 2 * (x 6) * (x 7) + (x 2) * (x 4) * (x 5) * (x 7) + (1 / 2) * (x 2) * (x 5) ^ 2 * (x 6) * (x 7) = 0 := by
  have h0 := hk 0
  have h5 := hk 5
  have h12 := hk 12
  norm_num [kktResidual] at h0 h5 h12
  linear_combination ((1 / 4) * (x 1) * (x 5) * (x 6) ^ 2 * (x 8) + (1 / 4) * (x 1) * (x 5) * (x 8)) * h0 + ((1 / 4) * (x 1) * (x 5) * (x 8)) * h5 + (1) * h12

private theorem stress_divergence_at_0 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (0 : Fin 27) =
      (((force 0).1 + (force 1).1) - (0), ((force 0).2 + (force 1).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_1 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (1 : Fin 27) =
      (((force 2).1 + (force 3).1) - (0), ((force 2).2 + (force 3).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_2 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (2 : Fin 27) =
      (((force 4).1 + (force 5).1) - (0), ((force 4).2 + (force 5).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_3 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (3 : Fin 27) =
      (((force 6).1 + (force 7).1) - (0), ((force 6).2 + (force 7).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_4 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (4 : Fin 27) =
      (((force 8).1 + (force 9).1) - (0), ((force 8).2 + (force 9).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_5 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (5 : Fin 27) =
      (((force 10).1 + (force 11).1) - (0), ((force 10).2 + (force 11).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_6 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (6 : Fin 27) =
      (((force 12).1 + (force 13).1) - (0), ((force 12).2 + (force 13).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_7 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (7 : Fin 27) =
      (((force 14).1 + (force 15).1) - (0), ((force 14).2 + (force 15).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_8 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (8 : Fin 27) =
      (((force 16).1 + (force 17).1) - (0), ((force 16).2 + (force 17).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff]

private theorem stress_divergence_at_9 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (9 : Fin 27) =
      ((0) - ((force 0).1 + (force 17).1 + (force 27).1), (0) - ((force 0).2 + (force 17).2 + (force 27).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_10 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (10 : Fin 27) =
      ((0) - ((force 1).1 + (force 2).1 + (force 18).1), (0) - ((force 1).2 + (force 2).2 + (force 18).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_11 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (11 : Fin 27) =
      ((0) - ((force 3).1 + (force 4).1 + (force 19).1), (0) - ((force 3).2 + (force 4).2 + (force 19).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_12 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (12 : Fin 27) =
      ((0) - ((force 5).1 + (force 6).1 + (force 30).1), (0) - ((force 5).2 + (force 6).2 + (force 30).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_13 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (13 : Fin 27) =
      ((0) - ((force 7).1 + (force 8).1 + (force 21).1), (0) - ((force 7).2 + (force 8).2 + (force 21).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_14 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (14 : Fin 27) =
      ((0) - ((force 9).1 + (force 10).1 + (force 22).1), (0) - ((force 9).2 + (force 10).2 + (force 22).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_15 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (15 : Fin 27) =
      ((0) - ((force 11).1 + (force 12).1 + (force 33).1), (0) - ((force 11).2 + (force 12).2 + (force 33).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_16 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (16 : Fin 27) =
      ((0) - ((force 13).1 + (force 14).1 + (force 24).1), (0) - ((force 13).2 + (force 14).2 + (force 24).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_17 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (17 : Fin 27) =
      ((0) - ((force 15).1 + (force 16).1 + (force 25).1), (0) - ((force 15).2 + (force 16).2 + (force 25).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_18 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (18 : Fin 27) =
      ((0) - ((force 23).1 + (force 31).1 + (force 34).1), (0) - ((force 23).2 + (force 31).2 + (force 34).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_19 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (19 : Fin 27) =
      ((0) - ((force 26).1 + (force 28).1 + (force 35).1), (0) - ((force 26).2 + (force 28).2 + (force 35).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_20 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (20 : Fin 27) =
      ((0) - ((force 20).1 + (force 29).1 + (force 32).1), (0) - ((force 20).2 + (force 29).2 + (force 32).2)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_21 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (21 : Fin 27) =
      (((force 18).1 + (force 19).1 + (force 20).1) - (0), ((force 18).2 + (force 19).2 + (force 20).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_22 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (22 : Fin 27) =
      (((force 21).1 + (force 22).1 + (force 23).1) - (0), ((force 21).2 + (force 22).2 + (force 23).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_23 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (23 : Fin 27) =
      (((force 24).1 + (force 25).1 + (force 26).1) - (0), ((force 24).2 + (force 25).2 + (force 26).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_24 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (24 : Fin 27) =
      (((force 27).1 + (force 28).1 + (force 29).1) - (0), ((force 27).2 + (force 28).2 + (force 29).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_25 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (25 : Fin 27) =
      (((force 30).1 + (force 31).1 + (force 32).1) - (0), ((force 30).2 + (force 31).2 + (force 32).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_divergence_at_26 (force : Fin 36 → Point) :
    divergence stressSrc stressDst force (26 : Fin 27) =
      (((force 33).1 + (force 34).1 + (force 35).1) - (0), ((force 33).2 + (force 34).2 + (force 35).2) - (0)) := by
  rw [stress_divergence_incidence]
  apply Prod.ext <;> norm_num [stressOutgoing, stressIncoming, Fin.ext_iff] <;> ring

private theorem stress_free_balance_0 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (0 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (9 : Fin 27) = (0,0)
  rw [stress_divergence_at_9]
  apply Prod.ext
  · have h := stress_identity_center_0_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_0_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_1 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (1 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (10 : Fin 27) = (0,0)
  rw [stress_divergence_at_10]
  apply Prod.ext
  · have h := stress_identity_center_1_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_1_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_2 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (2 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (11 : Fin 27) = (0,0)
  rw [stress_divergence_at_11]
  apply Prod.ext
  · have h := stress_identity_center_2_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_2_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_3 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (3 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (12 : Fin 27) = (0,0)
  rw [stress_divergence_at_12]
  apply Prod.ext
  · have h := stress_identity_center_3_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_3_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_4 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (4 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (13 : Fin 27) = (0,0)
  rw [stress_divergence_at_13]
  apply Prod.ext
  · have h := stress_identity_center_4_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_4_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_5 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (5 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (14 : Fin 27) = (0,0)
  rw [stress_divergence_at_14]
  apply Prod.ext
  · have h := stress_identity_center_5_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_5_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_6 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (6 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (15 : Fin 27) = (0,0)
  rw [stress_divergence_at_15]
  apply Prod.ext
  · have h := stress_identity_center_6_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_6_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_7 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (7 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (16 : Fin 27) = (0,0)
  rw [stress_divergence_at_16]
  apply Prod.ext
  · have h := stress_identity_center_7_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_7_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_8 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (8 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (17 : Fin 27) = (0,0)
  rw [stress_divergence_at_17]
  apply Prod.ext
  · have h := stress_identity_center_8_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_8_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_9 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (9 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (18 : Fin 27) = (0,0)
  rw [stress_divergence_at_18]
  apply Prod.ext
  · have h := stress_identity_center_9_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_9_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_10 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (10 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (19 : Fin 27) = (0,0)
  rw [stress_divergence_at_19]
  apply Prod.ext
  · have h := stress_identity_center_10_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_10_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_11 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (11 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (20 : Fin 27) = (0,0)
  rw [stress_divergence_at_20]
  apply Prod.ext
  · have h := stress_identity_center_11_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_center_11_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_12 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (12 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (21 : Fin 27) = (0,0)
  rw [stress_divergence_at_21]
  apply Prod.ext
  · have h := stress_identity_witness_0_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_0_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_13 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (13 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (22 : Fin 27) = (0,0)
  rw [stress_divergence_at_22]
  apply Prod.ext
  · have h := stress_identity_witness_1_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_1_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]
private theorem stress_free_balance_14 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (14 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (23 : Fin 27) = (0,0)
  rw [stress_divergence_at_23]
  apply Prod.ext
  · have h := stress_identity_witness_2_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_2_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_15 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (15 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (24 : Fin 27) = (0,0)
  rw [stress_divergence_at_24]
  apply Prod.ext
  · have h := stress_identity_witness_3_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_3_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]
private theorem stress_free_balance_16 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (16 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (25 : Fin 27) = (0,0)
  rw [stress_divergence_at_25]
  apply Prod.ext
  · have h := stress_identity_witness_4_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_4_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
private theorem stress_free_balance_17 (x : Params) (hk : KKT x) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 (17 : Fin 18)) = (0,0) := by
  change divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (26 : Fin 27) = (0,0)
  rw [stress_divergence_at_26]
  apply Prod.ext
  · have h := stress_identity_witness_5_0 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
  · have h := stress_identity_witness_5_1 x hk
    norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff]; nlinarith only [h]
theorem stress_free_balance (x : Params) (hk : KKT x) (i : Fin 18) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) (Fin.natAdd 9 i) = (0,0) := by
  fin_cases i
  · exact stress_free_balance_0 x hk
  · exact stress_free_balance_1 x hk
  · exact stress_free_balance_2 x hk
  · exact stress_free_balance_3 x hk
  · exact stress_free_balance_4 x hk
  · exact stress_free_balance_5 x hk
  · exact stress_free_balance_6 x hk
  · exact stress_free_balance_7 x hk
  · exact stress_free_balance_8 x hk
  · exact stress_free_balance_9 x hk
  · exact stress_free_balance_10 x hk
  · exact stress_free_balance_11 x hk
  · exact stress_free_balance_12 x hk
  · exact stress_free_balance_13 x hk
  · exact stress_free_balance_14 x hk
  · exact stress_free_balance_15 x hk
  · exact stress_free_balance_16 x hk
  · exact stress_free_balance_17 x hk
private theorem stress_anchor_tangent_zero_0 (x : Params) (hk : KKT x) :
    cross (anchors x 0) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (0 : Fin 9))) = 0 := by
  change cross (anchors x 0) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (0 : Fin 27)) = 0
  rw [stress_divergence_at_0]
  have h := stress_identity_tangent_0_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_1 (x : Params) (hk : KKT x) :
    cross (anchors x 1) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (1 : Fin 9))) = 0 := by
  change cross (anchors x 1) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (1 : Fin 27)) = 0
  rw [stress_divergence_at_1]
  have h := stress_identity_tangent_1_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_2 (x : Params) (hk : KKT x) :
    cross (anchors x 2) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (2 : Fin 9))) = 0 := by
  change cross (anchors x 2) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (2 : Fin 27)) = 0
  rw [stress_divergence_at_2]
  have h := stress_identity_tangent_2_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_3 (x : Params) (hk : KKT x) :
    cross (anchors x 3) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (3 : Fin 9))) = 0 := by
  change cross (anchors x 3) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (3 : Fin 27)) = 0
  rw [stress_divergence_at_3]
  have h := stress_identity_tangent_3_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_4 (x : Params) (hk : KKT x) :
    cross (anchors x 4) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (4 : Fin 9))) = 0 := by
  change cross (anchors x 4) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (4 : Fin 27)) = 0
  rw [stress_divergence_at_4]
  have h := stress_identity_tangent_4_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]
private theorem stress_anchor_tangent_zero_5 (x : Params) (hk : KKT x) :
    cross (anchors x 5) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (5 : Fin 9))) = 0 := by
  change cross (anchors x 5) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (5 : Fin 27)) = 0
  rw [stress_divergence_at_5]
  have h := stress_identity_tangent_5_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_6 (x : Params) (hk : KKT x) :
    cross (anchors x 6) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (6 : Fin 9))) = 0 := by
  change cross (anchors x 6) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (6 : Fin 27)) = 0
  rw [stress_divergence_at_6]
  have h := stress_identity_tangent_6_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_7 (x : Params) (hk : KKT x) :
    cross (anchors x 7) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (7 : Fin 9))) = 0 := by
  change cross (anchors x 7) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (7 : Fin 27)) = 0
  rw [stress_divergence_at_7]
  have h := stress_identity_tangent_7_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]
private theorem stress_anchor_tangent_zero_8 (x : Params) (hk : KKT x) :
    cross (anchors x 8) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 (8 : Fin 9))) = 0 := by
  change cross (anchors x 8) (divergence stressSrc stressDst
    (weightedForce stressEdges (stressWeight x) (stressPosition x)) (8 : Fin 27)) = 0
  rw [stress_divergence_at_8]
  have h := stress_identity_tangent_8_0 x hk
  norm_num [weightedForce, stressEdges, stressWeight, stressWeightIndex, stressPosition, centersAt, anchors, activeWitnesses, vsmul, vsub, Fin.ext_iff,cross]; nlinarith only [h]

theorem stress_anchor_tangent_zero (x : Params) (hk : KKT x) (i : Fin 9) :
    cross (anchors x i) (divergence stressSrc stressDst
      (weightedForce stressEdges (stressWeight x) (stressPosition x))
        (Fin.castAdd 18 i)) = 0 := by
  fin_cases i
  · exact stress_anchor_tangent_zero_0 x hk
  · exact stress_anchor_tangent_zero_1 x hk
  · exact stress_anchor_tangent_zero_2 x hk
  · exact stress_anchor_tangent_zero_3 x hk
  · exact stress_anchor_tangent_zero_4 x hk
  · exact stress_anchor_tangent_zero_5 x hk
  · exact stress_anchor_tangent_zero_6 x hk
  · exact stress_anchor_tangent_zero_7 x hk
  · exact stress_anchor_tangent_zero_8 x hk

theorem stress_harmonic (x : Params) (hk : KKT x) (v : Fin 27)
    (hv : v ∉ stressAnchorSet) :
    divergence stressSrc stressDst (weightedForce stressEdges (stressWeight x)
      (stressPosition x)) v = (0,0) := by
  have h9 : 9 ≤ v.val := by simpa [stressAnchorSet] using hv
  let i : Fin 18 := ⟨v.val-9,by omega⟩
  have hi : Fin.natAdd 9 i = v := by apply Fin.ext; dsimp [i]; omega
  rw [← hi]
  exact stress_free_balance x hk i

/-- Exact minimality when the nine anchor values are fixed. The separate
whole-angle theorem must still compare DIFFERENT legal anchor tuples. -/
theorem same_anchor_energy_lower (x : Params) (hk : KKT x) (hx : RootBox x)
    (p : Fin 27 → Point)
    (ha : ∀ v ∈ stressAnchorSet, stressPosition x v = p v) :
    (x 0)^2 ≤ weightedEnergy stressEdges (stressWeight x) p := by
  rw [← stress_energy_eq_radius_sq x hk]
  apply weightedEnergy_le_of_harmonic stressEdges (stressWeight x)
    (stressPosition x) p stressAnchorSet
    (fun e => (stressWeight_positive x hx e).le) ha
  exact stress_harmonic x hk

end
end DiskCovering.N12.Lower.Candidate
