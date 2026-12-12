module

public import DiskCovering.N21.Lower.Candidate.Stress
meta import DiskCovering.N21.Lower.Candidate.Stress

@[expose] public section

/-! The physical endpoints and owners of each role in the actual rod table. -/

namespace DiskCovering.N21.Lower.Candidate.StationarityRoles
open Energy.Graph (weightedForce)
open Geometry.Basic (vsmul vsub)
open scoped BigOperators
open Root

def roleEndpoint : DiskCovering.N21.Lower.Candidate.Stress.RodRole → Fin 47
  | .inl (f, _) => DiskCovering.N21.Lower.Candidate.Data.witnessNode f
  | .inr (j, _) => DiskCovering.N21.Lower.Candidate.Data.anchorNode j

def roleCenter : DiskCovering.N21.Lower.Candidate.Stress.RodRole → Fin 21
  | .inl (f, s) => DiskCovering.N21.Lower.Candidate.Data.activeFace f s
  | .inr (j, s) => DiskCovering.N21.Lower.Candidate.Data.boundaryPair j s

theorem actual_role_binding (k : Fin 68) :
    (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = roleEndpoint (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) ∧
    DiskCovering.N21.Lower.Candidate.Data.supportedCenter (DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k) = roleCenter (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) := by
  have h : ∀ k : Fin 68,
      (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = roleEndpoint (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) ∧
      DiskCovering.N21.Lower.Candidate.Data.supportedCenter (DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k) = roleCenter (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) := by
    native_decide
  exact h k

noncomputable def rolePoint : DiskCovering.N21.Lower.Candidate.Stress.RodRole → Point
  | .inl (f, _) => Root.Upper.witness f
  | .inr (j, _) => Root.Upper.anchor j

noncomputable def roleForce (r : DiskCovering.N21.Lower.Candidate.Stress.RodRole) : Point :=
  vsmul ((DiskCovering.N21.Lower.Candidate.Stress.roleWeightExpr r).eval exactRoot)
    (vsub (centers (roleCenter r)) (rolePoint r))

theorem actual_force_role (k : Fin 68) :
    weightedForce DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight DiskCovering.N21.Lower.Candidate.Stress.rootRealization k =
      roleForce (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) := by
  obtain ⟨he, hc⟩ := actual_role_binding k
  simp only [weightedForce, DiskCovering.N21.Lower.Candidate.Stress.weight, DiskCovering.N21.Lower.Candidate.Stress.weightExpr_role, roleForce,
    DiskCovering.N21.Lower.Candidate.Stress.rootRealization, DiskCovering.N21.Lower.Candidate.Data.rod, DiskCovering.N21.Lower.Candidate.Bridge.realization_center, hc]
  rw [show DiskCovering.N21.Lower.Candidate.Data.endpointNode (DiskCovering.N21.Lower.Candidate.Data.rodEndpoint k) = roleEndpoint (DiskCovering.N21.Lower.Candidate.Stress.rodRole k) from he]
  cases h : DiskCovering.N21.Lower.Candidate.Stress.rodRole k with
  | inl p =>
    rcases p with ⟨f, s⟩
    simp [roleEndpoint, rolePoint, DiskCovering.N21.Lower.Candidate.Bridge.realization_witness]
  | inr p =>
    rcases p with ⟨j, s⟩
    simp [roleEndpoint, rolePoint, DiskCovering.N21.Lower.Candidate.Bridge.realization_anchor]

theorem endpoint_sum (v : Fin 47) (projection : Point → ℝ) :
    (∑ k : Fin 68, if (DiskCovering.N21.Lower.Candidate.Data.rod k).2 = v then
      projection (weightedForce DiskCovering.N21.Lower.Candidate.Data.rod DiskCovering.N21.Lower.Candidate.Stress.weight DiskCovering.N21.Lower.Candidate.Stress.rootRealization k) else 0) =
    ∑ r : DiskCovering.N21.Lower.Candidate.Stress.RodRole, if roleEndpoint r = v then projection (roleForce r) else 0 := by
  let e : Fin 68 ≃ DiskCovering.N21.Lower.Candidate.Stress.RodRole := Equiv.ofBijective DiskCovering.N21.Lower.Candidate.Stress.rodRole DiskCovering.N21.Lower.Candidate.Stress.rodRole_bijective
  apply Fintype.sum_equiv e
  intro k
  rw [actual_force_role, (actual_role_binding k).1]
  rfl

theorem center_ne_witness (i : Fin 20) (f : Fin 14) :
    DiskCovering.N21.Lower.Candidate.Data.centerNode i ≠ DiskCovering.N21.Lower.Candidate.Data.witnessNode f := by
  intro h
  have hv := congrArg Fin.val h
  simp only [DiskCovering.N21.Lower.Candidate.Data.centerNode, DiskCovering.N21.Lower.Candidate.Data.witnessNode, Fin.val_mk] at hv
  have := i.isLt
  omega

theorem center_ne_anchor (i : Fin 20) (j : Fin 13) :
    DiskCovering.N21.Lower.Candidate.Data.centerNode i ≠ DiskCovering.N21.Lower.Candidate.Data.anchorNode j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [DiskCovering.N21.Lower.Candidate.Data.centerNode, DiskCovering.N21.Lower.Candidate.Data.anchorNode, Fin.val_mk] at hv
  have := j.isLt
  omega

theorem witness_eq (f g : Fin 14) :
    DiskCovering.N21.Lower.Candidate.Data.witnessNode f = DiskCovering.N21.Lower.Candidate.Data.witnessNode g ↔ f = g := by
  simp [DiskCovering.N21.Lower.Candidate.Data.witnessNode, Fin.ext_iff]

theorem anchor_eq (i j : Fin 13) :
    DiskCovering.N21.Lower.Candidate.Data.anchorNode i = DiskCovering.N21.Lower.Candidate.Data.anchorNode j ↔ i = j := by
  simp [DiskCovering.N21.Lower.Candidate.Data.anchorNode, Fin.ext_iff]

theorem anchor_ne_witness (j : Fin 13) (f : Fin 14) :
    DiskCovering.N21.Lower.Candidate.Data.anchorNode j ≠ DiskCovering.N21.Lower.Candidate.Data.witnessNode f := by
  intro h
  have hv := congrArg Fin.val h
  simp only [DiskCovering.N21.Lower.Candidate.Data.anchorNode, DiskCovering.N21.Lower.Candidate.Data.witnessNode, Fin.val_mk] at hv
  have := j.isLt
  omega

theorem witness_role_sum (f : Fin 14) (projection : Point → ℝ) :
    (∑ r : DiskCovering.N21.Lower.Candidate.Stress.RodRole, if roleEndpoint r = DiskCovering.N21.Lower.Candidate.Data.witnessNode f then
      projection (roleForce r) else 0) =
    ∑ s : Fin 3, projection (roleForce (.inl (f, s))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [roleEndpoint, witness_eq, anchor_ne_witness]

theorem anchor_role_sum (j : Fin 13) (projection : Point → ℝ) :
    (∑ r : DiskCovering.N21.Lower.Candidate.Stress.RodRole, if roleEndpoint r = DiskCovering.N21.Lower.Candidate.Data.anchorNode j then
      projection (roleForce r) else 0) =
    ∑ s : Fin 2, projection (roleForce (.inr (j, s))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [roleEndpoint, anchor_eq, Ne.symm (anchor_ne_witness _ _)]

/-- Sparse incidence index; checked against every entry of the physical table. -/
def incidentRodsImpl : Fin 20 → Finset (Fin 68) := (fun k => match k.val with
  | 0 => {0, 42, 44}
  | 1 => {1, 45, 48}
  | 2 => {6, 12, 49, 52}
  | 3 => {7, 53, 56}
  | 4 => {18, 57, 60}
  | 5 => {24, 61, 64}
  | 6 => {25, 27, 30, 65, 66}
  | 7 => {9, 54, 58}
  | 8 => {10, 15, 50, 55}
  | 9 => {3, 46, 51}
  | 10 => {4, 43, 47}
  | 11 => {19, 26, 31, 33}
  | 12 => {11, 16, 21, 36}
  | 13 => {5, 17, 37}
  | 14 => {2, 13, 39}
  | 15 => {8, 14, 20, 40}
  | 16 => {34, 38, 41}
  | 17 => {22, 28, 32, 35}
  | 18 => {23, 59, 62}
  | _ => {29, 63, 67})
@[simp] theorem incidentRodsImpl_0 : incidentRodsImpl 0 = {0, 42, 44} := rfl
@[simp] theorem incidentRodsImpl_1 : incidentRodsImpl 1 = {1, 45, 48} := rfl
@[simp] theorem incidentRodsImpl_2 : incidentRodsImpl 2 = {6, 12, 49, 52} := rfl
@[simp] theorem incidentRodsImpl_3 : incidentRodsImpl 3 = {7, 53, 56} := rfl
@[simp] theorem incidentRodsImpl_4 : incidentRodsImpl 4 = {18, 57, 60} := rfl
@[simp] theorem incidentRodsImpl_5 : incidentRodsImpl 5 = {24, 61, 64} := rfl
@[simp] theorem incidentRodsImpl_6 : incidentRodsImpl 6 = {25, 27, 30, 65, 66} := rfl
@[simp] theorem incidentRodsImpl_7 : incidentRodsImpl 7 = {9, 54, 58} := rfl
@[simp] theorem incidentRodsImpl_8 : incidentRodsImpl 8 = {10, 15, 50, 55} := rfl
@[simp] theorem incidentRodsImpl_9 : incidentRodsImpl 9 = {3, 46, 51} := rfl
@[simp] theorem incidentRodsImpl_10 : incidentRodsImpl 10 = {4, 43, 47} := rfl
@[simp] theorem incidentRodsImpl_11 : incidentRodsImpl 11 = {19, 26, 31, 33} := rfl
@[simp] theorem incidentRodsImpl_12 : incidentRodsImpl 12 = {11, 16, 21, 36} := rfl
@[simp] theorem incidentRodsImpl_13 : incidentRodsImpl 13 = {5, 17, 37} := rfl
@[simp] theorem incidentRodsImpl_14 : incidentRodsImpl 14 = {2, 13, 39} := rfl
@[simp] theorem incidentRodsImpl_15 : incidentRodsImpl 15 = {8, 14, 20, 40} := rfl
@[simp] theorem incidentRodsImpl_16 : incidentRodsImpl 16 = {34, 38, 41} := rfl
@[simp] theorem incidentRodsImpl_17 : incidentRodsImpl 17 = {22, 28, 32, 35} := rfl
@[simp] theorem incidentRodsImpl_18 : incidentRodsImpl 18 = {23, 59, 62} := rfl
@[simp] theorem incidentRodsImpl_19 : incidentRodsImpl 19 = {29, 63, 67} := rfl
def incidentRods : Fin 20 → Finset (Fin 68) := incidentRodsImpl

theorem incidentRods_mem (i : Fin 20) (k : Fin 68) :
    k ∈ incidentRods i ↔ DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i := by
  have h : ∀ i : Fin 20, ∀ k : Fin 68,
      k ∈ incidentRods i ↔ DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i := by native_decide
  exact h i k

theorem sum_incident (i : Fin 20) (F : Fin 68 → ℝ) :
    (∑ k : Fin 68, if DiskCovering.N21.Lower.Candidate.Data.rodCenterIndex k = i then F k else 0) =
      ∑ k ∈ incidentRods i, F k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [incidentRods_mem]

end DiskCovering.N21.Lower.Candidate.StationarityRoles
