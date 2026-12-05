module

public import DiskCovering.N21.Lower.Candidate.Stress
meta import DiskCovering.N21.Lower.Candidate.Stress

@[expose] public section

/-! The physical endpoints and owners of each role in the actual rod table. -/

namespace DiskCovering.N21.Candidate.StationarityRoles
open scoped BigOperators
open Root

def roleEndpoint : Stress.RodRole → Fin 47
  | .inl (f, _) => Data.witnessNode f
  | .inr (j, _) => Data.anchorNode j

def roleCenter : Stress.RodRole → Fin 21
  | .inl (f, s) => Data.activeFace f s
  | .inr (j, s) => Data.boundaryPair j s

theorem actual_role_binding (k : Fin 68) :
    (Data.rod k).2 = roleEndpoint (Stress.rodRole k) ∧
    Data.supportedCenter (Data.rodCenterIndex k) = roleCenter (Stress.rodRole k) := by
  have h : ∀ k : Fin 68,
      (Data.rod k).2 = roleEndpoint (Stress.rodRole k) ∧
      Data.supportedCenter (Data.rodCenterIndex k) = roleCenter (Stress.rodRole k) := by
    native_decide
  exact h k

noncomputable def rolePoint : Stress.RodRole → Point
  | .inl (f, _) => Upper.witness f
  | .inr (j, _) => Upper.anchor j

noncomputable def roleForce (r : Stress.RodRole) : Point :=
  vsmul ((Stress.roleWeightExpr r).eval exactRoot)
    (vsub (centers (roleCenter r)) (rolePoint r))

theorem actual_force_role (k : Fin 68) :
    weightedForce Data.rod Stress.weight Stress.rootRealization k =
      roleForce (Stress.rodRole k) := by
  obtain ⟨he, hc⟩ := actual_role_binding k
  simp only [weightedForce, Stress.weight, Stress.weightExpr_role, roleForce,
    Stress.rootRealization, Data.rod, Bridge.realization_center, hc]
  rw [show Data.endpointNode (Data.rodEndpoint k) = roleEndpoint (Stress.rodRole k) from he]
  cases h : Stress.rodRole k with
  | inl p =>
    rcases p with ⟨f, s⟩
    simp [roleEndpoint, rolePoint, Bridge.realization_witness]
  | inr p =>
    rcases p with ⟨j, s⟩
    simp [roleEndpoint, rolePoint, Bridge.realization_anchor]

theorem endpoint_sum (v : Fin 47) (projection : Point → ℝ) :
    (∑ k : Fin 68, if (Data.rod k).2 = v then
      projection (weightedForce Data.rod Stress.weight Stress.rootRealization k) else 0) =
    ∑ r : Stress.RodRole, if roleEndpoint r = v then projection (roleForce r) else 0 := by
  let e : Fin 68 ≃ Stress.RodRole := Equiv.ofBijective Stress.rodRole Stress.rodRole_bijective
  apply Fintype.sum_equiv e
  intro k
  rw [actual_force_role, (actual_role_binding k).1]
  rfl

theorem center_ne_witness (i : Fin 20) (f : Fin 14) :
    Data.centerNode i ≠ Data.witnessNode f := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Data.centerNode, Data.witnessNode, Fin.val_mk] at hv
  have := i.isLt
  omega

theorem center_ne_anchor (i : Fin 20) (j : Fin 13) :
    Data.centerNode i ≠ Data.anchorNode j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Data.centerNode, Data.anchorNode, Fin.val_mk] at hv
  have := j.isLt
  omega

theorem witness_eq (f g : Fin 14) :
    Data.witnessNode f = Data.witnessNode g ↔ f = g := by
  simp [Data.witnessNode, Fin.ext_iff]

theorem anchor_eq (i j : Fin 13) :
    Data.anchorNode i = Data.anchorNode j ↔ i = j := by
  simp [Data.anchorNode, Fin.ext_iff]

theorem anchor_ne_witness (j : Fin 13) (f : Fin 14) :
    Data.anchorNode j ≠ Data.witnessNode f := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Data.anchorNode, Data.witnessNode, Fin.val_mk] at hv
  have := j.isLt
  omega

theorem witness_role_sum (f : Fin 14) (projection : Point → ℝ) :
    (∑ r : Stress.RodRole, if roleEndpoint r = Data.witnessNode f then
      projection (roleForce r) else 0) =
    ∑ s : Fin 3, projection (roleForce (.inl (f, s))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [roleEndpoint, witness_eq, anchor_ne_witness]

theorem anchor_role_sum (j : Fin 13) (projection : Point → ℝ) :
    (∑ r : Stress.RodRole, if roleEndpoint r = Data.anchorNode j then
      projection (roleForce r) else 0) =
    ∑ s : Fin 2, projection (roleForce (.inr (j, s))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [roleEndpoint, anchor_eq, Ne.symm (anchor_ne_witness _ _)]

/-- Sparse incidence index; checked against every entry of the physical table. -/
def incidentRods : Fin 20 → Finset (Fin 68) :=
  ![{0, 42, 44}, {1, 45, 48}, {6, 12, 49, 52}, {7, 53, 56},
    {18, 57, 60}, {24, 61, 64}, {25, 27, 30, 65, 66}, {9, 54, 58},
    {10, 15, 50, 55}, {3, 46, 51}, {4, 43, 47}, {19, 26, 31, 33},
    {11, 16, 21, 36}, {5, 17, 37}, {2, 13, 39}, {8, 14, 20, 40},
    {34, 38, 41}, {22, 28, 32, 35}, {23, 59, 62}, {29, 63, 67}]

theorem incidentRods_mem (i : Fin 20) (k : Fin 68) :
    k ∈ incidentRods i ↔ Data.rodCenterIndex k = i := by
  have h : ∀ i : Fin 20, ∀ k : Fin 68,
      k ∈ incidentRods i ↔ Data.rodCenterIndex k = i := by native_decide
  exact h i k

theorem sum_incident (i : Fin 20) (F : Fin 68 → ℝ) :
    (∑ k : Fin 68, if Data.rodCenterIndex k = i then F k else 0) =
      ∑ k ∈ incidentRods i, F k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [incidentRods_mem]

end DiskCovering.N21.Candidate.StationarityRoles
