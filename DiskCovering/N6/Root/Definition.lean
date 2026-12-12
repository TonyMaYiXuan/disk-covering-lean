module

public import DiskCovering.N6.Root.Binding

@[expose] public section

namespace DiskCovering.N6.Root
open Exact.Root (exists_unique_zero_of_contraction preconditioned)
open DiskCovering.N6.Root.RootCircuit Derivatives.RootCircuit Ranges.RootCircuit
open scoped NNReal

noncomputable def rootPreconditioner : Point3 →ₗ[ℝ] Point3 where
  toFun p := (((a00 : ℝ)*p.1.1+(a01 : ℝ)*p.1.2+(a02 : ℝ)*p.2,
               (a10 : ℝ)*p.1.1+(a11 : ℝ)*p.1.2+(a12 : ℝ)*p.2),
               (a20 : ℝ)*p.1.1+(a21 : ℝ)*p.1.2+(a22 : ℝ)*p.2)
  map_add' p q := by ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a p := by
    change (((a00 : ℝ)*(a*p.1.1)+(a01 : ℝ)*(a*p.1.2)+(a02 : ℝ)*(a*p.2),
             (a10 : ℝ)*(a*p.1.1)+(a11 : ℝ)*(a*p.1.2)+(a12 : ℝ)*(a*p.2)),
             (a20 : ℝ)*(a*p.1.1)+(a21 : ℝ)*(a*p.1.2)+(a22 : ℝ)*(a*p.2)) =
           ((a*((a00 : ℝ)*p.1.1+(a01 : ℝ)*p.1.2+(a02 : ℝ)*p.2),
             a*((a10 : ℝ)*p.1.1+(a11 : ℝ)*p.1.2+(a12 : ℝ)*p.2)),
             a*((a20 : ℝ)*p.1.1+(a21 : ℝ)*p.1.2+(a22 : ℝ)*p.2))
    ext <;> ring

def determinant : ℝ :=
  (a00 : ℝ)*((a11 : ℝ)*(a22 : ℝ)-(a12 : ℝ)*(a21 : ℝ)) -
  (a01 : ℝ)*((a10 : ℝ)*(a22 : ℝ)-(a12 : ℝ)*(a20 : ℝ)) +
  (a02 : ℝ)*((a10 : ℝ)*(a21 : ℝ)-(a11 : ℝ)*(a20 : ℝ))

theorem rootPreconditioner_injective : Function.Injective rootPreconditioner := by
  have hdet : determinant ≠ 0 := by norm_num [determinant,a00,a01,a02,a10,a11,a12,a20,a21,a22]
  intro p q hpq
  have hx := congrArg (fun z : Point3 => z.1.1) hpq
  have hy := congrArg (fun z : Point3 => z.1.2) hpq
  have hz := congrArg (fun z : Point3 => z.2) hpq
  change (a00:ℝ)*p.1.1+(a01:ℝ)*p.1.2+(a02:ℝ)*p.2 =
    (a00:ℝ)*q.1.1+(a01:ℝ)*q.1.2+(a02:ℝ)*q.2 at hx
  change (a10:ℝ)*p.1.1+(a11:ℝ)*p.1.2+(a12:ℝ)*p.2 =
    (a10:ℝ)*q.1.1+(a11:ℝ)*q.1.2+(a12:ℝ)*q.2 at hy
  change (a20:ℝ)*p.1.1+(a21:ℝ)*p.1.2+(a22:ℝ)*p.2 =
    (a20:ℝ)*q.1.1+(a21:ℝ)*q.1.2+(a22:ℝ)*q.2 at hz
  have h0 : determinant*(p.1.1-q.1.1) = 0 := by
    unfold determinant
    linear_combination ((a11:ℝ)*(a22:ℝ)-(a12:ℝ)*(a21:ℝ))*hx +
      ((a02:ℝ)*(a21:ℝ)-(a01:ℝ)*(a22:ℝ))*hy +
      ((a01:ℝ)*(a12:ℝ)-(a02:ℝ)*(a11:ℝ))*hz
  have h1 : determinant*(p.1.2-q.1.2) = 0 := by
    unfold determinant
    linear_combination ((a12:ℝ)*(a20:ℝ)-(a10:ℝ)*(a22:ℝ))*hx +
      ((a00:ℝ)*(a22:ℝ)-(a02:ℝ)*(a20:ℝ))*hy +
      ((a02:ℝ)*(a10:ℝ)-(a00:ℝ)*(a12:ℝ))*hz
  have h2 : determinant*(p.2-q.2) = 0 := by
    unfold determinant
    linear_combination ((a10:ℝ)*(a21:ℝ)-(a11:ℝ)*(a20:ℝ))*hx +
      ((a01:ℝ)*(a20:ℝ)-(a00:ℝ)*(a21:ℝ))*hy +
      ((a00:ℝ)*(a11:ℝ)-(a01:ℝ)*(a10:ℝ))*hz
  exact Prod.ext (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdet))

noncomputable def rootMap : Point3 → Point3 := preconditioned rootSystem rootPreconditioner

theorem rootMap_coordinates (p : Point3) (hp : InRootBox p) :
    rootMap p = ((T0 p,T1 p),T2 p) := by
  ext <;> simp only [rootMap,preconditioned,rootSystem,rootPreconditioner,LinearMap.coe_mk,
    AddHom.coe_mk,Prod.fst_sub,Prod.snd_sub,T0_formula,T1_formula,T2_formula,
    F0_binding,F1_binding p hp,F2_binding p hp]

theorem rootCenter_mem : InRootBox rootCenter := by
  unfold InRootBox Box3 rootCenter rootLower rootUpper
  norm_num [boxRadius,Rat.cast_add,Rat.cast_sub]

theorem rootMap_lipschitz {p q : Point3} (hp : InRootBox p) (hq : InRootBox q) :
    ‖rootMap p-rootMap q‖ ≤ (1:ℝ)/100*‖p-q‖ := by
  have h0 := box3_lipschitz (lo := rootLower) (hi := rootUpper)
    (f := T0) (d0 := D00) (d1 := D01) (d2 := D02) (M := (1:ℝ)/300)
    (by norm_num) T0_deriv0 T0_deriv1 T0_deriv2 D00_bound D01_bound D02_bound hp hq
  have h1 := box3_lipschitz (lo := rootLower) (hi := rootUpper)
    (f := T1) (d0 := D10) (d1 := D11) (d2 := D12) (M := (1:ℝ)/300)
    (by norm_num) T1_deriv0 T1_deriv1 T1_deriv2 D10_bound D11_bound D12_bound hp hq
  have h2 := box3_lipschitz (lo := rootLower) (hi := rootUpper)
    (f := T2) (d0 := D20) (d1 := D21) (d2 := D22) (M := (1:ℝ)/300)
    (by norm_num) T2_deriv0 T2_deriv1 T2_deriv2 D20_bound D21_bound D22_bound hp hq
  rw [rootMap_coordinates p hp,rootMap_coordinates q hq,norm_prod_le_iff]
  constructor
  · rw [norm_prod_le_iff]
    constructor <;> simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    · linarith only [h0]
    · linarith only [h1]
  · simp only [Prod.snd_sub,Real.norm_eq_abs]
    linarith only [h2]

theorem rootMap_center : ‖rootMap rootCenter-rootCenter‖ ≤ (boxRadius:ℝ)/100 := by
  rw [rootMap_coordinates rootCenter rootCenter_mem,norm_prod_le_iff]
  constructor
  · rw [norm_prod_le_iff]
    exact ⟨T0_center,T1_center⟩
  · exact T2_center

theorem rootMap_maps : Set.MapsTo rootMap (Box3 rootLower rootUpper)
    (Box3 rootLower rootUpper) := by
  intro p hp
  have hdist : ‖p-rootCenter‖ ≤ (boxRadius:ℝ) := by
    apply box3_norm_le
    simpa only [rootLower,rootUpper,rootCenter,Rat.cast_sub,Rat.cast_add] using hp
  have hl := rootMap_lipschitz hp rootCenter_mem
  have htri := norm_sub_le_norm_sub_add_norm_sub (rootMap p) (rootMap rootCenter) rootCenter
  have hmul := mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤ 1/100)
  have hnorm : ‖rootMap p-rootCenter‖ ≤ (boxRadius:ℝ) := by
    have heps : (0:ℝ) ≤ boxRadius := by norm_num [boxRadius]
    linarith [rootMap_center]
  have hm := box3_mem_of_norm_le hnorm
  simpa only [rootLower,rootUpper,rootCenter,Rat.cast_sub,Rat.cast_add] using hm

theorem rootMap_contracting :
    ContractingWith (1/100 : ℝ≥0) (rootMap_maps.restrict rootMap _ _) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro p q
  change dist (rootMap p.val) (rootMap q.val) ≤ (↑(1/100 : ℝ≥0))*dist p.val q.val
  simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
    rootMap_lipschitz p.property q.property

/-- Existence and uniqueness of the actual stationary system inside the retained box. -/
theorem stationary_root_exists_unique :
    ∃! p : Point3, InRootBox p ∧ rootSystem p = 0 := by
  obtain ⟨p,hp,hunique⟩ := exists_unique_zero_of_contraction rootSystem rootPreconditioner
    rootPreconditioner_injective (Box3 rootLower rootUpper) (1/100)
    (box3_complete _ _) rootMap_maps rootMap_contracting ⟨rootCenter,rootCenter_mem⟩
  refine ⟨p.val,⟨p.property,hp⟩,?_⟩
  intro q hq
  exact congrArg Subtype.val (hunique ⟨q,hq.1⟩ hq.2)

noncomputable def exactRoot : Point3 := Classical.choose stationary_root_exists_unique

theorem exactRoot_mem : InRootBox exactRoot :=
  (Classical.choose_spec stationary_root_exists_unique).1.1

theorem exactRoot_zero : rootSystem exactRoot = 0 :=
  (Classical.choose_spec stationary_root_exists_unique).1.2

noncomputable def radius : ℝ := exactRoot.2

end DiskCovering.N6.Root
