module

public import DiskCovering.N16.Root.Binding
public import DiskCovering.Exact.Root.BoxContraction
public import DiskCovering.N16.Root.RectangleContraction

@[expose] public section

namespace DiskCovering.N16.Root
open Exact.Root (exists_unique_zero_of_contraction preconditioned)
open DiskCovering.N16.Root.Circuit Derivatives.Circuit Ranges.Circuit
open scoped NNReal

noncomputable def rootCenter : Point := (tCenter,RCenter)
noncomputable def rootLower : Point :=
  (((tCenter-boxRadius : ℚ) : ℝ),((RCenter-boxRadius : ℚ) : ℝ))
noncomputable def rootUpper : Point :=
  (((tCenter+boxRadius : ℚ) : ℝ),((RCenter+boxRadius : ℚ) : ℝ))

theorem root_rectangle_iff (p : Point) :
    p ∈ Rectangle rootLower rootUpper ↔ InRootBox p.1 p.2 := Iff.rfl

theorem rootCenter_mem : InRootBox rootCenter.1 rootCenter.2 := by
  unfold InRootBox rootCenter
  norm_num [boxRadius, Rat.cast_add, Rat.cast_sub]

noncomputable def rootSystem (p : Point) : Point := (F p.1 p.2,Ft p)

noncomputable def rootPreconditioner : Point →ₗ[ℝ] Point where
  toFun p := ((a00 : ℝ)*p.1+(a01 : ℝ)*p.2,
    (a10 : ℝ)*p.1+(a11 : ℝ)*p.2)
  map_add' p q := by ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a p := by
    change ((a00 : ℝ)*(a*p.1)+(a01 : ℝ)*(a*p.2),
      (a10 : ℝ)*(a*p.1)+(a11 : ℝ)*(a*p.2)) =
      (a*((a00 : ℝ)*p.1+(a01 : ℝ)*p.2),a*((a10 : ℝ)*p.1+(a11 : ℝ)*p.2))
    ext <;> ring

theorem rootPreconditioner_injective : Function.Injective rootPreconditioner := by
  have hdet : (a00 : ℝ)*(a11 : ℝ)-(a01 : ℝ)*(a10 : ℝ) ≠ 0 := by
    norm_num [a00,a01,a10,a11]
  intro p q hpq
  have hx := congrArg Prod.fst hpq
  have hy := congrArg Prod.snd hpq
  change (a00 : ℝ)*p.1+(a01 : ℝ)*p.2 = (a00 : ℝ)*q.1+(a01 : ℝ)*q.2 at hx
  change (a10 : ℝ)*p.1+(a11 : ℝ)*p.2 = (a10 : ℝ)*q.1+(a11 : ℝ)*q.2 at hy
  have he1 : ((a00 : ℝ)*(a11 : ℝ)-(a01 : ℝ)*(a10 : ℝ))*(p.1-q.1) = 0 := by
    linear_combination (a11 : ℝ)*hx-(a01 : ℝ)*hy
  have he2 : ((a00 : ℝ)*(a11 : ℝ)-(a01 : ℝ)*(a10 : ℝ))*(p.2-q.2) = 0 := by
    linear_combination (a00 : ℝ)*hy-(a10 : ℝ)*hx
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp he1).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_left hdet))

noncomputable def rootMap : Point → Point := preconditioned rootSystem rootPreconditioner

theorem rootMap_coordinates (p : Point) : rootMap p = (T0 p,T1 p) := by
  ext <;>
    simp only [rootMap,preconditioned,rootSystem,rootPreconditioner,LinearMap.coe_mk,
      AddHom.coe_mk,Prod.fst_sub,Prod.snd_sub,T0_formula,T1_formula]

theorem rootMap_lipschitz {p q : Point}
    (hp : InRootBox p.1 p.2) (hq : InRootBox q.1 q.2) :
    ‖rootMap p-rootMap q‖ ≤ (1:ℝ)/50*‖p-q‖ := by
  have h0 := rectangle_lipschitz (lo := rootLower) (hi := rootUpper)
    (f := T0) (dt := D00) (dr := D01) (M := (1:ℝ)/100)
    (by norm_num) T0_deriv0 T0_deriv1 D00_bound D01_bound hp hq
  have h1 := rectangle_lipschitz (lo := rootLower) (hi := rootUpper)
    (f := T1) (dt := D10) (dr := D11) (M := (1:ℝ)/100)
    (by norm_num) T1_deriv0 T1_deriv1 D10_bound D11_bound hp hq
  rw [rootMap_coordinates p,rootMap_coordinates q,norm_prod_le_iff]
  constructor <;> simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  · linarith only [h0]
  · linarith only [h1]

theorem rootMap_center : ‖rootMap rootCenter-rootCenter‖ ≤ (boxRadius:ℝ)/100 := by
  rw [rootMap_coordinates,norm_prod_le_iff]
  exact ⟨T0_center,T1_center⟩

theorem rootMap_maps : Set.MapsTo rootMap (Rectangle rootLower rootUpper)
    (Rectangle rootLower rootUpper) := by
  intro p hp
  have hdist : ‖p-rootCenter‖ ≤ (boxRadius:ℝ) := by
    apply rectangle_norm_le
    simpa only [rootLower,rootUpper,rootCenter,Rat.cast_sub,Rat.cast_add] using hp
  have hl := rootMap_lipschitz hp rootCenter_mem
  have htri := norm_sub_le_norm_sub_add_norm_sub (rootMap p) (rootMap rootCenter) rootCenter
  have heps : (0:ℝ) ≤ boxRadius := by norm_num [boxRadius]
  have hmul := mul_le_mul_of_nonneg_left hdist (by norm_num : (0:ℝ) ≤ 1/50)
  have hnorm : ‖rootMap p-rootCenter‖ ≤ (boxRadius:ℝ) := by
    linarith [rootMap_center]
  have hm := rectangle_mem_of_norm_le hnorm
  simpa only [rootLower,rootUpper,rootCenter,Rat.cast_sub,Rat.cast_add] using hm

theorem rootMap_contracting :
    ContractingWith (1/50 : ℝ≥0) (rootMap_maps.restrict rootMap _ _) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro p q
  change dist (rootMap p.val) (rootMap q.val) ≤ (↑(1/50 : ℝ≥0))*dist p.val q.val
  simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
    rootMap_lipschitz p.property q.property

theorem rootSystem_zero_iff {p : Point} (hp : InRootBox p.1 p.2) :
    rootSystem p = 0 ↔ Stationary p.1 p.2 := by
  simp only [rootSystem,Prod.mk_eq_zero,Ft_binding p hp,Stationary]

/-- Existence and uniqueness of the actual stationary pair in the original
10⁻⁶⁰ rational box, proved from analytic derivatives and checked arithmetic. -/
theorem stationary_pair_exists_unique :
    ∃! p : Point, InRootBox p.1 p.2 ∧ Stationary p.1 p.2 := by
  obtain ⟨p,hp,hunique⟩ := exists_unique_zero_of_contraction rootSystem rootPreconditioner
    rootPreconditioner_injective (Rectangle rootLower rootUpper) (1/50)
    (rectangle_complete _ _) rootMap_maps rootMap_contracting ⟨rootCenter,rootCenter_mem⟩
  refine ⟨p.val,⟨p.property,(rootSystem_zero_iff p.property).mp hp⟩,?_⟩
  intro q hq
  have he := hunique ⟨q,hq.1⟩ ((rootSystem_zero_iff hq.1).mpr hq.2)
  exact congrArg Subtype.val he

end DiskCovering.N16.Root

namespace DiskCovering.N16.Root
open Root

noncomputable def exactRoot : ExactRoot :=
  let p := Classical.choose stationary_pair_exists_unique
  let h := (Classical.choose_spec stationary_pair_exists_unique).1
  ⟨p.1,p.2,h.1,h.2⟩

section

theorem exactRoot_unique (root : ExactRoot) : root.t = exactRoot.t ∧ root.R = exactRoot.R := by
  have he := (Classical.choose_spec stationary_pair_exists_unique).2 (root.t,root.R)
    ⟨root.inBox,root.stationary⟩
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩


end
end DiskCovering.N16.Root
