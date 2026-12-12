module

public import DiskCovering.N18.Lower.Classification.PhysicalAngleBase
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

/-! Integer lifts of cyclic anchor turns, independent of finite window checks. -/

namespace DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase

open Geometry.UnitDiskVoronoi
noncomputable section


theorem cyclicIndex_decompose {B : Nat} (hB : 0<B) (z : Int) :
    z=((cyclicIndex B hB z).val : Int)+(z/(B : Int))*(B : Int) := by
  have hn : 0≤z%(B : Int) :=
    Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt hB)
  change z=(((z%(B : Int)).toNat : Nat) : Int)+(z/(B : Int))*(B : Int)
  rw [Int.toNat_of_nonneg hn]
  have h := Int.emod_add_mul_ediv z (B : Int)
  nlinarith

theorem liftTurn_nat_le {B : Nat} (hB : 0<B) (theta : Fin B → ℝ)
    (n : Nat) (hn : n≤B) :
    liftTurn hB theta (n : Int)=turnsOfAnchors hB theta ⟨n,by omega⟩ := by
  by_cases hlt : n<B
  · rw [liftTurn_at_fin hB theta ⟨n,hlt⟩]
    simp [turnsOfAnchors,hlt]
  · have heq : n=B := by omega
    subst n
    have hp := liftTurn_add_one_period hB theta 0
    simp only [Int.zero_add] at hp
    have hz := liftTurn_at_fin hB theta ⟨0,hB⟩
    change liftTurn hB theta 0 = theta ⟨0,hB⟩ at hz
    rw [hp,hz]
    simp [turnsOfAnchors]

theorem liftTurn_step {B : Nat} (hB : 0<B) (theta : Fin B → ℝ) (z : Int) :
    liftTurn hB theta (z+1)-liftTurn hB theta z=
      successorGap hB theta (cyclicIndex B hB z) := by
  let i := cyclicIndex B hB z
  let q : Int := z/(B : Int)
  have hd := cyclicIndex_decompose hB z
  have hz : z=(i.val : Int)+q*(B : Int) := hd
  have hs : z+1=((i.val+1 : Nat) : Int)+q*(B : Int) := by
    push_cast
    linarith
  have hcyc : cyclicIndex B hB ((i.val : Int)+q*(B : Int))=i := by
    rw [← hz]
  rw [hs,hz,liftTurn_add_periods,liftTurn_add_periods,
    liftTurn_nat_le hB theta (i.val+1) (by have := i.isLt; omega),
    liftTurn_at_fin]
  rw [hcyc]
  have hsucc : (⟨i.val+1,by omega⟩ : Fin (B+1)) = i.succ := Fin.ext rfl
  rw [hsucc]
  dsimp [successorGap]
  ring

theorem boundaryPoint_liftTurn {B : Nat} (hB : 0<B) (theta : Fin B → ℝ) (z : Int) :
    boundaryPoint (liftTurn hB theta z)=boundaryPoint (theta (cyclicIndex B hB z)) :=
  Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift _ _


end
end DiskCovering.N18.Lower.Classification.Census.PhysicalAngleBase
