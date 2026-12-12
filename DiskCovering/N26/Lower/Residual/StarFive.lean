module

public import DiskCovering.N26.Lower.Residual.StarFiveBudget
public import DiskCovering.N26.Lower.Residual.StarFiveData

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (length length_sq)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem source_row {z : Fin D.m} (hz : deepSites D.center={z}) (i : Fin C.cycle.length)
    (d : Bool) {m : ℕ} (hM : m=1 ∨ m=2) :
    let j := shellSlot C i d
    angle (witness C i) (site C j)+shellCharge C z j+ownerCost (ownerRadius (D:=D) (ownerLabel C i))/m
      ≤(shellLimit (nearFlag C z j):ℝ)+(if m=2 then (repeatFix:ℝ)/2 else 0) := by
  have row := verifyCode_sound Envelope.FiveData.accepted (originalAssociation C hz i d) hM
  dsimp [Envelope.Association.value,originalAssociation,Envelope.Association.star,shellCharge,testCost,deepCost,nearFlag,
    deepDist,shellRadius] at row ⊢
  rw [length_sq] at row
  simp only [decide_eq_true_eq] at row
  convert row using 1
  ring

private theorem cap_sum {z : Fin D.m} (m : Finset (Fin C.cycle.length))
    (bind : m.image C.cycle.vertex = neighbors D.center z) (five : m.card=5)
    (eight : C.cycle.length=8) :
    (∑ i,(shellLimit (nearFlag C z i):ℝ))=5*(ordinaryNear:ℝ)+3*(ordinaryFar:ℝ) := by
  have turn (i : Fin C.cycle.length) : C.cycle.vertex i∈neighbors D.center z ↔ i∈m := by
    rw [←bind]
    constructor
    · intro hf
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hf
      exact C.cycle.vertex_injective he ▸ hj
    · exact Finset.mem_image_of_mem _
  have h1 : (∑ i∈m,(shellLimit (nearFlag C z i):ℝ))=5*(ordinaryNear:ℝ) := by
    calc
      _=∑ _i∈m,(ordinaryNear:ℝ) := Finset.sum_congr rfl (fun i hi => by simp [nearFlag,turn i,hi,shellLimit])
      _=_ := by simp [five]
  have rest : (Finset.univ \ m).card=3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ m),Finset.card_univ,Fintype.card_fin]
    omega
  have h2 : (∑ i∈Finset.univ \ m,(shellLimit (nearFlag C z i):ℝ))=3*(ordinaryFar:ℝ) := by
    calc
      _=∑ _i∈Finset.univ \ m,(ordinaryFar:ℝ) := Finset.sum_congr rfl
        (fun i hi => by simp [nearFlag,turn i,(Finset.mem_sdiff.mp hi).2,shellLimit])
      _=_ := by simp [rest]
  have sp := Finset.sum_sdiff (f:=fun i => (shellLimit (nearFlag C z i):ℝ)) (Finset.subset_univ m)
  linarith only [sp,h1,h2]

theorem five_impossible (hm : D.m=26) (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (five : (neighbors D.center z).card=5) : False := by
  obtain ⟨eight,hK⟩ := (shell_cases C hm).2.2.2 hb
  obtain ⟨mask,bind,_,_,_⟩ := seventeen_deep_mask D le_rfl C z eight hz shell
  let own := ownerLabel C
  let K := (used own).card
  let N := fun i => multiplicity own (own i)
  let pc := fun o : Fin D.B => ownerCost (ownerRadius (D:=D) o)
  let H := fun i : Fin C.cycle.length => (shellLimit (nearFlag C z i):ℝ)
  let credit := fun i : Fin C.cycle.length => if N i=2 then (repeatFix:ℝ)/2 else 0
  have casesK : K=7 ∨ K=8 := hK.imp And.left And.left
  have length : Fintype.card (Fin C.cycle.length)=8 := by simp [eight]
  have one : Fintype.card (Fin C.cycle.length)≤(used own).card+1 := by change _≤K+1; omega
  have mult (i : Fin C.cycle.length) : N i=1 ∨ N i=2 := mult_le_two own one (used_mem own i)
  have fund := endpoint_winding C
  have m5 : mask.card=5 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at five; exact five
  have unit := cap_sum C mask bind m5 eight
  have near : neighbors D.center z ⊆ Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ mask)
  have lower := all_prices_lower C hz shell near
  have row (i : Fin C.cycle.length) :
      (angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i)))+
      (shellCharge C z i+shellCharge C z (finRotate _ i))+2*(pc (own i)/N i)≤
      (H i+H (finRotate _ i))+2*credit i := by
    have l := source_row C hz i false (mult i)
    have r := source_row C hz i true (mult i)
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l r
    change _≤_ at l r
    dsimp only [H,pc,credit,own,N] at ⊢
    linarith only [l,r]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp] at sum
  have hpay : (∑ i, pc (own i)/(N i:ℝ)) = ∑ o ∈ used own, pc o := split_owner_cost own pc
  rw [hpay] at sum
  rw [Finset.sum_add_distrib] at fund
  have cre (i : Fin C.cycle.length) : credit i=
      (repeatFix:ℝ)/2*(if multiplicity own (own i)=2 then (1:ℝ) else 0) := by
    simp only [credit,N]; split_ifs <;> ring
  have repay : (∑ i,credit i)=(repeatFix:ℝ)*(8-(K:ℝ)) := by
    simp_rw [cre]
    rw [←Finset.mul_sum,repeated_count own one,length]
    dsimp [K]; push_cast; ring
  change (∑ i,H i)=_ at unit
  have un : (∑ o∈Finset.univ \ used own,pc o)≤(17-(K:ℝ))*(unused:ℝ) := by
    calc
      _ ≤ ∑ _o∈Finset.univ \ used own,(unused:ℝ) :=
        Finset.sum_le_sum (fun o _ => unused_bound (original_owner_range (D:=D) o))
      _ = _ := by
        rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        have r : D.B-(used own).card = 17-K := congrArg (fun b : ℕ => b-K) hb
        rw [r]
        rw [Nat.cast_sub (by omega : K≤17)]
        norm_num
  have os := Finset.sum_sdiff (f:=pc) (Finset.subset_univ (used own))
  change _≤(∑ o,pc o)+_ at lower
  rw [unit,repay] at sum
  simp only [finRotate_apply] at fund
  rcases casesK with h|h <;> rw [h] at un sum <;>
    norm_num [pTest,pOuter,pStar,ordinaryNear,ordinaryFar,repeatFix,unused] at sum un lower <;>
    linarith only [fund,sum,un,os,lower,Real.pi_gt_d20]

end
end DiskCovering.N26.Lower.Residual.Star
