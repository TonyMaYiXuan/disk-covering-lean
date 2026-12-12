module

public import DiskCovering.N29.Lower.Classification.SupportMultiplicity

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.FifteenTen
open DiskCovering.N29.Lower.Classification (repeated singles support_profile)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N29.Lower.Classification.ShellCone
open scoped BigOperators Classical
noncomputable section

def used {n k : ℕ} (o : Fin k→Fin n) := Finset.univ.image o
def count {n k : ℕ} (o : Fin k→Fin n) (z : Fin n) := (Finset.univ.filter (fun i => o i=z)).card
def Roles {n k : ℕ} (o : Fin k→Fin n) : Prop :=
  Function.Injective o ∨ ∃ z∈used o,count o z=2 ∧ ((used o).erase z).card=8 ∧
    ∀ x∈(used o).erase z,count o x=1

/-- In the original ten-slot ring, nine different support labels force just
one repeated owner and determine the other eight singleton charges. -/
theorem roles {n k : ℕ} (o : Fin k→Fin n) (hk : k=10) (many : 9≤(used o).card) : Roles o := by
  by_cases inj : Function.Injective o
  · exact Or.inl inj
  right
  simp only [Function.Injective] at inj
  push Not at inj
  obtain ⟨i,j,equal,ne⟩ := inj
  let z := o i
  let U := used o
  have mem : z∈U := Finset.mem_image_of_mem o (Finset.mem_univ i)
  have min2 : 2≤count o z := by
    have sb : ({i,j}:Finset (Fin k))⊆Finset.univ.filter (fun k => o k=z) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · simp [z]
      · obtain rfl := Finset.mem_singleton.mp h
        simp [z,equal]
    simpa only [count,Finset.card_pair ne] using Finset.card_le_card sb
  have positive (a : Fin n) (ha : a∈U) : 1≤count o a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.card_pos.mpr ⟨i,by simp⟩
  have total : k=∑ a∈U,count o a := by
    simpa only [Finset.card_univ,Fintype.card_fin,count] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=U) (f:=o) (fun i hi => Finset.mem_image_of_mem o hi)
  have budget := Finset.sum_erase_add (s:=U) (count o) mem
  have floor : (U.erase z).card ≤ ∑ a∈U.erase z, count o a := by
    simpa only [←Finset.card_eq_sum_ones] using
      Finset.sum_le_sum (s:=U.erase z) (fun a ha => positive a (Finset.mem_of_mem_erase ha))
  have dropped := Finset.card_erase_add_one mem
  change 9≤U.card at many
  have pair : count o z=2 := by omega
  have otherCount : (U.erase z).card=8 := by omega
  refine ⟨z,mem,pair,otherCount,?_⟩
  intro a ha
  by_contra bad
  have strict : 1<count o a := lt_of_le_of_ne (positive a (Finset.mem_of_mem_erase ha)) (Ne.symm bad)
  have below : (U.erase z).card < ∑ a∈U.erase z, count o a := by
    simpa only [←Finset.card_eq_sum_ones] using
      Finset.sum_lt_sum (fun x hx => positive x (Finset.mem_of_mem_erase hx)) ⟨a,ha,strict⟩
  omega

/-- Exact labels of a single normalized sample, before the common
closed-property transport used by FifteenTurns.original_credit_disk. -/
theorem sample {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (C : BoundaryCycle e) (root : InteriorVertex e) (P : Data e (originalBlock root))
    (deep : deepSites e⊆originalBlock root) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ≤1)
    (bo : (unitBoundaryCells e).card=15) (ten : P.size=10) : Roles P.support := by
  obtain ⟨sum,rep⟩ := (support_profile h C root deep P small).1 bo ten
  let O := ↥(unitBoundaryCells e)
  let f := mult P
  let S := singles f
  let R := repeated f
  have dis : Disjoint S R := Finset.disjoint_left.mpr (fun _ a b => by
    have one := (Finset.mem_filter.mp a).2
    have two := (Finset.mem_filter.mp b).2
    omega)
  have actual : (S∪R).image (fun z : O => z.val)⊆used P.support := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    have pos : 0<f z := by
      rcases Finset.mem_union.mp hz with s|r
      · have := (Finset.mem_filter.mp s).2;omega
      · have := (Finset.mem_filter.mp r).2;omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩
  have enough := Finset.card_le_card actual
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_union_of_disjoint dis] at enough
  change S.card+2*R.card=10 at sum
  change R.card≤1 at rep
  exact roles P.support ten (by omega)
end
end DiskCovering.N29.Lower.B15.K10.Classification.FifteenTen
