module

public import DiskCovering.N14.Lower.Classification.CycleGuards

@[expose] public section

/-! The small-core exclusions consume complete physical radial covers and
the same original boundary-owner responsibilities. No angular budget is a
certificate premise, and repeated guards are treated as a single disk. -/
namespace DiskCovering.N14.Lower.Classification.CapacityExclusion
open scoped BigOperators
open DiskCovering.Geometry.Radial.SmallCarrierRadial DiskCovering.N14.Lower.Classification.RadialCapacity DiskCovering.N14.Lower.Classification.CycleGuards
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

theorem three_F_lt (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (pick : Fin 3 → Fin D.boundaryCount) (hpick : Function.Injective pick) :
    (∑ i, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (pick i))) < 9/10 := by
  have ha := three_responsibility_lower hρ hB pick hpick
  have hf (i : Fin 3) := DiskCovering.N14.Lower.Classification.CapacityScalar.F_lt_line
    (D.responsibility_physical_domain hρ (pick i))
  have hs : (∑ i, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (pick i))) <
      ∑ i : Fin 3, (27/50-3*D.responsibility (pick i)) := by
    apply Finset.sum_lt_sum
    · exact fun i _ => (hf i).le
    · exact ⟨0,Finset.mem_univ _,hf 0⟩
  have hi : (∑ i : Fin 3, (27/50-3*D.responsibility (pick i))) =
      81/50-3*(∑ i, D.responsibility (pick i)) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    norm_num
  rw [hi] at hs
  norm_num [responsibilityCap,responsibilityCapRat] at ha
  linarith

theorem triangle_impossible (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    (v : Fin 3 → Fin D.prepared.m) (E : Fin 3 → GuardedEdge D)
    (hleft : ∀ i, (E i).left=v i) (hright : ∀ i, (E i).right=v (next3 i))
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint))) : False := by
  have hinj := triangle_guards_injective hρ v E hleft hright hcover
  have hb := edge_budget hρ E hcover
  have hu : (∑ i, (Piece.edge (E i)).capacity)≤
      ∑ i, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (E i).guard) :=
    Finset.sum_le_sum fun i _ => edge_capacity_le_F hρ (E i)
  have hf := three_F_lt hρ hB (fun i => (E i).guard) hinj
  linarith

theorem quadrilateral_guards_injective (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=10)
    (v : Fin 4 → Fin D.prepared.m) (E : Fin 4 → GuardedEdge D)
    (hleft : ∀ i, (E i).left=v i) (hright : ∀ i, (E i).right=v (shift4 i 1))
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint))) :
    Function.Injective (fun i => (E i).guard) := by
  have hopp := quadrilateral_opposite_guards_ne hρ v E hleft hright hcover
  by_contra hinj
  obtain ⟨i,hi⟩ := adjacent_repeat_of_not_injective (fun i => (E i).guard) hopp hinj
  have indices : ∀ i k : Fin 4,
      k=i ∨ k=shift4 i 1 ∨ k=shift4 i 2 ∨ k=shift4 i 3 := by decide +kernel
  have shift12 : shift4 (shift4 i 1) 2=shift4 i 3 := by
    have h : ∀ i : Fin 4, shift4 (shift4 i 1) 2=shift4 i 3 := by decide +kernel
    exact h i
  by_cases he : (E (shift4 i 2)).guard=(E (shift4 i 3)).guard
  · apply two_guards_impossible hρ E hcover (E i).guard (E (shift4 i 2)).guard
    intro k
    rcases indices i k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl hi.symm
    · exact Or.inr rfl
    · exact Or.inr he.symm
  · let pick : Fin 3 → Fin D.boundaryCount :=
      ![(E i).guard,(E (shift4 i 2)).guard,(E (shift4 i 3)).guard]
    have h02 : (E i).guard≠(E (shift4 i 2)).guard := hopp i
    have h03 : (E i).guard≠(E (shift4 i 3)).guard := by
      have h := hopp (shift4 i 1)
      rw [shift12] at h
      exact fun heq => h (hi.symm.trans heq)
    have hpick : Function.Injective pick := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [pick]
    let P : Fin 3 → Piece D :=
      ![Piece.guard (E i).guard,Piece.edge (E (shift4 i 2)),Piece.edge (E (shift4 i 3))]
    have hb := piece_budget hρ E P hcover (by
      intro k
      rcases indices i k with rfl | rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨0,hi.symm⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩)
    have hG := guard_capacity_le_G hρ (E i).guard
    have hF2 := edge_capacity_le_F hρ (E (shift4 i 2))
    have hF3 := edge_capacity_le_F hρ (E (shift4 i 3))
    have hdiff := DiskCovering.N14.Lower.Classification.CapacityScalar.G_sub_F_lt
      (D.responsibility_physical_domain hρ (E i).guard)
    have hs := three_F_lt hρ hB pick hpick
    simp [P,Fin.sum_univ_succ] at hb
    simp [pick,Fin.sum_univ_succ] at hs
    linarith

end
end DiskCovering.N14.Lower.Classification.CapacityExclusion
