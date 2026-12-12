module

public import DiskCovering.N23.Lower.Classification.B13ForcedWord
public import DiskCovering.N23.Lower.Classification.EarAdjacentBudget
public import DiskCovering.N23.Lower.Classification.B15Caps
public import DiskCovering.N23.Lower.Candidate.B15H0
public import DiskCovering.N23.Lower.Residual.B14DoubleDeep

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! The remaining actual branches, after B13, the B14 seven-rim star
argument and all B15 cap-free cases. This is a statement about the same prepared
strict covering. Missing finite-catalogue and geometric work is not
replaced by a claim that the checked certificate directory is complete. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open scoped Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem boundary_fourteen_or_fifteen : D.B=14 ∨ D.B=15 := by
  have hlo:=D.thirteen_le_boundary
  have hhi:=D.boundary_le_fifteen
  have h13 : D.B≠13 := by intro h;exact D.b13_impossible h
  omega

theorem fourteen_central_cases (hB : D.B=14) :
    (D.centralShell.card=7 ∧ D.centralDeep.card=2 ∧ D.outsideCentral.card=0) ∨
    (D.centralShell.card=8 ∧ D.centralDeep.card=1 ∧ D.outsideCentral.card=0) := by
  have hs:=D.seven_le_centralShell
  have hz:=D.one_le_centralDeep
  have hsplit:=D.interior_split
  have hsize:=D.boundary_add_interior
  have hbudget:=D.within_budget
  by_cases hs7 : D.centralShell.card=7
  · obtain ⟨x,hx,y,hy,hxy⟩:=OriginEarStar.b14_seven_deep_edge_exists D hB hs7
    have hsub : ({x,y} : Finset (Fin D.m))⊆D.centralDeep := by
      intro z hz
      rcases (show z=x ∨ z=y by simpa using hz) with rfl | rfl
      · exact hx
      · exact hy
    have htwo:=Finset.card_le_card hsub
    rw [Finset.card_pair hxy.1] at htwo
    left
    exact ⟨hs7,by omega,by omega⟩
  · right
    exact ⟨by omega,by omega,by omega⟩

/-- Every prepared competitor below U uses all 23 original disks.
This follows from the actual central cases without assuming an irredundant 23-label realization. -/
theorem full_budget : D.m=23 := by
  rcases D.boundary_fourteen_or_fifteen with hB | hB
  · have hI:=D.interior_split
    have hsize:=D.boundary_add_interior
    rcases D.fourteen_central_cases hB with ⟨hs,hz,hq⟩ | ⟨hs,hz,hq⟩ <;> omega
  · have hI:=D.interior_split
    have hsize:=D.boundary_add_interior
    obtain ⟨hs,hz,hq⟩:=D.fifteen_owner_central_counts hB
    omega

def Remaining : Prop :=
  (D.B=14 ∧ D.capCount≤1 ∧
    D.centralShell.card=8 ∧ D.centralDeep.card=1 ∧ D.outsideCentral.card=0) ∨
  (D.B=15 ∧ D.centralShell.card=7 ∧ D.centralDeep.card=1 ∧
    D.outsideCentral.card=0 ∧ 0<D.capCount ∧ D.capCount≤3)

theorem remaining_of_strict (hρ : D.rho<radius) : D.Remaining := by
  rcases D.boundary_fourteen_or_fifteen with hB | hB
  · rcases D.fourteen_central_cases hB with ⟨hs,hz,hq⟩ | ⟨hs,hz,hq⟩
    · exact (DiskCovering.N23.Lower.Residual.b14_double_deep_excludes D hB hs hz hq).elim
    · exact Or.inl ⟨hB,D.b14_capCount_le_one hB,hs,hz,hq⟩
  · have counts:=D.fifteen_owner_central_counts hB
    right
    refine ⟨hB,counts.1,counts.2.1,counts.2.2,?_,D.b15_capCount_le_three hB⟩
    apply Nat.pos_of_ne_zero
    intro hc
    exact (not_le_of_gt hρ) (DiskCovering.N23.Lower.Candidate.radius_le_of_b15_h0 D hB hc)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
