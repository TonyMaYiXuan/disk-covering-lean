module

public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Core

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (physical)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def Six : Prop := ∀ z∈deepSites M.diagram.center,
  (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=6

def Alternatives : Prop :=
  ∃ P : Data M.diagram.center (originalBlock M.root),
    (P.size=9 ∧ (deepSites M.diagram.center).card=3 ∧ ears M.diagram≤1 ∧
      (ears M.diagram=0 ∨ Six M)) ∨
    (P.size=10 ∧ (deepSites M.diagram.center).card=2 ∧ ears M.diagram=0 ∧ Six M)

/-- Actual 29/17 ten-shell stars are both six-valent and the owner ring
contains no pure triangle. A nine-shell configuration with a pure owner ear
has only that ear and all three real deep stars are six-valent. -/
theorem classified (hm : M.diagram.m=29) (hb : M.diagram.B=17) : Alternatives M := by
  obtain ⟨hall,_,P,split,F,_,_,hi⟩:=DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.physical M hm hb
  have T:=tax_limit M hm hb P hall F (split.imp And.left And.left)
  have nonneg:=tax_nonnegative M.diagram
  refine ⟨P,?_⟩
  rcases split with ⟨nine,d⟩|⟨ten,d⟩
  · rw [nine,ite_eq_left rfl] at T
    have E : ears M.diagram≤1 := by
      by_contra! h
      have h' : (2:ℝ)≤(ears M.diagram:ℝ):=by exact_mod_cast (show 2≤ears M.diagram by omega)
      linarith only [T,nonneg,h']
    refine Or.inl ⟨nine,d,E,?_⟩
    by_cases empty : ears M.diagram=0
    · exact Or.inl empty
    · have one : ears M.diagram=1:=by omega
      rw [one] at T; norm_num at T
      exact Or.inr fun z hz=>degree_six M hz (hi z hz) (by linarith)
  · rw [ten,ite_eq_right (by decide : (10:ℕ)≠9)] at T
    have E : ears M.diagram=0 := by
      by_contra h
      have h' : (1:ℝ)≤(ears M.diagram:ℝ):=by exact_mod_cast (show 1≤ears M.diagram by omega)
      linarith only [T,nonneg,h']
    rw [E] at T
    norm_num at T
    exact Or.inr ⟨ten,d,E,fun z hz=>degree_six M hz (hi z hz) (by linarith)⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
