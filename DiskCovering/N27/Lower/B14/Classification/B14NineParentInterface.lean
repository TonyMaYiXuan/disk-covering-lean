module

public import DiskCovering.N27.Lower.B14.Classification.B14NineExclusion
public import DiskCovering.N27.Lower.ClassifiedLower
public import DiskCovering.Proof.RepresentativeTransport

@[expose] public section

/-! The classified B14 nine-shell branch uses the original fourteen representatives. -/
namespace DiskCovering.N27.Classification.B14NineExclusion

open ClassifiedLower NineShellLabels

theorem excluded {R : ℝ} (C : ActualCompetitor R)
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) : False :=
  NineShellLabels.nine_shell_excluded C hB hk

/-- These are ten of the original 35 noncandidate/nonphase parents. -/
def parentSet : Finset ParentDomain :=
  otherParents.filter fun p => p.owners = 14 ∧ p.shell = 9

theorem parentSet_card : parentSet.card = 10 := by decide +kernel

theorem parentSet_subset : parentSet ⊆ otherParents := by
  intro p hp
  exact (Finset.mem_filter.mp hp).1

def nineShell (R : ℝ) : BranchRefutation.Domain Case (Model R) :=
  fun _ p _ => p.val.owners = 14 ∧ p.val.shell = 9

private abbrev Representative (R : ℝ) (source : Fin 14) (_ρ : ℝ) :=
  Σ C : ActualCompetitor R, SourceInput C source

private def certifiedDomain (R : ℝ) (source : Fin 14) (ρ : ℝ)
    (input : Representative R source ρ) : Prop :=
  input.1.coveringRadius = ρ

private theorem reaches (R : ℝ) :
    RepresentativeTransport.Reaches R (Realizes R) (nineShell R) (certifiedDomain R) := by
  intro ρ p C _ hreal hbranch
  have hB : C.owners.card = 14 := (congrArg ParentDomain.owners hreal.2).trans hbranch.1
  have hk : C.interfaceShell.card = 9 := (congrArg ParentDomain.shell hreal.2).trans hbranch.2
  obtain ⟨source, ⟨input⟩⟩ := actual_certificate_input C hB hk
  exact ⟨source, ⟨C, input⟩, hreal.1⟩

theorem classified_excluded (R : ℝ) :
    BranchRefutation.Excludes R (Realizes R) (nineShell R) :=
  RepresentativeTransport.excludes (reaches R) (fun _ _ input _ _ => input.2.excluded)

theorem parent_excluded (R : ℝ) (p : ParentDomain) (hp : p ∈ parentSet)
    (C : ActualCompetitor R) (hcounts : C.interfaceCounts = p) : False := by
  obtain ⟨hother, hbranch⟩ := Finset.mem_filter.mp hp
  have hparent := (Finset.mem_filter.mp hother).1
  exact classified_excluded R C.coveringRadius ⟨p, hparent⟩ C C.below_candidate
    ⟨rfl, hcounts⟩ hbranch

/-- No state is deleted from the original other-parent domain.  Its
remaining 25 records are precisely the complement of the ten just proved. -/
def remainingParents : Finset ParentDomain := otherParents \ parentSet

theorem remainingParents_card : remainingParents.card = 25 := by decide +kernel

theorem other_partition {p : ParentDomain} (hp : p ∈ otherParents) :
    p ∈ parentSet ∨ p ∈ remainingParents := by
  by_cases hb : p ∈ parentSet
  · exact Or.inl hb
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hp,hb⟩)





end DiskCovering.N27.Classification.B14NineExclusion
