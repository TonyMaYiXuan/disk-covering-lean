module

public import DiskCovering.N29.Lower.B15.Four.CutCore
meta import DiskCovering.N29.Lower.B15.Four.CutCore

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

theorem boundary_count {m : ℕ} (size : m=10) (g : Fin m→Fin n) (inj : Function.Injective g) : (cyclicEdges g).card=10 := by
  subst m
  have J : Function.Injective (fun i : Fin 10=>({i,finRotate 10 i}:Finset (Fin 10))) := by native_decide
  have K : Function.Injective (fun i : Fin 10=>({g i,g (finRotate 10 i)}:Finset (Fin n))) := by
    intro i j same
    apply J
    apply Finset.image_injective inj
    simpa using same
  unfold cyclicEdges
  rw [Finset.card_image_of_injective _ K]
  exact Fintype.card_fin _

/-- The limit cycle on which the angles were priced has exactly the
boundary edges of the original shell patch, including at coincident angles. -/
theorem incidence (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (sz : P.size=10) (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) :
    B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v := by
  have sub : cyclicEdges v⊆cyclicEdges P.vertices := by
    intro e mem
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
    have j : B18.K9.Classification.Eighteen.Chord.slot i 1=finRotate 10 i := by simpa only [slot_zero] using slot_succ i 0
    have q (s : Fin 10) : v s∈Q := (Finset.mem_filter.mp (show v s∈shell Q (positiveOwners d) D.labels.1 from
      L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ s))).1
    have edge : ({v i,v (finRotate 10 i)}:Finset (Fin n))∈onBlock (diskEdges D.labels.1) Q :=
      Finset.mem_filter.mpr ⟨mem_neighbors.mp (j ▸ row_step L i), by exact Finset.insert_subset_iff.mpr ⟨q i, Finset.singleton_subset_iff.mpr (q (finRotate 10 i))⟩⟩
    have upper:=perimeter_at_most_one D A L i
    rw [j] at upper
    have h:=P.incidence _ edge
    by_contra off
    rw [ite_eq_right off] at h
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff] at h
    omega
  have eq:=Finset.eq_of_subset_of_card_le sub (by rw [boundary_count sz _ P.vertices.injective,boundary_count rfl _ L.1])
  intro e m
  simpa only [eq] using P.incidence e m

def Trimmed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) :=
  let F:=onBlock D.labels.1 Q
  let S:=shell Q (positiveOwners d) D.labels.1
  let B:=earStarts F v
  EarPositions F S v ∧ 5≤(live B).card ∧ (live B).card+B.card=10 ∧
  (∀ i∈live B,∃ z∈Q \ S,coreFace B v i z∈F) ∧
  ∀ f∈F \ (B.image (twoStepFace v)),∃ z∈Q \ S,z∈f

theorem trimmed (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (sz : P.size=10) (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (base : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.OnlyEars D Q v) : Trimmed D Q v := by
  let F:=onBlock D.labels.1 Q
  let S:=shell Q (positiveOwners d) D.labels.1
  let B:=earStarts F v
  have ear:=original_ear_positions D A L base.1
  have count:=(finite_pairs B ear.2.1).1
  have lim : B.card≤5:=ear.2.2.2
  have enough : 5 ≤ (live B).card := by omega
  refine ⟨ear,enough,count,original_core_faces D L (incidence A P sz L) ear,?_⟩
  intro f m
  obtain ⟨real,kept⟩:=Finset.mem_sdiff.mp m
  have removed:=ear.1
  have diff : ¬f⊆S := fun inside=>kept (removed.symm ▸ Finset.mem_filter.mpr ⟨real,inside⟩)
  obtain ⟨z,inF,out⟩:=Finset.not_subset.mp diff
  exact ⟨z,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp real).2 inF,out⟩,inF⟩

def Actual {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) :=
  ∀ sz : m=10,Trimmed D Q (fun i : Fin 10=>v (finCongr sz.symm i))

theorem original {m : ℕ} {v o : Fin m→Fin n} (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=m)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) (ears : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.Actual D Q v) :
    Actual D Q v := by
  intro eq
  rw [eq] at sz
  subst m
  exact trimmed A P sz L (ears rfl)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
