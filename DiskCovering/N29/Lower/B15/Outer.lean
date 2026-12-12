module

public import DiskCovering.N29.Lower.B15.OwnerChord
public import DiskCovering.N29.Lower.Residual.Bridge.Leaf

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def Outside (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  (Q.card=14 ∧ Q=Finset.univ \ positiveOwners d) ∨
  (Q.card=13 ∧ ∃ x y : Fin n,rest (positiveOwners d) Q={x} ∧ y∈Q ∧
    Q.filter (fun j => j∈neighbors D.labels.1 x)={y} ∧
    y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
    3≤((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card ∧
    2≤(sideFaces D.labels.1 (positiveOwners d) x).card ∧
    (sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card ∧
    ∃ a∈positiveOwners d,∃ b∈positiveOwners d,a≠b ∧
      ({x,y,a}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,b}:Finset (Fin n))∈D.labels.1)

/-- The two possibilities at B15 after grouped pricing. In the smaller
block the attachment, both physical bridge sides and all leaf counts
are exhibited on the same original diagram. -/
theorem outside (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hn : n=29) (hb : (positiveOwners d).card=15) (q : 13≤Q.card ∧ Q.card≤14)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) :
    Outside D Q := by
  have budget := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪positiveOwners d))
  change (rest (positiveOwners d) Q).card+(Q∪positiveOwners d).card=_ at budget
  rw [Finset.card_union_of_disjoint A.nonowners,hb,Finset.card_univ,Fintype.card_fin] at budget
  by_cases full : Q.card=14
  · left
    refine ⟨full,Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp A.nonowners hj⟩
    · have cnt := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
      rw [Finset.card_univ,Fintype.card_fin,hb] at cnt
      omega
  · obtain ⟨x,alone⟩ := Finset.card_eq_one.mp (show (rest (positiveOwners d) Q).card=1 by omega)
    obtain ⟨y,yQ,parent⟩ := general_parent A P (by omega) noChord alone
    obtain ⟨shell,degree,bridge⟩ := parent_faces A alone parent
    obtain ⟨owners,sides⟩ := three_owners_two_sides A alone
    exact Or.inr ⟨by omega,x,y,alone,yQ,parent,shell,owners,sides,degree,bridge⟩

/-- The all-nonowner faces of the weak disk are precisely the actual
central faces even when the nonowner graph has an exterior leaf. -/
theorem zero_faces (A : Autonomous d mark r D.labels Q) (o : Outside D Q) :
    D.labels.1.filter (fun f => Disjoint f (positiveOwners d))=onBlock D.labels.1 Q := by
  classical
  ext f
  change f∈D.labels.1.filter _ ↔ f∈D.labels.1.filter _
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hf,dis⟩
    refine ⟨hf,?_⟩
    rcases o with ⟨_,full⟩|⟨_,x,y,alone,yQ,parent,_⟩
    · intro j hj
      rw [full]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp dis hj⟩
    · intro j hj
      rcases site_cases x alone j with jq|jo|jx
      · exact jq
      · exact (Finset.disjoint_left.mp dis hj jo).elim
      · subst j
        have sub : f.erase x⊆{y} := by
          intro z hz
          obtain ⟨zx,zf⟩ := Finset.mem_erase.mp hz
          have zq := (site_cases x alone z).resolve_right
            (fun H => H.elim (Finset.disjoint_left.mp dis zf) zx)
          exact parent ▸ Finset.mem_filter.mpr ⟨zq,adjacent_of_face hf zx.symm hj zf⟩
        have card := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem hj,(D.incidences.faces _ hf).1,Finset.card_singleton] at card
        omega
  · rintro ⟨hf,sub⟩
    exact ⟨hf,Finset.disjoint_left.mpr (fun j hj => Finset.disjoint_left.mp A.nonowners (sub hj))⟩

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
