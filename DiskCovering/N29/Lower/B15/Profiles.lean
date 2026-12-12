module

public import DiskCovering.N29.Lower.B15.ClusterExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalAngles
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def deep (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1)

def Profile (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (q k l core interior : ℕ) : Prop :=
  Q.card=q ∧ P.size=k ∧ (row D 1).card=l ∧ (onBlock D.labels.1 Q).card=core ∧ (deep D Q).card=interior

theorem profiles (P : ShellPatch (positiveOwners d) Q D.labels.1) (low : 10≤P.size)
    (outer : Outside D Q) (counts : (row D 1).card=if Q.card=14 then P.size else P.size+2)
    (lim : (row D 1).card≤12) :
    Profile D P 13 10 12 14 3 ∨ Profile D P 14 10 10 16 4 ∨
    Profile D P 14 11 11 15 3 ∨ Profile D P 14 12 12 14 2 := by
  have faces := P.face_count
  have sh : ownerShell Q (positiveOwners d) (diskEdges D.labels.1)⊆Q := Finset.filter_subset _ _
  have card := Finset.card_sdiff_add_card_eq_card sh
  rw [←P.size_eq] at card
  change (deep D Q).card+P.size=Q.card at card
  rcases outer with ⟨q,_⟩|⟨q,_⟩ <;> simp [q] at counts <;> unfold Profile <;> omega

/-- Including the bridge case, no exterior neighbor can belong to the
full star of a true deep vertex. Both its degree and its complete angle
therefore occur on the original faces of this autonomous block. -/
theorem deep_faces (_A : Autonomous d mark r D.labels Q) (outer : Outside D Q)
    {z : Fin n} (hz : z∈deep D Q) :
    (onBlock D.labels.1 Q).filter (fun f => z∈f)=D.labels.1.filter (fun f => z∈f) := by
  obtain ⟨zQ,zshell⟩ := Finset.mem_sdiff.mp hz
  have neighbors_inside (j) (jz : j∈neighbors D.labels.1 z) : j∈Q := by
    have jo : j∉positiveOwners d := fun h => zshell (Finset.mem_filter.mpr ⟨zQ,j,h,mem_neighbors.mp jz⟩)
    rcases outer with ⟨_,full⟩|⟨_,x,y,alone,yq,parent,yShell,_⟩
    · rw [full]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,jo⟩
    · rcases site_cases x alone j with jq|owner|jx
      · exact jq
      · exact (jo owner).elim
      · have mem : z∈Q.filter (fun t => t∈neighbors D.labels.1 x) :=
          Finset.mem_filter.mpr ⟨zQ,neighbor_symm (jx ▸ jz)⟩
        rw [parent,Finset.mem_singleton] at mem
        exact (zshell (mem.symm ▸ yShell)).elim
  ext f
  simp only [onBlock,Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hf,hfz⟩
    refine ⟨⟨hf,fun j jm => ?_⟩,hfz⟩
    by_cases eq : z=j
    · exact eq ▸ zQ
    · exact neighbors_inside j (adjacent_of_face hf eq hfz jm)

theorem deep_stars (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (outer : Outside D Q) {z : Fin n} (hz : z∈deep D Q) :
    4≤(neighbors D.labels.1 z).card ∧
    ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card=(neighbors D.labels.1 z).card ∧
    ∑ f∈(onBlock D.labels.1 Q).filter (fun f => z∈f),corner d f z=2*Real.pi := by
  have no := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp hz).1
  rw [deep_faces A outer hz]
  exact ⟨(original_degree D no).1,(original_degree D no).2,star D M z no⟩

theorem deep_total (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (outer : Outside D Q) :
    (∑ f∈onBlock D.labels.1 Q,∑ z∈deep D Q,if z∈f then corner d f z else 0)=
      ((deep D Q).card:ℝ)*(2*Real.pi) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _z∈deep D Q,2*Real.pi := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [←Finset.sum_filter]
      exact (deep_stars A M outer hz).2.2
    _ = _ := by simp

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
