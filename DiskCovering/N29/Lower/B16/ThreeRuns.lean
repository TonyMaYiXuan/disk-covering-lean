module

public import DiskCovering.N29.Lower.B16.ThreeCore
public import DiskCovering.N29.Lower.Residual.DeepFans

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenCore
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

structure Runs (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 9→Fin n) where
  start : Fin 9
  center : Fin 3 ↪ Fin n
  deep_set : Finset.univ.image center=deep D Q
  face : ∀ j : Fin 9,({center (Residual.Receiver.SpokeWalk.thirdSector j),v (start+j),v (start+j+1)}:Finset (Fin n))∈onBlock D.labels.1 Q
  seams : ∀ j k : Fin 3,j≠k → ({center j,center k}:Finset (Fin n))∈diskEdges D.labels.1

theorem three_runs (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (q : Q.card=12) (k : P.size=9)
    {v o : Fin 9→Fin n} (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (T : Three D Q) : Nonempty (Runs D Q v) := by
  have setEq : Q \ Finset.univ.image v=deep D Q := by rw [L.2.1];rfl
  have inside (i) (hi : i∈Q \ Finset.univ.image v) (j) (edge : ({i,j}:Finset (Fin n))∈diskEdges D.labels.1) : j∈Q := by
    obtain ⟨f,hf,hs⟩ := Finset.mem_biUnion.mp edge
    have sub := (Finset.mem_powersetCard.mp hs).1
    exact B.incident_in A (setEq ▸ hi) hf (sub (by simp)) (sub (by simp))
  have same (i) : Residual.Receiver.shellDegree D.labels i=(neighbors D.labels.1 i).card := by
    unfold Residual.Receiver.shellDegree neighbors
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨fun eq => by subst j; exact not_self D.labels.1 i (mem_neighbors.mpr h),h⟩⟩
  obtain ⟨p,u,ui,labels,edges,faces⟩ := Residual.Receiver.SpokeWalk.original_deep_fans_inside D P k q v o L inside
    (fun i hi => by rw [same,T.degree i (setEq ▸ hi)])
  exact ⟨⟨p,⟨u,ui⟩,labels.trans setEq,faces,edges⟩⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenCore
