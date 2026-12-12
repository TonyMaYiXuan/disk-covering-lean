module

public import DiskCovering.N29.Lower.B15.Four.TrueFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

def TrueDrawing (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin 10→Fin n) : Prop :=
  let H:=Q\shell Q (positiveOwners d) D.labels.1
  let F:=onBlock D.labels.1 Q
  ∃ (k : Fin 4) (w : Fin 4 ↪ Fin n) (pos : Corner k→Fin 10) (back : Fin 10→Fin 4),
    Finset.univ.image w=H ∧
    (sourceSides.get k).image (fun e=>e.image w)=innerEdges (onBlock (diskEdges D.labels.1) Q) H ∧
    (sourceTriangles.get k).image (fun f=>f.image w)=F.filter (fun f=>f⊆H) ∧
    Rungs F k w v pos ∧ drawnComplex (earStarts F v) k w v back pos=F

def OriginalDrawing {m : ℕ} (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop :=
  ∀ size : m=10,TrueDrawing D Q (fun i : Fin 10=>v (finCongr size.symm i))

theorem original_drawing {m : ℕ} {v o : Fin m→Fin n} (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (ps : P.size=m) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (trim : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Actual D Q v) (shape : m=10 → DeepShape D Q) : OriginalDrawing D Q v := by
  intro size
  rw [size] at ps
  subst m
  obtain ⟨k,w,pos,sites,sides,faces,rungs⟩:=original_rungs A P ps L (shape rfl)
  obtain ⟨back,all⟩:=full_faces P ps hq L (trim rfl) sites faces rungs
  exact ⟨k,w,pos,back,sites,sides,faces,rungs,all⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
