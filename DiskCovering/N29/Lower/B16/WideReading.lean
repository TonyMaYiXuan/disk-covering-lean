module

public import DiskCovering.N29.Lower.B16.WideFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Equidistant Full Measured shellSide side)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cycleNext diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}
def multiplicity (T : Frame m) (j : Fin m) := (Finset.univ.filter (fun i : O => T.side i=j)).card
def Balanced [NeZero m] (T : Frame m) := ∀ x k,
    ((({k-1,k}:Finset O).filter (fun i => T.side i=x)).card+
      (Finset.univ.filter (fun j : Fin m => T.port j=k ∧ (x=j ∨ x=j+1))).card)%2=0

structure Reading [NeZero m] (A : Full D Q v o) (hb : (positiveOwners d).card=16) (T : Frame m) : Prop where
  address : Bound A hb T
  balance : Balanced T
  rim : ∀ i,∃ w,Equidistant d r {v (T.side i),ownerAt D hb i,ownerAt D hb (i+1)} w
  shell : ∀ j,∃ w,Equidistant d r {v j,v (finRotate m j),ownerAt D hb (T.port j)} w

theorem read [NeZero m] (A : Full D Q v o) (physical : Measured A) (hb : (positiveOwners d).card=16)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) : ∃ T : Frame m,Reading A hb T := by
  obtain ⟨T,B⟩ := bind A hb L
  refine ⟨T,B,parity A hb B L dis,?_,?_⟩
  · intro i
    refine ⟨physical.rimWitness (slot hb i),?_⟩
    have h := physical.rimRods (slot hb i)
    change Equidistant d r {A.third (slot hb i), D.owner (slot hb i),
      D.owner (cycleNext (slot hb i))} (physical.rimWitness (slot hb i)) at h
    rw [B.rim i, show cycleNext (slot hb i) = slot hb (i+1) from slot_next hb i] at h
    exact h
  · intro j
    refine ⟨physical.shellWitness j,?_⟩
    simpa only [shellSide,B.shell] using physical.shellRods j
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
