module

public import DiskCovering.N29.Lower.B16.TwoEarPrice
public import DiskCovering.N29.Lower.B16.SmallEarGeometry
meta import DiskCovering.N29.Lower.B16.TwoEarPrice
meta import DiskCovering.N29.Lower.B16.SmallEarGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
noncomputable def origins : Finset Slot := Finset.univ.filter (fun i=>triangle D hb i∈D.labels.1)

theorem separated {i : Slot} (fi : i∈origins D hb) : i+1∉origins D hb := by
  intro fj
  let o:=ownerAt D hb
  have a:=(Finset.mem_filter.mp fi).2;have b:=(Finset.mem_filter.mp fj).2
  change ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 at a
  change ({o (i+1),o (i+1+1),o (i+1+2)}:Finset (Fin n))∈D.labels.1 at b
  rw [show i+1+1=i+2 by abel,show i+1+2=i+3 by abel] at b
  have oi:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  have ne := (by decide : ∀ i:Slot,i≠i+2 ∧ i+1≠i+3 ∧ i+3≠i ∧ i+3≠i+2) i
  have chord:=adjacent_of_face a (oi.ne ne.1) (by simp [o]) (by simp [o])
  have diag:=adjacent_of_face b (oi.ne ne.2.1) (by simp [o]) (by simp [o])
  have two:=(by decide : ∀ i:Slot,Residual.Bridge.Receiver.BridgeLeaf.steps i (i+2)=2) i
  rcases OwnerAnnulus.Sixteen.Cut.ear_tip D hb chord two (o (i+3)) diag with u|v
  · exact ne.2.2.1 (oi u)
  · exact ne.2.2.2 (oi v)

def rest (i j u v : Slot) := (List.finRange 16).filter (fun k=>k∉([u,v,i,i+1,j,j+1] : List Slot))
def linked (i u : Slot) := u+1=i ∨ u=i+2
instance (i u : Slot) : Decidable (linked i u) := by unfold linked;infer_instance

/-- Two distinct true ears can each reserve a different ordinary side, including
when their diagonals meet at one original owner. The other ten sides are ordinary. -/
theorem select : ∀ i j : Slot,i≠j → i+1≠j → j+1≠i → ∃ u v : Slot,
    linked i u ∧ linked j v ∧ (rest i j u v).length=10 ∧
      ((rest i j u v)++[u,v,i,i+1,j,j+1]).Perm (List.finRange 16) := by native_decide

theorem split {i j u v : Slot} (p : ((rest i j u v)++[u,v,i,i+1,j,j+1]).Perm (List.finRange 16))
    (f : Slot→ℝ) : ((rest i j u v).map f).sum+f u+f v+f i+f (i+1)+f j+f (j+1)=∑ k,f k := by
  simpa only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,List.finRange,List.map_ofFn,List.sum_ofFn,Function.comp_def,id_eq,add_assoc] using (p.map f).sum_eq

theorem bulk (f : Slot→ℝ) (c : ℝ) (pay : ∀ i,c≤f i) (l : List Slot) : (l.length:ℝ)*c≤(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    linarith only [ih,pay a]
end DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
