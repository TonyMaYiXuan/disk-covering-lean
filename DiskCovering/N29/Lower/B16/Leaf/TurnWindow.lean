module

public import DiskCovering.N29.Lower.B16.Leaf.WeightedDemand
meta import DiskCovering.N29.Lower.B16.Leaf.WeightedDemand

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.TenInnerRadial
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
theorem halfFeet : ∀ c:Fin 48,(DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.Price.angles false).get c≤halfFoot := by native_decide
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

theorem footprint (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (E : SmallFan D Q hb P x y) :
    totalTurn E≤beta B18.Classification.Eighteen.Chord.q (length (scaled d (heads E)))+beta B18.Classification.Eighteen.Chord.q (length (scaled d (tail E)))+
      2*((E.width.val:ℝ)-1)*(halfFoot:ℝ) := by
  let i:=E.start;let z:=fun s=>scaled d (ownerAt D hb s);let u:=fun s=>beta B18.Classification.Eighteen.Chord.q (length (z s))
  have big (j:Slot) : 1<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have bound (j:Slot) : u j≤(halfFoot:ℝ) := by
    obtain ⟨c,hit⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
    apply le_trans (DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.endpoint false hit)
    exact_mod_cast halfFeet c
  have jump (j:Slot) : turn D hb j≤u j+u (j+1) := (step D hb M cap big j).2.2
  have L:=jump i;have N:=jump (i+1);have R:=jump (i+2)
  have ids:=(by decide : ∀ i:Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2 ∧ i+1+1=i+2 ∧ i+2+1=i+3) i
  rw [ids.2.2.2.1] at N;rw [ids.2.2.2.2] at R
  change (∑ s∈innerPairs (window i E.width.val),turn D hb s)≤u i+u (finish i E.width)+_
  rcases E.small with two|three
  · have p:=(by native_decide : ∀ (i:Slot) (v:Fin 6),v.val=2 → innerPairs (window i v.val)={i,i+1} ∧ finish i v=i+2) i E.width two
    rw [p.1,p.2,Finset.sum_insert (by simp [ids.1]),Finset.sum_singleton,two];norm_num;linarith only [L,N,bound (i+1)]
  · have p:=(by native_decide : ∀ (i:Slot) (v:Fin 6),v.val=3 → innerPairs (window i v.val)={i,i+1,i+2} ∧ finish i v=i+3) i E.width three
    rw [p.1,p.2,Finset.sum_insert (by simp [ids.1,ids.2.1]),Finset.sum_insert (by simp [ids.2.2.1]),Finset.sum_singleton,three]
    norm_num;linarith only [L,N,R,bound (i+1),bound (i+2)]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
