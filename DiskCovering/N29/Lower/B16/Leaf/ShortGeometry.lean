module

public import DiskCovering.N29.Lower.B16.Leaf.ShortPrice
public import DiskCovering.N29.Lower.B16.Leaf.SurgeryLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot turn step radii)
open DiskCovering.N29.Lower.B16.Classification.SixteenFourLeaf (SmallFan)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1} {x y : Fin n}

def totalTurn (E : SmallFan D Q hb P x y) := ∑ s∈sites E,turn D hb s

private theorem two : ∀ (i:Slot) (v:Fin 6),v.val=2 → innerPairs (window i v.val)={i,i+1} ∧ finish i v=i+2 := by decide
private theorem three : ∀ (i:Slot) (v:Fin 6),v.val=3 → innerPairs (window i v.val)={i,i+1,i+2} ∧ finish i v=i+3 := by decide

theorem original_turn (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) :
    0≤totalTurn E ∧ Geometry.Basic.SignedAngle.value (scaled d (heads E)) (scaled d (tail E))=totalTurn E := by
  let i:=E.start;let z:=fun j=>scaled d (ownerAt D hb j);let δ:=turn D hb
  have big (j:Slot) : 1<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have positive (j:Slot) : 0<length (z j) := by linarith only [big j]
  have signed (k:Slot) : Geometry.Basic.SignedAngle.value (z k) (z (k+1))=δ k := (step D hb M cap big k).2.1
  have lim (j:Slot) : 0≤δ j ∧ δ j≤45/100 := by
    obtain ⟨a,l⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
    obtain ⟨b,r'⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (j+1))
    have t0 : 0≤δ j := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
    exact ⟨t0,DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Price.small l r' t0 (step D hb M cap big j).2.2⟩
  obtain ⟨a,_,h0⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (positive i)
  have h1:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z (i+1)) (positive i) h0
  rw [signed] at h1
  have h2:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+1)+1)) (positive (i+1)) h1
  rw [signed,show i+1+1=i+2 by abel] at h2
  have h3:=Geometry.Basic.SignedAngle.second_endpoint_phase (q:=z ((i+2)+1)) (positive (i+2)) h2
  rw [signed,show i+2+1=i+3 by abel] at h3
  have aa:=lim i;have bb:=lim (i+1);have cc:=lim (i+2)
  have ne:=(by decide : ∀ i:Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  change 0≤(∑ s∈innerPairs (window i E.width.val),δ s) ∧ Geometry.Basic.SignedAngle.value (z i) (z (finish i E.width))=_
  rcases E.small with h|h
  · have p2:=two i E.width h
    have range : a+δ i+δ (i+1)-a∈Set.Ioo (-Real.pi) Real.pi := by constructor <;> linarith only [aa.1,aa.2,bb.1,bb.2,Real.pi_gt_d2]
    have v:=Geometry.Basic.SignedAngle.value_of_polar_lifts (positive i) (positive (i+2)) h0 h2 range
    change 0≤(∑ s∈innerPairs (window i E.width.val),δ s) ∧ Geometry.Basic.SignedAngle.value (z i) (z (finish i E.width))=∑ s∈innerPairs (window i E.width.val),δ s
    rw [p2.1,p2.2,Finset.sum_insert (by simp [ne.1]),Finset.sum_singleton]
    constructor <;> linarith only [aa.1,bb.1,v]
  · have p3:=three i E.width h
    have range : a+δ i+δ (i+1)+δ (i+2)-a∈Set.Ioo (-Real.pi) Real.pi := by constructor <;> linarith only [aa.1,aa.2,bb.1,bb.2,cc.1,cc.2,Real.pi_gt_d2]
    have v:=Geometry.Basic.SignedAngle.value_of_polar_lifts (positive i) (positive (i+3)) h0 h3 range
    change 0≤(∑ s∈innerPairs (window i E.width.val),δ s) ∧ Geometry.Basic.SignedAngle.value (z i) (z (finish i E.width))=∑ s∈innerPairs (window i E.width.val),δ s
    rw [p3.1,p3.2,Finset.sum_insert (by simp [ne.1,ne.2.1]),Finset.sum_insert (by simp [ne.2.2]),Finset.sum_singleton]
    constructor <;> linarith only [aa.1,bb.1,cc.1,v]

theorem midpoint_cap (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : SmallFan D Q hb P x y) (g : Bool) (short : sqDist (scaled d (heads E)) (scaled d (tail E))≤(ShortPrice.lengthCap g:ℝ)^2) :
    let A:=scaled d (heads E);let B:=scaled d (tail E);let h:ℝ:=(ShortPrice.lengthCap g:ℝ)/2
    totalTurn E≤Real.arcsin (h/length A)+Real.arcsin (h/length B) := by
  let A:=scaled d (heads E);let B:=scaled d (tail E);let Z:Point:=((A.1+B.1)/2,(A.2+B.2)/2)
  let h:ℝ:=(ShortPrice.lengthCap g:ℝ)/2
  have hi : 0≤h ∧ h≤3/2 := by cases g <;> norm_num [h,ShortPrice.lengthCap]
  have big (s:Slot) : h<length (scaled d (ownerAt D hb s)) := by
    have v:=(radii D hb M coarse cap s).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at v;linarith only [v,hi.2]
  have a : sqDist Z A≤h^2 := by
    have id : sqDist Z A=sqDist A B/4 := by dsimp [Z,sqDist];ring
    rw [id];dsimp [h];change sqDist A B≤_ at short;linarith only [short]
  have b : sqDist Z B≤h^2 := by
    have id : sqDist Z B=sqDist A B/4 := by dsimp [Z,sqDist];ring
    rw [id];dsimp [h];change sqDist A B≤_ at short;linarith only [short]
  have l:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hi.1 (big E.start) a
  have r':=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap hi.1 (big (finish E.start E.width)) b
  change Geometry.Basic.VectorAngle.angle A Z≤Real.arcsin (h/length A) at l
  change Geometry.Basic.VectorAngle.angle B Z≤Real.arcsin (h/length B) at r'
  have ar:=original_turn M coarse cap E
  have ab:=Geometry.Basic.SignedAngle.abs_value A B;rw [ar.2,abs_of_nonneg ar.1] at ab
  have chain : Geometry.Basic.VectorAngle.angle A B≤Geometry.Basic.VectorAngle.angle A Z+Geometry.Basic.VectorAngle.angle Z B := by
    simp only [DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner];exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  rw [Geometry.Basic.VectorAngle.angle_symm Z _] at chain
  change totalTurn E≤Real.arcsin (h/length A)+Real.arcsin (h/length B)
  linarith only [ab,chain,l,r']

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery
