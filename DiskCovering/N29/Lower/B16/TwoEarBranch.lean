module

public import DiskCovering.N29.Lower.B16.TwoEarExit
public import DiskCovering.N29.Lower.B16.ThreeOwnerIsland
public import DiskCovering.N29.Lower.B16.Leaf.Rows
meta import DiskCovering.N29.Lower.B16.TwoEarExit
meta import DiskCovering.N29.Lower.B16.ThreeOwnerIsland

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open B17.K10.Classification.SeventeenTen.BridgeEars (allOwner cuts)
open Residual.Bridge.Receiver.BridgeLeaf (steps NoChord)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot triangle)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)

theorem all_faces (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    allOwner D=(origins D hb).image (triangle D hb) := by
  let o:=ownerAt D hb
  have actual:=(OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1
  ext f;constructor
  · intro m
    obtain ⟨face,sub⟩:=Finset.mem_filter.mp m
    obtain ⟨a,b,c,ab,ac,bc,eq⟩:=Finset.card_eq_three.mp (D.incidences.faces f face).1
    subst f
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (Finset.mem_insert_self a _))
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (show b∈({o i,b,c}:Finset (Fin n)) by simp))
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp (actual.symm ▸ sub (show c∈({o i,o j,c}:Finset (Fin n)) by simp))
    have ij:=DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.short D hb M hn coarse cap (adjacent_of_face face ab (by simp) (by simp))
    have ik:=DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.short D hb M hn coarse cap (adjacent_of_face face ac (by simp) (by simp))
    have jk:=DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.short D hb M hn coarse cap (adjacent_of_face face bc (by simp) (by simp))
    have keys : ∀ i j k : Slot,i≠j → i≠k → j≠k → (steps i j≤2 ∨ steps j i≤2) →
        (steps i k≤2 ∨ steps k i≤2) → (steps j k≤2 ∨ steps k j≤2) →
        ∃ a:Slot,({a,a+1,a+2}:Finset Slot)={i,j,k} := by native_decide
    obtain ⟨s,h⟩:=keys i j k (fun e=>ab (congrArg o e)) (fun e=>ac (congrArg o e)) (fun e=>bc (congrArg o e)) ij ik jk
    have img : triangle D hb s={o i,o j,o k} := by simpa [triangle,o] using congrArg (Finset.image o) h
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,img.symm ▸ face⟩,img⟩
  · intro m
    obtain ⟨s,mem,rfl⟩:=Finset.mem_image.mp m
    have own (k) : o k∈positiveOwners d := actual ▸ Finset.mem_image_of_mem o (Finset.mem_univ k)
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).2,?_⟩
    change ({o s,o (s+1),o (s+2)}:Finset (Fin n))⊆positiveOwners d
    simp [Finset.insert_subset_iff,own]

def Unique (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (i : Slot) : Prop :=
  origins D hb={i} ∧ allOwner D={triangle D hb i} ∧ (cuts D).card≤1

def Clear (D : PhysicalDiagram d mark r) : Prop := NoChord D ∧ ∀ f∈D.labels.1,¬f⊆positiveOwners d

theorem alternatives (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    Clear D ∨ ∃ i,Unique D hb i := by
  have size:=at_most_one D hb M hn coarse cap
  have ids:=all_faces D hb M hn coarse cap
  have count:=DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.enough D hb M hn coarse cap
  by_cases empty : origins D hb=∅
  · rw [empty,Finset.image_empty] at ids
    have none : cuts D=∅ := Finset.card_eq_zero.mp (by rw [ids,Finset.card_empty] at count;omega)
    refine Or.inl ⟨?_,?_⟩
    · intro e edge own;by_contra notRim
      have m : e∈cuts D := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨edge,own⟩,notRim⟩
      simp [none] at m
    · intro f fF fo
      have m : f∈allOwner D := Finset.mem_filter.mpr ⟨fF,fo⟩
      simp [ids] at m
  · have one:=Finset.card_eq_one.mp (show (origins D hb).card=1 by have p:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty);omega)
    obtain ⟨i,h⟩:=one
    rw [h,Finset.image_singleton] at ids
    refine Or.inr ⟨i,h,ids,?_⟩
    simpa only [ids,Finset.card_singleton] using count

inductive Boundary (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11)
      (x y : Fin n) (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
      (extra : (Clear D ∧ ∃ Z : Leaf.Classification.SixteenLeaf.OuterRows D Q hb P x,Z.y=y) ∨ ∃ i,Unique D hb i)
  | ear (full : Q=Finset.univ \ positiveOwners d) (counts : (n=28 ∧ Q.card=12) ∨ (n=29 ∧ Q.card=13))
      (i : Slot) (one : Unique D hb i)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13) {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A) (W : OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem at_boundary {P : ShellPatch (positiveOwners d) Q D.labels.1} [NeZero P.size]
    (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (A : Autonomous d mark r D.labels Q)
    (given : DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner.Boundary D hb P) : Boundary D hb P := by
  cases given with
  | leaf h q k x y s =>
    apply Boundary.leaf h q k x y s
    rcases alternatives D hb M hn coarse cap with none|one
    · exact Or.inl ⟨none,Leaf.Classification.SixteenLeaf.outer_rows A P hb s none.1 none.2⟩
    · exact Or.inr one
  | ear f ns g gf gs i j e z =>
    rcases alternatives D hb M hn coarse cap with none|⟨a,one⟩
    · exact (none.2 g gf gs).elim
    · exact .ear f ns a one
  | ring f o s st a b w pay angles => exact .ring f o s st a b w pay angles

end
end DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar
