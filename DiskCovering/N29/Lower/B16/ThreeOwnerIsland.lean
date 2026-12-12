module

public import DiskCovering.N29.Lower.B16.ThreeOwnerExit
public import DiskCovering.N29.Lower.B16.WideBranch
public import DiskCovering.N29.Lower.B16.WideProviders
public import DiskCovering.N29.Lower.B17.K10.BridgeEars
meta import DiskCovering.N29.Lower.B16.ThreeOwnerExit
meta import DiskCovering.N29.Lower.B16.WideBranch
meta import DiskCovering.N29.Lower.B16.WideProviders

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide
open B17.K10.Classification.SeventeenTen.BridgeEars (cuts allOwner budget)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open Residual.Bridge.Receiver.BridgeLeaf (steps general_parent_budget)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
def diagonal (i : Slot) : Finset Slot := {i,OwnerAnnulus.Sixteen.Cut.nextOwner (OwnerAnnulus.Sixteen.Cut.nextOwner i)}
def triple (i : Slot) : Finset Slot := {i,OwnerAnnulus.Sixteen.Cut.nextOwner i,OwnerAnnulus.Sixteen.Cut.nextOwner (OwnerAnnulus.Sixteen.Cut.nextOwner i)}
def rimPair (i : Slot) : Finset Slot := {i,OwnerAnnulus.Sixteen.Cut.nextOwner i}

theorem keys : Function.Injective triple ∧ ∀ i j : Slot,i≠j → (steps i j≤2 ∨ steps j i≤2) →
    j=OwnerAnnulus.Sixteen.Cut.nextOwner i ∨ i=OwnerAnnulus.Sixteen.Cut.nextOwner j ∨ j=OwnerAnnulus.Sixteen.Cut.nextOwner (OwnerAnnulus.Sixteen.Cut.nextOwner i) ∨ i=OwnerAnnulus.Sixteen.Cut.nextOwner (OwnerAnnulus.Sixteen.Cut.nextOwner j) := by native_decide

/-- Every internal OO edge is the diagonal of its own distinct genuine ear
when all such edges have short index span at most two. -/
theorem enough (hb : (positiveOwners d).card=16) (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    (cuts D).card≤(allOwner D).card := by
  let o := ownerAt D hb
  let E := fun i : Slot => (diagonal i).image o
  let F := fun i : Slot => (triple i).image o
  let S := Finset.univ.filter (fun i => E i∈cuts D)
  have oi := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).1
  have O := (OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1
  have own (a : Slot) : o a∈positiveOwners d := O ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have R (a) : (rimPair a).image o∈rimEdges D.labels.2 := by simpa [o,rimPair] using OwnerAnnulus.Sixteen.Cut.rim_side (D:=D) (hb:=hb) a
  have re (a) : o (OwnerAnnulus.Sixteen.Cut.nextOwner a)∈neighbors D.labels.1 (o a) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (by simpa [rimPair] using R a))
  have cover : cuts D⊆S.image E := by
    intro e he
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp he
    obtain ⟨g,hg,faces⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp mem).1
    have size := (Finset.mem_powersetCard.mp faces).2
    obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp size
    have named (x : Fin n) (hx : x∈positiveOwners d) : ∃ i : Slot,o i=x := by
      obtain ⟨i,_,ix⟩ := Finset.mem_image.mp (O.symm ▸ hx);exact ⟨i,ix⟩
    obtain ⟨i,rfl⟩ := named x ((Finset.mem_filter.mp mem).2 (by simp))
    obtain ⟨j,rfl⟩ := named y ((Finset.mem_filter.mp mem).2 (by simp))
    have near : o j∈neighbors D.labels.1 (o i) := mem_neighbors.mpr (Finset.mem_filter.mp mem).1
    rcases keys.2 i j (fun e => xy (congrArg o e)) (short D hb M hn coarse cap near) with ab|ba|ab|ba
    · exact (out (ab.symm ▸ (by simpa [rimPair] using R i))).elim
    · have rim : ({o j,o (OwnerAnnulus.Sixteen.Cut.nextOwner j)}:Finset (Fin n))∈rimEdges D.labels.2 := by simpa [rimPair] using R j
      exact (out (by simpa [ba,Finset.pair_comm] using rim)).elim
    · have eq : E i={o i,o j} := by simp [E,diagonal,ab]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ he⟩,eq⟩
    · have eq : E j={o i,o j} := by simp [E,diagonal,ba,Finset.pair_comm]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ he⟩,eq⟩
  have trueFaces : S.image F⊆allOwner D := by
    intro f m
    obtain ⟨i,ii,rfl⟩ := Finset.mem_image.mp m
    have ee := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ii).2).1).1
    have cut : o (OwnerAnnulus.Sixteen.Cut.nextOwner (OwnerAnnulus.Sixteen.Cut.nextOwner i))∈neighbors D.labels.1 (o i) := mem_neighbors.mpr (by simpa [E,diagonal] using ee)
    have realF := original_three D (re i) (re (OwnerAnnulus.Sixteen.Cut.nextOwner i)) (neighbor_symm cut)
    refine Finset.mem_filter.mpr ⟨by simpa [F,triple] using realF,?_⟩
    intro v hv;obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv;exact own k
  have inject : Function.Injective F := fun i j eq => keys.1 (Finset.image_injective oi eq)
  have left := (Finset.card_le_card cover).trans Finset.card_image_le
  have right := Finset.card_le_card trueFaces
  rw [Finset.card_image_of_injective _ inject] at right
  exact left.trans right

theorem no_island (hb : (positiveOwners d).card=16) (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {x : Fin n} (island : OwnerAnnulus.Sixteen.Wide.Island D Q x) : False := by
  obtain ⟨y,inQ,eq⟩:=general_parent_budget A P (budget D (enough D hb M hn coarse cap)) island.1
  have adj := (Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self y)).2
  exact Finset.disjoint_left.mp A.nonowners inQ (island.2.1 adj)

inductive Boundary (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11)
      (x y : Fin n) (shape : OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
  | ear (full : Q=Finset.univ \ positiveOwners d) (counts : (n=28 ∧ Q.card=12) ∨ (n=29 ∧ Q.card=13))
      (f : Finset (Fin n)) (face : f∈D.labels.1) (only : f⊆positiveOwners d)
      (i j : O) (chord : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
      (leftRight : j≠OwnerAnnulus.Sixteen.Cut.nextOwner i ∧ i≠OwnerAnnulus.Sixteen.Cut.nextOwner j)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13)
      {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A)
      (W : OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (first : OwnerAnnulus.Sixteen.Wide.Shift.Misses W) (angles : OwnerAnnulus.Sixteen.Wide.Arcs.Observed W)

theorem at_boundary {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} [NeZero P.size]
    (M : CappedMinimum 29 n r d) (hn : n≤29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (A : Autonomous d mark r D.labels Q) (H : OwnerAnnulus.Sixteen.Wide.Classified D hb P) : Boundary D hb P := by
  cases H with
  | island _ _ _ x bad => exact (no_island D hb M hn coarse cap A P bad).elim
  | leaf h q k x y shape => exact .leaf h q k x y shape
  | ear f sz s z o i j e n => exact .ear f sz s z o i j e n
  | ring f o s st a b w pay => exact .ring f o s st a b w pay (OwnerAnnulus.Sixteen.Wide.Arcs.actual w M.covering.1 cap)

end
end DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
