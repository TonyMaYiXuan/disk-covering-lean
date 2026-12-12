module

public import DiskCovering.N29.Lower.B16.RingTour
public import DiskCovering.N29.Lower.Residual.Bridge.Turns
meta import DiskCovering.N29.Lower.B16.RingTour

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcTurnCap cycleNext diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Residual.Bridge.Receiver.BridgeLeaf (steps reaches physical_short_turn liftDiff lifted_step_bound turnLimit)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n}

/-- In a sixteen-owner circle the six-rod and eight-rod obstructions
have respective inclusive index intervals [6,10] and [7,9]. -/
def forbidden (wide : Bool) (i j : O) : Prop :=
  if wide then 7≤steps i j ∧ steps i j≤9 else 6≤steps i j ∧ steps i j≤10
instance (wide : Bool) (i j : O) : Decidable (forbidden wide i j) := by unfold forbidden;infer_instance

theorem cast_steps {b : ℕ} (h : b=16) (i j : O) :
    steps (finCongr h.symm i) (finCongr h.symm j)=steps i j := by subst b;rfl

theorem window (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=16) (wide : Bool) {x y} {i j : O}
    (edge : if wide then y∈neighbors D.labels.1 x else x=y)
    (hi : reaches D x (slot hb i)) (hj : reaches D y (slot hb j)) : ¬ forbidden wide i j := by
  intro h
  have finite : ∀ wide i j,forbidden wide i j → i≠j ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit wide ∧
      (steps j i:ℚ)*arcTurnCap<1-turnLimit wide := by native_decide
  obtain ⟨dif,fw,bw⟩ := finite wide i j h
  have lift {k : ℕ} (H : (k:ℚ)*arcTurnCap<1-turnLimit wide) :
      (k:ℝ)*(arcTurnCap:ℝ)<1-(turnLimit wide:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_lt (K:=ℝ)).mpr H
  have upper := physical_short_turn D M.covering hu wide edge hi hj
    (by simpa only [slot,cast_steps hb] using lift fw)
  have back := lifted_step_bound D.arcs (slot hb j) (slot hb i)
  have limit : (steps (slot hb j) (slot hb i):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit wide:ℝ) := by
    simpa only [slot,cast_steps hb] using lift bw
  have different : (slot hb i).val≠(slot hb j).val := fun eq => dif ((slot hb).injective (Fin.ext eq))
  have circle : liftDiff D.turns (slot hb i) (slot hb j)+liftDiff D.turns (slot hb j) (slot hb i)=1 := by
    rcases lt_or_gt_of_ne different with h|h <;> simp [liftDiff,h,not_lt_of_gt h] <;> ring
  linarith only [upper,back,limit,circle]

def touches (i k : O) : Prop := k=i ∨ k=i+1 ∨ k=i+2
instance (i k : O) : Decidable (touches i k) := by unfold touches;infer_instance

theorem side_hits (A : Full D Q v o) (hb : (positiveOwners d).card=16) {T : Frame} (B : Bound A hb T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (i k : O) (hk : touches i k) : reaches D (v (T.side i)) (slot hb k) := by
  let x := v (T.side i)
  have mem : x ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
    rw [←L.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ (T.side i))
  have xq : x∈Q := (Finset.mem_filter.mp mem).1
  have neq (j : O) : x≠D.owner (slot hb j) := by
    intro eq
    have owner : D.owner (slot hb j) ∈ Finset.univ.image D.owner :=
      Finset.mem_image_of_mem D.owner (Finset.mem_univ (slot hb j))
    rw [D.listed.2.1] at owner
    exact Finset.disjoint_left.mp dis xq (eq.symm ▸ owner)
  have face := A.rimFaces (slot hb i)
  change {A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))}∈D.labels.1 at face
  have next (j : O) : cycleNext (slot hb j)=slot hb (j+1) := slot_next hb j
  rw [B.rim,next] at face
  have first := adjacent_of_face face (neq i) (by simp [x] : x∈{v (T.side i),D.owner (slot hb i),D.owner (slot hb (i+1))})
    (by simp : D.owner (slot hb i)∈{v (T.side i),D.owner (slot hb i),D.owner (slot hb (i+1))})
  have last : D.owner (slot hb (i+1))∈neighbors D.labels.1 x := adjacent_of_face face (neq (i+1)) (by simp [x]) (by simp)
  rcases hk with rfl|rfl|rfl
  · exact Or.inl first
  · exact Or.inl last
  · exact Or.inr ⟨slot hb (i+1),by rw [next];congr 1;abel,last⟩

def Compatible (T : Frame) : Prop :=
  ∀ i j a b : O,touches i a → touches j b →
    (T.side i=T.side j → ¬ forbidden false a b) ∧
    ((T.side i+1=T.side j ∨ T.side j+1=T.side i) → ¬ forbidden true a b)

theorem compatible (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (A : Full D Q v o)
    (hb : (positiveOwners d).card=16) {T : Frame} (B : Bound A hb T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) : Compatible T := by
  intro i j a b ha hb'
  have left := side_hits A hb B L dis i a ha
  have right := side_hits A hb B L dis j b hb'
  have pair (k : S) : v (k+1)∈neighbors D.labels.1 (v k) := by
    have face := A.shellFaces k
    change {v k,v (finRotate 9 k),o k}∈D.labels.1 at face
    rw [show finRotate 9 k=k+1 from (by decide : ∀ k : S,finRotate 9 k=k+1) k] at face
    exact adjacent_of_face face (L.1.ne ((by decide : ∀ k : S,k≠k+1) k)) (by simp) (by simp)
  constructor
  · intro eq;exact window M hu hb false (congrArg v eq) left right
  · rintro (eq|eq)
    · exact window M hu hb true (eq ▸ pair (T.side i)) left right
    · exact window M hu hb true (neighbor_symm (eq ▸ pair (T.side j))) left right

def near (m : ℕ) (i j : O) : Prop := steps i j≤m ∨ steps j i≤m
instance (m : ℕ) (i j : O) : Decidable (near m i j) := by unfold near;infer_instance

private theorem spanTable : ∀ b : Bool,∀ i j : O,
    (∀ a c : O,touches i a → touches j c → ¬ forbidden b a c) → near (if b then 4 else 3) i j := by
  native_decide

private theorem fourColors : ∀ i j : O,near 3 i j → Fin.ofNat 4 i.val=Fin.ofNat 4 j.val → i=j := by
  decide +kernel

private def color (p i : O) : Fin 5 := Fin.ofNat 5 (i-p+4).val
private theorem fiveColors : ∀ p i j : O,near 4 p i → near 4 p j → near 4 i j → color p i=color p j → i=j := by
  native_decide

theorem at_most_four (T : Frame) (H : Compatible T) (x : S) : multiplicity T x≤4 := by
  let U := Finset.univ.filter (fun i : O => T.side i=x)
  have sides (i : O) (hi : i∈U) : T.side i=x := by simpa [U] using hi
  have one : Set.InjOn (fun i : O => Fin.ofNat 4 i.val) U := by
    intro i hi j hj eq
    apply fourColors i j _ eq
    exact spanTable false i j (fun a b p q => (H i j a b p q).1 ((sides i hi).trans (sides j hj).symm))
  simpa only [U,Finset.card_univ,Fintype.card_fin,multiplicity] using
    Finset.card_le_card_of_injOn (fun i : O => Fin.ofNat 4 i.val) (s:=U) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) one

/-- At most five original SOO sides in total can meet two consecutive shell vertices. -/
theorem consecutive (T : Frame) (H : Compatible T) (x : S) : multiplicity T x+multiplicity T (x+1)≤5 := by
  let A := Finset.univ.filter (fun i : O => T.side i=x)
  let B := Finset.univ.filter (fun i : O => T.side i=x+1)
  let U := A∪B
  have ne := (by decide : ∀ x : S,x≠x+1) x
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun i ha hb => ne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have lo (i : O) (hi : i∈U) : T.side i=x ∨ T.side i=x+1 := by simpa [U,A,B] using hi
  have close (i j : O) (hi : i∈U) (hj : j∈U) : near 4 i j := by
    by_cases eq : T.side i=T.side j
    · have n := spanTable false i j (fun a b p q => (H i j a b p q).1 eq)
      unfold near at n ⊢;simp only [Bool.false_eq_true,ite_false] at n;omega
    · have nbr : T.side i+1=T.side j ∨ T.side j+1=T.side i := by
        rcases lo i hi with a|a <;> rcases lo j hj with b|b <;> grind
      exact spanTable true i j (fun a b p q => (H i j a b p q).2 nbr)
  change A.card+B.card≤5
  rw [←Finset.card_union_of_disjoint dis]
  by_cases non : U.Nonempty
  · obtain ⟨p,hp⟩ := non
    have one : Set.InjOn (color p) U := fun _ hi _ hj eq => fiveColors p _ _ (close _ _ hp hi) (close _ _ hp hj) (close _ _ hi hj) eq
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card_of_injOn (color p) (s:=U) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _) one
  · change U.card≤5;rw [Finset.not_nonempty_iff_eq_empty.mp non];decide

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
