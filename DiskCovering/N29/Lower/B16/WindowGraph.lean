module

public import DiskCovering.N29.Lower.B16.WindowReplay
meta import DiskCovering.N29.Lower.B16.WindowReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcTurnCap diskEdges ownerShell positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Fin.NatCast
open Residual.Bridge.Receiver.BridgeLeaf (steps liftDiff turnLimit lifted_step_bound physical_short_turn)
open scoped BigOperators

def perm (a : S) (f : Bool) (i : S) := if f then a-i else a+i
private theorem inject : ∀ a f,Function.Injective (perm a f) := by decide +kernel
private theorem respects : ∀ a f wide i j,close wide i j → close wide (perm a f i) (perm a f j) := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

theorem marked_side (T : Frame) (R : Readout T 0) (i : O) :
    T.side i=perm (T.side (0-1)) R.flip (tag (ports T 0) i) := by
  simpa only [zero_add,perm,tag,axis] using R.side i

theorem marked_count (T : Frame) (R : Readout T 0) (i : S) :
    labels (ports T 0) i=multiplicity T (perm (T.side (0-1)) R.flip i) := by
  unfold labels multiplicity
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,marked_side T R j,(inject _ _).eq_iff]

theorem tight (W : Worded A hb) (R : Readout W.frame 0) : Tight (ports W.frame 0) := by
  intro j
  simp only [labelCounts_get,marked_count W.frame R j,marked_count W.frame R (j+1)]
  constructor
  · exact at_most_four _ W.paths _
  · obtain step|step := respects (W.frame.side (0-1)) R.flip true j (j+1) (Or.inl rfl)
    · rw [←step];exact consecutive _ W.paths _
    · rw [←step]
      calc
        _ = multiplicity W.frame (perm (W.frame.side (0-1)) R.flip (j+1)) +
            multiplicity W.frame (perm (W.frame.side (0-1)) R.flip (j+1)+1) := add_comm _ _
        _ ≤ 5 := consecutive _ W.paths _

def turn (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (i : O) : ℝ :=
  (D.turns (slot hb i).castSucc).val
theorem delta (i j : O) : liftDiff D.turns (slot hb i) (slot hb j)=turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  by_cases h : j.val < i.val <;> simp [liftDiff,wrap,turn,slot,h]
theorem nonnegative (i j : O) : 0≤turn D hb j-turn D hb i+(wrap i j:ℝ) := by
  let e := slot hb
  change 0≤(D.turns (e j).castSucc).val-(D.turns (e i).castSucc).val+(wrap i j:ℝ)
  by_cases h : j.val < i.val
  · have first := D.arcs.turns_strict.monotone (Fin.zero_le (e j).castSucc)
    have last := D.arcs.turns_strict.monotone (Fin.le_last (e i).castSucc)
    have endpts := D.arcs.closed_arcs.1
    simp only [wrap,ite_eq_left h,Rat.cast_one]
    linarith only [first,last,endpts]
  · have ord := D.arcs.turns_strict.monotone (show (e i).castSucc≤(e j).castSucc by change i.val≤j.val;omega)
    simp only [wrap,ite_eq_right h,Rat.cast_zero,add_zero]
    exact sub_nonneg.mpr ord

theorem charge (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (W : Worded A hb)
    (R : Readout W.frame 0)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (i j : O) (g : Kind) (h : legal (ports W.frame 0) i j g) :
    turn D hb j-turn D hb i≤(fee i j g:ℝ) := by
  by_cases fw : g=0
  · have next : j=i+1 := by simpa [legal,fw] using h
    subst j
    have step := lifted_step_bound D.arcs (slot hb i) (slot hb (i+1))
    have unit : steps (slot hb i) (slot hb (i+1))=1 := (cast_steps hb i (i+1)).trans
      ((by decide : ∀ x : O,steps x (x+1)=1) i)
    rw [unit,delta] at step
    simp only [fee,ite_eq_left fw,Rat.cast_sub]
    norm_num at step
    linarith only [step]
  by_cases bw : g=1
  · have hi := nonnegative (D:=D) (hb:=hb) j i
    simp only [fee,ite_eq_right fw,ite_eq_left bw];linarith only [hi]
  have check : seen (ports W.frame 0) (g==3) i j := by simpa only [legal,ite_eq_right fw,ite_eq_right bw] using h
  obtain ⟨⟨a,b,aa,bb,pair⟩,lim⟩ := check
  have x := side_hits A hb W.bound L dis a i aa
  have y := side_hits A hb W.bound L dis b j bb
  have same := respects (W.frame.side (0-1)) R.flip (g==3) _ _ pair
  rw [←marked_side W.frame R a,←marked_side W.frame R b] at same
  have nbr (z : S) : v (z+1)∈neighbors D.labels.1 (v z) := by
    have face := A.shellFaces z
    change {v z,v (finRotate 9 z),o z}∈D.labels.1 at face
    have nxt : finRotate 9 z=z+1 := (by decide : ∀ z : S,finRotate 9 z=z+1) z
    rw [nxt] at face
    exact adjacent_of_face face (L.1.ne ((by decide : ∀ z : S,z≠z+1) z)) (by simp) (by simp)
  have edge : if g==3 then v (W.frame.side b)∈neighbors D.labels.1 (v (W.frame.side a))
      else v (W.frame.side a)=v (W.frame.side b) := by
    cases k : (g==3)
    · exact congrArg v (by simpa only [k,close,Bool.false_eq_true,ite_false] using same)
    · rcases (show W.frame.side a+1=W.frame.side b ∨ W.frame.side b+1=W.frame.side a by
          simpa [close,k] using same) with eq|eq
      · exact eq ▸ nbr (W.frame.side a)
      · exact neighbor_symm (eq ▸ nbr (W.frame.side b))
  have span : (steps i j:ℝ)*(arcTurnCap:ℝ)<1-(turnLimit (g==3):ℝ) := by exact_mod_cast lim
  have bound := physical_short_turn D M.covering hu (g==3) edge x y
    (by simpa only [slot,cast_steps hb] using span)
  rw [delta (D:=D) (hb:=hb)] at bound
  simp only [fee,ite_eq_right fw,ite_eq_right bw,Rat.cast_sub]
  linarith only [bound]

private theorem negative_cycle {U : Finset O} {l : List (O×Kind)} (checked : Checked U l) (u : O→ℝ)
    (prices : ∀ i j g,legal U i j g → u j-u i≤(fee i j g:ℝ)) : False := by
  let value := fun k : Fin l.length => u (l.get k).1
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun (k : Fin l.length) _ => prices _ _ _ (checked.1 k))
  change (∑ k : Fin l.length,(value (finRotate l.length k)-value k))≤_ at bound
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate l.length) value,sub_self] at bound
  have neg : ((∑ k : Fin l.length,fee (l.get k).1 (l.get (finRotate l.length k)).1 (l.get k).2:ℚ):ℝ)<0 := by
    exact_mod_cast checked.2
  push_cast at neg
  exact neg.not_ge bound

theorem physical (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (W : Worded A hb)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) : Inside (ports W.frame 0) := by
  obtain ⟨R⟩ := W.readout 0
  rcases database _ R.size (tight W R) with yes|no
  · exact yes
  · exact (negative_cycle no (turn D hb) (charge M hu W R L dis)).elim
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window
