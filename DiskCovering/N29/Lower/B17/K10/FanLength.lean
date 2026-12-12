module

public import DiskCovering.N29.Lower.B17.K10.FourRun
meta import DiskCovering.N29.Lower.B17.K10.FourRun

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical
noncomputable section

/-- Original kept SOO positions in the half-open raw owner interval. -/
def intervalSteps (S : Finset Slot) (a : Slot) (l u : Nat) :=
  Finset.univ.filter (fun i : Slot=>l≤ i.val ∧ i.val<u ∧ a+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S)

def paidRun {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame} (C : Central.Classification.SeventeenCentral.Annular.Course S F) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  (intervalSteps S C.start (Central.Classification.SeventeenCentral.Annular.cuts C j.val) (Central.Classification.SeventeenCentral.Annular.cuts C (j.val+1))).card

private theorem shift : ∀ e s k : Slot,K11.Classification.SeventeenEleven.Ear.Many.next {e} (s+k)=s+K11.Classification.SeventeenEleven.Ear.Many.next {e-s} k ∧
    (s+k∈K11.Classification.SeventeenEleven.Ear.Many.kept {e} ↔ k∈K11.Classification.SeventeenEleven.Ear.Many.kept {e-s}) := by native_decide

private def block (e : Slot) (l u : Fin 18) :=
  Finset.univ.filter (fun i : Slot=>l.val≤ i.val ∧ i.val<u.val ∧ i∈K11.Classification.SeventeenEleven.Ear.Many.kept {e})

private theorem choose_four : ∀ e : Slot,∀ l u : Fin 18,4≤(block e l u).card →
    ∃ k : Slot,four {e} k⊆block e l u := by native_decide

theorem at_most_three {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (full : Q=Finset.univ\positiveOwners d) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb M.covering)
    (single : (origins D hb).card=1) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) : paidRun C.cumulative j≤3 := by
  let S:=origins D hb;let V:=C.cumulative;let s:=V.start
  obtain ⟨e,eq⟩:=Finset.card_eq_one.mp single
  have cut (i : Nat) : Central.Classification.SeventeenCentral.Annular.cuts V i≤17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  let l : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V j.val,by have h:=cut j.val;omega⟩
  let u : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V (j.val+1),by have h:=cut (j.val+1);omega⟩
  have sets : intervalSteps S s l u=block (e-s) l u:=by
    ext i;simp only [intervalSteps,block,Finset.mem_filter,Finset.mem_univ,true_and,show S={e} from eq,(shift e s i).2]
  by_contra! wide
  have ct : 4≤(block (e-s) l u).card:=by rw [←sets];exact wide
  obtain ⟨k,inside⟩:=choose_four (e-s) l u ct
  have moved : four S (s+k)=(four {e-s} k).image (s+·):=by
    rw [show S={e} from eq]
    simp only [four,(shift e s _).1,Finset.image_insert,Finset.image_singleton]
  let x:=Central.Classification.SeventeenCentral.Annular.cell V j;let z:=C.patch.vertices (finCongr C.size.symm x)
  apply no_four M A hn coarse cap full C.toTour.toChart single (s+k) z
  intro i h
  obtain ⟨a,am,rfl⟩:=Finset.mem_image.mp (moved ▸ h)
  have yes:=Finset.mem_filter.mp (inside am)
  have live : s+a∈K11.Classification.SeventeenEleven.Ear.Many.kept S:=by rw [show S={e} from eq];exact (shift e s a).2.mpr yes.2.2.2
  have real:=C.same_fan j a yes.2.1 yes.2.2.1
  have src : Central.Classification.SeventeenCentral.Annular.source S (s+a)=s+a:=by
    rw [show S={e} from eq] at live ⊢
    exact (by native_decide : ∀ (v w : Slot),w∈K11.Classification.SeventeenEleven.Ear.Many.kept {v} → Central.Classification.SeventeenCentral.Annular.source {v} w=w) e (s+a) live
  change C.frame.side (Central.Classification.SeventeenCentral.Annular.source S (s+a))=x at real
  rw [src] at real
  refine ⟨live,?_⟩
  change C.ears.w (s+a)=C.patch.vertices (finCongr C.size.symm x)
  rw [←C.bound.fan _ live,real]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
structure Measured (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover where
  single : (origins D hb).card=1 → ∀ j,paidRun cumulative j≤3

theorem original (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ\positiveOwners d)
    (h : Nonempty (Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb M.covering)) : Nonempty (Measured D Q hb M.covering) := by
  obtain ⟨C⟩:=h;exact ⟨⟨C,at_most_three M A hn coarse cap full C⟩⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
