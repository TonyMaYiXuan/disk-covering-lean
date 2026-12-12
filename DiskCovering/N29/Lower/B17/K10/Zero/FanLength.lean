module

public import DiskCovering.N29.Lower.B17.K10.FanLength
meta import DiskCovering.N29.Lower.B17.K10.FanLength

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (Measured intervalSteps paidRun)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical
noncomputable section

private def arcBlock (lo hi : Fin 18) := Finset.univ.filter (fun i : Slot=>lo.val≤ i.val ∧ i.val<hi.val)
private theorem six_index : ∀ lo hi : Fin 18,6≤(arcBlock lo hi).card →
      7≤((arcBlock lo hi).biUnion (K11.Classification.SeventeenEleven.Ear.Many.ends ∅)).card := by native_decide

/-- The six genuine clipped edges of a zero-ear fan reach at least seven
distinct original owners, although the six-rod diameter bound allows only
six original owner-neighbors of one physical shell center. -/
theorem zero_at_most_five {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
    (cap : r≤(Root.cap:ℝ)) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover)
    (zero : (origins D hb).card=0) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) : paidRun C.cumulative j≤5 := by
  let V:=C.cumulative;let s:=V.start;let S:=origins D hb;let o:=ownerAt D hb
  let x:=Central.Classification.SeventeenCentral.Annular.cell V j;let z:=C.patch.vertices (finCongr C.size.symm x)
  have eq : S=∅:=Finset.card_eq_zero.mp zero
  have cut (k : Nat) : Central.Classification.SeventeenCentral.Annular.cuts V k≤17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  let lo : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V j.val,by have h:=cut j.val;omega⟩
  let hi : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V (j.val+1),by have h:=cut (j.val+1);omega⟩
  let J:=arcBlock lo hi;let K:=J.biUnion (K11.Classification.SeventeenEleven.Ear.Many.ends ∅)
  have same : intervalSteps S s lo hi=J:=by ext k;simp [J,eq,intervalSteps,arcBlock,K11.Classification.SeventeenEleven.Ear.Many.kept]
  have owns (k : Slot) : o k∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  let move:=fun k : Slot=>o (s+k)
  have inj : Function.Injective move:=(rim17 D hb).1.comp (Equiv.addLeft s).injective
  have sub : K.image move⊆(positiveOwners d).filter (fun a=>a∈neighbors D.labels.1 z) := by
    intro a m
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp m
    obtain ⟨i,ji,ki⟩:=Finset.mem_biUnion.mp hk
    obtain ⟨l,h⟩:=(Finset.mem_filter.mp ji).2
    have live : s+i∈K11.Classification.SeventeenEleven.Ear.Many.kept S:=by simp [eq,K11.Classification.SeventeenEleven.Ear.Many.kept]
    have id : C.frame.side (s+i)=x:=by
      have real:=C.same_fan j i l h
      change C.frame.side (Central.Classification.SeventeenCentral.Annular.source S (s+i))=x at real
      simpa [Central.Classification.SeventeenCentral.Annular.source,eq] using real
    have shell : C.ears.w (s+i)=z:=by rw [←C.bound.fan _ live,id]
    have all:=C.ears.actual (s+i) live
    have trans : s+k∈K11.Classification.SeventeenEleven.Ear.Many.ends S (s+i):=by
      rw [eq];exact (by native_decide : ∀ s i k : Slot,k∈K11.Classification.SeventeenEleven.Ear.Many.ends ∅ i → s+k∈K11.Classification.SeventeenEleven.Ear.Many.ends ∅ (s+i)) s i k ki
    have non := C.ears.non (s+i) live
    rw [shell] at non all
    refine Finset.mem_filter.mpr ⟨owns _,?_⟩
    have different : z ≠ move k := by
      intro id
      apply non
      rw [id]
      exact owns (s+k)
    exact adjacent_of_face all different (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ trans))
  have bound:=six_owner_neighbors D hb cover cap z
  have limited:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj] at limited
  by_contra! large
  have six : 6≤J.card:=by rw [←same];exact large
  exact (by omega : ¬7≤K.card) (six_index lo hi six)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
structure BoundedFans (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Measured D Q hb cover where
  zero : (origins D hb).card=0 → ∀ j,paidRun cumulative j≤5

theorem original_both (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ\positiveOwners d)
    (h : Nonempty (Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb M.covering)) : Nonempty (BoundedFans D Q hb M.covering) := by
  obtain ⟨C⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.original D M A hn coarse cap full h
  exact ⟨⟨C,zero_at_most_five cap C.toCoordinates⟩⟩

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength
