module

public import DiskCovering.N29.Lower.B16.Leaf.Balance
public import DiskCovering.N29.Lower.Residual.Bridge.Trail
meta import DiskCovering.N29.Lower.B16.Leaf.Balance

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

abbrev ends := Residual.Bridge.Receiver.BridgeLeaf.Trace.ends
abbrev step := Residual.Bridge.Receiver.BridgeLeaf.Trace.step
abbrev travel := Residual.Bridge.Receiver.BridgeLeaf.Trace.travel

def fiber (T : Frame) (k : Slot) := Finset.univ.filter (fun j => T.support j=k)
def bridgeAt (T : Frame) (k : Slot) := decide (k=T.first ∨ k=finish T.first T.width)

def degree (S : Finset (Fin 9)) (bridge : Bool) (x : Small) : ℕ :=
  (∑ j : Fin 9,if j∈S ∧ (x=shell j ∨ x=shell (j+1)) then 1 else 0)+
    (if bridge=true ∧ (x=0 ∨ x=9) then 1 else 0)

theorem support_shape : ∀ (x : Small) (k l : Slot) (j : Fin 9),
    spoke x k⊆({DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell (j+1)),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer l}:Finset Site) ↔
      l=k ∧ (x=shell j ∨ x=shell (j+1)) := by native_decide

private theorem bridge_shape : ∀ (x : Small) (k l : Slot),
    spoke x k⊆({DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer l}:Finset Site) ↔
      l=k ∧ (x=0 ∨ x=9) := by native_decide

theorem fiber_le_two (T : Frame) (many : 8≤(Finset.univ.image T.support).card) (k : Slot) :
    (fiber T k).card≤2 := by
  let S := fiber T k
  let C := (Finset.univ \ S).image T.support
  have sub : Finset.univ.image T.support⊆insert k C := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    by_cases m : T.support j=k
    · simp [m]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [S,fiber] using m⟩)
  have image := Finset.card_le_card sub
  have top := Finset.card_insert_le k C
  have other : C.card≤(Finset.univ \ S).card := Finset.card_image_le
  have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ,Fintype.card_fin] at total
  change S.card≤2
  omega

theorem degree_eq (T : Frame) (hw : 2≤T.width.val) (k : Slot) (x : Small) :
    degree (fiber T k) (bridgeAt T k) x=cuts T x k := by
  have diff := (by decide : ∀ (k : Slot) (m : Fin 6),2≤m.val → finish k m≠k) T.first T.width hw
  have A (j : Fin 9) : (spoke x k⊆vertices T (.inr (.inl j))) ↔
      j∈fiber T k ∧ (x=shell j ∨ x=shell (j+1)) := by
    unfold vertices
    simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using support_shape x k (T.support j) j
  have B (b : Bool) : (spoke x k⊆vertices T (.inr (.inr b))) ↔
      (if b then finish T.first T.width else T.first)=k ∧ (x=0 ∨ x=9) :=
    bridge_shape _ _ _
  unfold cuts degree
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp_rw [A,B]
  by_cases l : k=T.first <;> by_cases r : k=finish T.first T.width <;>
    by_cases z : x=0 ∨ x=9 <;> simp_all [bridgeAt,eq_comm]

/-- A parity-admissible set of at most two shell edges, with the
optional bridge edge, joins the specified endpoints in some order. -/
theorem local_word (S : Finset (Fin 9)) (cap : S.card≤2) (b : Bool) (u v : Small)
    (even : ∀ x,(degree S b x+bits u v x)%2=0) :
    ∃ l,travel u l=some v ∧ (∀ j,l.count (shell j)=(if j∈S then 1 else 0)) ∧
      l.count 9=(if b then 1 else 0) := by
  exact Residual.Bridge.Receiver.BridgeLeaf.Trace.local_word S cap b u v even

structure LocalReplay (T : Frame) where
  word : Slot→List Small
  path : ∀ k,travel (T.side (prevOwner k)) (word k)=some (T.side k)
  shellCount : ∀ k j,(word k).count (shell j)=if T.support j=k then 1 else 0
  bridgeCount : ∀ k,(word k).count 9=if bridgeAt T k then 1 else 0

theorem replay (T : Frame) (hw : 2≤T.width.val) (bal : Balanced T)
    (many : 8≤(Finset.univ.image T.support).card) : Nonempty (LocalReplay T) := by
  have each (k : Slot) : ∃ l,travel (T.side (prevOwner k)) l=some (T.side k) ∧
      (∀ j,l.count (shell j)=if T.support j=k then 1 else 0) ∧
      l.count 9=(if bridgeAt T k then 1 else 0) := by
    simpa only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] using
      local_word (fiber T k) (fiber_le_two T many k) (bridgeAt T k) (T.side (prevOwner k)) (T.side k)
        (fun x => by rw [degree_eq T hw]; exact bal x k)
  choose l h p q using each
  exact ⟨⟨l,h,p,q⟩⟩

theorem travel_append (x : Small) (l m : List Small) :
    travel x (l++m)=(travel x l).bind (fun y => travel y m) := Residual.Bridge.Receiver.BridgeLeaf.Trace.travel_append x l m

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
