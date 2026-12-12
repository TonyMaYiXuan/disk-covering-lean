module

public import DiskCovering.N29.Lower.B17.Bridge.EntrySample

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain
open Exact.Interval
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- All three representative tariffs refer to actual faces, the actual
parent and the same ordered support endpoints used by the physical walk. -/
def Known (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let S := origins D hb
  let T := ownerSlots D hb z
  let c := fun j : Slot => realCell (length (scaled d (ownerAt D hb j)))
  ∃ a : Slot,∃ t : Fin 6,∃ E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,∃ ori : Orientation D.labels,
    (∀ f,0<tripleArea d (ori.val f)) ∧ 2≤t.val ∧ t.val≤3 ∧ Fits T a t ∧
    (∀ i∈free D hb z,c i=18 → c (K11.Classification.SeventeenEleven.Ear.Many.next S i)=74 →
      ((if i∈S then clippedFee else normalFee:ℤ):ℝ)≤10000000*ordinaryCost E ori i) ∧
    (t=2 → c a=18 → c (finish a t)=74 → (parentFee:ℝ)≤10000000*virtualCost D hb z p a t)

theorem actual_known (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {z p : Fin n}
    (zo : z∉positiveOwners d) (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (h : Remaining D hb z p) : Known D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right,corner,area⟩ := h
  obtain ⟨E⟩ := K11.Classification.SeventeenEleven.Ear.Many.packet D hb short
  obtain ⟨ori,pos⟩ := D.incidences.recurs.original_orientation M
  let S := origins D hb
  let R := fun j : Slot => length (scaled d (ownerAt D hb j))
  let c := fun j : Slot => realCell (R j)
  have rad := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have box (i : Slot) {j : Cell} (key : c i=j) : Contains (slab j) (R i) := key ▸ in_slab (rad i)
  refine ⟨a,t,E,ori,pos,fit.1,small,fit,?_,?_⟩
  · intro i mem u v
    have data := original_edge D hb M coarse cap E ori pos i (Finset.mem_sdiff.mp mem).1
    by_cases cut : i∈S
    · change EdgeGeometry (if i∈S then 2 else 1) false _ _ _ _ _ at data
      rw [ite_eq_left cut] at data
      rw [ite_eq_left cut]
      exact entry_sound data (by decide) (box i u) (box _ v) clipped_entry
    · change EdgeGeometry (if i∈S then 2 else 1) false _ _ _ _ _ at data
      rw [ite_eq_right cut] at data
      rw [ite_eq_right cut]
      exact entry_sound data (by decide) (box i u) (box _ v) normal_entry
  · intro t2 u v
    subst t
    have data := virtual_edge D hb M coarse cap zo small fit actual corner.1
    exact entry_sound data (by decide) (box a u) (box _ v) parent_entry

set_option maxHeartbeats 600000 in
attribute [local irreducible] gate in
/-- Six locally verified table witnesses suffice for the original outside
branch. The table and the proof depth may depend on the physical address. -/
theorem reject_all {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {z : Fin n}
    (a : Address D hb z)
    (done : ∀ t : Fin 6,2≤t.val → t.val≤3 → ∀ e : Fin 3,∃ A : Tables,∃ fuel : ℕ,gate A t e fuel=true) : False := by
  obtain ⟨s,t,e,two,three,fit,ears,pending⟩ := a
  obtain ⟨A,f,ck⟩ := done t two three e
  exact (show true ≠ false by decide) (ck.symm.trans (pending A f))

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
