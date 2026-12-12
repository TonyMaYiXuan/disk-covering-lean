module

public import DiskCovering.N15.Lower.Classification.FiniteModel

@[expose] public section

/-! Literal transport of complete models, with explicit inverse maps.

For a reflected owner cycle, anchor i is mapped using center i+1.  This is
checked independently of the canonical lookup key.  All 43 auxiliary
points, every face and all rods are checked in both directions.
-/
namespace DiskCovering.N15.Lower.Classification.Census

structure TransportData where
  center : List Nat
  auxiliary : List Nat
  inverse : List Nat
  shift : Nat
  reflected : Bool
  deriving Repr, DecidableEq

def TransportData.centerAt (t : TransportData) (i : Nat) : Nat := t.center.getD i 0
def TransportData.forward (t : TransportData) (i : Nat) : Nat := t.auxiliary.getD i 0
def TransportData.backward (t : TransportData) (i : Nat) : Nat := t.inverse.getD i 0

def dihedral (B shift : Nat) (reflected : Bool) (i : Nat) : Nat :=
  if reflected then (shift + B - i % B) % B else (shift + i) % B

def TransportData.Valid (source target : Model) (t : TransportData) : Prop :=
  source.Valid ∧ target.Valid ∧ source.B = target.B ∧
  t.center.length = 15 ∧ t.auxiliary.length = 43 ∧ t.inverse.length = 43 ∧
  (∀ i : Fin 43,
    t.forward i < 43 ∧ t.backward i < 43 ∧
    t.backward (t.forward i) = i ∧ t.forward (t.backward i) = i) ∧
  (∀ i : Fin 15,
    t.centerAt i < 15 ∧ (t.centerAt i < source.B ↔ i.val < source.B) ∧
    t.forward (source.B + i.val) = target.B + t.centerAt i) ∧
  t.shift < source.B ∧
  (∀ i : Fin source.B,
    t.centerAt i = dihedral source.B t.shift t.reflected i ∧
    t.forward i = t.centerAt (if t.reflected then (i.val+1) % source.B else i.val) ∧
    t.backward i < source.B) ∧
  (∀ j : Fin source.faces.length, ∃ k : Fin target.faces.length,
    ((source.faces.get j).vertexSet.image t.centerAt) = (target.faces.get k).vertexSet ∧
      t.forward (source.B + 15 + j.val) = target.B + 15 + k.val) ∧
  (∀ e ∈ source.rods, edgeImage t.forward e ∈ target.rods.map edgeKey) ∧
  (∀ e ∈ target.rods, edgeImage t.backward e ∈ source.rods.map edgeKey)

instance (source target : Model) (t : TransportData) :
    Decidable (t.Valid source target) := by
  unfold TransportData.Valid
  infer_instance

def TransportData.check (source target : Model) (t : TransportData) : Bool :=
  decide (t.Valid source target)

theorem TransportData.valid_of_check {source target : Model} {t : TransportData}
    (h : t.check source target = true) : t.Valid source target :=
  of_decide_eq_true h

theorem TransportData.rods_sound {source target : Model} {t : TransportData}
    (h : t.check source target = true) {p : Nat → Point} {r : ℝ}
    (hp : RodBounds source p r) : RodBounds target (p ∘ t.backward) r := by
  have hv := t.valid_of_check h
  rcases hv with ⟨hs, ht, hB, hcl, hal, hil, hperm, hc, hshift, hanchor, hface, hf, hb⟩
  apply rodBounds_transport t.backward ?_ hp
  exact hb

theorem TransportData.anchors_sound {source target : Model} {t : TransportData}
    (h : t.check source target = true) {p : Nat → Point}
    (hp : UnitAnchors source p) : UnitAnchors target (p ∘ t.backward) := by
  have hv := t.valid_of_check h
  rcases hv with ⟨hs, ht, hB, hcl, hal, hil, hperm, hc, hshift, hanchor, hface, hf, hb⟩
  intro i hi
  have hiB : i < source.B := by simpa [hB] using List.mem_range.mp hi
  have hbB := (hanchor ⟨i, hiB⟩).2.2
  exact hp (t.backward i) (List.mem_range.mpr hbB)

/-- Every labelled source point reappears at exactly its prescribed target
slot.  This includes all centers and witnesses, not only boundary anchors. -/
theorem TransportData.point_identity {source target : Model} {t : TransportData}
    (h : t.check source target = true) (p : Nat → Point) (i : Fin 43) :
    (p ∘ t.backward) (t.forward i) = p i := by
  have hv := t.valid_of_check h
  rcases hv with ⟨hs, ht, hB, hcl, hal, hil, hperm, hc, hshift, hanchor, hface, hf, hb⟩
  simp only [Function.comp_apply, (hperm i).2.2.1]

/-- Reindexing the fifteen actual centers preserves coverage at the same
radius.  The selected covering center is transported, not replaced. -/
theorem TransportData.covers_sound {source target : Model} {t : TransportData}
    (h : t.check source target = true) (p : Nat → Point) (r : ℝ)
    (hp : covers 15 (fun i => p (source.B + i.val)) r) :
    covers 15 (fun i => p (t.backward (target.B + i.val))) r := by
  have hv := t.valid_of_check h
  rcases hv with ⟨hs, ht, hB, hcl, hal, hil, hperm, hc, hshift, hanchor, hface, hf, hb⟩
  refine ⟨hp.1, ?_⟩
  intro q hq
  obtain ⟨i, hi⟩ := hp.2 q hq
  refine ⟨⟨t.centerAt i, (hc i).1⟩, ?_⟩
  have hslot : source.B + i.val < 43 := by
    have hBi := hs.1
    have hi := i.isLt
    rcases hBi with hBi | hBi <;> omega
  have hid := (hperm ⟨source.B + i.val, hslot⟩).2.2.1
  change t.backward (t.forward (source.B + i.val)) = source.B + i.val at hid
  rw [(hc i).2.2] at hid
  simpa only [hid] using hi

end DiskCovering.N15.Lower.Classification.Census
