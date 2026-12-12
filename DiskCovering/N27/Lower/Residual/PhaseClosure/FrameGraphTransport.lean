module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames

@[expose] public section

/-!
Compose a canonical graph occurrence with the actual word frame once.
The finite source frame and the actual-to-word frame are combined by the
same dihedral action on owners and switches. This explicitly handles the
reversed pair of owners at a reflected anchor.

All center occurrences and all recipes use ONE label map. Neither a face
nor a path can select an independent reflection or an independent center.
The original common-face witness is subsequently constructed in the same
actual target by SourceGraphTransport.Certificate.incidence.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport

variable {n m l : ℕ}

/-- A graph map is geometric proof data, not an unchecked numerical
certificate. Actual word/core/outer-face providers establish its fields. -/
structure Relabel (g : Target (n+1) m) (h : Target (n+1) l)
    (outer : Fin (n+1)) (reverse : Bool) where
  label : Fin m → Fin l
  injective : Function.Injective label
  owner : ∀ i, label (g.owner i) = h.owner (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner outer reverse i)
  edge : ∀ a b, g.edge a b = true → h.edge (label a) (label b) = true

def mapRecipe (f : Fin m → Fin l) : Recipe m → Recipe l
  | .point a => .point (f a)
  | .pair a b => .pair (f a) (f b)
  | .face a b c => .face (f a) (f b) (f c)

theorem mapRecipe_contains (f : Fin m → Fin l) (q : Recipe m) (v : Fin m)
    (hv : q.Contains v) : (mapRecipe f q).Contains (f v) := by
  cases q with
  | point a => exact congrArg f hv
  | pair a b => exact hv.imp (congrArg f) (congrArg f)
  | face a b c =>
    rcases hv with h | h | h
    · exact Or.inl (congrArg f h)
    · exact Or.inr (Or.inl (congrArg f h))
    · exact Or.inr (Or.inr (congrArg f h))

namespace Relabel
variable {g : Target (n+1) m} {h : Target (n+1) l}
  {outer : Fin (n+1)} {ro : Bool}

theorem recipe_valid (r : Relabel g h outer ro) (q : Recipe m) (hq : q.Valid g) :
    (mapRecipe r.label q).Valid h := by
  cases q with
  | point a => trivial
  | pair a b =>
    exact ⟨fun he => hq.1 (r.injective he), r.edge a b hq.2⟩
  | face a b c =>
    exact ⟨fun he => hq.1 (r.injective he),
      fun he => hq.2.1 (r.injective he),
      fun he => hq.2.2.1 (r.injective he),
      r.edge a b hq.2.2.2.1, r.edge b c hq.2.2.2.2.1,
      r.edge c a hq.2.2.2.2.2⟩

def composedFrame (outer inner : Fin (n+1)) (ro ri : Bool) :
    Energy.Graph.Exact.CyclicAngleTransport.Data (n+1) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.composeShift outer ro inner) (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.composeReverse ro ri)

def transport {d : Data} (r : Relabel g h outer ro)
    {inner : Fin (n+1)} {ri : Bool}
    (t : Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri)) :
    Certificate d h (composedFrame outer inner ro ri) where
  center := fun v => r.label (t.center v)
  face := fun f => mapRecipe r.label (t.face f)

theorem owner_endpoint (r : Relabel g h outer ro) (hB : n+1 = 16 ∨ n+1 = 17)
    (inner : Fin (n+1)) (ri : Bool) (i a : Fin (n+1))
    (ha : a = (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri).anchor i ∨
      a = SourcePathDomain.Cyclic.next ((DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri).anchor i)) :
    r.label (g.owner a) = h.owner ((composedFrame outer inner ro ri).anchor i) ∨
      r.label (g.owner a) = h.owner (SourcePathDomain.Cyclic.next ((composedFrame outer inner ro ri).anchor i)) := by
  have hm : DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner outer ro a ∈
      ({DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner outer ro (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.anchor inner ri i),
        DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.owner outer ro (SourcePathDomain.Cyclic.next (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.anchor inner ri i))} :
          Finset (Fin (n+1))) := by
    rcases ha with rfl | rfl <;> simp [DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame]
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.anchor_owner_pair_composition hB outer inner ro ri i] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rw [r.owner a]
  exact hm.imp (congrArg h.owner) (congrArg h.owner)

/-- Compose every source occurrence, including all folded labels and
every positive arm. No source weight or Required predicate is changed. -/
theorem transport_valid {d : Data} (r : Relabel g h outer ro)
    (hB : n+1 = 16 ∨ n+1 = 17) {inner : Fin (n+1)} {ri : Bool}
    (t : Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri)) (ht : t.Valid) :
    (r.transport t).Valid := by
  refine ⟨ht.1, ?_⟩
  intro e he
  have hh := ht.2 e he
  rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
  cases hub with
  | anchor a =>
    simp only [SourceGraphTransport.Certificate.ArmValid, hr] at hh ⊢
    obtain ⟨i, hai, hi⟩ := hh
    refine ⟨i, hai, ?_⟩
    rcases hi with hi | hi
    · change r.label (t.center v) = _ ∨ r.label (t.center v) = _
      rw [hi]
      exact r.owner_endpoint hB inner ri i _ (Or.inl rfl)
    · change r.label (t.center v) = _ ∨ r.label (t.center v) = _
      rw [hi]
      exact r.owner_endpoint hB inner ri i _ (Or.inr rfl)
  | face f =>
    simp only [SourceGraphTransport.Certificate.ArmValid, hr] at hh ⊢
    exact ⟨r.recipe_valid (t.face f) hh.1,
      mapRecipe_contains r.label (t.face f) (t.center v) hh.2⟩

noncomputable section

/-- The final exclusion uses the one original actual target. The only
source-side hypothesis is its already established full framed theorem. -/
theorem excludes {d : Data} (r : Relabel g h outer ro)
    (hB : n+1 = 16 ∨ n+1 = 17) {inner : Fin (n+1)} {ri : Bool}
    (t : Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri)) (ht : t.check = true)
    (source : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded n d)
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = n+1}
    (I : Realization C hcount h) : False := by
  have hvalid : (r.transport t).check = true := by
    apply decide_eq_true
    exact r.transport_valid hB t (of_decide_eq_true ht)
  exact source C hcount (composedFrame outer inner ro ri)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame_checked hB _ _)
    ((r.transport t).incidence hvalid I)

theorem same_physical_center {d : Data} (r : Relabel g h outer ro)
    {inner : Fin (n+1)} {ri : Bool}
    (t : Certificate d g (DiskCovering.N27.Lower.Residual.PhaseClosure.OwnerFrames.frame inner ri))
    {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count = n+1}
    (I : Realization C hcount h) (v : ℕ) :
    ((r.transport t).placement I).centerMap v = I.site (r.label (t.center v)) := rfl

end
end Relabel







end DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport
