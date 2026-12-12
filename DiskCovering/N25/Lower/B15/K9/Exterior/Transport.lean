module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Data
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B15.K9.Exterior.SparseFaces

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification

structure Route where
  word : Word
  source : Fin sourceCount
  owners : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15
  innerSites : Fin 10 → Fin 25
  choice : Array Kind

def Route.outer (r : Route) (i : Fin 15) : Fin 15 := ⟨r.owners.index i.val,r.owners.index_lt i.val⟩

def Route.site (r : Route) (v : Fin 25) : Fin 25 :=
  if h : v.val < 15 then out (r.outer ⟨v.val,h⟩)
  else r.innerSites ⟨v.val-15,by have := v.isLt; omega⟩

def Route.owns (r : Route) (i : Fin 15) (v : Fin 25) : Prop :=
  r.site v = out (r.outer i) ∨ r.site v = out (r.outer (nextOuter i))

def Route.part (r : Route) (f : Fin (entry r.source).stars) : Finset (Fin 25) :=
  members r.word r.choice[f.val]!

def Route.positiveRow (r : Route) :
    Labeling.Vertex 25 (entry r.source).stars → Labeling.Vertex 25 (entry r.source).stars → Bool
  | .anchor i, .center v | .center v, .anchor i =>
    decide (r.site v = out (r.outer i) ∨ r.site v = out (r.outer (nextOuter i)))
  | .face f, .center v | .center v, .face f => decide (r.site v ∈ r.part f)
  | _, _ => false

def Route.check (r : Route) : Bool :=
  (List.finRange 9).all (fun i => decide (fanEnd r.word (prevShell i) = fanStart r.word i)) &&
  (List.finRange (entry r.source).edges).all (fun e =>
    if 0 < (entry r.source).prices e then
      r.positiveRow (node ((entry r.source).ends e).1) (node ((entry r.source).ends e).2)
    else true)

def Route.onlyExterior (r : Route) : Bool :=
  (List.finRange (entry r.source).stars).all (fun f => r.choice[f.val]!.exterior)

def Route.exteriorCheck (r : Route) : Bool := r.check && r.onlyExterior

/-- The target's ordered outer centers use the same switch cut as the
source rod diagram, allowing either orientation of responsibility arcs. -/
def Route.Aligned {ρ : ℝ} {C : Prepared25 ρ} (r : Route) (T : SparseOriginal C r.word)
    (hB : C.boundary.count = 15) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : Prop :=
  ∀ i u, (u = r.outer i ∨ u = r.outer (nextOuter i)) →
    T.site (out u) = C.boundary.owner (originalIndex C hB m i) ∨
    T.site (out u) = C.boundary.owner (C.boundary.next (originalIndex C hB m i))

theorem Route.realize {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 15}
    (r : Route) (ok : r.check = true) (T : SparseOriginal C r.word)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (frame : r.Aligned T hB m)
    (stars : ∀ f : Fin (entry r.source).stars, T.Available r.choice[f.val]!) :
    Occurs C hB (entry r.source).stress := by
  obtain ⟨hseam,hrows⟩ := Bool.and_eq_true_iff.mp ok
  have seam (j : Fin 9) : fanEnd r.word (prevShell j) = fanStart r.word j :=
    of_decide_eq_true (List.all_eq_true.mp hseam j (List.mem_finRange j))
  let legs := fun f : Fin (entry r.source).stars =>
    Finset.univ.filter (fun v : Fin 25 => r.site v ∈ r.part f)
  have member (f : Fin (entry r.source).stars) (v : Fin 25) (h : r.site v ∈ r.part f) :
      v ∈ legs f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have own (i : Fin 15) (v : Fin 25) (h : r.owns i v) :
      T.site (r.site v) = C.boundary.owner (originalIndex C hB m i) ∨
      T.site (r.site v) = C.boundary.owner (C.boundary.next (originalIndex C hB m i)) := by
    rcases h with h | h
    · rw [h]
      exact frame i _ (Or.inl rfl)
    · rw [h]
      exact frame i _ (Or.inr rfl)
  apply occurs_of_targets C hB (entry r.source).stress m (fun v => T.site (r.site v)) legs
    (fun f => (r.part f).image T.site)
  · intro f
    exact T.realizes seam r.choice[f.val]! (stars f)
  · intro f v hv
    exact Finset.mem_image.mpr ⟨r.site v,(Finset.mem_filter.mp hv).2,rfl⟩
  · intro e he
    dsimp only [Entry.stress] at he ⊢
    rw [(entry r.source).prices_eq] at he
    have hr := List.all_eq_true.mp hrows e (List.mem_finRange e)
    simp only [he,ite_true] at hr
    rw [(entry r.source).ends_eq]
    generalize ha : node ((entry r.source).ends e).1 = a at hr ⊢
    generalize hb : node ((entry r.source).ends e).2 = b at hr ⊢
    cases a <;> cases b <;>
      simp only [Route.positiveRow, Bool.false_eq_true, decide_eq_true_eq] at hr
    all_goals first | exact own _ _ hr | exact member _ _ hr

/-- Compose the two center numberings, then move to the preceding switch if
the composed center order is reversed. The normalization always starts at a switch. -/
def switchFrame (a b : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 :=
  let rev := if a.reversed then !b.reversed else b.reversed
  ⟨⟨(a.index b.shift.val + (if rev then 14 else 0))%15,by omega⟩,rev⟩

theorem switch_incidence (a b : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (i j : Fin 15)
    (hj : j=i ∨ j=nextOuter i) :
    a.index (b.index j.val) = (switchFrame a b).index i.val ∨
    a.index (b.index j.val) = ((switchFrame a b).index i.val+1)%15 := by
  have := a.shift.isLt
  have := b.shift.isLt
  have := i.isLt
  rcases hj with rfl | rfl <;> cases ha : a.reversed <;> cases hb : b.reversed <;>
    simp [switchFrame,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,nextOuter,ha,hb] <;> omega

theorem Route.exists_aligned {ρ : ℝ} {C : Prepared25 ρ} (r : Route) (T : SparseOriginal C r.word)
    (hB : C.boundary.count = 15) : ∃ m, r.Aligned T hB m := by
  obtain ⟨a,ha⟩ := T.order
  let m := switchFrame a r.owners
  refine ⟨m,?_⟩
  intro i u hu
  rw [← T.owner u]
  have limb : a.index u.val = m.index i.val ∨ a.index u.val = (m.index i.val+1)%15 := by
    rcases hu with rfl | rfl
    · exact switch_incidence a r.owners i i (Or.inl rfl)
    · exact switch_incidence a r.owners i (nextOuter i) (Or.inr rfl)
  rcases limb with h | h
  · left
    apply congrArg C.boundary.owner
    apply Fin.ext
    exact (ha u).trans h
  · right
    apply congrArg C.boundary.owner
    apply Fin.ext
    change (T.ownerIndex u).val = (m.index i.val+1)%C.boundary.count
    calc
      (T.ownerIndex u).val = a.index u.val := ha u
      _ = (m.index i.val + 1) % 15 := h
      _ = (m.index i.val + 1) % C.boundary.count :=
        congrArg (fun count => (m.index i.val + 1) % count) hB.symm

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then some (⟨v, h⟩, c) else none

private def readKind : Exact.Certificate.CompactStream.Reader Kind := fun c => do
  let (tag, c) ← Exact.Certificate.CompactStream.readNat c
  match tag with
  | 0 => let (v, c) ← readFin 25 c; return (.isolated v, c)
  | 1 => let (i, c) ← readFin 15 c; return (.adjacentOwners i, c)
  | 2 => let (j, c) ← readFin 9 c; return (.outside j, c)
  | 3 => let (j, c) ← readFin 9 c; return (.unitStep j, c)
  | 4 =>
      let (a, c) ← readFin 25 c
      let (b, c) ← readFin 25 c
      let (d, c) ← readFin 25 c
      return (.physical a b d, c)
  | 5 =>
      let (a, c) ← readFin 10 c
      let (b, c) ← readFin 10 c
      let (d, c) ← readFin 10 c
      return (.central a b d, c)
  | _ => none

@[no_expose] def readRoute : Exact.Certificate.CompactStream.Reader Route := fun c => do
  let (word, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 9 c
  let (source, c) ← readFin sourceCount c
  let (own, c) ← Exact.Certificate.CompactStream.readNat c
  if hown : own / 2 < 15 then
    let (inner, c) ← Exact.Certificate.CompactStream.readMany (readFin 25) 10 c
    let (choice, c) ← Exact.Certificate.CompactStream.readArray readKind c
    let wArr := word.toArray
    let iArr := inner.toArray
    return (⟨fun i => wArr[i.val]!, source, ⟨⟨own / 2, hown⟩, own % 2 == 1⟩,
      fun i => iArr[i.val]!, choice⟩, c)
  else none

@[no_expose] def decodeRoutes (p : Exact.Certificate.CompactStream.Payload) : Option (List Route) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRoute)

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
