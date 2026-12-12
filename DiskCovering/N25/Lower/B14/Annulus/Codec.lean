module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.Classification.B14AnnularForm

@[expose] public section

/-! CompactData decoder and soundness bridge for `B14.Annulus` blocks. -/

namespace DiskCovering.N25.Lower.B14.Annulus.Codec
open Geometry.Basic (length)

open _root_.DiskCovering Classification.B14AnnularForm

private def readFaceFor (t : Triangle) : Exact.Certificate.CompactStream.Reader Face := fun c => do
  let (u, c) ← Exact.Certificate.CompactStream.readInt c
  let (v, c) ← Exact.Certificate.CompactStream.readInt c
  let (w, c) ← Exact.Certificate.CompactStream.readInt c
  let (uv, c) ← Exact.Certificate.CompactStream.readInt c
  let (vw, c) ← Exact.Certificate.CompactStream.readInt c
  let (uw, c) ← Exact.Certificate.CompactStream.readInt c
  return (⟨t.1, t.2.1, t.2.2, u, v, w, uv, vw, uw⟩, c)

private def readFacesFor : List Triangle → Exact.Certificate.CompactStream.Reader (List Face)
  | [], c => some ([], c)
  | t :: rest, c => do
      let (f, c) ← readFaceFor t c
      let (fs, c) ← readFacesFor rest c
      return (f :: fs, c)

private theorem readFacesFor_map_tri (ts : List Triangle) (c : Exact.Certificate.CompactStream.Cursor)
    (fs : List Face) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readFacesFor ts c = some (fs, c')) :
    fs.map Classification.B14AnnularForm.Face.triangle = ts := by
  induction ts generalizing c fs c' with
  | nil =>
      simp only [readFacesFor, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | cons t rest ih =>
      simp only [readFacesFor, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨f, c1⟩, hf, ⟨fs', c2⟩, hrest, hmk⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hmk
      rw [← hmk.1, List.map_cons]
      have hft : f.triangle = t := by
        simp only [readFaceFor, bind, Option.bind_eq_some_iff] at hf
        rcases hf with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, heq⟩
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at heq
        rw [← heq.1]
        rfl
      rw [hft, ih c1 fs' c2 hrest]

private def readCorePrice (charge : Bool) : Exact.Certificate.CompactStream.Reader Int := fun c =>
  if charge then
    match Exact.Certificate.CompactStream.readInt c with
    | none => none
    | some (v, c') => if v = 0 then none else some (v, c')
  else
    some (0, c)

private theorem readCorePrice_spec (charge : Bool) (c : Exact.Certificate.CompactStream.Cursor)
    (v : Int) (c' : Exact.Certificate.CompactStream.Cursor) (h : readCorePrice charge c = some (v, c')) :
    decide (v ≠ 0) = charge := by
  cases charge with
  | false =>
      simp only [readCorePrice, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.1]
      decide
  | true =>
      simp only [readCorePrice, ↓reduceIte] at h
      cases hr : Exact.Certificate.CompactStream.readInt c with
      | none => simp [hr] at h
      | some vc =>
          rcases vc with ⟨u, c1⟩
          simp only [hr] at h
          split_ifs at h with hu0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          exact decide_eq_true hu0

private def readRowFor (s : Shape) : Exact.Certificate.CompactStream.Reader Row := fun c => do
  let (first, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 14 c
  let (last, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 14 c
  let (unit, c) ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 14 c
  let (band, c) ← readFacesFor s.band c
  let (core, c) ← readFacesFor s.core c
  let (allP, c) ← Exact.Certificate.CompactStream.readInt c
  let (bandP, c) ← Exact.Certificate.CompactStream.readInt c
  let (coreP, c) ← readCorePrice s.chargeCore c
  let (en, c) ← Exact.Certificate.CompactStream.readNat c
  if en > 1 then none
  else return (⟨first.toArray, last.toArray, unit.toArray, band, core, allP, bandP, coreP, en == 1⟩, c)

private theorem readRowFor_footprint (s : Shape) (c : Exact.Certificate.CompactStream.Cursor)
    (r : Row) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readRowFor s c = some (r, c')) :
    footprint r = s := by
  simp only [readRowFor, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨_, _⟩, _, ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨band, _⟩, hband, ⟨core, _⟩, hcore,
    ⟨_, _⟩, _, ⟨_, _⟩, _, ⟨coreP, _⟩, hcoreP, ⟨en, _⟩, _, hfin⟩
  split_ifs at hfin with hen
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hfin
  cases s with
  | mk sb sc scc =>
      rw [← hfin.1]
      simp only [footprint]
      rw [readFacesFor_map_tri sb _ band _ hband, readFacesFor_map_tri sc _ core _ hcore,
        readCorePrice_spec scc _ coreP _ hcoreP]

private def readRowsFor : List Shape → Exact.Certificate.CompactStream.Reader (List Row)
  | [], c => some ([], c)
  | s :: rest, c => do
      let (r, c) ← readRowFor s c
      let (rs, c) ← readRowsFor rest c
      return (r :: rs, c)

private theorem readRowsFor_map_footprint (ss : List Shape) (c : Exact.Certificate.CompactStream.Cursor)
    (rs : List Row) (c' : Exact.Certificate.CompactStream.Cursor)
    (h : readRowsFor ss c = some (rs, c')) :
    rs.map footprint = ss := by
  induction ss generalizing c rs c' with
  | nil =>
      simp only [readRowsFor, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | cons s rest ih =>
      simp only [readRowsFor, bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨r, c1⟩, hr, ⟨rs', c2⟩, hrest, hmk⟩
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hmk
      rw [← hmk.1, List.map_cons, readRowFor_footprint s c r c1 hr, ih c1 rs' c2 hrest]

@[no_expose] def decodeRows (ss : List Shape) (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (readRowsFor ss)

@[no_expose] def checkBlock (ss : List Shape) (count : Nat) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  ss.length == count &&
  match decodeRows ss p with
  | none => false
  | some rs => rs.all check

@[no_expose] def publishBlock (ss : List Shape) (count : Nat) (p : Exact.Certificate.CompactStream.Payload)
    (ok : checkBlock ss count p = true) : {b : PublicBlock // b.shapes = ss} := by
  unfold checkBlock at ok
  have h1 := (Bool.and_eq_true_iff.mp ok).2
  cases hd : decodeRows ss p with
  | none => simp [hd] at h1
  | some rs =>
      simp only [hd] at h1
      have halign : rs.map footprint = ss := by
        unfold decodeRows Exact.Certificate.CompactStream.parse at hd
        simp only [bind, Option.bind_eq_some_iff] at hd
        rcases hd with ⟨arr, _, ⟨rs', c'⟩, hread, hfin⟩
        split_ifs at hfin
        simp only [Option.some.injEq] at hfin
        rw [← hfin]
        exact readRowsFor_map_footprint ss ⟨arr, 0⟩ rs' c' hread
      exact ⟨⟨ss, rs, h1, halign⟩, rfl⟩

end DiskCovering.N25.Lower.B14.Annulus.Codec
