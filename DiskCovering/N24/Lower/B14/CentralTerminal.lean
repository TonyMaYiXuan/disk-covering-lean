module

public import DiskCovering.N24.Lower.B14.PositiveTerminal
meta import DiskCovering.N24.Lower.B14.PositiveTerminal

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralTerminal
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress

structure Entry where
  word : List ℕ
  faces : List ℕ
  provider : Fin 1076 ⊕ Fin 1439

def readEntry : Reader Entry := fun cursor => do
  let (w,c) ← readList readNat cursor
  let (f,c) ← readList readNat c
  let (t,c) ← readNat c
  let (i,c) ← readNat c
  if t=0 then
    if h : i<1076 then return (⟨w,f,.inl ⟨i,h⟩⟩,c) else none
  else if t=1 then
    if h : i<1439 then return (⟨w,f,.inr ⟨i,h⟩⟩,c) else none
  else none

theorem positive_count : DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size = 1076 := by native_decide

def positiveIndex (n : Fin 1076) : Fin DiskCovering.N24.Lower.B14.Positive.checkedRows.val.size := n.cast positive_count.symm

def Entry.check (t : Entry) : Bool :=
  match t.provider with
  | .inl n =>
    let r := DiskCovering.N24.Lower.B14.Positive.checkedRows.val.get (positiveIndex n)
    decide (r.word=t.word ∧ r.faces=t.faces)
  | .inr n =>
    let r := DiskCovering.N24.Lower.B14.StressTerminal.row n
    decide (r.word=t.word) && DiskCovering.N24.Lower.B14.StressTerminal.valid r t.word.length t.faces

/-- The owner and deep-site numbering, the face witnesses and every price are
taken on the same placement. Both possible radius bounds use its actual arcs. -/
theorem Entry.excludes (t : Entry) (ok : t.check=true)
    {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
    (P : Placement D C) (L : Labels D C P.O P.S) (hs : t.word.length = C.rim.size)
    (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (hu : D.rho≤comparisonRadius) (original : ∀ x∈t.faces, x∈source D C L) : False := by
  cases h : t.provider with
  | inl n =>
    simp only [Entry.check,h,decide_eq_true_eq] at ok
    apply DiskCovering.N24.Lower.B14.PositiveTerminal.at_index P L.site (positiveIndex n) L.owner_eq _ hu
    intro x hx
    exact source_is_original D C L (original x (ok.2 ▸ hx))
  | inr n =>
    simp only [Entry.check,h,Bool.and_eq_true] at ok
    exact DiskCovering.N24.Lower.B14.StressTerminal.sound D C n hs hb hm ha hu P L t.faces original ok.2

end DiskCovering.N24.Lower.B14.CentralTerminal
