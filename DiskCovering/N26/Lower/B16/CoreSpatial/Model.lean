module

public import DiskCovering.N26.Lower.B16.Spatial.Decode
public import DiskCovering.N26.Lower.B16.Ring.Central

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CoreSpatial.Residual.B16CoreSpatial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform Spatial.Residual.B16Spatial Classification.Uniform DiskCovering.N26.Lower.Candidate
open Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi

structure Entry where
  ps : List Anchor
  required : Nat
  rows : Array (Constraint × Nat)

def subset (smaller larger : Nat) : Bool := (List.finRange 120).all fun i =>
  !smaller.testBit i.val || larger.testBit i.val

def Entry.system (e : Entry) : Spatial.Residual.B16Spatial.System := ⟨centralNet e.ps e.required,e.rows⟩

def Entry.ok (e : Entry) : Bool :=
  if e.rows.isEmpty then !consistent (centralNet e.ps e.required) else e.system.ok

def Entry.fits (e : Entry) (ps : List Anchor) (full : Nat) : Bool :=
  decide (e.ps=ps) && subset e.required full

def readEntry : Reader Entry := fun c => do
  let (ps,c) ← readList (DiskCovering.N26.Lower.Residual.index 16) c
  let (fs,c) ← readList (DiskCovering.N26.Lower.Residual.index 120) c
  let (rows,c) ← readArray readConstraint c
  return (⟨ps,fs.foldl (fun v i => v ||| (1 <<< i.val)) 0,rows⟩,c)

def entries (code : Payload) := (parse code (readList readEntry)).getD []
def valid (code : Payload) : Bool :=
  match parse code (readList readEntry) with | none => false | some l => l.all Entry.ok

theorem valid_entry (code : Payload) (ok : valid code=true) (e : Entry) (h : e∈entries code) : e.ok=true := by
  cases p : parse code (readList readEntry) with
  | none => simp [valid,p] at ok
  | some l =>
    have all : l.all Entry.ok=true := by simpa [valid,p] using ok
    exact List.all_eq_true.mp all _ (by simpa [entries,p] using h)

theorem core_subset {a b : Nat} (ok : subset a b=true) :
    ∀f∈coreFaces a,f∈coreFaces b := by
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have ha := (List.mem_filter.mp hi).2
  have both := List.all_eq_true.mp ok i (List.mem_finRange _)
  have hb : b.testBit i.val=true := by simpa only [ha,Bool.not_true,Bool.false_or] using both
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,hb⟩,rfl⟩

theorem sound {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (e : Entry) (ok : e.ok=true)
    {ps : List Anchor} {c : Nat} (T : RealizationOf D (centralNet ps c)) (fits : e.fits ps c=true)
    (cap : R≤workingUpper) : False := by
  have pair : e.ps=ps ∧ subset e.required c=true := by simpa only [Entry.fits,Bool.and_eq_true,decide_eq_true_eq] using fits
  obtain ⟨eq,sub⟩ := pair
  subst ps
  let net := centralNet e.ps e.required
  let S : RealizationOf D net := {
    arc := T.arc
    forward := T.forward
    label := T.label
    outer := T.outer
    faces := by
      intro f hf
      apply T.faces f
      rcases List.mem_append.mp hf with ring|core
      · exact List.mem_append.mpr (Or.inl ring)
      · exact List.mem_append.mpr (Or.inr (core_subset sub f core)) }
  unfold Entry.ok at ok
  split at ok <;> rename_i mode
  · have hc := actual_consistent S cap
    simp [net,hc] at ok
  · exact system_excludes e.system S cap ok

end DiskCovering.N26.Lower.B16.CoreSpatial.Residual.B16CoreSpatial
