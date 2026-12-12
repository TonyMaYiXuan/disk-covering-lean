module

public import DiskCovering.N26.Lower.B16.CoreSpatial.Model
public import DiskCovering.N26.Lower.B16.Ring.Ordinary

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapFree.Residual.B16CapFree
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform Spatial.Residual.B16Spatial Classification.Uniform Classification.ActualCentral
open DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Entry where
  word : List Nat
  rows : Array (Constraint × Nat)

def Entry.faces (e : Entry) := ringFaces (wordPins e.word) ++ ordinaryFaces e.word
def Entry.system (e : Entry) : Spatial.Residual.B16Spatial.System := ⟨e.faces,e.rows⟩
def Entry.check (e : Entry) : Bool := if e.rows.isEmpty then !consistent e.faces else e.system.ok

def readEntry : Reader Entry := fun c => do
  let (w,c) ← readList readNat c
  let (rs,c) ← readArray readConstraint c
  return (⟨w,rs⟩,c)

def entries (code : Payload) := (parse code (readList readEntry)).getD []
def valid (code : Payload) : Bool :=
  match parse code (readList readEntry) with | none => false | some l => l.all Entry.check

theorem valid_entry (code : Payload) (ok : valid code=true) (e : Entry) (h : e∈entries code) : e.check=true := by
  cases p : parse code (readList readEntry) with
  | none => simp [valid,p] at ok
  | some l =>
    have all : l.all Entry.check=true := by simpa [valid,p] using ok
    exact List.all_eq_true.mp all _ (by simpa [entries,p] using h)

theorem sound {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (small : A.rim.size≤10) (cut : Fin A.rim.size) (cap : R≤workingUpper) (e : Entry)
    (ok : e.check=true) (hit : e.word=Ring.Residual.B16Ring.word D A hb cut) : False := by
  have sub : ∀f∈e.faces, f∈centralNet (positions D A hb cut) (centralCode D A hb cut) ++
      fanFaces D A hb full cut := by
    intro f hf
    rw [Entry.faces,hit,pins_eq] at hf
    rcases List.mem_append.mp hf with a|b
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl a)))
    · exact List.mem_append.mpr (Or.inr (ordinary_real D A hb full uncap cut f b))
  obtain ⟨T⟩ := full_face_realization D A hb full cut small sub
  unfold Entry.check at ok
  split at ok
  · have yes := actual_consistent T cap
    simp only [yes,Bool.not_true,Bool.false_eq_true] at ok
  · exact system_excludes e.system T cap ok

end DiskCovering.N26.Lower.B16.CapFree.Residual.B16CapFree
