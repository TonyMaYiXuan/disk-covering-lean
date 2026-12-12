module

public import DiskCovering.N27.Lower.B16.PhaseClosure.HighArea
public import DiskCovering.N27.Lower.B16.K8.Area.Shapes

@[expose] public section

namespace DiskCovering.N27.Lower.B16.PhaseClosure.B16HighArea

open DiskCovering.N27.Lower.Classification K8.Area.Classification.B16AreaEight DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi

def RefutedWord (w : List Nat) : Prop :=
  ∀ {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C),
    C.owners.card=16 → P.word=w → False

abbrev Rows := {ws : List (List Nat) // ∀ w ∈ ws, RefutedWord w}

structure Choice where
  word : List Nat
  index : Nat
  frame : Frame
  deriving DecidableEq, Repr

def Choice.test (c : Choice) : Bool :=
  match shapes.val[c.index]? with
  | none => false
  | some s => mounted s c.frame c.word

def checked (rs : List Choice) (ok : rs.all Choice.test=true) : Rows := by
  refine ⟨rs.map Choice.word,?_⟩
  intro w hw R C P hb he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  have h := List.all_eq_true.mp ok _ hc
  cases hs : shapes.val[c.index]? with
  | none => simp [Choice.test,hs] at h
  | some s =>
    rw [Choice.test,hs,← he] at h
    obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp hs
    exact excludes P hb s (shapes.property s (List.mem_iff_getElem.mpr ⟨_,hi,hv⟩)) c.frame h

def join (groups : List Rows) : Rows :=
  ⟨groups.flatMap Subtype.val, by
    intro w h
    obtain ⟨r,_,hm⟩ := List.mem_flatMap.mp h
    exact r.property w hm⟩

end DiskCovering.N27.Lower.B16.PhaseClosure.B16HighArea
