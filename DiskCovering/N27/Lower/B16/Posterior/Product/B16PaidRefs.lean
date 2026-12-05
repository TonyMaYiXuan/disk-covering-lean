module

public import DiskCovering.N27.Lower.Posterior.StructuralTransport
public import DiskCovering.N27.Lower.Posterior.Sound

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16PaidRefs

open Residual PhaseClosure PhaseClosure.CompactOrdinaryKernel PhaseClosure.CompactSourcesCodec

abbrev Ref := Nat × Residual.Data
abbrev Paid := { d : Residual.Data // FramedSourceFamily.Excluded 15 d }
abbrev Group := { rs : List Ref // ∀ r ∈ rs, FramedSourceFamily.Excluded 15 r.2 }

def projected (rs : List (Posterior.Entry 15)) : List Ref :=
  (rs.filter (fun r => r.2.2.length == 1)).map (fun r => (r.1,r.2.1))

def readRefs (text : String) : Option (List Ref) := parseCompressed
  (list (pair nat CompactOrdinaryKernel.data)) text

def binds (rows : List Ref) (code : String) : Bool :=
  match Posterior.readBlock 15 code with
  | none => false
  | some table => decide (projected table = rows)

def certified (rs : List Ref) (code : String) (keys : List Nat)
    (h : Posterior.accepts 15 code keys = true) (hb : binds rs code = true) : Group := by
  refine ⟨rs,?_⟩
  intro r hr
  cases he : Posterior.readBlock 15 code with
  | none => simp [binds,he] at hb
  | some rows =>
    rw [binds,he] at hb
    rw [← (of_decide_eq_true hb : projected rows=rs)] at hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha,hs⟩ := List.mem_filter.mp ha
    rw [Posterior.accepts,he] at h
    have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ ha
    rcases a with ⟨key,ref,ps⟩
    change (ps.length == 1)=true at hs
    cases ps with
    | nil => simp at hs
    | cons p qs =>
      cases qs with
      | cons q tail => simp at hs
      | nil =>
        intro R C hcount frame hframe incidence
        exact Posterior.ordinary_excluded key ref p hc C hcount frame hframe incidence

abbrev Cached := { t : Paid × List StructuralTransport.Arm // t.2 = StructuralTransport.active t.1.val }

def cache (d : Paid) : Cached := ⟨(d,StructuralTransport.active d.val),rfl⟩

def «seal» (g : Group) : Array (Nat × Cached) :=
  (g.val.attach.map (fun r => (r.val.1,cache ⟨r.val.2,g.property r.val r.property⟩))).toArray

def get (g : Array (Nat × Cached)) (index key : Nat) : Option Cached := do
  let r ← g[index]?
  if r.1=key then return r.2
  none

end DiskCovering.N27.Posterior.Product.B16PaidRefs
