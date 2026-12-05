module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Format
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound
public import DiskCovering.N27.Lower.Posterior.StructuralTransport

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid

open Residual PhaseClosure PhaseClosure.CompactOrdinaryKernel PhaseClosure.CompactSourcesCodec

abbrev Paid := { d : Residual.Data // FramedSourceFamily.Excluded 16 d }
abbrev Cached := { p : Paid × List StructuralTransport.Arm // p.2=StructuralTransport.active p.1.val }

theorem sufficient (e : Posterior.Entry 16) (h : adequate e = true) :
    FramedSourceFamily.Excluded 16 e.2.1 := by
  rcases e with ⟨key,d,ps⟩
  cases ps with
  | nil => simp [adequate] at h
  | cons p qs =>
    cases qs with
    | cons q tail => simp [adequate] at h
    | nil =>
      change (decide (p.source=d ∧ p.cutRows=0) && PhaseBatchReplay.check p.packed (upperRadiusQ^2))=true at h
      have both := Bool.and_eq_true_iff.mp h
      obtain ⟨equal,noCuts⟩ := of_decide_eq_true both.1
      have complete : p.packed.check (upperRadiusQ^2) = true :=
        (PhaseBatchReplay.check_eq p.packed (upperRadiusQ^2) PhaseBatch.check_seventeen).symm.trans both.2
      rw [← equal]
      intro R C hcount frame hframe incidence
      exact FramedSourceFamily.ordinary p.packed complete noCuts C hcount frame hframe incidence

theorem accepted_source (refs : List Ref) (code : String) (h : accepted refs code=true)
    (r : Ref) (hr : r∈refs) : FramedSourceFamily.Excluded 16 r.2 := by
  cases hd : Posterior.readBlock 16 code with
  | none => simp [accepted,hd] at h
  | some xs =>
    rw [accepted,hd] at h
    have both := Bool.and_eq_true_iff.mp h
    have same : xs.map original=refs := of_decide_eq_true both.1
    rw [←same] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    intro R C hcount frame hframe incidence
    exact sufficient e (List.all_eq_true.mp both.2 e he) C hcount frame hframe incidence

def cache (p : Paid) : Cached := ⟨(p,StructuralTransport.active p.val),rfl⟩

def sourceGroup (refs : List Ref) (code : String) (h : accepted refs code=true) :
    Array (Nat × Cached) :=
  (refs.attach.map (fun r => (r.val.1,cache ⟨r.val.2,accepted_source refs code h r.val r.property⟩))).toArray

def getSource (group : Array (Nat × Cached)) (i key : Nat) : Option Cached := do
  let p ← group[i]?
  if p.1=key then return p.2 else none

end DiskCovering.N27.Posterior.Product.B17Paid
