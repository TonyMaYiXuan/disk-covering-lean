module

public import DiskCovering.N27.Lower.Residual.Posterior.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourceRecipes
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
open DiskCovering.N27.Root (upperRadiusQ)
open Residual.Posterior (Entry readBlock)

open DiskCovering.N27.Lower.Residual Residual.PhaseClosure.CompactOrdinaryKernel Residual.PhaseClosure.CompactSourcesCodec

abbrev Ref := Nat × DiskCovering.N27.Lower.Residual.Data

def readRefs (text : String) : Option (List Ref) :=
  parseCompressed (list (pair nat Residual.PhaseClosure.CompactOrdinaryKernel.data)) text

def adequate (e : Residual.Posterior.Entry 16) : Bool :=
  match e.2.2 with
  | [p] => decide (p.source=e.2.1 ∧ p.cutRows=0) && Residual.PhaseBatchReplay.check p.packed (upperRadiusQ^2)
  | _ => false

def original (r : Residual.Posterior.Entry 16) : Ref := (r.1,r.2.1)

def accepted (refs : List Ref) (code : String) : Bool :=
  match Residual.Posterior.readBlock 16 code with
  | none => false
  | some rows => decide (rows.map original=refs) && rows.all adequate

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid

open DiskCovering.N27.Lower.Residual Residual.PhaseClosure.SourceGraphTransport Residual.SourcePathDomain Residual.PhaseClosure.CompactSourcesCodec

structure Map where
  ordinal : Nat
  key : Nat
  shift : Fin 17
  reverse : Bool
  centers : Array (Fin 27)
  originalMask : Nat
  deriving DecidableEq, Repr

def Map.center (r : Map) (i : Nat) : Fin 27 := r.centers[i]?.getD 0

abbrev Request := Nat × Map

def readRequest : Parser Request := do
  let address ← nat
  let originalId ← nat
  let key ← nat
  let shift ← fin 17
  let reverse ← bool
  let centers ← Residual.PhaseClosure.CompactSourceRecipes.parseCenters
  let originalMask ← nat
  return (address,⟨originalId,key,shift,reverse,centers,originalMask⟩)

def readMaps (text : String) : Option (List Request) := parseCompressed (list readRequest) text

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
end

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
open Residual.Posterior (Entry readBlock)

open DiskCovering.N27.Lower.Residual Residual.PhaseClosure.CompactOrdinaryKernel Residual.PhaseClosure.CompactSourcesCodec

abbrev Paid := { d : DiskCovering.N27.Lower.Residual.Data // Residual.PhaseClosure.FramedSourceFamily.Excluded 16 d }
abbrev Cached := { p : Paid × List Residual.Posterior.StructuralTransport.Arm // p.2=Residual.Posterior.StructuralTransport.active p.1.val }

theorem sufficient (e : Residual.Posterior.Entry 16) (h : adequate e = true) :
    Residual.PhaseClosure.FramedSourceFamily.Excluded 16 e.2.1 := by
  rcases e with ⟨key,d,ps⟩
  cases ps with
  | nil => simp [adequate] at h
  | cons p qs =>
    cases qs with
    | cons q tail => simp [adequate] at h
    | nil =>
      change (decide (p.source=d ∧ p.cutRows=0) && Residual.PhaseBatchReplay.check p.packed (DiskCovering.N27.Root.upperRadiusQ^2))=true at h
      have both := Bool.and_eq_true_iff.mp h
      obtain ⟨equal,noCuts⟩ := of_decide_eq_true both.1
      have complete : p.packed.check (DiskCovering.N27.Root.upperRadiusQ^2) = true :=
        (Residual.PhaseBatchReplay.check_eq p.packed (DiskCovering.N27.Root.upperRadiusQ^2) Residual.PhaseBatch.check_seventeen).symm.trans both.2
      rw [← equal]
      intro R C hcount frame hframe incidence
      exact Residual.PhaseClosure.FramedSourceFamily.ordinary p.packed complete noCuts C hcount frame hframe incidence

theorem accepted_source (refs : List Ref) (code : String) (h : accepted refs code=true)
    (r : Ref) (hr : r∈refs) : Residual.PhaseClosure.FramedSourceFamily.Excluded 16 r.2 := by
  cases hd : Residual.Posterior.readBlock 16 code with
  | none => simp [accepted,hd] at h
  | some xs =>
    rw [accepted,hd] at h
    have both := Bool.and_eq_true_iff.mp h
    have same : xs.map original=refs := of_decide_eq_true both.1
    rw [←same] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    intro R C hcount frame hframe incidence
    exact sufficient e (List.all_eq_true.mp both.2 e he) C hcount frame hframe incidence

def cache (p : Paid) : Cached := ⟨(p,Residual.Posterior.StructuralTransport.active p.val),rfl⟩

def sourceGroup (refs : List Ref) (code : String) (h : accepted refs code=true) :
    Array (Nat × Cached) :=
  (refs.attach.map (fun r => (r.val.1,cache ⟨r.val.2,accepted_source refs code h r.val r.property⟩))).toArray

def getSource (group : Array (Nat × Cached)) (i key : Nat) : Option Cached := do
  let p ← group[i]?
  if p.1=key then return p.2 else none

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
end
