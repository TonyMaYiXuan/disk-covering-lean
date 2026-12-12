module

public import DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid.Part00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
open Residual.Posterior (Entry)

open DiskCovering.N27.Lower.Residual Residual.PhaseClosure Residual.PhaseClosure.SourceGraphTransport Residual.SourcePathDomain Residual.PhaseClosure.CompactSourcesCodec

@[noinline] def recipes (d : DiskCovering.N27.Lower.Residual.Data) (r : Map) := Residual.PhaseClosure.CompactSourceRecipes.recipes d r.center
@[noinline] def mask (d : DiskCovering.N27.Lower.Residual.Data) (r : Map) := Residual.PhaseClosure.CompactSourceRecipes.recipesMask (recipes d r)

def graph (d : DiskCovering.N27.Lower.Residual.Data) (r : Map) : Target 17 27 :=
  Residual.PhaseClosure.GraphBitset.target (fun i => Residual.PhaseClosure.CanonicalOII.label i.val) (mask d r)

def transport (d : DiskCovering.N27.Lower.Residual.Data) (r : Map) : Certificate d (graph d r)
    (Residual.PhaseClosure.OwnerFrames.frame r.shift r.reverse) :=
  let rs := recipes d r
  { center := r.center, face := fun i => rs.getD i (.point 0) }

def check (d : Cached) (r : Map) : Bool :=
  (decide (r.centers.size=27) && decide ((mask d.val.1.val r &&& r.originalMask)=mask d.val.1.val r)) &&
    Residual.Posterior.StructuralTransport.gate (transport d.val.1.val r) d.val.2

def entry (d : Cached) (r : Map) (h : check d r=true) : Residual.PhaseClosure.FiniteExitBank.Entry 16 :=
  ⟨mask d.val.1.val r,Residual.PhaseClosure.FiniteDispatch.source (Or.inr rfl) (transport d.val.1.val r)
    (Residual.Posterior.StructuralTransport.checked (transport d.val.1.val r) d.property (Bool.and_eq_true_iff.mp h).2)
    d.val.1.property⟩

theorem entry_submask (d : Cached) (r : Map) (h : check d r=true) :
    ((entry d r h).mask &&& r.originalMask) = (entry d r h).mask := by
  change (mask d.val.1.val r &&& r.originalMask) = mask d.val.1.val r
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

def verify (lookup : Nat → Nat → Option Cached) (p : Request) : Bool :=
  match lookup p.1 p.2.key with
  | none => false
  | some d => check d p.2

def checked (lookup : Nat → Nat → Option Cached) (rs : List Request)
    (ok : rs.all (verify lookup)=true) : Array (Nat × Residual.PhaseClosure.FiniteExitBank.Entry 16) :=
  (rs.attach.map (fun p => by
    have hv := List.all_eq_true.mp ok p.val p.property
    cases hg : lookup p.val.1 p.val.2.key with
    | none => simp [verify,hg] at hv
    | some d =>
      rw [verify,hg] at hv
      exact (p.val.2.ordinal,entry d p.val.2 hv))).toArray

def verifyGroups (lookup : Nat → Nat → Option Cached) (groups : Array (List Request)) : Bool :=
  groups.toList.all (fun rs => rs.all (verify lookup))

def checkedGroups (lookup : Nat → Nat → Option Cached) (groups : Array (List Request))
    (ok : verifyGroups lookup groups = true) : Array (Array (Nat × Residual.PhaseClosure.FiniteExitBank.Entry 16)) :=
  (groups.toList.attach.map (fun g =>
    checked lookup g.val (List.all_eq_true.mp ok g.val g.property))).toArray

end DiskCovering.N27.Lower.B17.Posterior.Product.B17Paid
end
