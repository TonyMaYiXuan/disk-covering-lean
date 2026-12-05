module

public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidRefs
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16PaidMapFormat
public import DiskCovering.N27.Lower.PhaseClosure.CompactOrdinaryMaps
public import DiskCovering.N27.Lower.PhaseClosure.FiniteExitBank

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16PaidMap

open Residual PhaseClosure Residual.SourceGraphTransport Residual.SourcePathDomain

@[noinline] def recipes (d : Residual.Data) (r : Map) := CompactSourceRecipes.recipes d r.center
@[noinline] def mask (d : Residual.Data) (r : Map) := CompactSourceRecipes.recipesMask (recipes d r)

def graph (d : Residual.Data) (r : Map) : Target 16 27 :=
  GraphBitset.target (fun i => CanonicalOII.label i.val) (mask d r)

def transport (d : Residual.Data) (r : Map) : Certificate d (graph d r)
    (OwnerFrames.frame r.shift r.reverse) :=
  let rs := recipes d r
  { center := r.center, face := fun i => rs.getD i (.point 0) }

def check (d : B16PaidRefs.Cached) (r : Map) : Bool :=
  decide (r.centers.size=27) && StructuralTransport.gate (transport d.val.1.val r) d.val.2

def entry (d : B16PaidRefs.Cached) (r : Map) (h : check d r=true) : FiniteExitBank.Entry 15 :=
  ⟨mask d.val.1.val r,FiniteDispatch.source (Or.inl rfl) (transport d.val.1.val r)
    (StructuralTransport.checked (transport d.val.1.val r) d.property (Bool.and_eq_true_iff.mp h).2)
    d.val.1.property⟩

def verify (lookup : Nat → Nat → Option B16PaidRefs.Cached) (p : Nat × Map) : Bool :=
  match lookup p.1 p.2.key with
  | none => false
  | some d => check d p.2

def checked (lookup : Nat → Nat → Option B16PaidRefs.Cached) (rs : Requests)
    (ok : rs.all (verify lookup)=true) : Array (FiniteExitBank.Entry 15) :=
  (rs.attach.map (fun p => by
    have hv := List.all_eq_true.mp ok p.val p.property
    cases hg : lookup p.val.1 p.val.2.key with
    | none => simp [verify,hg] at hv
    | some d =>
      rw [verify,hg] at hv
      exact entry d p.val.2 hv)).toArray

end DiskCovering.N27.Posterior.Product.B16PaidMap
