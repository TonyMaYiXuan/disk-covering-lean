module

public import DiskCovering.N18.Lower.Forest.Model
meta import DiskCovering.N18.Lower.Forest.Model
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Preserve the original Bool checks while evaluating finite coefficient
vectors and incidence maps once per force witness. -/
namespace DiskCovering.N18.Forest
open scoped BigOperators

private theorem vector_get_ofFn {α : Type*} {n : Nat} (f : Fin n → α) :
    (Vector.ofFn f).get = f := by
  funext i
  simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  rfl

@[noinline] def ForceCertificate.checkCached {a e : Nat} {V : Type*}
    [Fintype V] [DecidableEq V] (c : ForceCertificate a e)
    (source target : Fin e → V) (anchor : Fin a → V) (base : V) (upper : ℚ) : Bool :=
  let force := Vector.ofFn c.force
  let forceNorm := Vector.ofFn c.forceNorm
  let lambda := Vector.ofFn c.lambda
  let support := Vector.ofFn c.support
  let supportNorm := Vector.ofFn c.supportNorm
  let net := Vector.ofFn c.net
  let lower := Vector.ofFn c.lower
  let sources := Vector.ofFn source
  let targets := Vector.ofFn target
  let anchors := Vector.ofFn anchor
  decide (0 ≤ upper) &&
  decide (∀ v, qDivergence sources.get targets.get force.get v =
    qDivergence anchors.get (fun _ => base) net.get v) &&
  decide (∀ i, 0 ≤ lambda.get i) &&
  decide (∀ i, normCheck (force.get i) (forceNorm.get i) = true) &&
  decide (∀ i, normCheck (support.get i) (supportNorm.get i) = true) &&
  decide (upper * ∑ i, forceNorm.get i < ∑ i, lower.get i)

@[csimp] theorem ForceCertificate.check_eq_cached :
    @ForceCertificate.check = @ForceCertificate.checkCached := by
  funext a e V hfin hdec c source target anchor base upper
  simp only [ForceCertificate.checkCached, vector_get_ofFn, ForceCertificate.check]

def RawForce.checkRuntime := compiledBody% RawForce.check

@[csimp] theorem RawForce.check_eq_runtime : @RawForce.check = @RawForce.checkRuntime := rfl

def DirectRecord.checkRuntime := compiledBody% DirectRecord.check

@[csimp] theorem DirectRecord.check_eq_runtime :
    @DirectRecord.check = @DirectRecord.checkRuntime := rfl

end DiskCovering.N18.Forest
