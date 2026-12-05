module

public import DiskCovering.N27.Lower.Posterior.StructuralTransport
public import DiskCovering.N27.Lower.B16.PhaseClosure.B16CompactMaps
public import DiskCovering.N27.Lower.PhaseClosure.CompactJointPathMask

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16PrefixPath

open Residual PhaseClosure Residual.SourceGraphTransport

abbrev Source (count : Nat) := Fin count → Residual.Data
abbrev Arms {count : Nat} (d : Source count) := {xs : Array (List StructuralTransport.Arm) //
  ∀ i : Fin count, xs[i.val]?.getD []=StructuralTransport.active (d i)}

def arms {count : Nat} (d : Source count) : Arms d :=
  ⟨Array.ofFn (fun i => StructuralTransport.active (d i)),by
    intro i
    rw [Array.getElem?_eq_getElem (by simp [i.isLt])]
    simp⟩

variable {count : Nat} (d aux : Source count)

@[noinline] def mask (r : B16CompactMaps.Row count) : Nat := r.mask d aux

def graph (r : B16CompactMaps.Row count) : Target 16 27 :=
  FiniteExitBank.target 15 (mask d aux r)

def transport (r : B16CompactMaps.Row count) (ref : Residual.Data) :
    Certificate ref (graph d aux r) (OwnerFrames.frame r.shift r.reverse) :=
  let fs := CompactSourceRecipes.recipes ref r.center
  {center := r.center,face := fun i => fs.getD i (.point 0)}

def mapCheck (u : Arms d) (v : Arms aux) (r : B16CompactMaps.Row count) : Bool :=
  decide (r.centers.size=27 ∧ (r.fixedOwners=true → ∀ i : Fin 16,
    r.center i.val = CanonicalOII.label (OwnerFrames.owner r.shift r.reverse i).val)) &&
    (StructuralTransport.gate (transport d aux r (d r.source)) (u.val[r.source.val]?.getD []) &&
     StructuralTransport.gate (transport d aux r (aux r.source)) (v.val[r.source.val]?.getD []))

def prefixEntry (u : Arms d) (v : Arms aux)
    (sources : ∀ i, PairedSourceFamily.Excluded 15 (d i) (aux i)) (r : B16CompactMaps.Row count)
    (ok : mapCheck d aux u v r=true) : FiniteExitBank.Entry 15 := by
  refine ⟨mask d aux r,?_⟩
  intro R C hcount l actual outer reverse mapping realization
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact FiniteDispatch.paired (Or.inl rfl) (transport d aux r (d r.source))
    (transport d aux r (aux r.source))
    (StructuralTransport.checked _ (u.property r.source) h.1)
    (StructuralTransport.checked _ (v.property r.source) h.2) rfl (sources r.source)
    C hcount actual outer reverse mapping realization

def pre (u : Arms d) (v : Arms aux) (sources : ∀ i, PairedSourceFamily.Excluded 15 (d i) (aux i))
    (rs : Array (B16CompactMaps.Row count)) (ok : rs.toList.all (mapCheck d aux u v)=true) :=
  (rs.toList.attach.map (fun r => prefixEntry d aux u v sources r.val
    (List.all_eq_true.mp ok _ r.property))).toArray

def pathCheck (p : CompactJointPaths.Packet 15) : Bool := p.check && CompactJointPathMask.binding p

def paths (rs : Array (CompactJointPaths.Packet 15)) (ok : rs.toList.all pathCheck=true) :=
  (rs.toList.attach.map (fun r => CompactJointPathMask.entry r.val (Or.inl rfl)
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ r.property)).1
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ r.property)).2)).toArray

end DiskCovering.N27.Posterior.Product.B16PrefixPath
