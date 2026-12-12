module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductNetwork
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData

@[expose] public section

/-! The product checker reads one core bound per distinct selection mask.
The cache is a pure computed value, with a proof that lookup equals the
original intersection/union. Other factor bounds are cheap local Catalan
computations. Possible faces are demanded only by a missing-face terminal.
All acceptance rules remain ProductCertificate.leafCheckBounds.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CachedProductCertificate

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds DiskCovering.N27.Lower.Residual.PhaseClosure.ProductNetwork

structure Bounds where
  lower : Nat
  upper : Nat

def bounds (core : Factor) (bits : Nat) : Bounds :=
  let masks := factorMasks core bits
  ⟨intersection masks,DiskCovering.Exact.Certificate.FiniteBitset.union masks⟩

abbrev Cache (core : Factor) := DiskCovering.N27.Lower.Exact.MemoTable.Table (bounds core)

def cache (core : Factor) (masks : Array Nat) : Cache core :=
  DiskCovering.N27.Lower.Exact.MemoTable.prepared masks (bounds core)

theorem selectedMasks_factor (c : Context) (selections : Array Nat) (j : Fin c.arity.size) :
    selectedMasks c.domain.toDomain selections j =
      factorMasks (c.factor j.val) (selections[j.val]?.getD 0) := by
  let h := (c.factor_size j).symm
  have hop : c.domain.option j = fun i =>
      ((c.factor j.val)[(Fin.cast h i).val]'(Fin.cast h i).isLt).mask := by
    funext i
    change (c.option j.val i.val).mask = _
    have hi : i.val < (c.factor j.val).size := (Fin.cast h i).isLt
    change (c.option j.val i.val).mask = ((c.factor j.val)[i.val]'hi).mask
    rw [ProductContext.Context.option,dite_eq_left hi]
  unfold selectedMasks selected
  rw [hop]
  exact map_selected_cast h (selections[j.val]?.getD 0)
    (fun i => ((c.factor j.val)[i.val]).mask)

def lowPiece (c : Context) (core : Factor) (memo : Cache core)
    (selections : Array Nat) (j : Fin c.arity.size) : Nat :=
  if j.val=0 then (memo.lookup (selections[0]?.getD 0)).lower
  else intersection (selectedMasks c.domain.toDomain selections j)

def highPiece (c : Context) (core : Factor) (memo : Cache core)
    (selections : Array Nat) (j : Fin c.arity.size) : Nat :=
  if j.val=0 then (memo.lookup (selections[0]?.getD 0)).upper
  else DiskCovering.Exact.Certificate.FiniteBitset.union (selectedMasks c.domain.toDomain selections j)

theorem lowPiece_eq (c : Context) (core : Factor) (hcore : c.factor 0=core)
    (memo : Cache core) (selections : Array Nat) (j : Fin c.arity.size) :
    lowPiece c core memo selections j=intersection (selectedMasks c.domain.toDomain selections j) := by
  unfold lowPiece
  split
  next hj => rw [DiskCovering.N27.Lower.Exact.MemoTable.Table.lookup_eq,selectedMasks_factor,hj,hcore]; rfl
  next hj => rfl

theorem highPiece_eq (c : Context) (core : Factor) (hcore : c.factor 0=core)
    (memo : Cache core) (selections : Array Nat) (j : Fin c.arity.size) :
    highPiece c core memo selections j=DiskCovering.Exact.Certificate.FiniteBitset.union (selectedMasks c.domain.toDomain selections j) := by
  unfold highPiece
  split
  next hj => rw [DiskCovering.N27.Lower.Exact.MemoTable.Table.lookup_eq,selectedMasks_factor,hj,hcore]; rfl
  next hj => rfl

def lower (c : Context) (core : Factor) (memo : Cache core) (selections : Array Nat) : Nat :=
  c.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange c.arity.size).map (lowPiece c core memo selections))

def upper (c : Context) (core : Factor) (memo : Cache core) (selections : Array Nat) : Nat :=
  c.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange c.arity.size).map (highPiece c core memo selections))

theorem lower_eq (c : Context) (core : Factor) (hcore : c.factor 0=core)
    (memo : Cache core) (selections : Array Nat) :
    lower c core memo selections=DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.lower c.domain.toDomain selections := by
  have he : lowPiece c core memo selections =
      fun j => intersection (selectedMasks c.domain.toDomain selections j) :=
    funext (lowPiece_eq c core hcore memo selections)
  rw [lower,he]
  rfl

theorem upper_eq (c : Context) (core : Factor) (hcore : c.factor 0=core)
    (memo : Cache core) (selections : Array Nat) :
    upper c core memo selections=DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.upper c.domain.toDomain selections := by
  have he : highPiece c core memo selections =
      fun j => DiskCovering.Exact.Certificate.FiniteBitset.union (selectedMasks c.domain.toDomain selections j) :=
    funext (highPiece_eq c core hcore memo selections)
  rw [upper,he]
  rfl

def leafCheck {B : Nat} (exits : Array Nat) (c : Context) (core : Factor)
    (memo : Cache core) (selections : Array Nat) (leaf : Leaf B) : Bool :=
  leafCheckBounds exits (fun _ => lower c core memo selections)
    (fun _ => upper c core memo selections)
    (fun _ => possibleFaces c.domain selections) leaf

theorem leafCheck_eq {B : Nat} (exits : Array Nat) (c : Context) (core : Factor)
    (hcore : c.factor 0=core) (memo : Cache core) (selections : Array Nat) (leaf : Leaf B) :
    leafCheck exits c core memo selections leaf=DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.leafCheck exits c.domain selections leaf := by
  unfold leafCheck DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.leafCheck
  simp only [lower_eq c core hcore memo selections,upper_eq c core hcore memo selections]

def checkedLeaf {B : Nat} (exits : Array Nat) (c : Context) (core : Factor)
    (memo : Cache core) (leaves : Array (Leaf B)) (selections : Array Nat) (key : Nat) : Bool :=
  if h : key<leaves.size then leafCheck exits c core memo selections (leaves[key]'h) else false

theorem checkedLeaf_eq {B : Nat} (exits : Array Nat) (c : Context) (core : Factor)
    (hcore : c.factor 0=core) (memo : Cache core) (leaves : Array (Leaf B)) :
    checkedLeaf exits c core memo leaves=DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.checkedLeaf exits c.domain leaves := by
  funext selections key
  unfold checkedLeaf DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.checkedLeaf
  split
  · exact leafCheck_eq exits c core hcore memo selections _
  · rfl

def forestCheck {B : Nat} (exits : Array Nat) (contexts : Nat → Context)
    (core : Factor) (memo : Cache core) (leaves : Array (Leaf B))
    (f : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData.Forest) : Bool :=
  let c := contexts f.original
  DiskCovering.N27.Lower.Exact.ProductDispatch.fastCheck c.arity (checkedLeaf exits c core memo leaves) f.nodes &&
    DiskCovering.N27.Lower.Exact.ProductDispatch.checkRoot c.arity f.nodes f.root

theorem forestCheck_sound {B : Nat} (exits : Array Nat) (contexts : Nat → Context)
    (core : Factor) (memo : Cache core) (leaves : Array (Leaf B))
    (f : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData.Forest) (hcore : (contexts f.original).factor 0=core)
    (hc : forestCheck exits contexts core memo leaves f=true) :
    f.check exits leaves (fun key => (contexts key).domain)=true := by
  unfold forestCheck at hc
  have h := Bool.and_eq_true_iff.mp hc
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,h.2⟩
  have hn := DiskCovering.N27.Lower.Exact.ProductDispatch.fastCheck_sound (contexts f.original).arity
    (checkedLeaf exits (contexts f.original) core memo leaves) f.nodes h.1
  rw [checkedLeaf_eq exits (contexts f.original) core hcore memo leaves] at hn
  exact hn

def familyCheck {B : Nat} (exits : Array Nat) (contexts : Nat → Context)
    (core : Factor) (memo : Cache core) (family : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData.Family B) : Bool :=
  family.forests.toList.all (forestCheck exits contexts core memo family.leaves)

/-- Recover the original whole-family gate from checks of every original row. -/
theorem familyCheck_of_each {B : Nat} (exits : Array Nat) (contexts : Nat → Context)
    (core : Factor) (memo : Cache core) (family : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData.Family B)
    (checked : ∀ i : Fin family.forests.size,
      forestCheck exits contexts core memo family.leaves family.forests[i.val] = true) :
    familyCheck exits contexts core memo family = true := by
  have all : family.forests.all (forestCheck exits contexts core memo family.leaves) = true :=
    Array.all_eq_true.mpr (fun i hi => checked ⟨i, hi⟩)
  simpa only [familyCheck, Array.all_toList] using all

theorem familyCheck_sound {B : Nat} (exits : Array Nat) (contexts : Nat → Context)
    (core : Factor) (memo : Cache core) (family : DiskCovering.N27.Lower.Residual.PhaseClosure.CompactProductData.Family B)
    (hcore : ∀ key, (contexts key).factor 0=core)
    (hc : familyCheck exits contexts core memo family=true) :
    family.check exits (fun key => (contexts key).domain)=true := by
  apply List.all_eq_true.mpr
  intro f hf
  exact forestCheck_sound exits contexts core memo family.leaves f (hcore f.original)
    (List.all_eq_true.mp hc f hf)




end DiskCovering.N27.Lower.Residual.PhaseClosure.CachedProductCertificate
