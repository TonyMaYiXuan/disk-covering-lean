module

public import DiskCovering.N27.Lower.Geometry.FiniteTriangleFilling
meta import DiskCovering.N27.Lower.Geometry.FiniteTriangleFilling
public import DiskCovering.N27.Lower.Geometry.Bundle00
meta import DiskCovering.N27.Lower.Geometry.Bundle00
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section


/-! Small exact cyclic identities for the literal owner arcs.  The gates
check indices and F₂ edge coordinates only; actual geometry is supplied
by OwnerArcFilling and its consumers. -/
namespace DiskCovering.N27.Lower.Residual.OwnerArcData
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan

def point {b : ℕ} (start : Fin b) (j : ℕ) : Fin b :=
  (finRotate b)^[j] start

def pathCoefficient {b : ℕ} (start : Fin b) (u v : Fin b) : ℕ → ZMod 2
  | 0 => 0
  | length+1 => pathCoefficient start u v length+
      if s(point start length,point start (length+1))=s(u,v) then 1 else 0

def coefficient {b : ℕ} (start : Fin b) (length : ℕ) (u v : Fin b) : ZMod 2 :=
  pathCoefficient start u v length+
    if s(point start 0,point start length)=s(u,v) then 1 else 0

def injectiveCheck : Bool := decide (∀ b : Fin 19,∀ start : Fin b.val,
  ∀ length : Fin 5,length.val<b.val →
    Function.Injective (fun j : Fin (length.val+1) => point start j.val))

def coefficientCheck : Bool := decide (∀ b : Fin 19,∀ start : Fin b.val,
  ∀ length : Fin 5,2≤length.val → length.val<b.val →
    ∀ u v : Fin (length.val+1),u≠v →
      coefficient start length.val (point start u.val) (point start v.val)=
        if ringPair u v then 1 else 0)

def edgeCheck : Bool := decide (∀ b : Fin 19,∀ start : Fin b.val,
  ∀ length : Fin 5,2≤length.val → length.val<b.val →
    ∀ u v : Fin (length.val+1),ringPair u v →
      s(point start u.val,point start v.val)=s(point start 0,point start length.val) ∨
      ∃ j : Fin length.val,
        s(point start u.val,point start v.val)=s(point start j.val,point start (j.val+1)))

def betweenCheck : Bool := decide (∀ b : Fin 19,∀ start : Fin b.val,
  ∀ length : Fin 5,0<length.val → length.val<b.val → ∀ v : Fin b.val,
    DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles.cyclicBetween start (point start length.val) v ↔
      ∃ j : Fin 5,0<j.val ∧ j.val<length.val ∧ point start j.val=v)

def spanCheck : Bool := decide (∀ b : Fin 19,14≤b.val → ∀ u v : Fin b.val,
  u≠v → Classification.ShortPaths.cyclicSpan u v≤4 →
    ∃ length : Fin 5,0<length.val ∧
      (point u length.val=v ∨ point v length.val=u))

theorem injectiveCheck_true : injectiveCheck=true := by native_decide
theorem coefficientCheck_true : coefficientCheck=true := by native_decide
theorem edgeCheck_true : edgeCheck=true := by native_decide
theorem betweenCheck_true : betweenCheck=true := by native_decide
theorem spanCheck_true : spanCheck=true := by native_decide

theorem point_injective {b length : ℕ} (hb : b≤18) (hl : length≤4) (hlt : length<b)
    (start : Fin b) : Function.Injective (fun j : Fin (length+1) => point start j.val) :=
  (of_decide_eq_true injectiveCheck_true) ⟨b,by omega⟩ start ⟨length,by omega⟩ hlt

theorem coefficient_ring {b length : ℕ} (hb : b≤18) (hl : length≤4)
    (hlower : 2≤length) (hlt : length<b) (start : Fin b)
    (u v : Fin (length+1)) (huv : u≠v) :
    coefficient start length (point start u.val) (point start v.val)=
      if ringPair u v then 1 else 0 :=
  (of_decide_eq_true coefficientCheck_true) ⟨b,by omega⟩ start
    ⟨length,by omega⟩ hlower hlt u v huv

theorem ring_edge_cases {b length : ℕ} (hb : b≤18) (hl : length≤4)
    (hlower : 2≤length) (hlt : length<b) (start : Fin b)
    (u v : Fin (length+1)) (huv : ringPair u v) :
    s(point start u.val,point start v.val)=s(point start 0,point start length) ∨
      ∃ j : Fin length,s(point start u.val,point start v.val)=
        s(point start j.val,point start (j.val+1)) :=
  (of_decide_eq_true edgeCheck_true) ⟨b,by omega⟩ start
    ⟨length,by omega⟩ hlower hlt u v huv

theorem between_iff {b length : ℕ} (hb : b≤18) (hl : length≤4)
    (hlower : 0<length) (hlt : length<b) (start v : Fin b) :
    DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles.cyclicBetween start (point start length) v ↔
      ∃ j : Fin 5,0<j.val ∧ j.val<length ∧ point start j.val=v :=
  (of_decide_eq_true betweenCheck_true) ⟨b,by omega⟩ start
    ⟨length,by omega⟩ hlower hlt v

theorem short_arc {b : ℕ} (hb : b≤18) (hlower : 14≤b)
    (u v : Fin b) (huv : u≠v) (hspan : Classification.ShortPaths.cyclicSpan u v≤4) :
    ∃ length : Fin 5,0<length.val ∧
      (point u length.val=v ∨ point v length.val=u) :=
  (of_decide_eq_true spanCheck_true) ⟨b,by omega⟩ hlower u v huv hspan

end DiskCovering.N27.Lower.Residual.OwnerArcData
