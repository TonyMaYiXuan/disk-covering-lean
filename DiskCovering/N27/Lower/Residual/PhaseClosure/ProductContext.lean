module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate

@[expose] public section

/-! Shared finite product data. Original faces are the source of the cheap
edge masks. Original core/outer keys are not changed by dictionary sharing.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate

structure OptionData where
  mask : Nat
  faces : Faces
  deriving DecidableEq

abbrev Factor := Array OptionData

def emptyOption : OptionData := ⟨0,∅⟩

def faceMask (f : Finset (Fin 27)) : Nat :=
  let xs := (List.finRange 27).filter (fun a => decide (a ∈ f))
  DiskCovering.Exact.Certificate.FiniteBitset.union (xs.flatMap fun a =>
    xs.map fun b => if a=b then 0 else 2^(DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.index a b))

def facesMask (fs : Faces) : Nat := DiskCovering.Exact.Certificate.FiniteBitset.foldUnion fs faceMask

def ofFaces (fs : Faces) : OptionData := ⟨facesMask fs,fs⟩

structure Context where
  base : Nat
  baseFaces : Faces
  factors : Array Factor

namespace Context

def arity (c : Context) : Array Nat := c.factors.map Array.size

@[simp] theorem arity_size (c : Context) : c.arity.size=c.factors.size := by
  simp only [arity,Array.size_map]

def factor (c : Context) (j : Nat) : Factor :=
  if h : j<c.factors.size then c.factors[j]'h else #[]

def option (c : Context) (j q : Nat) : OptionData :=
  if h : q<(c.factor j).size then (c.factor j)[q]'h else emptyOption

@[simp] theorem factor_size (c : Context) (j : Fin c.arity.size) :
    (c.factor j.val).size=c.arity[j.val] := by
  have hj : j.val<c.factors.size := by simpa only [arity_size] using j.isLt
  simp only [factor,dite_eq_left hj,arity,Array.getElem_map]

abbrev domain (c : Context) : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Domain where
  arity := c.arity
  base := c.base
  option := fun j q => (c.option j.val q.val).mask
  baseFaces := c.baseFaces
  optionFaces := fun j q => (c.option j.val q.val).faces

/-- `core` is factor zero; factor `j+1` is the original ordered Catalan
choice of sector j, including a width-zero sector's single empty option. -/
def ordered (base : Nat) (baseFaces : Faces) (core : Factor)
    {k : Nat} (outer : Fin k → Factor) : Context :=
  ⟨base,baseFaces,(core :: List.ofFn outer).toArray⟩

@[simp] theorem ordered_size (base : Nat) (baseFaces : Faces) (core : Factor)
    {k : Nat} (outer : Fin k → Factor) :
    (ordered base baseFaces core outer).factors.size=k+1 := by
  simp only [ordered,List.size_toArray,List.length_cons,List.length_ofFn]

@[simp] theorem ordered_core (base : Nat) (baseFaces : Faces) (core : Factor)
    {k : Nat} (outer : Fin k → Factor) :
    (ordered base baseFaces core outer).factor 0=core := by
  simp [factor,ordered]

@[simp] theorem ordered_outer (base : Nat) (baseFaces : Faces) (core : Factor)
    {k : Nat} (outer : Fin k → Factor) (j : Fin k) :
    (ordered base baseFaces core outer).factor (j.val+1)=outer j := by
  have hj : j.val+1<k+1 := by omega
  simp [factor,ordered,hj,List.getElem_ofFn]

end Context



end DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext
