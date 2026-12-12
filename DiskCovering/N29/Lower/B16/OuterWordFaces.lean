module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section

open scoped BigOperators
open Fin.NatCast

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths

variable {m : ℕ} [NeZero m]
def startAt (g : Fin m→ℕ) (x : ℕ) := ∑ i∈Finset.range x,g (i:Fin m)

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer

variable {k : ℕ} [NeZero k]
def shellSite (j:Fin k) : Fin (k+16):=⟨j.val,by omega⟩
def ownerSite (i:Fin 16) : Fin (k+16):=⟨k+i.val,by omega⟩

namespace Book


def word (k packed:ℕ) (j:Fin k) : ℕ:=packed /5^(k-1-j.val)%5
def sorted (a b c:ℕ) := let l:=min a (min b c);let h:=max a (max b c);1024*l+32*(a+b+c-l-h)+h
def unpack (k code:ℕ) : (Fin (k+16) × Fin (k+16) × Fin (k+16)):=
  (⟨(code/1024)%(k+16),Nat.mod_lt _ (by omega)⟩,⟨(code/32%32)%(k+16),Nat.mod_lt _ (by omega)⟩,⟨(code%32)%(k+16),Nat.mod_lt _ (by omega)⟩)

variable {k:ℕ} [NeZero k]
def originalFaces (g:Fin k→ℕ) : Vector ((Fin (k+16) × Fin (k+16) × Fin (k+16))) (k+16):=
  let build:=fun j:Fin k=>
    let p:=OwnerAnnulus.Sixteen.Wide.Paths.startAt g j.val
    let inside:=(List.range (g j)).map (fun t=>sorted j.val (k+(p+t)%16) (k+(p+t+1)%16))
    inside++[sorted j.val ((j.val+1)%k) (k+(p+g j)%16)]
  let ordered:=((List.finRange k).flatMap build).mergeSort
  Vector.ofFn (fun j=>unpack k (ordered[j.val]?.getD 0))

end Book
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
