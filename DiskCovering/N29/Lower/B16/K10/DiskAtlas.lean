module

public import DiskCovering.N29.Lower.B16.K10.DiskSearch
public import DiskCovering.N29.Lower.B16.K10.ChoiceKernel
meta import DiskCovering.N29.Lower.B16.K10.DiskSearch
meta import DiskCovering.N29.Lower.B16.K10.ChoiceKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
abbrev Id := Fin 3213
abbrev Pose := Fin 120
def start (p:Pose) : Fin 10 := ⟨p.val/6%10,by omega⟩
def reverse (p:Pose) : Bool := decide (p.val≥60)
def shellMove (p:Pose) (j:Fin 10) : Fin 10 := if reverse p then start p-j else j-start p
def deepMove (p:Pose) (j:Fin 3) : Fin 3 :=
  (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] : Fin 6→Fin 3→Fin 3) ⟨p.val%6,by omega⟩ j
def move (p:Pose) (i:Site) : Site :=
  if h:i.val<10 then shellSite (shellMove p ⟨i.val,h⟩) else
    let j:=deepMove p ⟨i.val-10,by omega⟩
    ⟨10+j.val,by omega⟩
theorem symmetry : ∀ p:Pose,∀ i j:Site,move p i=move p j→i=j:=by native_decide
def embedding (p:Pose) : Site ↪ Site := ⟨move p,symmetry p⟩
def codes : Array Int := (Exact.Certificate.PackedData.decode input).getD #[]
def source (k:Id) : Complex := let code:=(codes[k.val]?.getD 0).toNat
  ((Catalog.triples.zipIdx.filter (fun q=>code.testBit (285-q.2))).map Prod.fst).toFinset
def positioned (k:Id) (p:Pose) := (source k).image (fun f=>f.map (embedding p))
def Matches (s:Complex) : Prop := ∃ (i:Id) (p:Pose),positioned i p=s

def mask (f:Face) := f.sum (fun v=>2^v.val)
def permutedRanks (p:Pose) := Catalog.triples.zipIdx.foldl (fun a q=>
  a.setIfInBounds (mask (q.1.map (embedding p))) (2^(285-q.2))) (Array.replicate 8192 0)
def tables : Vector (Array Nat) 120 := Vector.ofFn permutedRanks
def fingerprint (s:Complex) (table:Array Nat) := s.sum (fun f=>table[mask f]?.getD 0)
def canon (s:Complex) := (List.finRange 120).foldl (fun best p=>
  let key:=fingerprint s (tables.get p)
  if best.1<key then (key,p) else best) (0,(0:Pose))
private def fingerprintMasks (masks : Multiset Nat) (table : Array Nat) : Nat :=
  (masks.map fun i => table[i]?.getD 0).sum

@[no_expose] def canonWithMasks (s : Complex) : Nat × Pose :=
  let masks := s.val.map mask
  (List.finRange 120).foldl (fun best p =>
    let key := fingerprintMasks masks (tables.get p)
    if best.1 < key then (key,p) else best) (0, (0:Pose))

@[csimp] theorem canon_eq_withMasks : canon = canonWithMasks := by
  funext s
  unfold canon canonWithMasks
  have evaluate (table : Array Nat) : fingerprintMasks (s.val.map mask) table = fingerprint s table := by
    unfold fingerprintMasks fingerprint
    rw [Multiset.map_map]
    rfl
  simp only [evaluate]

def findCode (key:Nat) (low high:Nat) : Nat→Option Nat
  | 0=>none
  | k+1=>if low>=high then none else
    let mid:=(low+high)/2
    let value:=(codes[mid]?.getD 0).toNat
    if value=key then some mid else if value<key then findCode key low mid k else findCode key (mid+1) high k
def located (s:Complex) : Bool :=
  let (key,p):=canon s
  match findCode key 0 3213 13 with
  | none=>false
  | some z=>if h:z<3213 then decide (positioned ⟨z,h⟩ p=s) else false

theorem located_sound {s:Complex} (h:located s=true):Matches s:=by
  obtain ⟨key,p,read⟩ : ∃ key p,canon s=(key,p):=⟨(canon s).1,(canon s).2,rfl⟩
  rw [located,read] at h
  cases result:findCode key 0 3213 13 with
  | none=>simp [result] at h
  | some z=>
    by_cases bound:z<3213
    · exact ⟨⟨z,bound⟩,p,by simpa [result,bound] using h⟩
    · simp [result,bound] at h
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
