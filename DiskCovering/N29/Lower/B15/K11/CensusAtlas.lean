module

public import DiskCovering.N29.Lower.B15.K11.CensusSearch
public import DiskCovering.N29.Lower.B15.K11.CensusData
meta import DiskCovering.N29.Lower.B15.K11.CensusSearch
meta import DiskCovering.N29.Lower.B15.K11.CensusData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
abbrev Id := Fin 1296
abbrev Pose := Fin 132
def start (p:Pose) : Fin 11 := ⟨p.val/6%11,by omega⟩
def reverse (p:Pose) : Bool := decide (p.val≥66)
def shellMove (p:Pose) (j:Fin 11) : Fin 11 := if reverse p then start p-j else j-start p
def deepMove (p:Pose) (j:Fin 3) : Fin 3 :=
  (![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] : Fin 6→Fin 3→Fin 3) ⟨p.val%6,by omega⟩ j
def move (p:Pose) (i:Site) : Site :=
  if h:i.val<11 then shellSite (shellMove p ⟨i.val,h⟩) else
    let j:=deepMove p ⟨i.val-11,by omega⟩
    ⟨11+j.val,by omega⟩
theorem symmetry : ∀ p:Pose,∀ i j:Site,move p i=move p j→i=j:=by native_decide
def embedding (p:Pose) : Site ↪ Site := ⟨move p,symmetry p⟩
def codes : Array Int := censusCodes
def source (k:Id) : Complex := let code:=(codes[k.val]?.getD 0).toNat
  ((Catalog.triples.zipIdx.filter (fun q=>code.testBit (363-q.2))).map Prod.fst).toFinset
def positioned (k:Id) (p:Pose) := (source k).image (fun f=>f.map (embedding p))
def Matches (s:Complex) : Prop := ∃ (i:Id) (p:Pose),positioned i p=s

def mask (f:Face) := f.sum (fun v=>2^v.val)
def permutedRanks (p:Pose) := Catalog.triples.zipIdx.foldl (fun a q=>
  a.setIfInBounds (mask (q.1.map (embedding p))) (2^(363-q.2))) (Array.replicate 16384 0)
def tables : Vector (Array Nat) 132 := Vector.ofFn permutedRanks
def fingerprint (s:Complex) (table:Array Nat) := s.sum (fun f=>table[mask f]?.getD 0)
def canon (s:Complex) := (List.finRange 132).foldl (fun best p=>
  let key:=fingerprint s (tables.get p)
  if best.1<key then (key,p) else best) (0,(0:Pose))
private def fingerprintMasks (masks : Multiset Nat) (table : Array Nat) : Nat :=
  (masks.map fun i => table[i]?.getD 0).sum

@[no_expose] def canonWithMasks (s : Complex) : Nat × Pose :=
  let masks := s.val.map mask
  (List.finRange 132).foldl (fun best p =>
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
def locatedRaw (s:Complex) : Bool :=
  let (key,p):=canon s
  match findCode key 0 1296 12 with
  | none=>false
  | some z=>if h:z<1296 then decide (positioned ⟨z,h⟩ p=s) else false

theorem locatedRaw_sound {s:Complex} (h:locatedRaw s=true):Matches s:=by
  obtain ⟨key,p,read⟩ : ∃ key p,canon s=(key,p):=⟨(canon s).1,(canon s).2,rfl⟩
  rw [locatedRaw,read] at h
  cases result:findCode key 0 1296 12 with
  | none=>simp [result] at h
  | some z=>
    by_cases bound:z<1296
    · exact ⟨⟨z,bound⟩,p,by simpa [result,bound] using h⟩
    · simp [result,bound] at h
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
