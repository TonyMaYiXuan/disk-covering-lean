module

public import DiskCovering.N29.Lower.B17.Central.Eleven
meta import DiskCovering.N29.Lower.B17.Central.Eleven

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog
open DiskCovering.N29.Lower.Classification (FaceSet)
open scoped Classical
abbrev Site := Fin 12
abbrev Pose := Fin 10 × Bool × Bool
structure Root where
  family : Nat
  unit : Nat
  pattern : Nat
  disk : Nat
  ear : Nat
  earMask : Nat
  deriving DecidableEq,Inhabited
def triples : List (Finset Site) :=
  (List.finRange 12).flatMap fun a=>(List.finRange 12).flatMap fun b=>
    if a<b then ((List.finRange 12).filter (fun c=>decide (b<c))).map (fun c=>({a,b,c}:Finset Site)) else []
def numberAt (word i : Nat) := (word >>> (8*i))%256
def unpack (word : Nat) : FaceSet 12 :=
  ((List.range 12).map (fun i=>(triples[numberAt word i]?).getD ∅)).toFinset
def permute (p : Pose) (i : Site) : Site :=
  if h : i.val<10 then ⟨(p.1.val+(if p.2.1 then 10-i.val else i.val))%10,by omega⟩
  else if p.2.2 then ⟨21-i.val,by omega⟩ else i
theorem symmetry : ∀ p : Pose,∀ i j : Site,permute p i=permute p j→i=j := by native_decide
def embedding (p : Pose) : Site ↪ Site := ⟨permute p,symmetry p⟩
def moved (code : Nat) (p : Pose) := (unpack code).image (fun f=>f.map (embedding p))
def boundary : FaceSet 12 := Finset.univ.image (fun j : Fin 10=>({(⟨j.val,by omega⟩:Site),⟨(j.val+1)%10,by omega⟩}:Finset Site))
def skeleton (fs : FaceSet 12) : FaceSet 12 := fs.biUnion (fun f=>f.powersetCard 2)
def wellFormed (code : Nat) := let fs:=unpack code;let es:=skeleton fs
  decide (fs.card=12 ∧ es.card=23 ∧ (∀ f∈fs,f.card=3) ∧
    (∀ e∈es,(fs.filter (fun f=>e⊆f)).card=(if e∈boundary then 1 else 2)))
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog
