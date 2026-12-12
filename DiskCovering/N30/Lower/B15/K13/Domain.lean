module

public import DiskCovering.N30.Lower.B15.K13.Catalog
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.K13.Thirteen
open DiskCovering.Geometry.Basic (length)

def olderWords : Array (List ℕ) := DiskCovering.N30.Lower.B15.Annulus.words.toArray
def longerWords : Array (List ℕ) := words.toArray

theorem older_at (i : Fin 176) : olderWords[i.val]?=some (DiskCovering.N30.Lower.B15.Annulus.entry i).word := by
  simpa [olderWords] using DiskCovering.N30.Lower.B15.Annulus.entry_word i

theorem longer_at (i : Fin 1008) : longerWords[i.val]?=some (entry i).word := by
  simpa [longerWords] using entry_word i

attribute [irreducible] olderWords longerWords

def Resolved (w : List ℕ) : Prop :=
  (∃ i : Fin 176, ∃ j rev, DiskCovering.N30.Lower.B15.Annulus.Fits w (DiskCovering.N30.Lower.B15.Annulus.entry i).word j rev) ∨
  (∃ i : Fin 1008, ∃ j rev, DiskCovering.N30.Lower.B15.Annulus.Fits w (entry i).word j rev)

def choiceOK (w : List ℕ) (c : ℕ) : Bool :=
  let k:=c/32
  let j:=c%16
  let rev:=decide (16≤c%32)
  if k<176 then
    match olderWords[k]? with
    | none => false
    | some s => decide (DiskCovering.N30.Lower.B15.Annulus.Fits w s j rev)
  else if k-176<1008 then
    match longerWords[k-176]? with
    | none => false
    | some s => decide (DiskCovering.N30.Lower.B15.Annulus.Fits w s j rev)
  else false

theorem choice_sound (w : List ℕ) (c : ℕ) (h : choiceOK w c=true) : Resolved w := by
  by_cases old : c/32<176
  · let i : Fin 176:=⟨_,old⟩
    have hit : olderWords[c/32]?=some (DiskCovering.N30.Lower.B15.Annulus.entry i).word:=older_at i
    simp only [choiceOK,ite_eq_left old,hit] at h
    exact Or.inl ⟨i,_,_,of_decide_eq_true h⟩
  · by_cases fresh : c/32-176<1008
    · let i : Fin 1008:=⟨_,fresh⟩
      have hit : longerWords[c/32-176]?=some (entry i).word:=longer_at i
      simp only [choiceOK,ite_eq_right old,ite_eq_left fresh,hit] at h
      exact Or.inr ⟨i,_,_,of_decide_eq_true h⟩
    · simp [choiceOK,old,fresh] at h

def routesOK (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat) with
  | none => false
  | some a => (DiskCovering.N30.Lower.B15.Annulus.domain 13 15).zipIdx.all fun e=>choiceOK e.1 (a.getD e.2 (1184*32))

theorem routes_sound (p : Exact.Certificate.CompactStream.Payload) (h : routesOK p=true)
    (w : List ℕ) (hw : w.length=13) (ht : w.sum=15) (hd : ∀ d∈w,d≤2) : Resolved w := by
  have hm : w∈(DiskCovering.N30.Lower.B15.Annulus.domain 13 15).zipIdx.map Prod.fst := by
    rw [List.zipIdx_map_fst,←hw]
    exact DiskCovering.N30.Lower.B15.Annulus.mem_domain w 15 ht hd
  obtain ⟨e,mem,eqn⟩:=List.mem_map.mp hm
  cases ha : Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat) with
  | none => simp [routesOK,ha] at h
  | some a =>
    rw [routesOK,ha] at h
    rw [←eqn]
    exact choice_sound _ _ (List.all_eq_true.mp h _ mem)

end DiskCovering.N30.Lower.B15.K13.Thirteen
