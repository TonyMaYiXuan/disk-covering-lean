module

public import DiskCovering.N26.Lower.B15.Core.Original
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N26.Lower.B15.Core.Original
meta import DiskCovering.Exact.Certificate.FiniteBitset

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open Exact.Certificate.CompactStream

def faceCode (s : Finset Face) := DiskCovering.Exact.Certificate.FiniteBitset.foldUnion s (fun f => 2^f.val)

theorem code_contains (s : Finset Face) (f : Face) : (faceCode s).testBit f.val=true ↔ f∈s := by
  rw [faceCode,DiskCovering.Exact.Certificate.FiniteBitset.foldUnion,DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor]
  have bits : ∀ i j : Face,(2^i.val:Nat).testBit j.val=true ↔ i=j := by native_decide
  simp only [bits]
  simp

def seed (i : Fin 9) : Face := ⟨i.val,by omega⟩
def expand : Nat → List Nat → List Nat
  | _,[] => []
  | old,d::ds => let x := old+d; x::expand x ds

def decodedCodes (p : Payload) := expand 0 ((parse p (readList readNat)).getD [])
def packedCheck (k : Nat) (i : Fin 9) (p : Payload) : Bool := decide (
  ((enumerate (boundary k) (valid k) (19-k) {seed i}).map faceCode).mergeSort=decodedCodes p)

def packedCheckCached (k : Nat) (i : Fin 9) (p : Payload) : Bool := decide (
  ((cachedEnumeration k (19-k) {seed i}).map faceCode).mergeSort=decodedCodes p)

theorem packedCheck_eq_cached : packedCheck = packedCheckCached := by
  funext k i p
  unfold packedCheck packedCheckCached
  exact decide_eq_decide.mpr (by rw [cachedEnumeration_eq])

theorem packet_sound {k : Nat} (kMax : k≤10) {i : Fin 9} {p : Payload}
    {s : Finset Face} (h : Shape k s) (contains : seed i∈s) (pass : packedCheck k i p=true) :
    faceCode s∈decodedCodes p := by
  have start : ({seed i} : Finset Face)⊆s := Finset.singleton_subset_iff.mpr contains
  have size := h.size
  have source := enumerate_complete (valid k) (19-k) start h.incidence h.triangles h.valid
    (by simp only [Finset.card_singleton]; omega)
  have codes : faceCode s∈(enumerate (boundary k) (valid k) (19-k) {seed i}).map faceCode :=
    List.mem_map.mpr ⟨s,source,rfl⟩
  have matched := of_decide_eq_true pass
  rw [←matched]
  exact (List.mergeSort_perm _ _).mem_iff.mpr codes

private theorem rootEdges : (∀ f : Face,(0 : Edge)∈edges f ↔ ∃ i : Fin 9,f=seed i) ∧
    boundary 9 0=true ∧ boundary 10 0=true := by native_decide

theorem has_seed {k : Nat} {s : Finset Face} (size : k=9 ∨ k=10) (h : Shape k s) : ∃ i : Fin 9,seed i∈s := by
  have on : boundary k 0=true := by
    rcases size with rfl|rfl
    · exact rootEdges.2.1
    · exact rootEdges.2.2
  have one := h.incidence 0
  rw [Good,ite_eq_left on] at one
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by change 0<count s 0; omega : 0<(incident s 0).card)
  obtain ⟨i,rfl⟩ := (rootEdges.1 f).mp (Finset.mem_filter.mp hf).2
  exact ⟨i,(Finset.mem_filter.mp hf).1⟩

end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
