module

public import DiskCovering.N26.Lower.B16.Uniform.PhysicalCensus
meta import DiskCovering.N26.Lower.B16.Uniform.PhysicalCensus

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.Geometry.Basic (length)
open Uniform.Residual.B16Uniform.Census

abbrev Shell := Fin 9

def shellLabel (i : Shell) : Label := ⟨i.val,by omega⟩

def rimList : List (Finset Label) := List.ofFn fun i : Shell => {shellLabel i,shellLabel (finRotate 9 i)}
def rimEdge (e : Edge) := decide (pair e∈rimList)

def onSpoke (s : Finset Face) (i : Shell) : Bool :=
  (List.finRange 45).any (fun e => decide (pair e={shellLabel i,9} ∧ 0<count s e))

def neighborMask (s : Finset Face) : Fin 512 :=
  ⟨((List.finRange 9).filter (onSpoke s)).foldl (fun a i => a ||| 2^i.val) 0 % 512,by omega⟩

def code (s : Finset Face) := DiskCovering.Exact.Certificate.FiniteBitset.foldUnion s (fun f => 2^f.val)

theorem bit_faces (s : Finset Face) (f : Face) : (code s).testBit f.val=true ↔ f∈s := by
  rw [code,DiskCovering.Exact.Certificate.FiniteBitset.foldUnion,DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor]
  have bits : ∀i j : Face,(2^i.val : Nat).testBit j.val=true ↔ i=j := by native_decide
  simp only [bits]
  simp

def faceBits := Vector.ofFn fun i : Face => (triple i,2^i.val)

def faceBit (a b c : Nat) := (faceBits.toList.find? (fun p =>
    p.1=({⟨a%10,by omega⟩,⟨b%10,by omega⟩,⟨c%10,by omega⟩}:Finset Label))).map Prod.snd |>.getD 0

/-- Triangulate one pocket by the triangle incident to its two endpoints. -/
def pocket : Nat → List Nat → List Nat
  | 0, _ => [0]
  | d+1,vs =>
    if vs.length<3 then [0] else
    ((List.range (vs.length-2)).flatMap fun k =>
      let j := k+1
      let top := faceBit (vs.getD 0 0) (vs.getD j 0) (vs.getD (vs.length-1) 0)
      (pocket d (vs.take (j+1))).flatMap fun l =>
      (pocket d (vs.drop j)).map (fun r => (l ||| r) ||| top))

def combine (a b : List Nat) := a.flatMap (fun i => b.map (fun j => i ||| j))

def cores (m : Fin 512) : List Nat :=
  let ids := (List.range 9).filter (fun i => m.val.testBit i)
  if ids.length<4 then [] else
    (List.range ids.length).foldl (fun book i =>
      let a := ids.getD i 0
      let b := ids.getD ((i+1)%ids.length) 0
      let span := (b+9-a)%9
      let path := (List.range (span+1)).map fun k => (a+k)%9
      combine book ((pocket 9 path).map fun f => f ||| faceBit 9 a b)) [0]

def family : Vector (List Nat) 512 := Vector.ofFn cores

def admissible (s : Finset Face) : Bool := decide (code s∈family.get (neighborMask s))

def valid (s : Finset Face) : Bool :=
  let cc := counts s
  (List.finRange 45).all (fun e => if rimEdge e then cc.get e==1 else cc.get e==0 || cc.get e==2) &&
    ((List.finRange 120).all (fun f => !((edges f).all (fun e => 0<cc.get e)) || decide (f∈s)) &&
      decide (4≤degree s 9))

structure Shape (s : Finset Face) : Prop where
  nine : s.card=9
  incidence : ∀e,Uniform.Residual.B16Uniform.Census.Search.Good rimEdge s e
  triangles : ∀ f,(∀ e∈edges f,0<count s e) → f∈s
  spokeDegree : 4≤degree s 9

theorem Shape.checked {s : Finset Face} (h : Shape s) : valid s=true := by
  simp only [valid,Bool.and_eq_true,counts,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨?_,?_,h.spokeDegree⟩
  · intro e _
    have H := h.incidence e
    cases b : rimEdge e <;> simpa [Uniform.Residual.B16Uniform.Census.Search.Good,b] using H
  · intro f _
    by_cases all : (edges f).all (fun e => decide (0<count s e))=true
    · exact Or.inr (h.triangles f (fun e he => of_decide_eq_true (List.all_eq_true.mp all e he)))
    · exact Or.inl (Bool.eq_false_of_not_eq_true all)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : Uniform.Residual.B16Uniform.Census.Search.test rimEdge valid admissible 9 ∅=true := by native_decide

theorem accepted {s : Finset Face} (h : Shape s) : code s∈cores (neighborMask s) := by
  have res := Uniform.Residual.B16Uniform.Census.Search.complete 9 (Finset.empty_subset s) h.incidence h.checked (by simp [h.nine]) checked
  simpa [admissible,family,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] using of_decide_eq_true res

set_option maxRecDepth 100000 in
theorem count_types : (family.toList.map List.length).sum=2002 := by native_decide

end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
