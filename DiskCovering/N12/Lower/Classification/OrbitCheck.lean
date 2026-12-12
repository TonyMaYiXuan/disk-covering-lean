module

public import DiskCovering.N12.Lower.Classification.LegalCheck

@[expose] public section

/-! Actual dihedral/interior-label orbits, with stabilizers retained.
Codes use a positional base larger than every sorted face code.  They are
finite serialization values only; counting them does not by itself assert
that every legal disk has been enumerated. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Energy.Metric

def faceCode (N : ℕ) (f : Face) : ℕ := (f.a*N+f.b)*N+f.c

def stateCode (B I : ℕ) (fs : List Face) : ℕ :=
  ((fs.map (faceCode (B+I))).mergeSort (fun a b => decide (a ≤ b))).foldl
    (fun a b => a*(B+I)^3+b) 0

def sortedFace (a b c : ℕ) : Face :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  ⟨lo,a+b+c-lo-hi,hi⟩

def relabel (B shift : ℕ) (reflect : Bool) (perm : List ℕ) (v : ℕ) : ℕ :=
  if v < B then
    if reflect then (B-v+shift)%B else (v+shift)%B
  else B + (perm[v-B]?.getD 0)

def transformedFaces (B shift : ℕ) (reflect : Bool) (perm : List ℕ)
    (fs : List Face) : List Face :=
  fs.map (fun f => sortedFace (relabel B shift reflect perm f.a)
    (relabel B shift reflect perm f.b) (relabel B shift reflect perm f.c))

def orbitCodes (B I : ℕ) (fs : List Face) : List ℕ :=
  (([false,true].flatMap fun refl => (List.range B).flatMap fun shift =>
    (List.range I).permutations.map fun perm =>
      stateCode B I (transformedFaces B shift refl perm fs))).eraseDups

def strictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && strictlyIncreasing (b :: xs)

theorem strictlyIncreasing_head {a : ℕ} {xs : List ℕ}
    (h : strictlyIncreasing (a::xs) = true) : ∀ b ∈ xs, a < b := by
  induction xs generalizing a with
  | nil => simp
  | cons c cs ih =>
    have hh : a < c ∧ strictlyIncreasing (c::cs) = true := by
      simpa only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] using h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hh.1
    · exact hh.1.trans (ih hh.2 b hb)

theorem strictlyIncreasing_nodup {xs : List ℕ}
    (h : strictlyIncreasing xs = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro ha
      exact (lt_irrefl a) (strictlyIncreasing_head h a ha)
    · apply ih
      cases xs with
      | nil => rfl
      | cons b bs => exact (Bool.and_eq_true_iff.mp h).2

def allOrbitCodes (B I : ℕ) (es : List CatalogEntry) : List ℕ :=
  es.flatMap (fun e => orbitCodes B I e.faces)

def disjointOrbitCheck (B I : ℕ) (es : List CatalogEntry) : Bool :=
  strictlyIncreasing ((allOrbitCodes B I es).mergeSort (fun a b => decide (a ≤ b)))

theorem disjointOrbitCheck_sound {B I : ℕ} {es : List CatalogEntry}
    (h : disjointOrbitCheck B I es = true) : (allOrbitCodes B I es).Nodup := by
  have hn := strictlyIncreasing_nodup h
  exact (List.mergeSort_perm _ _).nodup_iff.mp hn

def orbitTotal (B I : ℕ) (es : List CatalogEntry) : ℕ :=
  (es.map (fun e => (orbitCodes B I e.faces).length)).sum

theorem orbitTotal_eq_length (B I : ℕ) (es : List CatalogEntry) :
    orbitTotal B I es = (allOrbitCodes B I es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simpa only [orbitTotal, allOrbitCodes, List.map_cons, List.sum_cons,
      List.flatMap_cons, List.length_append] using congrArg
      (fun n => (orbitCodes B I e.faces).length + n) ih

/-- Generate the actual group orbit once for both completeness obligations.
The same codes establish mutual disjointness and the exact state count. -/
def orbitTableCheck (B I : ℕ) (es : List CatalogEntry) (expected : ℕ) : Bool :=
  let codes := allOrbitCodes B I es
  decide (codes.length = expected) &&
    strictlyIncreasing (codes.mergeSort (fun a b => decide (a ≤ b)))

theorem orbitTableCheck_sound {B I expected : ℕ} {es : List CatalogEntry}
    (h : orbitTableCheck B I es expected = true) :
    disjointOrbitCheck B I es = true ∧ orbitTotal B I es = expected := by
  have hc : (allOrbitCodes B I es).length = expected ∧
      disjointOrbitCheck B I es = true := by
    simpa only [orbitTableCheck, disjointOrbitCheck, Bool.and_eq_true,
      decide_eq_true_eq] using h
  exact ⟨hc.2, (orbitTotal_eq_length B I es).trans hc.1⟩

end DiskCovering.N12.Lower.Classification
