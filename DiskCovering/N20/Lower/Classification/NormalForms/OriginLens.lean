module

public import DiskCovering.N20.Lower.Residual.RawTreeAdapter

@[expose] public section

/-! Literal integer implementation of the common-origin lens filter.
This file is only the pure finite function.  Its continuous semantics is
proved separately from the same root center and actual face witnesses. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
open Geometry.Basic (length)

open Residual.Forest

def D : ℤ := 10000000
def A : ℤ := 873043
def AO : ℤ := 691707
def CO : ℤ := 2238931

def intercepts : Array ℤ :=
  #[230660,253782,301936,348725,435895,537867,662819,935446,1288151,3417387]

def slopes : Array ℤ :=
  #[244615,899387,1957983,2846131,4355268,6009504,7959017,12079926,17299391,48282718]

def prices : List (ℤ×ℤ) :=
  (CO,0) :: (List.range 10).map
    (fun i => (10*intercepts.getD i 0,10*slopes.getD i 0))

/-- Incremental exact min-plus closure.  A negative closed walk is rejected.
The old column and row are frozen before any update. -/
def closedEdge (B : ℕ) (M : RawMatrix) (i j : ℕ) (w : ℤ) : Option RawMatrix :=
  if matrixGet M i j ≤ w then some M
  else if w+matrixGet M j i < 0 then none
  else some (Array.ofFn (fun a : Fin B => Array.ofFn (fun b : Fin B =>
    min (matrixGet M a.val b.val)
      (matrixGet M a.val i+w+matrixGet M j b.val))))

def addEdges (B : ℕ) : RawMatrix → List (ℕ×ℕ×ℤ) → Option RawMatrix
  | M, [] => some M
  | M, (i,j,w)::tail => do
    let next ← closedEdge B M i j w
    addEdges B next tail

def previous (B o : ℕ) : ℕ := (o+B-1)%B

def arcLower (B : ℕ) (M : RawMatrix) (o : ℕ) : ℤ :=
  -matrixGet M o (previous B o)+(if o=0 then D else 0)

def endpointCap (low : ℤ) : ℤ :=
  (List.range 10).foldl
    (fun c i => min c ((intercepts.getD i 0*D-slopes.getD i 0*low+999999)/1000000)) CO

def neighborList (B : ℕ) (ns : List ℕ) : List ℕ :=
  (List.range B).filter (fun i => decide (i ∈ ns))

def longestGap (B : ℕ) (ns : List ℕ) : ℕ :=
  ns.foldl (fun largest o =>
    max largest (((List.range' 1 B).find? (fun g => decide ((o+g)%B ∈ ns))).getD B)) 0

def anchorList (B : ℕ) (ns : List ℕ) : List ℕ :=
  (List.range B).filter (fun i =>
    ns.any (fun o => decide (i=previous B o ∨ i=o)))

/-- Pointwise form of the two endpoint min-updates.  On the checked owner
range it is the same original cap array, with the frozen input matrix. -/
def endpointCaps (B : ℕ) (ns : List ℕ) (M : RawMatrix) (i : ℕ) : ℤ :=
  ns.foldl (fun c o => if i=previous B o ∨ i=o then
    min c (endpointCap (arcLower B M o)) else c) CO

def tighteningPairs : List ℕ → List (ℕ×ℕ)
  | [] => []
  | i::tail => tail.map (fun j => (i,j)) ++ tighteningPairs tail

def pairEdges (M : RawMatrix) (caps : ℕ → ℤ) (ij : ℕ×ℕ) :
    Option (List (ℕ×ℕ×ℤ)) :=
  let i := ij.1
  let j := ij.2
  let c := (caps i+caps j+1)/2
  let fw := matrixGet M i j < D-c
  let bw := matrixGet M j i+D < D-c
  if fw ∧ bw then none else
    some ((if fw then [(i,j,c)] else []) ++ (if bw then [(j,i,c-D)] else []))

def tighteningEdges (M : RawMatrix) (caps : ℕ → ℤ) :
    List (ℕ×ℕ) → Option (List (ℕ×ℕ×ℤ))
  | [] => some []
  | ij::rest => do
    let first ← pairEdges M caps ij
    let tail ← tighteningEdges M caps rest
    return first++tail

/-- Recursive form of the original loops, retaining their pair order and
their simultaneous (frozen-matrix) cap and short-branch tests. -/
def tightenRound (B : ℕ) (ns anchors : List ℕ) (M : RawMatrix) : Option RawMatrix :=
  if ns.any (fun o => decide (endpointCap (arcLower B M o)<0)) then none
  else do
    let edges ← tighteningEdges M (endpointCaps B ns M) (tighteningPairs anchors)
    addEdges B M edges

def tightenRounds (B : ℕ) (ns anchors : List ℕ) : ℕ → RawMatrix → Option RawMatrix
  | 0, M => some M
  | count+1, M => do
    let next ← tightenRound B ns anchors M
    if next = M then return M else tightenRounds B ns anchors count next

def liftedLower (B : ℕ) (M : RawMatrix) (a b : ℕ) : ℤ :=
  -matrixGet M (b%B) (a%B)+(((b/B : ℕ) : ℤ)-((a/B : ℕ) : ℤ))*D

def transportValue (laa lab lba lbb qi qj x : ℤ) : ℤ :=
  x*laa+(qi+2*D-x)*lab+(qi-x)*lba+(qj-qi+x)*lbb

def pairIndices (B oi oj : ℕ) : ℕ×ℕ×ℕ×ℕ :=
  let ends := if oj-oi > B/2 then (oj,oi+B) else (oi,oj)
  (ends.1+B-1,ends.1+B,ends.2+B-1,ends.2+B)

def pairAllowed (B : ℕ) (M : RawMatrix) (oi oj : ℕ) : Bool :=
  let idx := pairIndices B oi oj
  let a := idx.1
  let b := idx.2.1
  let c := idx.2.2.1
  let d := idx.2.2.2
  let laa := liftedLower B M a b
  let lab := liftedLower B M a d
  let lba := liftedLower B M c b
  let lbb := liftedLower B M c d
  prices.all (fun pi => prices.all (fun pj =>
    decide (max
      (transportValue laa lab lba lbb pi.2 pj.2 (max 0 (pi.2-pj.2)))
      (transportValue laa lab lba lbb pi.2 pj.2 pi.2) ≤ (pi.1+pj.1)*D)))

def pairsAllowed (B : ℕ) (M : RawMatrix) (ns : List ℕ) : Bool :=
  (tighteningPairs ns).all (fun (oi,oj) => pairAllowed B M oi oj)

def originChoice (B : ℕ) (neighbors : List ℕ) (base : RawMatrix) : Bool :=
  let ns := neighborList B neighbors
  if ns.isEmpty then true
  else if B-longestGap B ns+1 > B-9 then false
  else if (B : ℤ)*A-(ns.length : ℤ)*(A-AO) < D then false
  else
    let initial := ns.map (fun o =>
      (previous B o,o,AO-(if o=0 then D else 0)))
    match addEdges B base initial with
    | none => false
    | some M =>
      match tightenRounds B ns (anchorList B ns) 12 M with
      | none => false
      | some final => pairsAllowed B final ns

/-- The exact three-argument interface used by the annulus enumeration.
Deep-point branches are retained by the caller; an empty neighbor list also
passes here, in agreement with its actual absence of outer restrictions. -/
def originAccept (B : ℕ) (neighbors : Array (List ℕ)) (base : RawMatrix) : Bool :=
  decide (12 ≤ B ∧ B ≤ 14 ∧ base.size=B ∧
    (∀ i : Fin B, (base.getD i.val #[]).size=B)) &&
    neighbors.all (fun ns => ns.all (fun i => decide (i<B))) &&
    neighbors.any (fun ns => originChoice B ns base)

theorem empty_choice (B : ℕ) (base : RawMatrix) : originChoice B [] base = true := by
  simp [originChoice,neighborList]

end DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
