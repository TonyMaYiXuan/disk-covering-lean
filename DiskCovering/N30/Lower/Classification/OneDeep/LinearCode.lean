module

public import DiskCovering.N30.Lower.Classification.OneDeep.Tree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.LinearCode
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N30.Lower.Classification.TenDisk

structure Entry where
  bounds : Box
  quantity : Nat
  skipped : Nat

def encode : Tree → List Entry
  | .leaf bounds p => [⟨bounds,p.weight,0⟩]
  | .join bounds mass l r =>
    let left := encode l
    let right := encode r
    ⟨bounds,mass,left.length+right.length⟩ :: (left ++ right)

theorem encode_nonempty (t : Tree) : 0 < (encode t).length := by
  cases t <;> simp [encode]

def scan (b : Box) (fuel : Nat) (code : List Entry) (sum : Nat) : Nat :=
  match fuel,code with
  | 0,_ | _,[] => sum
  | k+1,e::rest =>
    if 10000^2 < distanceFloor e.bounds b then
      scan b (k-e.skipped) (rest.drop e.skipped) sum
    else if e.skipped = 0 ∨ insideBudget e.bounds b = true then
      scan b (k-e.skipped) (rest.drop e.skipped) (sum+e.quantity)
    else
      scan b k rest sum
termination_by fuel

/-- The encoded tree consumes its own tape entries and contributes the same
quantity as the original tree traversal. -/
theorem scan_encode (b : Box) (t : Tree) (rest : List Entry) (fuel sum : Nat)
    (h : (encode t).length ≤ fuel) :
    scan b fuel (encode t ++ rest) sum =
      scan b (fuel-(encode t).length) rest (sum + upper b t) := by
  induction t generalizing rest fuel sum with
  | leaf bounds p =>
    cases fuel with
    | zero => simp [encode] at h
    | succ k =>
      simp only [encode,List.cons_append,List.nil_append,List.length_singleton,scan,upper]
      split <;> simp
  | join bounds mass l r ihL ihR =>
    cases fuel with
    | zero => simp [encode] at h
    | succ k =>
      have hl := encode_nonempty l
      have hr := encode_nonempty r
      have lengths : (encode l).length + (encode r).length ≤ k := by
        simpa only [encode,List.length_cons,List.length_append,Nat.succ_le_succ_iff] using h
      simp only [encode,List.cons_append, List.length_cons, List.length_append,scan,upper]
      have drop : ((encode l ++ encode r) ++ rest).drop ((encode l).length + (encode r).length) =
          rest := by rw [← List.length_append, List.drop_left]
      have sub : k-((encode l).length + (encode r).length) =
          k+1-((encode l).length + (encode r).length+1) := by omega
      by_cases far : 10000^2 < distanceFloor bounds b
      · simp only [far, ↓reduceIte, drop, Nat.add_zero, sub]
      · by_cases inside : insideBudget bounds b = true
        · simp only [far, ↓reduceIte, inside, or_true, drop, sub]
        · have nonzero : (encode l).length + (encode r).length ≠ 0 := by omega
          simp only [far, ↓reduceIte, inside, nonzero, false_or, Bool.false_eq_true, List.append_assoc]
          rw [ihL (encode r ++ rest) k sum (by omega)]
          rw [ihR rest (k-(encode l).length) _ (by omega)]
          congr 1 <;> omega

def program (f : List Tree) : List Entry := f.flatMap encode

theorem scan_program (b : Box) (f : List Tree) (fuel sum : Nat)
    (h : (program f).length ≤ fuel) :
    scan b fuel (program f) sum = sum + (f.map (upper b)).sum := by
  induction f generalizing fuel sum with
  | nil =>
    cases fuel <;> simp [program,scan]
  | cons t ts ih =>
    change scan b fuel (encode t ++ program ts) sum = sum + (upper b t + (ts.map (upper b)).sum)
    change (encode t ++ program ts).length ≤ fuel at h
    rw [List.length_append] at h
    rw [scan_encode b t _ fuel sum (by omega), ih _ _ (by omega), Nat.add_assoc]

end DiskCovering.N30.Lower.Classification.OneDeep.LinearCode
