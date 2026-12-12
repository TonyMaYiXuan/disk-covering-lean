module

public import DiskCovering.N30.Lower.B18.K10.Ears.Variance

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChain
open scoped BigOperators
noncomputable section

/-- A path starts at its actual cut endpoint. For each of its first three edges
the right endpoint of one charge is the left endpoint of the next charge. -/
theorem «prefix» (V : Nat→ℝ→ℝ) (x f : Nat→ℝ) (base : ℝ) (free : ∀s,V 0 s=0)
    (step : ∀i j,j<3 → base+V (j+1) (x i)-V j (x (i+1))≤f i)
    (n a : Nat) (short : n≤3) :
    (n:ℝ)*base+V n (x a)≤∑i∈Finset.range n,f (a+i):=by
  induction n generalizing a with
  | zero=>simp [free]
  | succ n ih=>
    have tail:=ih (a+1) (by omega)
    have first:=step a n (by omega)
    rw [Finset.sum_range_succ']
    have align : (∑i∈Finset.range n,f (a+(i+1)))=∑i∈Finset.range n,f (a+1+i):=by
      apply Finset.sum_congr rfl
      intro i _
      congr 1; omega
    rw [align,add_zero,Nat.cast_succ]
    linarith only [tail,first]

theorem arm (V : Nat→ℝ→ℝ) (x f : Nat→ℝ) (base : ℝ) (free : ∀s,V 0 s=0)
    (plain : ∀i,base≤f i) (step : ∀i j,j<3 → base+V (j+1) (x i)-V j (x (i+1))≤f i)
    (n : Nat) : (n:ℝ)*base+V (min n 3) (x 0)≤∑i∈Finset.range n,f i:=by
  let k:=min n 3
  have small : k≤3:=Nat.min_le_right _ _
  have kn : k≤n:=Nat.min_le_left _ _
  have head : (k:ℝ)*base+V k (x 0)≤∑i∈Finset.range k,f i:=by
    simpa only [Nat.zero_add] using «prefix» V x f base free step k 0 small
  have tail : ((n-k:Nat):ℝ)*base≤∑i∈Finset.range (n-k),f (k+i):=by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.range (n-k)) (fun i _=>plain (k+i)))
  have shape : k+(n-k)=n:=by omega
  have combine:=Finset.sum_range_add f k (n-k)
  rw [shape] at combine
  rw [combine];change (n:ℝ)*base+V k (x 0)≤_
  rw [Nat.cast_sub kn,sub_mul] at tail
  linarith only [head,tail]

/-- After removing one three-step block and one two-step cut, the ordinary
edges on the two complementary paths number thirteen in total. -/
theorem between (V : Nat→ℝ→ℝ) (loss : Nat→ℝ) (l r f g : Nat→ℝ)
    (C I J cut triple : ℝ) (n m : Nat) (parts : n+m=13) (free : ∀s,V 0 s=0)
    (spill : ∀k s,k≤3 → V 3 s-V k s≤loss k)
    (plainL : ∀i,I≤f i) (plainR : ∀i,I≤g i)
    (stepL : ∀i j,j<3 → I+V (j+1) (l i)-V j (l (i+1))≤f i)
    (stepR : ∀i j,j<3 → I+V (j+1) (r i)-V j (r (i+1))≤g i)
    (cap : C≤cut+V 3 (l 0)+V 3 (r 0)) (fan : J≤triple) :
    13*I+C+J-loss (min n 3)-loss (min m 3)≤cut+triple+
      (∑i∈Finset.range n,f i)+(∑i∈Finset.range m,g i):=by
  have L:=arm V l f I free plainL stepL n
  have R:=arm V r g I free plainR stepR m
  have N : (n:ℝ)+(m:ℝ)=13:=by exact_mod_cast parts
  have count:=congrArg (fun x:ℝ=>x*I) N
  simp only [add_mul] at count
  linarith only [L,R,count,spill (min n 3) (l 0) (Nat.min_le_right _ _),
    spill (min m 3) (r 0) (Nat.min_le_right _ _),cap,fan]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChain
