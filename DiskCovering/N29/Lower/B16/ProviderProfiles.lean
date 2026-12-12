module

public import DiskCovering.N29.Lower.B16.ProviderProfileData
public import DiskCovering.N29.Lower.B16.RoleBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
open DiskCovering.N29.Lower.Classification (repeated singles)
open scoped BigOperators

def level {α : Type*} [Fintype α] (f : α→ℕ) (k : ℕ) := (Finset.univ.filter (fun i => f i=k)).card
def profile {α : Type*} [Fintype α] (f : α→ℕ) : Profile := (level f 1,level f 2,level f 3,level f 4)

private def valid (t : Fin 3) (i : Fin 7) (j : Fin 5) (l : Fin 4) : Prop :=
  let z := 10 + t.val - 2*i.val - 3*j.val - 4*l.val
  z + 2*i.val + 3*j.val + 4*l.val = 10 + t.val → enough z (i.val+j.val+l.val) →
    (z,i.val,j.val,l.val) ∈ rows (10+t.val)

private instance (t : Fin 3) (i : Fin 7) (j : Fin 5) (l : Fin 4) : Decidable (valid t i j l) := by
  unfold valid
  dsimp only
  infer_instance

private theorem table : ∀ t i j l, valid t i j l := by decide +kernel

private theorem small {k a b c d : ℕ} (size : k=10 ∨ k=11 ∨ k=12)
    (parts : a+2*b+3*c+4*d=k) (bound : enough a (b+c+d)) : (a,b,c,d)∈rows k := by
  let t : Fin 3:=⟨k-10,by omega⟩
  have eq : 10+t.val=k:=by dsimp [t];omega
  have ia : 10+t.val-2*b-3*c-4*d=a:=by omega
  have checked := table t ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩
  unfold valid at checked
  dsimp only at checked
  rw [ia, eq] at checked
  exact checked parts bound

theorem counts {α : Type*} [Fintype α] (f : α→ℕ) {k : ℕ} (size : k=10 ∨ k=11 ∨ k=12)
    (sum : (∑ i,f i)=k) (bill : enough (singles f).card (repeated f).card) :
    (∀ i,f i≤4) ∧ profile f∈rows k := by
  let S:=(singles f).card
  let J:=(repeated f).card
  let ext:=fun i => f i-2
  have simple (i) : (if f i=1 then 1 else 0)+2*(if 2≤f i then 1 else 0)+ext i=f i := by
    dsimp [ext];split_ifs <;> omega
  have total : S+2*J+(∑ i,ext i)=k := by
    rw [←sum]
    simp only [S,J,singles,repeated,Finset.card_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => simple i)
  have hi (i) : f i≤4 := by
    by_contra! many
    have part:=Finset.single_le_sum (f:=ext) (fun a _ => Nat.zero_le (ext a)) (Finset.mem_univ i)
    have extra : 3≤∑ a,ext a := by dsimp [ext] at part ⊢;omega
    have rep : i∈repeated f:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have pos : 0<J:=Finset.card_pos.mpr ⟨i,rep⟩
    change 17945419<2076875*S+3263750*J at bill
    omega
  have c (p : ℕ) : level f p=∑ i,if f i=p then 1 else 0 := by simp only [level,Finset.card_filter]
  have each (i) : (if f i=1 then 1 else 0)+2*(if f i=2 then 1 else 0)+
      3*(if f i=3 then 1 else 0)+4*(if f i=4 then 1 else 0)=f i := by
    have := hi i;split_ifs <;> omega
  have eachRep (i) : (if 2≤f i then 1 else 0)=
      (if f i=2 then 1 else 0)+(if f i=3 then 1 else 0)+(if f i=4 then 1 else 0) := by
    have :=hi i;split_ifs <;> omega
  have total' : level f 1+2*level f 2+3*level f 3+4*level f 4=k := by
    rw [←sum]
    simp only [c,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => each i)
  have reps : J=level f 2+level f 3+level f 4 := by
    simp only [J,repeated,Finset.card_filter,c,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => eachRep i)
  exact ⟨hi,small size total' (reps ▸ bill)⟩
end DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget
