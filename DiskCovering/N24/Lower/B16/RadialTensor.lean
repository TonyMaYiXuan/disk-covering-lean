module

public import DiskCovering.N24.Lower.Exact.SparseTrivariateArithmetic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace DiskCovering.N24.Lower.B16.RadialTensor
open DiskCovering.N24.Lower.Exact.SparseTrivariate
open scoped BigOperators

/-- Coefficients for expanding x^i in the unweighted basis x^j(1-x)^(d-j). -/
def lift (d i j : ℕ) : ℕ := if i≤j then (d-i).choose (j-i) else 0

noncomputable def basis (d i : ℕ) (x : ℝ) := x^i*(1-x)^(d-i)

theorem one_axis (d i : ℕ) (h : i≤d) (x : ℝ) :
    (∑ j∈Finset.range (d+1),(lift d i j:ℝ)*basis d j x)=x^i := by
  let f := fun j : ℕ => (lift d i j:ℝ)*basis d j x
  change (∑ j∈Finset.range (d+1),f j)=_
  rw [show d+1=i+(d-i+1) by omega,Finset.sum_range_add]
  have zero : (∑ j∈Finset.range i,f j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f,lift,not_le_of_gt (Finset.mem_range.mp hj)]
  rw [zero,zero_add]
  have mono : (x+(1-x))^(d-i)=(1:ℝ) := by rw [show x+(1-x)=1 by ring,one_pow]
  conv_rhs => rw [←mul_one (x^i),←mono,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [f,lift,show i ≤ i + j by omega,ite_true,Nat.add_sub_cancel_left,basis,
    pow_add,show d-(i+j)=d-i-j by omega]
  ring

def weight (p : Term) (a b c i j k : ℕ) : ℚ :=
  p.coeff*(2/7:ℚ)^p.i*(lift a p.i i)*(lift b p.j j)*(lift c p.k k)

def coeff (ps : List Term) (a b c i j k : ℕ) : ℚ :=
  (ps.map (fun t=>weight t a b c i j k)).sum

def check (ps : List Term) (a b c : ℕ) : Bool :=
  ps.all (fun t=>decide (t.i≤a ∧ t.j≤b ∧ t.k≤c)) &&
  (List.range (a+1)).all (fun i=>(List.range (b+1)).all
    (fun j=>(List.range (c+1)).all (fun k=>decide (0≤coeff ps a b c i j k))))

noncomputable section
private def mass (ps : List Term) (a b c : ℕ) (u v w : ℝ) :=
  ∑ i∈Finset.range (a+1),∑ j∈Finset.range (b+1),∑ k∈Finset.range (c+1),
    (coeff ps a b c i j k:ℝ)*basis a i u*basis b j v*basis c k w

private theorem term_mass (p : Term) {a b c : ℕ} (ha : p.i≤a) (hb : p.j≤b) (hc : p.k≤c)
    (u v w : ℝ) :
    (∑ i∈Finset.range (a+1),∑ j∈Finset.range (b+1),∑ k∈Finset.range (c+1),
      (weight p a b c i j k:ℝ)*basis a i u*basis b j v*basis c k w)=p.eval ((2/7)*u) v w := by
  let F := fun d z l j => (lift d l j:ℝ)*basis d j z
  let q : ℝ := p.coeff*(2/7:ℝ)^p.i
  have row (i j k : ℕ) :
      (weight p a b c i j k:ℝ)*basis a i u*basis b j v*basis c k w =
        ((q*F a u p.i i)*F b v p.j j)*F c w p.k k := by
    dsimp [weight,q,F]
    push_cast
    ring
  have inn (i j : ℕ) :
      (∑ k∈Finset.range (c+1),((q*F a u p.i i)*F b v p.j j)*F c w p.k k)=
        (q*F a u p.i i)*F b v p.j j*w^p.k := by
    rw [←Finset.mul_sum,show (∑ k∈Finset.range (c+1),F c w p.k k)=w^p.k from one_axis _ _ hc w]
  have mid (i : ℕ) :
      (∑ j∈Finset.range (b+1),(q*F a u p.i i)*F b v p.j j*w^p.k)=
        q*F a u p.i i*v^p.j*w^p.k := by
    rw [←Finset.sum_mul,←Finset.mul_sum,
      show (∑ j∈Finset.range (b+1),F b v p.j j)=v^p.j from one_axis _ _ hb v]
  simp_rw [row,inn,mid]
  rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum,
    show (∑ i∈Finset.range (a+1),F a u p.i i)=u^p.i from one_axis _ _ ha u]
  dsimp [q,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]
  ring

private theorem mass_eq (ps : List Term) (a b c : ℕ)
    (hd : ∀ t∈ps,t.i≤a ∧ t.j≤b ∧ t.k≤c) (u v w : ℝ) :
    mass ps a b c u v w=eval ps (2/7*u) v w := by
  induction ps with
  | nil => simp [mass,coeff,eval]
  | cons p ps ih =>
    obtain ⟨ha,hb,hc⟩:= hd p (by simp)
    have tail := ih (fun t ht=>hd t (List.mem_cons_of_mem _ ht))
    change _=p.eval _ _ _+_
    rw [←tail,←term_mass p ha hb hc]
    simp only [mass,coeff,List.map_cons,List.sum_cons,Rat.cast_add,add_mul,Finset.sum_add_distrib]

theorem sound (ps : List Term) (a b c : ℕ) (ok : check ps a b c=true) {u v w : ℝ}
    (hu : u∈Set.Icc (0:ℝ) 1) (hv : v∈Set.Icc (0:ℝ) 1) (hw : w∈Set.Icc (0:ℝ) 1) :
    0≤eval ps (2/7*u) v w := by
  obtain ⟨bounds,positive⟩:=Bool.and_eq_true_iff.mp ok
  rw [←mass_eq ps a b c (fun t ht=>of_decide_eq_true (List.all_eq_true.mp bounds t ht))]
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  have ai:=List.all_eq_true.mp positive i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have bj:=List.all_eq_true.mp ai j (List.mem_range.mpr (Finset.mem_range.mp hj))
  have ck:=List.all_eq_true.mp bj k (List.mem_range.mpr (Finset.mem_range.mp hk))
  have pos : 0≤(coeff ps a b c i j k:ℝ) := by exact_mod_cast of_decide_eq_true ck
  have basis_nn (d t : ℕ) {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : 0≤basis d t x :=
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  exact mul_nonneg (mul_nonneg (mul_nonneg pos (basis_nn _ _ hu)) (basis_nn _ _ hv)) (basis_nn _ _ hw)
end
end DiskCovering.N24.Lower.B16.RadialTensor
