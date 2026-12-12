module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.Combinatorics.CappedSimplex
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n×Fin n

private theorem crossing (l : Fin n→ℝ) {b : ℝ} (wide : 2*(1-b)≤b) (small : ∀i,l i≤1-b)
    (S : Finset (Fin n)) (large : 1-b≤∑i∈S,l i) :
    ∃T : Finset (Fin n),1-b≤∑i∈T,l i ∧ (∑i∈T,l i)≤b:=by
  induction S using Finset.induction_on with
  | empty=>exact ⟨∅,large,by simp only [Finset.sum_empty];linarith only [wide]⟩
  | @insert i S off ih=>
    by_cases enough : 1-b≤∑j∈S,l j
    · exact ih enough
    · refine ⟨insert i S,large,?_⟩
      rw [Finset.sum_insert off]
      linarith only [small i,lt_of_not_ge enough,wide]

theorem partition (l : Fin n→ℝ) {b : ℝ} (wide : 2/3≤b) (hi : ∀i,l i≤b) (unit : ∑i,l i=1) :
    ∃T : Finset (Fin n),1-b≤∑i∈T,l i ∧ (∑i∈T,l i)≤b:=by
  by_cases big : ∃i,1-b≤l i
  · obtain ⟨i,lo⟩:=big;exact ⟨{i},by simpa using lo,by simpa using hi i⟩
  · exact crossing l (by linarith only [wide])
      (fun i=>le_of_lt (lt_of_not_ge fun h=>big ⟨i,h⟩)) Finset.univ (by rw [unit];linarith only [wide])

def mix (b : ℝ) (f : Fin n→ℝ) (e : Edge n):=b*f e.1+(1-b)*f e.2

private theorem tensor (x y : Fin n→ℝ) : (∑e : Edge n,x e.1*y e.2)=(∑j,x j)*(∑j,y j):=by
  rw [Fintype.sum_prod_type];simp_rw [←Finset.mul_sum];rw [Finset.sum_mul]

private theorem marginal (b : ℝ) (x y f : Fin n→ℝ) (hx : ∑j,x j=1) (hy : ∑j,y j=1) :
    (∑e : Edge n,(x e.1*y e.2)*mix b f e)=b*(∑j,x j*f j)+(1-b)*(∑j,y j*f j):=by
  simp_rw [show ∀e : Edge n,(x e.1*y e.2)*mix b f e=
    b*((x e.1*f e.1)*y e.2)+(1-b)*(x e.1*(y e.2*f e.2)) by intro e;unfold mix;ring]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    tensor (fun j=>x j*f j) y,tensor x (fun j=>y j*f j),hx,hy,mul_one,one_mul]

structure Distribution (b : ℝ) (l : Fin n→ℝ) where
  weight : Edge n→ℝ
  positive : ∀e,0≤weight e
  diagonal : ∀i,weight (i,i)=0
  mass : ∑e,weight e=1
  moment : ∀ f : Fin n→ℝ,(∑e,weight e*mix b f e)=∑i,l i*f i

/-- A probability vector with every entry at most b is a mixture of the
ordered two-site vectors with entries b and 1-b, for 2/3 ≤ b < 1. -/
theorem exists_distribution (l : Fin n→ℝ) {b : ℝ} (lo : 2/3≤b) (less : b<1)
    (pos : ∀i,0≤l i) (hi : ∀i,l i≤b) (unit : ∑i,l i=1) : Nonempty (Distribution b l):=by
  obtain ⟨A,al,au⟩:=partition l lo hi unit
  let w:=∑i∈A,l i
  let c:=fun i=>if i∈A then l i else 0
  have C : ∑i,c i=w:=by simp [c,w,Finset.sum_ite_mem]
  have wp : 0<w:=by dsimp only [w];linarith only [al,less]
  have comp : 0<1-w:=by dsimp only [w];linarith only [au,less]
  have den : 0<2*b-1:=by linarith only [lo]
  let x:=fun i=>c i/w
  let y:=fun i=>(l i-c i)/(1-w)
  let t:=(w-(1-b))/(2*b-1)
  have t0 : 0≤t:=div_nonneg (sub_nonneg.mpr al) den.le
  have t1 : 0≤1-t:=sub_nonneg.mpr ((div_le_one den).mpr (by dsimp only [w];linarith only [au]))
  have sx : ∑i,x i=1:=by simp only [x,←Finset.sum_div,C,div_self wp.ne']
  have sy : ∑i,y i=1:=by simp only [y,←Finset.sum_div,Finset.sum_sub_distrib,unit,C,div_self comp.ne']
  have px (i) : 0≤x i:=by apply div_nonneg _ wp.le;by_cases h:i∈A <;> simp [c,h,pos i]
  have py (i) : 0≤y i:=by apply div_nonneg _ comp.le;by_cases h:i∈A <;> simp [c,h,pos i]
  have orig (i) : w*x i+(1-w)*y i=l i:=by dsimp only [x,y];field_simp [comp.ne',wp.ne']; ring
  let W:=fun e : Edge n=>t*(x e.1*y e.2)+(1-t)*(y e.1*x e.2)
  have moment (f : Fin n→ℝ) : (∑e,W e*mix b f e)=∑i,l i*f i:=by
    simp_rw [show ∀e,W e*mix b f e=t*((x e.1*y e.2)*mix b f e)+(1-t)*((y e.1*x e.2)*mix b f e) by
      intro e;dsimp only [W];ring]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,marginal b x y f sx sy,marginal b y x f sy sx]
    calc
      _ = w*(∑i,x i*f i)+(1-w)*(∑i,y i*f i):=by
        have htw : t * (2*b-1) = w-(1-b) := div_mul_cancel₀ _ den.ne'
        have htx : t*b + (1-t)*(1-b) = w := by linear_combination htw
        have hty : t*(1-b) + (1-t)*b = 1-w := by linear_combination -htw
        calc
          _ = (t*b+(1-t)*(1-b))*(∑i,x i*f i) +
              (t*(1-b)+(1-t)*b)*(∑i,y i*f i) := by ring
          _ = _ := by rw [htx, hty]
      _ = ∑i,l i*f i:=by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl;intro i _
        rw [←orig i];ring
  refine ⟨⟨W,fun e=>add_nonneg (mul_nonneg t0 (mul_nonneg (px _) (py _))) (mul_nonneg t1 (mul_nonneg (py _) (px _))),
    ?_,?_,moment⟩⟩
  · intro j;by_cases h:j∈A <;> simp [W,x,y,c,h]
  · have m:=moment (fun _=>1)
    simpa only [mix,mul_one,add_sub_cancel,show b+(1-b)=1 by ring,unit] using m

end
end DiskCovering.N30.Lower.Combinatorics.CappedSimplex
