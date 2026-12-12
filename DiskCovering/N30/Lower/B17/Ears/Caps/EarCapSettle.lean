module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook
meta import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapBook

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapSettle
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapRing DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff
open scoped BigOperators

def owns (g:Layout) (i j:Ix):Bool:=keep g i && decide (i.val≤j.val ∧ j.val < i.val+advance g i)
def group (g:Layout) (i:Ix):Finset Ix:=Finset.univ.filter fun j=>owns g i j=true

private theorem partition_all:∀(m:Fin 9) (e:Option Ix) (w:Fin 4),let g:Layout:=⟨m,e,w⟩
    legal g → ∀j:Ix,(∑i:Ix,if owns g i j then (1:Nat) else 0)=1:=by native_decide

private theorem forms_all:∀(m:Fin 9) (e:Option Ix) (w:Fin 4),let g:Layout:=⟨m,e,w⟩
    legal g → (keep g 0=true ∧ group g 0=Finset.univ.filter (fun j:Ix=>j.val<m.val) ∧
    ∀i:Ix, keep g i=true → i≠0 →
      ((e=some i → group g i={i,i+1} ∧ after g i=i+2 ∧ i≠i+1 ∧ m.val ≤ i.val ∧ m.val≤(i+1).val) ∧
       (e≠some i → group g i={i} ∧ after g i=i+1 ∧ m.val ≤ i.val))):=by native_decide

theorem forms (g:Layout) (h:legal g):keep g 0=true ∧ group g 0=Finset.univ.filter (fun j:Ix=>j.val<g.m.val) ∧
    ∀i:Ix,keep g i=true → i≠0 → ((g.mark=some i → group g i={i,i+1} ∧ after g i=i+2 ∧ i≠i+1 ∧ g.m.val ≤ i.val ∧ g.m.val≤(i+1).val) ∧
       (g.mark≠some i → group g i={i} ∧ after g i=i+1 ∧ g.m.val ≤ i.val)):=by
  cases g;exact forms_all _ _ _ h

theorem group_sum (g:Layout) (h:legal g) (x:Ix→ℝ):(∑i:Ix,∑j∈group g i,x j)=∑j:Ix,x j:=by
  have count (j:Ix):(∑i:Ix,if owns g i j then (1:ℝ) else 0)=1:=by
    have n:=partition_all g.m g.mark g.hat h j
    exact_mod_cast n
  simp only [group,Finset.sum_filter]
  calc
    _=∑i:Ix,∑j:Ix,(if owns g i j then (1:ℝ) else 0)*x j:=by
      apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
      by_cases p:owns g i j=true <;> simp [p]
    _=∑j:Ix,∑i:Ix,(if owns g i j then (1:ℝ) else 0)*x j:=Finset.sum_comm
    _=_:=by simp only [←Finset.sum_mul,count,one_mul]

noncomputable def adjustment (g:Layout) (p:Page) (u:Ix→ℝ) (i:Ix):ℝ:=
  ((firstFee g p i:ℝ)*u i+(lastFee g p i:ℝ)*u (after g i))/100

private theorem adjustment_eq (g:Layout) (p:Page) (u:Ix→ℝ) (i:Ix):
    (if keep g i then adjustment g p u i else 0)=∑j:Ix,(incidence g p i j:ℝ)*(u j/100):=by
  by_cases b:keep g i=true
  · simp only [b,ite_true,incidence,Int.cast_add,add_mul,Finset.sum_add_distrib,Int.cast_ite,Int.cast_zero]
    simp_rw [ite_mul,zero_mul]
    simp [adjustment,eq_comm,div_eq_mul_inv,mul_assoc,add_mul]
  · simp [incidence,b]

/-- Every original edge is charged once and the signed endpoint fees sum to zero. -/
theorem settle (g:Layout) (p:Page) (kind:legal g) (v:valid g p) (x u:Ix→ℝ) (H:ℝ)
    (h:∀i,keep g i=true → (∑j∈group g i,x j)+(if i=0 then H else 0)+adjustment g p u i≤(ceiling g p i:ℝ)):
    (∑j,x j)+H≤∑i:Ix,(ceiling g p i:ℝ):=by
  have localBound (i:Ix):(∑j∈group g i,x j)+(if i=0 then H else 0)+
      (if keep g i then adjustment g p u i else 0)≤(ceiling g p i:ℝ):=by
    by_cases k:keep g i=true
    · simpa [k] using h i k
    · have ne:i≠0:=fun eq=>k (eq ▸ (forms g kind).1)
      simp [group,owns,k,ne,ceiling]
  have adj:(∑i:Ix,if keep g i then adjustment g p u i else 0)=0:=by
    simp_rw [adjustment_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [←Finset.sum_mul,←Int.cast_sum,v.2.2.2.1 j,Int.cast_zero,zero_mul]
  have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>localBound i)
  simpa only [Finset.sum_add_distrib,group_sum g kind,Finset.sum_ite_eq',Finset.mem_univ,ite_true,adj,add_zero] using bound

end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapSettle
