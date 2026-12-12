module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N30.Lower.Combinatorics.DominantSimplex
open scoped Classical BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def support (w : ι→ℝ) := Finset.univ.filter (fun i=>0<w i)

structure Layers (p : ι) (w : ι→ℝ) where
  thickness : Finset ι→ℝ
  positive : ∀ S,0≤thickness S
  active : ∀ S,thickness S≠0 → p∈S
  coordinate : ∀ i,(∑S : Finset ι,if i∈S then thickness S else 0)=w i

private theorem empty_layers (p : ι) (w : ι→ℝ) (zero : ∀i,w i=0) : Nonempty (Layers p w):=by
  refine ⟨⟨fun _=>0,fun _=>le_rfl,fun _ h=>(h rfl).elim,?_⟩⟩
  intro i;simp [zero i]

private theorem peel (p : ι) (k : ℕ) (w : ι→ℝ) (pos : ∀i,0≤w i) (top : ∀i,w i≤w p)
    (size : (support w).card≤k) : Nonempty (Layers p w):=by
  induction k generalizing w with
  | zero =>
    apply empty_layers
    intro i
    have h : (support w).card = 0 := by omega
    have off : i ∉ support w := by simp [Finset.card_eq_zero.mp h]
    simp [support] at off
    exact le_antisymm off (pos i)
  | succ k ih =>
    let A:=support w
    by_cases live:A.Nonempty
    · obtain ⟨j,hj,least⟩:=A.exists_min_image w live
      have on (i : ι) : i∈A ↔ 0<w i:=by simp [A,support]
      have tpos : 0<w j:=(on j).mp hj
      have hp : p∈A:=(on p).mpr (tpos.trans_le (top j))
      let u:=fun i=>if i∈A then w i-w j else 0
      have nz (i : ι) : 0≤u i:=by dsimp only [u];split <;> first | exact le_rfl | exact sub_nonneg.mpr (least i ‹i∈A›)
      have mt (i : ι) : u i≤u p:=by
        dsimp only [u];rw [ite_eq_left hp];split
        · exact sub_le_sub_right (top i) _
        · exact sub_nonneg.mpr (top j)
      have sub : support u⊆A.erase j:=by
        intro i hi
        have h : 0<u i:=(Finset.mem_filter.mp hi).2
        refine Finset.mem_erase.mpr ⟨?_,?_⟩
        · rintro rfl;simp [u,hj] at h
        · by_contra no;simp [u,no] at h
      have mag:=Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hj] at mag
      change A.card≤k+1 at size
      obtain ⟨K⟩:=ih u nz mt (by omega)
      let th:=fun S=>K.thickness S+if S=A then w j else 0
      refine ⟨⟨th,fun S=>add_nonneg (K.positive S) (by split <;> positivity),?_,?_⟩⟩
      · intro S h
        by_cases eq:S=A
        · simpa only [eq] using hp
        · exact K.active S (by simpa only [th,ite_eq_right eq,add_zero] using h)
      · intro i
        have each (S : Finset ι) : (if i∈S then th S else 0)=
            (if i∈S then K.thickness S else 0)+(if S=A then (if i∈A then w j else 0) else 0):=by
          by_cases eq:S=A
          · subst S;by_cases h:i∈A <;> simp [th,h]
          · by_cases h:i∈S <;> simp [th,eq,h]
        simp_rw [each]
        rw [Finset.sum_add_distrib,K.coordinate]
        simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        by_cases hn:i∈A
        · simp [u,hn]
        · have v:=not_lt.mp (fun hc=>hn ((on i).mpr hc))
          simp [u,hn,le_antisymm v (pos i)]
    · apply empty_layers
      intro i
      exact le_antisymm (le_of_not_gt fun h=>live ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩) (pos i)

def mean {α : Type*} [DivisionRing α] (f : ι→α) (S : Finset ι) : α := (∑i∈S,f i)/(S.card:α)

structure Distribution (p : ι) (w : ι→ℝ) where
  weight : Finset ι→ℝ
  positive : ∀S,0≤weight S
  active : ∀S,weight S≠0 → p∈S
  unit : ∑S,weight S=1
  moment : ∀f : ι→ℝ,(∑S,weight S*mean f S)=∑i,w i*f i

theorem distribution (p : ι) (w : ι→ℝ) (pos : ∀i,0≤w i) (top : ∀i,w i≤w p)
    (mass : ∑i,w i=1) : Nonempty (Distribution p w):=by
  obtain ⟨K⟩:=peel p (Fintype.card ι) w pos top (Finset.card_le_univ _)
  let u:=fun S : Finset ι=>K.thickness S*(S.card:ℝ)
  have moments (f : ι→ℝ) : (∑S,u S*mean f S)=∑i,w i*f i:=by
    have one (S : Finset ι) : u S*mean f S=∑i : ι,(if i∈S then K.thickness S else 0)*f i:=by
      by_cases emp:S=∅
      · subst S;simp [u,mean]
      · have card : (S.card:ℝ)≠0:=by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr emp))
        simp_rw [ite_mul,zero_mul]
        simp only [Finset.sum_ite_mem,Finset.univ_inter,u,mean]
        rw [←Finset.mul_sum]
        field_simp [card]
    simp_rw [one];rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,K.coordinate]
  refine ⟨⟨u,fun S=>mul_nonneg (K.positive S) (Nat.cast_nonneg _),fun S h=>K.active S (left_ne_zero_of_mul h),?_,moments⟩⟩
  have h:=moments (fun _=>1)
  simp only [mul_one,mass] at h
  rw [←h]
  apply Finset.sum_congr rfl;intro S _
  by_cases e:S=∅
  · subst S;simp [u]
  · have card : (S.card:ℝ)≠0:=by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr e))
    simp [mean,card]

end
end DiskCovering.N30.Lower.Combinatorics.DominantSimplex
