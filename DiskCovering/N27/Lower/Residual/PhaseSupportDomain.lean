module

public import DiskCovering.N27.Lower.Classification.SupportSecondPrice
meta import DiskCovering.N27.Lower.Classification.SupportSecondPrice
public import DiskCovering.N27.Lower.Residual.PhaseSupportGap
meta import DiskCovering.N27.Lower.Residual.PhaseSupportGap

@[expose] public section


/-!
# The actual raw support domain of the four phase parents

Both certified support prices are charged to physical owner fibers.  Their
finite consequence is checked before any cyclic-order or annulus assertion.
In particular repeated supporters are allowed at nonconsecutive shell slots.
The resulting raw domain includes folded support sequences and retains the
actual unoriented short-path and empty-support-interval constraints.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseSupportDomain

open DiskCovering.N27.Lower.Classification Classification.SupportAccounting
open scoped BigOperators

def parents : List (ℕ × ℕ) := [(16,9),(16,10),(17,8),(17,9)]

def allowedCounts (b k : ℕ) : List (ℕ × ℕ) :=
  if b=16 ∧ k=9 then [(7,2),(8,1),(9,0)] else
  if b=16 ∧ k=10 then [(6,4),(7,2),(7,3),(8,1),(8,2),(9,1),(10,0)] else
  if b=17 ∧ k=8 then [(7,1),(8,0)] else
  if b=17 ∧ k=9 then [(6,3),(7,1),(7,2),(8,1),(9,0)] else []

def firstPrice (b K m : ℕ) : ℚ :=
  ((K : ℚ)-m)*(107/200)+m*(73/100)+(4/5)*((b : ℚ)-K)*(233/1000)

def secondPrice (b K m : ℕ) : ℚ :=
  ((K : ℚ)-m)*(121/250)+m*(17/25)+(1/2)*((b : ℚ)-K)*(233/1000)

def CountBudget (b k K m : ℕ) : Prop :=
  K+m≤k ∧ m≤K ∧ (K=k ∨ 0<m) ∧
  (9/5)*DiskCovering.N27.Lower.Residual.PhaseSupportGap.piLower<firstPrice b K m ∧
  (3/2)*DiskCovering.N27.Lower.Residual.PhaseSupportGap.piLower<secondPrice b K m

instance (b k K m : ℕ) : Decidable (CountBudget b k K m) := by
  unfold CountBudget
  infer_instance

def countCheck : Bool := decide (∀ b : Fin 18, ∀ k K m : Fin 11,
  (b.val,k.val)∈parents → CountBudget b.val k.val K.val m.val →
    (K.val,m.val)∈allowedCounts b.val k.val)

theorem countCheck_true : countCheck=true := by native_decide

def maximumCheck : Bool := decide (∀ b : Fin 18, ∀ k K m : Fin 11,
  (b.val,k.val)∈parents → (K.val,m.val)∈allowedCounts b.val k.val →
    k.val≤K.val+m.val+1)

theorem maximumCheck_true : maximumCheck=true := by native_decide

theorem counts_of_budget {b k K m : ℕ} (hp : (b,k)∈parents)
    (h : CountBudget b k K m) : (K,m)∈allowedCounts b k := by
  have hb : b<18 := by
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with hp|hp|hp|hp <;> omega
  have hk : k<11 := by
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with hp|hp|hp|hp <;> omega
  have hK : K<11 := by have := h.1; omega
  have hm : m<11 := by have := h.1; omega
  exact (of_decide_eq_true countCheck_true) ⟨b,hb⟩ ⟨k,hk⟩ ⟨K,hK⟩ ⟨m,hm⟩ hp h

theorem shell_le_counts_add_one {b k K m : ℕ} (hp : (b,k)∈parents)
    (hcounts : (K,m)∈allowedCounts b k) : k≤K+m+1 := by
  have hb : b<18 := by
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with hp|hp|hp|hp <;> omega
  have hk : k<11 := by
    simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with hp|hp|hp|hp <;> omega
  have hKm : K<11 ∧ m<11 := by
    simp only [allowedCounts] at hcounts
    split_ifs at hcounts <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq] at hcounts <;> omega
  exact (of_decide_eq_true maximumCheck_true)
    ⟨b,hb⟩ ⟨k,hk⟩ ⟨K,hKm.1⟩ ⟨m,hKm.2⟩ hp hcounts

/-- The excess of one selected repeated physical fiber is paid in addition
 to the one-unit excess already charged to every repeated fiber. -/
theorem multiplicity_plus_counts {b k : ℕ} (u : Fin k → Fin b) (o : Fin b)
    (ho : o∈repeated u) :
    (used u).card+(repeated u).card+multiplicity u o≤k+2 := by
  classical
  have hou : o∈used u := (Finset.mem_filter.mp ho).1
  have hmo : 2≤multiplicity u o := (Finset.mem_filter.mp ho).2
  have hlocal (p : Fin b) (hp : p∈used u) :
      1+(if 2≤multiplicity u p then 1 else 0)+
        (if p=o then multiplicity u o-2 else 0)≤multiplicity u p := by
    have hpos := multiplicity_pos u hp
    by_cases he : p=o
    · subst p
      simp only [ite_eq_left hmo,ite_true]
      omega
    · simp only [ite_eq_right he,add_zero]
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum hlocal
  rw [multiplicity_sum u] at hsum
  have hrep : (∑ p∈used u,if 2≤multiplicity u p then 1 else 0)=(repeated u).card := by
    simp [repeated]
  have hselected : (∑ p∈used u,if p=o then multiplicity u o-2 else 0)=
      multiplicity u o-2 := by simp [hou]
  have hleft : (∑ p∈used u, (1+(if 2≤multiplicity u p then 1 else 0)+
      (if p=o then multiplicity u o-2 else 0)))=
      (used u).card+(repeated u).card+(multiplicity u o-2) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hrep,hselected]
    simp
  rw [hleft] at hsum
  omega

theorem multiplicity_le_three {b k : ℕ} (u : Fin k → Fin b)
    (h : k≤(used u).card+(repeated u).card+1) (o : Fin b) :
    multiplicity u o≤3 := by
  by_cases hrep : o∈repeated u
  · have hp := multiplicity_plus_counts u o hrep
    omega
  · by_cases hu : o∈used u
    · have hm : ¬2≤multiplicity u o := by
        intro hm
        exact hrep (Finset.mem_filter.mpr ⟨hu,hm⟩)
      omega
    · rw [multiplicity_zero_of_not_used u hu]
      omega

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) {b k : ℕ}

theorem actual_count_budget (hB : C.owners.card=b) (hk : C.interfaceShell.card=k) :
    CountBudget b k (used (Classification.BoundaryLabels.support C hB hk)).card
      (repeated (Classification.BoundaryLabels.support C hB hk)).card := by
  let u := Classification.BoundaryLabels.support C hB hk
  refine ⟨used_add_repeated_le u,repeated_le_used u,?_,?_,?_⟩
  · by_cases he : (used u).card=k
    · exact Or.inl he
    · right
      have hbudget := used_add_repeated_le u
      exact repeated_pos_of_used_lt u (by omega)
  · have hp := Classification.BoundaryLabels.paid_bound C hB hk
    have hpi := DiskCovering.N27.Lower.Residual.PhaseSupportGap.pi_lower
    refine Rat.cast_lt (K := ℝ).mp ?_
    dsimp [firstPrice]
    push_cast
    linarith
  · have hp := Classification.BoundaryLabels.second_paid_bound C hB hk
    have hpi := DiskCovering.N27.Lower.Residual.PhaseSupportGap.pi_lower
    refine Rat.cast_lt (K := ℝ).mp ?_
    dsimp [secondPrice]
    push_cast
    linarith

theorem actual_counts (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hp : (b,k)∈parents) :
    ((used (Classification.BoundaryLabels.support C hB hk)).card,
      (repeated (Classification.BoundaryLabels.support C hB hk)).card)∈allowedCounts b k :=
  counts_of_budget hp (actual_count_budget C hB hk)

theorem actual_multiplicity_le_three (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hp : (b,k)∈parents) (o : Fin b) :
    multiplicity (Classification.BoundaryLabels.support C hB hk) o≤3 :=
  multiplicity_le_three _ (shell_le_counts_add_one hp (actual_counts C hB hk hp)) o

/-- Entirely necessary conditions on the actual ordered shell slots. The
span is shortest cyclic span, so this does not select an owner orientation. -/
def RawDomain {n : ℕ} (u : Fin k → Fin (n+1)) : Prop :=
  ((used u).card,(repeated u).card)∈allowedCounts (n+1) k ∧
  (∀ o,Classification.SupportAccounting.multiplicity u o≤3) ∧
  (∀ j,Classification.ShortPaths.cyclicSpan (u j) (u (finRotate k j))≤n+1-12) ∧
  (n+1≤16 → ∀ j,Classification.ShortPaths.cyclicSpan (u j)
    (u (finRotate k (finRotate k j)))≤n+1-10) ∧
  DiskCovering.N27.Lower.Residual.PhaseSupportGap.HitsEvery (n+1-10) u

instance {n : ℕ} (u : Fin k → Fin (n+1)) : Decidable (RawDomain u) := by
  unfold RawDomain
  infer_instance

theorem actual_raw_domain {n : ℕ} (hB : C.owners.card=n+1)
    (hk : C.interfaceShell.card=k) (hp : (n+1,k)∈parents) :
    RawDomain (Classification.BoundaryLabels.support C hB hk) := by
  refine ⟨actual_counts C hB hk hp,actual_multiplicity_le_three C hB hk hp,?_,?_,?_⟩
  · intro j
    exact Classification.BoundaryLabels.support_neighbor_span C hB hk j
  · intro hn j
    exact Classification.BoundaryLabels.support_two_step_span C hB hn hk j
  · have hBcase : n+1=16 ∨ n+1=17 := by
      simp only [parents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
      rcases hp with hp|hp|hp|hp <;> omega
    rcases hBcase with he|he
    · have hn : n=15 := by omega
      subst n
      exact DiskCovering.N27.Lower.Residual.PhaseSupportGap.b16_hits_every_six C hB hk
    · have hn : n=16 := by omega
      subst n
      exact DiskCovering.N27.Lower.Residual.PhaseSupportGap.b17_hits_every_seven C hB hk

end
end DiskCovering.N27.Lower.Residual.PhaseSupportDomain
