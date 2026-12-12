module

public import DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelExpansion

@[expose] public section

/-! Prefix weights of the actual ordered mixed word. Guards have weight
zero and every actual cap contributes its original responsibility span.
These identities match the original word positions to the literal prefix
positions in the full cap/fan model.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.MixedWord DiskCovering.N20.Lower.Classification.NormalForms.CappedWord DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R} {W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)}
  {E : GuardedCycle D} {hRU : R≤radiusUpper} (N : DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.Normalization W E hRU)

def stepWeight (i : Fin W.count) : ℕ := by
  classical
  exact if OuterStep W (N.data.index i) then
    (W.capAt hRU E (N.data.index i)).removed+1 else 0

def prefixWeight (q : ℕ) : ℕ :=
  ∑ i : Fin W.count,if i.val<q then stepWeight N i else 0

@[simp] theorem prefix_zero : prefixWeight N 0=0 := by simp [prefixWeight]

theorem prefix_succ (q : ℕ) (hq : q<W.count) :
    prefixWeight N (q+1)=prefixWeight N q+stepWeight N ⟨q,hq⟩ := by
  classical
  have hterm (i : Fin W.count) :
      (if i.val<q+1 then stepWeight N i else 0)=
        (if i.val<q then stepWeight N i else 0)+
          (if i=⟨q,hq⟩ then stepWeight N i else 0) := by
    by_cases hlt : i.val<q
    · have hne : i≠⟨q,hq⟩ := by
        intro he
        have hv : i.val=q := congrArg Fin.val he
        omega
      simp [hlt,show i.val<q+1 by omega,hne]
    · by_cases he : i=⟨q,hq⟩
      · subst i
        simp
      · have hval : i.val≠q := fun h => he (Fin.ext h)
        simp [hlt,show ¬i.val<q+1 by omega,he]
  simp only [prefixWeight,hterm,Finset.sum_add_distrib]
  simp

theorem step_guard (j : Fin E.k) :
    stepWeight N (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j)=0 := by
  unfold stepWeight
  have h := N.guardPosition_not_outerStep j
  change ¬OuterStep W (N.data.index (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered
    N.data.ordered_monotone N.data.ordered_surjective j)) at h
  exact ite_eq_right h

theorem step_cap (j : Fin E.k) (t : Fin (N.capCount j)) :
    stepWeight N (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t)=
      (W.capAt hRU E (N.capPosition j t)).removed+1 := by
  unfold stepWeight
  have h := N.capPosition_outerStep j t
  change OuterStep W (N.data.index (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered
    N.data.ordered_monotone N.data.ordered_surjective j t)) at h
  exact ite_eq_left h

theorem capStart_actual_succ (j : Fin E.k) (t : Fin (N.capCount j)) :
    capStart (N.fan j) (t.val+1)=capStart (N.fan j) t.val+
      (W.capAt hRU E (N.capPosition j t)).removed+1 := by
  have h := capStart_succ (N.fan j) (Fin.cast (N.fan_length j).symm t)
  rw [N.fan_get] at h
  exact h

/-- The guard contributes zero; the next `q` positions are exactly the
first `q` original caps of this same run.  The proof is a finite successor
induction on the original positions, including the zero-cap case. -/
theorem prefix_run (j : Fin E.k) (q : ℕ) (hq : q≤N.capCount j) :
    prefixWeight N (orderedWordPrefix N.data.ordered j.val+1+q)=
      prefixWeight N (orderedWordPrefix N.data.ordered j.val)+capStart (N.fan j) q := by
  revert hq
  induction q with
  | zero =>
    intro hq
    let first := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j
    have h := prefix_succ N first.val first.isLt
    have hz : stepWeight N first=0 := step_guard N j
    change prefixWeight N (first.val+1)=prefixWeight N first.val+stepWeight N first at h
    rw [hz,Nat.add_zero] at h
    simpa only [first,DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first_val,Nat.add_zero,capStart_zero] using h
  | succ q ih =>
    intro hq
    have hq' : q<N.capCount j := by omega
    let t : Fin (N.capCount j) := ⟨q,hq'⟩
    let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t
    have hi : i.val=orderedWordPrefix N.data.ordered j.val+1+q := by
      have hv : i.val=orderedWordPrefix N.data.ordered j.val+q+1 :=
        DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_val N.data.ordered N.data.ordered_monotone
          N.data.ordered_surjective j t
      omega
    have hnext : orderedWordPrefix N.data.ordered j.val+1+(q+1)=i.val+1 := by omega
    have hcap : capStart (N.fan j) (q+1)=capStart (N.fan j) q+
        (W.capAt hRU E (N.capPosition j t)).removed+1 :=
      capStart_actual_succ N j t
    calc
      prefixWeight N (orderedWordPrefix N.data.ordered j.val+1+(q+1))=
          prefixWeight N (i.val+1) := congrArg (prefixWeight N) hnext
      _ = prefixWeight N i.val+stepWeight N i := prefix_succ N i.val i.isLt
      _ = prefixWeight N (orderedWordPrefix N.data.ordered j.val+1+q)+
          ((W.capAt hRU E (N.capPosition j t)).removed+1) := by
        rw [hi]
        exact congrArg (prefixWeight N (orderedWordPrefix N.data.ordered j.val+1+q)+·)
          (step_cap N j t)
      _ = prefixWeight N (orderedWordPrefix N.data.ordered j.val)+
          capStart (N.fan j) q+((W.capAt hRU E (N.capPosition j t)).removed+1) := by
        rw [ih (Nat.le_of_lt hq')]
      _ = prefixWeight N (orderedWordPrefix N.data.ordered j.val)+
          capStart (N.fan j) (q+1) := by rw [hcap]; omega

theorem prefix_run_end (j : Fin E.k) :
    prefixWeight N (orderedWordPrefix N.data.ordered (j.val+1))=
      prefixWeight N (orderedWordPrefix N.data.ordered j.val)+weight (N.fan j) := by
  have h := prefix_run N j (N.capCount j) le_rfl
  have hpos := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.prefix_step_lt N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j
  have he : orderedWordPrefix N.data.ordered j.val+1+N.capCount j=
      orderedWordPrefix N.data.ordered (j.val+1) := by
    dsimp only [FanAssembly.Normalization.capCount,DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.runLength]
    omega
  rw [he] at h
  have hc : capStart (N.fan j) (N.capCount j)=weight (N.fan j) := by
    simpa only [N.fan_length j] using capStart_length (N.fan j)
  simpa only [hc] using h

/-- All earlier runs contribute exactly the earlier fan weights.  The
endpoint `j=k` is included, so this also accounts for the complete word. -/
theorem prefix_run_start (j : ℕ) (hj : j≤E.k) :
    prefixWeight N (orderedWordPrefix N.data.ordered j)=rowStart N.fans j := by
  revert hj
  induction j with
  | zero =>
    intro hj
    simp only [(orderedWordPrefix_ends N.data.ordered).1,prefix_zero,rowStart_zero]
  | succ j ih =>
    intro hj
    have hj' : j<E.k := by omega
    let l : Fin E.k := ⟨j,hj'⟩
    have hprev := ih (Nat.le_of_lt hj')
    have hrun := prefix_run_end N l
    have hrow := rowStart_succ N.fans ⟨j,by rw [N.fans_length]; exact hj'⟩
    have hget : N.fans.get ⟨j,by rw [N.fans_length]; exact hj'⟩=N.fan l := by
      exact N.fans_get l
    rw [hget] at hrow
    change prefixWeight N (orderedWordPrefix N.data.ordered (j+1))=
      prefixWeight N (orderedWordPrefix N.data.ordered j)+weight (N.fan l) at hrun
    rw [hprev] at hrun
    exact hrun.trans hrow.symm

theorem prefix_guard (j : Fin E.k) :
    prefixWeight N (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j).val=rowStart N.fans j.val := by
  rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first_val]
  exact prefix_run_start N j.val j.isLt.le

theorem prefix_guard_after (j : Fin E.k) :
    prefixWeight N ((DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j).val+1)=rowStart N.fans j.val := by
  let first := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j
  have h := prefix_succ N first.val first.isLt
  have hz : stepWeight N first=0 := step_guard N j
  have hs : prefixWeight N first.val=rowStart N.fans j.val := prefix_guard N j
  simpa only [hz,hs,Nat.add_zero] using h

theorem prefix_cap (j : Fin E.k) (t : Fin (N.capCount j)) :
    prefixWeight N (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t).val=
      rowStart N.fans j.val+capStart (N.fan j) t.val := by
  have he : (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t).val=
      orderedWordPrefix N.data.ordered j.val+1+t.val := by
    have hv := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_val N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t
    omega
  rw [he,prefix_run N j t.val t.isLt.le,prefix_run_start N j.val j.isLt.le]

theorem prefix_cap_after (j : Fin E.k) (t : Fin (N.capCount j)) :
    prefixWeight N ((DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j t).val+1)=
      rowStart N.fans j.val+capStart (N.fan j) t.val+
        (W.capAt hRU E (N.capPosition j t)).removed+1 := by
  let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j t
  have h := prefix_succ N i.val i.isLt
  have hw : stepWeight N i=(W.capAt hRU E (N.capPosition j t)).removed+1 := step_cap N j t
  have hs : prefixWeight N i.val=rowStart N.fans j.val+capStart (N.fan j) t.val :=
    prefix_cap N j t
  simpa only [hw,hs,Nat.add_assoc] using h

theorem prefix_full : prefixWeight N W.count=D.cycle.count := by
  have h := prefix_run_start N E.k le_rfl
  have hs : rowStart N.fans E.k=D.cycle.count := by
    have hr := rowStart_length N.fans
    rw [N.fans_length,N.fullCycle] at hr
    exact hr
  simpa only [(orderedWordPrefix_ends N.data.ordered).2,hs] using h

end
end DiskCovering.N20.Lower.Classification.NormalForms.FanPrefix
