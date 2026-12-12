module

public import DiskCovering.N27.Lower.Classification.SupportWordBounds
meta import DiskCovering.N27.Lower.Classification.SupportWordBounds

@[expose] public section


/-! Encode one actual cyclic support lift by its full increment word.
Prefix sums recover the SAME physical support owners. The explicit shell
reflection maps an edge i to t-i and a vertex i to t-i+1, so its OII faces
use the original endpoints instead of silently shifting one incidence. -/
namespace DiskCovering.N27.Lower.Classification.SupportWordEncoding
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {n m : ℕ}

def «prefix» (w : Fin n → ℕ) (length : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < length), w i

@[simp] theorem prefix_zero (w : Fin n → ℕ) : «prefix» w 0 = 0 := by simp [«prefix»]

theorem prefix_succ (w : Fin n → ℕ) (i : Fin n) :
    «prefix» w (i.val+1) = «prefix» w i.val+w i := by
  have he : Finset.univ.filter (fun j : Fin n => j.val < i.val+1) =
      insert i (Finset.univ.filter (fun j : Fin n => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro hj
      by_cases he : j = i
      · exact Or.inl he
      · right
        have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
        omega
    · rintro (rfl | hj) <;> omega
  have hn : i ∉ Finset.univ.filter (fun j : Fin n => j.val < i.val) := by simp
  simp only [«prefix»,he,Finset.sum_insert hn,Nat.add_comm]

theorem prefix_full (w : Fin n → ℕ) : «prefix» w n = ∑ i : Fin n, w i := by
  have hset : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i
    simp
  rw [«prefix»,hset]

variable [NeZero n]

theorem prefix_cons {k : ℕ} (w : Fin (k+1) → ℕ) (t : ℕ) :
    «prefix» w (t+1) = w 0+«prefix» (fun i : Fin k => w i.succ) t := by
  simp only [«prefix»,Finset.sum_filter,Fin.sum_univ_succ,Fin.val_zero,
    Fin.val_succ,Nat.zero_lt_succ,ite_true,Nat.add_lt_add_iff_right]

/-- Bind the original list-based word files to the same finite-index
prefix used for the real cyclic lift, with every zero and the final seam. -/
theorem list_prefix_ofFn {k : ℕ} (w : Fin k → ℕ) (t : ℕ) :
    ((List.ofFn w).take t).sum = «prefix» w t := by
  induction k generalizing t with
  | zero => simp [«prefix»]
  | succ k ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [List.ofFn_succ]
      simp only [List.take_succ_cons,List.sum_cons,prefix_cons]
      exact congrArg (fun value => w 0+value) (ih (fun i : Fin k => w i.succ) t)

theorem prefix_lift {s : Fin n → Fin m} (L : CyclicLift s) (j : Fin (n+1)) :
    «prefix» L.increment j.val = L.value j := by
  have aux : ∀ t, ∀ ht : t ≤ n,
      «prefix» L.increment t = L.value ⟨t,by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [prefix_zero]
      exact L.start.symm.trans (congrArg L.value (Fin.ext rfl))
    | succ t ih =>
      intro ht
      let i : Fin n := ⟨t,by omega⟩
      have hstep : «prefix» L.increment (t+1) =
          «prefix» L.increment t+L.increment i := prefix_succ L.increment i
      have hprev : «prefix» L.increment t = L.value i.castSucc := ih (by omega)
      rw [hprev] at hstep
      have hmono := L.step_monotone i
      dsimp only [SupportRunOrder.CyclicLift.increment] at hstep
      change «prefix» L.increment (t+1) = L.value i.succ
      omega
  exact aux j.val (by have := j.isLt; omega)

/-- The library's normalized support sequence, recovered from all prefix
increments. Reduction modulo B occurs only after the proven prefix sum. -/
noncomputable def wordSupport {s : Fin n → Fin m} (L : CyclicLift s) (i : Fin n) : Fin m :=
  ⟨«prefix» L.increment i.val % m,Nat.mod_lt _ (by have := (s 0).isLt; omega)⟩

theorem wordSupport_value {s : Fin n → Fin m} (L : CyclicLift s) (i : Fin n) :
    (wordSupport L i).val = orientedCoordinate s L.reverse i := by
  change «prefix» L.increment i.castSucc.val % m = _
  rw [prefix_lift L i.castSucc]
  exact L.residue i

/-- One global physical owner rotation/reflection. -/
def ownerMap {B : ℕ} (base : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  ⟨(if reverse then base.val+B-i.val else base.val+i.val)%B,
    Nat.mod_lt _ (by have := base.isLt; omega)⟩

def ownerInverse {B : ℕ} (base : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  ⟨(if reverse then DiskCovering.N27.Lower.Classification.ShellArcData.position i base else DiskCovering.N27.Lower.Classification.ShellArcData.position base i),
    by cases reverse <;> exact DiskCovering.N27.Lower.Classification.SupportRunOrder.position_lt _ _⟩

def ownerFrameCheck : Bool := decide
  (∀ B : Fin 19, ∀ base i : Fin B.val, ∀ reverse : Bool,
    ownerMap base reverse (ownerInverse base reverse i) = i ∧
      ownerInverse base reverse (ownerMap base reverse i) = i)

theorem ownerFrame_checked : ownerFrameCheck = true := by native_decide

def ownerEquiv {B : ℕ} (hB : B ≤ 18) (base : Fin B) (reverse : Bool) : Fin B ≃ Fin B where
  toFun := ownerMap base reverse
  invFun := ownerInverse base reverse
  left_inv := fun i => ((of_decide_eq_true ownerFrame_checked) ⟨B,by omega⟩ base i reverse).2
  right_inv := fun i => ((of_decide_eq_true ownerFrame_checked) ⟨B,by omega⟩ base i reverse).1

theorem prefix_recovers_support {s : Fin n → Fin m} (hm : m ≤ 18)
    (L : CyclicLift s) (i : Fin n) :
    ownerEquiv hm (s 0) L.reverse (wordSupport L i) = s i := by
  have he : wordSupport L i = ownerInverse (s 0) L.reverse (s i) := by
    apply Fin.ext
    rw [wordSupport_value]
    rfl
  rw [he]
  exact (ownerEquiv hm (s 0) L.reverse).apply_symm_apply (s i)

theorem wordSupport_counts {s : Fin n → Fin m} (hm : m ≤ 18) (L : CyclicLift s) :
    (DiskCovering.N27.Lower.Classification.SupportAccounting.used (wordSupport L)).card = (DiskCovering.N27.Lower.Classification.SupportAccounting.used s).card ∧
      (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated (wordSupport L)).card = (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated s).card := by
  have h := DiskCovering.N27.Lower.Classification.SupportPatternBounds.counts_equiv (wordSupport L) (ownerEquiv hm (s 0) L.reverse)
  have he : (fun i => ownerEquiv hm (s 0) L.reverse (wordSupport L i)) = s :=
    funext (prefix_recovers_support hm L)
  rw [he] at h
  exact ⟨h.1.symm,h.2.symm⟩

/-- Bounded compositions keep every raw support word, including zeros.
This generator has no inherited-source or frontier pruning. -/
def compositions (cap : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | count+1, total =>
      (List.range (cap+1)).flatMap (fun a =>
        if a ≤ total then (compositions cap count (total-a)).map (a :: ·) else [])

theorem compositions_complete (cap : ℕ) (w : List ℕ)
    (hcap : ∀ a ∈ w, a ≤ cap) :
    w ∈ compositions cap w.length w.sum := by
  revert hcap
  induction w with
  | nil => intro hcap; simp [compositions]
  | cons a w ih =>
    intro hcap
    have ha : a ≤ cap := hcap a (by simp)
    have hw : ∀ b ∈ w, b ≤ cap := fun b hb => hcap b (by simp [hb])
    have htail := ih hw
    simp only [List.length_cons,List.sum_cons,compositions]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (by omega : a ≤ a+w.sum)]
    apply List.mem_map.mpr
    refine ⟨w,?_,rfl⟩
    simpa only [Nat.add_sub_cancel_left] using htail

theorem increment_word_mem_compositions {s : Fin n → Fin m}
    (L : CyclicLift s) (cap : ℕ) (hcap : ∀ i, L.increment i ≤ cap) :
    List.ofFn L.increment ∈ compositions cap n m := by
  have hmem := compositions_complete cap (List.ofFn L.increment) (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hcap i)
  simpa only [List.length_ofFn,List.sum_ofFn,L.increment_sum] using hmem

/-- The shell EDGE map. For reflection it is t-i. -/
def shellEdge {k : ℕ} (shift : Fin k) (reverse : Bool) (i : Fin k) : Fin k :=
  ownerMap shift reverse i

/-- The shell VERTEX map. The +1 in the reflected case is essential. -/
def shellVertex {k : ℕ} (shift : Fin k) (reverse : Bool) (i : Fin k) : Fin k :=
  if reverse then finRotate k (shellEdge shift reverse i) else shellEdge shift reverse i

def shellFrameCheck : Bool := decide
  (∀ k : Fin 13, 3 ≤ k.val → ∀ shift i : Fin k.val, ∀ reverse : Bool,
    (if reverse then
      shellVertex shift reverse i = finRotate k.val (shellEdge shift reverse i) ∧
        shellVertex shift reverse (finRotate k.val i) = shellEdge shift reverse i
    else shellVertex shift reverse i = shellEdge shift reverse i ∧
      shellVertex shift reverse (finRotate k.val i) = finRotate k.val (shellEdge shift reverse i)))

theorem shellFrame_checked : shellFrameCheck = true := by native_decide

def shellNextCheck : Bool := decide
  (∀ k : Fin 13, ∀ i : Fin k.val, (finRotate k.val i).val = (i.val+1)%k.val)

theorem shellNext_checked : shellNextCheck = true := by decide +kernel

theorem shellNext_val {k : ℕ} (hk : k ≤ 12) (i : Fin k) :
    (finRotate k i).val = (i.val+1)%k :=
  (of_decide_eq_true shellNext_checked) ⟨k,by omega⟩ i

theorem shellFrame_endpoints {k : ℕ} (hk : k ≤ 12) (hk3 : 3 ≤ k)
    (shift i : Fin k) (reverse : Bool) :
    (shellVertex shift reverse i = shellEdge shift reverse i ∧
      shellVertex shift reverse (finRotate k i) = finRotate k (shellEdge shift reverse i)) ∨
    (shellVertex shift reverse i = finRotate k (shellEdge shift reverse i) ∧
      shellVertex shift reverse (finRotate k i) = shellEdge shift reverse i) := by
  have h := (of_decide_eq_true shellFrame_checked) ⟨k,by omega⟩ hk3 shift i reverse
  cases reverse
  · exact Or.inl h
  · exact Or.inr h

theorem shellEdge_injective {k : ℕ} (hk : k ≤ 12) (shift : Fin k) (reverse : Bool) :
    Function.Injective (shellEdge shift reverse) :=
  (ownerEquiv (by omega : k ≤ 18) shift reverse).injective

theorem shellVertex_injective {k : ℕ} (hk : k ≤ 12) (shift : Fin k) (reverse : Bool) :
    Function.Injective (shellVertex shift reverse) := by
  cases reverse
  · exact shellEdge_injective hk shift false
  · exact (finRotate k).injective.comp (shellEdge_injective hk shift true)

section Actual

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

/-- Before canonicalization, the full raw word already recovers every
original OII face on one physical center map and one original witness. -/
theorem actual_raw_oii (L : ActualSupportLift C D) (i : Fin D.size) :
    (D.outsideFace i).val =
      {D.vertex i,D.vertex (finRotate D.size i),
        C.ownerCycle.owner
          (ownerEquiv (by rw [C.ownerCycle_count]; exact C.owners_range.2)
            (C.supportCycleIndex D 0) L.reverse (wordSupport L i))} := by
  rw [prefix_recovers_support,D.outside_vertices,C.supportCycleIndex_label]

/-- This is the exact incidence contract for any canonical source row.
Its support binding is a finite equality on one global owner frame;
the face witness remains the original outsideFace at the mapped edge. -/
theorem framed_oii (shift : Fin D.size) (reverse : Bool)
    (ownerFrame : Fin C.ownerCycle.count ≃ Fin C.ownerCycle.count)
    (sourceSupport : Fin D.size → Fin C.ownerCycle.count)
    (hbind : ∀ i, ownerFrame (sourceSupport i) =
      C.supportCycleIndex D (shellEdge shift reverse i))
    (i : Fin D.size) :
    (D.outsideFace (shellEdge shift reverse i)).val =
      {D.vertex (shellVertex shift reverse i),
        D.vertex (shellVertex shift reverse (finRotate D.size i)),
        C.ownerCycle.owner (ownerFrame (sourceSupport i))} := by
  rw [hbind,C.supportCycleIndex_label,D.outside_vertices]
  rcases shellFrame_endpoints (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C D)
      D.size_ge_three shift i reverse with h | h
  · rw [h.1,h.2]
  · rw [h.1,h.2]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem actual_word_in_complete_compositions
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hdeep : deepSites C.centers ⊆ C.block) :
    ∃ L : ActualSupportLift C D,
      List.ofFn L.increment ∈ compositions (C.ownerCycle.count-12) D.size C.ownerCycle.count ∧
      (∀ i, ownerEquiv (by rw [C.ownerCycle_count]; exact C.owners_range.2)
        (C.supportCycleIndex D 0) L.reverse (wordSupport L i) = C.supportCycleIndex D i) ∧
      (∀ i, L.increment i+L.increment (finRotate D.size i) ≤ C.ownerCycle.count-10) ∧
      DiskCovering.N27.Lower.Classification.SupportPatternBounds.Allowed C.owners.card D.size
        (DiskCovering.N27.Lower.Classification.SupportAccounting.used (C.supportCycleIndex D)).card
        (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated (C.supportCycleIndex D)).card := by
  obtain ⟨L,_,hcap,hpair,hpattern⟩ := DiskCovering.N27.Lower.Classification.SupportWordBounds.actual_word_constraints C D hp hdeep
  exact ⟨L,increment_word_mem_compositions L _ hcap,
    prefix_recovers_support (by rw [C.ownerCycle_count]; exact C.owners_range.2) L,hpair,hpattern⟩

end Actual







end
end DiskCovering.N27.Lower.Classification.SupportWordEncoding

