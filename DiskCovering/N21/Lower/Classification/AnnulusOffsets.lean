module

public import DiskCovering.N21.Lower.Classification.AnnulusPathBoundary

@[expose] public section

/-! Cumulative original-owner positions along a real finite fan path.
The annotation retains each original label together with its cumulative
integer offset.  All properties are proved by finite list induction. -/

namespace DiskCovering.N21.Lower.Classification.AnnulusOffsets

open scoped BigOperators
noncomputable section

variable {α : Type*}

def total (w : α×α→ℕ) : List α→ℕ
  | [] => 0
  | [_] => 0
  | a::b::xs => w (a,b)+total w (b::xs)

def annotate (w : α×α→ℕ) (start : ℕ) : List α→List (α×ℕ)
  | [] => []
  | [a] => [(a,start)]
  | a::b::xs => (a,start)::annotate w (start+w (a,b)) (b::xs)

def offsets (w : α×α→ℕ) (start : ℕ) (xs : List α) : List ℕ :=
  (annotate w start xs).map Prod.snd

theorem annotate_head (w : α×α→ℕ) (start : ℕ) (a : α) (xs : List α) :
    (annotate w start (a::xs)).head?=some (a,start) := by
  cases xs <;> rfl

theorem annotate_fst (w : α×α→ℕ) (start : ℕ) (xs : List α) :
    (annotate w start xs).map Prod.fst=xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      change a::(annotate w (start+w (a,b)) (b::xs)).map Prod.fst=a::b::xs
      rw [ih]

theorem annotate_nonempty (w : α×α→ℕ) (start : ℕ) {xs : List α} (hne : xs≠[]) :
    annotate w start xs≠[] := by
  intro he
  have hh := annotate_fst w start xs
  rw [he] at hh
  exact hne hh.symm

theorem offsets_first (w : α×α→ℕ) (start : ℕ) {xs : List α} (hne : xs≠[]) :
    (offsets w start xs).head?=some start := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    rw [offsets,List.head?_map,annotate_head]
    rfl

theorem offsets_nonempty (w : α×α→ℕ) (start : ℕ) {xs : List α} (hne : xs≠[]) :
    offsets w start xs≠[] := by
  intro he
  have hh := offsets_first w start hne
  rw [he] at hh
  simp at hh

theorem offsets_last (w : α×α→ℕ) (start : ℕ) {xs : List α} (hne : xs≠[]) :
    (offsets w start xs).getLast?=some (start+total w xs) := by
  induction xs generalizing start with
  | nil => exact False.elim (hne rfl)
  | cons a xs ih =>
    cases xs with
    | nil => simp [offsets,annotate,total]
    | cons b xs =>
      have ht : offsets w (start+w (a,b)) (b::xs)≠[] :=
        offsets_nonempty w _ (by simp)
      have hlast : (start::offsets w (start+w (a,b)) (b::xs)).getLast?=
          (offsets w (start+w (a,b)) (b::xs)).getLast? := by
        cases he : offsets w (start+w (a,b)) (b::xs) with
        | nil => exact False.elim (ht he)
        | cons q qs => rfl
      change (start::offsets w (start+w (a,b)) (b::xs)).getLast?=_
      rw [hlast,ih (start+w (a,b)) (by simp)]
      simp only [total,Nat.add_assoc]

theorem annotate_bounds (w : α×α→ℕ) (start : ℕ) (xs : List α) :
    ∀ p∈annotate w start xs,start≤p.2 ∧ p.2≤start+total w xs := by
  induction xs generalizing start with
  | nil => simp [annotate]
  | cons a xs ih =>
    cases xs with
    | nil =>
      intro p hp
      have he : p=(a,start) := by simpa [annotate] using hp
      subst p
      simp [total]
    | cons b xs =>
      intro p hp
      change p∈(a,start)::annotate w (start+w (a,b)) (b::xs) at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [total]
      · have hh := ih (start+w (a,b)) p hp
        simp only [total]
        omega

theorem annotate_pairwise (w : α×α→ℕ) (start : ℕ) (xs : List α)
    (hpos : ∀ a b,(a,b)∈xs.zip xs.tail→0<w (a,b)) :
    (annotate w start xs).Pairwise (fun p q=>p.2<q.2) := by
  induction xs generalizing start with
  | nil => simp [annotate]
  | cons a xs ih =>
    cases xs with
    | nil => simp [annotate]
    | cons b xs =>
      have hab : 0<w (a,b) := hpos a b (by simp)
      have htail : ∀ c d,(c,d)∈(b::xs).zip (b::xs).tail→0<w (c,d) := by
        intro c d hcd
        exact hpos c d (by simpa using Or.inr hcd)
      change ((a,start)::annotate w (start+w (a,b)) (b::xs)).Pairwise _
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (start+w (a,b)) htail⟩
      intro q hq
      have hh := (annotate_bounds w (start+w (a,b)) (b::xs) q hq).1
      omega

theorem offsets_increasing (w : α×α→ℕ) (start : ℕ) (xs : List α)
    (hpos : ∀ a b,(a,b)∈xs.zip xs.tail→0<w (a,b)) :
    (offsets w start xs).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  exact annotate_pairwise w start xs hpos

theorem zip_map {β : Type*} (f : α→β) (xs : List α) :
    (xs.map f).zip (xs.map f).tail=
      (xs.zip xs.tail).map (fun p=>(f p.1,f p.2)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simpa using congrArg (List.cons (f a,f b)) ih

theorem annotate_pair_original (w : α×α→ℕ) (start : ℕ) (xs : List α)
    {p q : α×ℕ}
    (hpq : (p,q)∈(annotate w start xs).zip (annotate w start xs).tail) :
    (p.1,q.1)∈xs.zip xs.tail := by
  have hh : (p.1,q.1)∈((annotate w start xs).map Prod.fst).zip
      ((annotate w start xs).map Prod.fst).tail := by
    rw [zip_map]
    exact List.mem_map.mpr ⟨(p,q),hpq,rfl⟩
  simpa only [annotate_fst] using hh

theorem annotate_pair_step (w : α×α→ℕ) (start : ℕ) (xs : List α)
    {p q : α×ℕ}
    (hpq : (p,q)∈(annotate w start xs).zip (annotate w start xs).tail) :
    q.2=p.2+w (p.1,q.1) := by
  induction xs generalizing start with
  | nil => simp [annotate] at hpq
  | cons a xs ih =>
    cases xs with
    | nil => simp [annotate] at hpq
    | cons b xs =>
      have ht := annotate_head w (start+w (a,b)) b xs
      cases he : annotate w (start+w (a,b)) (b::xs) with
      | nil => rw [he] at ht; simp at ht
      | cons c cs =>
        have hc : c=(b,start+w (a,b)) := by simpa only [he,List.head?_cons,Option.some.injEq] using ht
        subst c
        change (p,q)∈((a,start)::annotate w (start+w (a,b)) (b::xs)).zip
          (((a,start)::annotate w (start+w (a,b)) (b::xs)).tail) at hpq
        rw [he] at hpq
        simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons] at hpq
        rcases hpq with heq | htail
        · have hp : p=(a,start) := congrArg Prod.fst heq
          have hq : q=(b,start+w (a,b)) := congrArg Prod.snd heq
          simp only [hp,hq]
        · apply ih (start+w (a,b))
          simpa only [he,List.tail_cons] using htail

theorem total_eq_sum [DecidableEq α] (w : α×α→ℕ) (xs : List α) (hnd : xs.Nodup) :
    total w xs=∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,w e := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    cases xs with
    | nil => simp [total]
    | cons b xs =>
      have ha : a∉b::xs := (List.nodup_cons.mp hnd).1
      have ht : (b::xs).Nodup := (List.nodup_cons.mp hnd).2
      have hnot : (a,b)∉DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (b::xs) := by
        intro h
        exact ha (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem h).1
      rw [total,DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges_cons_cons,Finset.sum_insert hnot,ih ht]

/-- A cumulative offset reconstructs its original label under any single
frame whose successor rule agrees with each actual weighted edge. -/
theorem annotate_realizes (w : α×α→ℕ) (F : ℕ→α) (start : ℕ) (xs : List α)
    (hfirst : xs.head?=some (F start))
    (hstep : ∀ a b t,(a,b)∈xs.zip xs.tail→a=F t→b=F (t+w (a,b))) :
    ∀ p∈annotate w start xs,p.1=F p.2 := by
  induction xs generalizing start with
  | nil => simp at hfirst
  | cons a xs ih =>
    have ha : a=F start := by simpa using hfirst
    cases xs with
    | nil =>
      intro p hp
      have hp' : p=(a,start) := by simpa [annotate] using hp
      simpa only [hp'] using ha
    | cons b xs =>
      have hb : b=F (start+w (a,b)) := hstep a b start (by simp) ha
      have htail : ∀ c d t,(c,d)∈(b::xs).zip (b::xs).tail→
          c=F t→d=F (t+w (c,d)) := by
        intro c d t hcd hc
        exact hstep c d t (by simpa using Or.inr hcd) hc
      intro p hp
      change p∈(a,start)::annotate w (start+w (a,b)) (b::xs) at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ha
      · exact ih (start+w (a,b)) (by simpa using hb) htail p hp

theorem map_eq_of_pointwise {β : Type*} (xs : List α) (f g : α→β)
    (h : ∀ a∈xs,f a=g a) : xs.map f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons]
    rw [h a (by simp),ih (fun b hb=>h b (by simp [hb]))]

theorem original_eq_offsets_map (w : α×α→ℕ) (F : ℕ→α)
    (start : ℕ) (xs : List α) (hfirst : xs.head?=some (F start))
    (hstep : ∀ a b t,(a,b)∈xs.zip xs.tail→a=F t→b=F (t+w (a,b))) :
    xs=(offsets w start xs).map F := by
  calc
    xs=(annotate w start xs).map Prod.fst := (annotate_fst w start xs).symm
    _=(annotate w start xs).map (fun p=>F p.2) :=
      map_eq_of_pointwise _ _ _ (annotate_realizes w F start xs hfirst hstep)
    _=(offsets w start xs).map F := by simp only [offsets,List.map_map,Function.comp_def]

end
end DiskCovering.N21.Lower.Classification.AnnulusOffsets
