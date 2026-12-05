module

public import DiskCovering.N27.Lower.B14.Area14.AnnularWords
public import DiskCovering.N27.Lower.B14.Area14.FrameSlots

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

def wordCode (w : List Nat) : Nat := w.foldl (fun n d => 3*n+d) 0

def chooseCut (w : List Nat) : Cut :=
  let cuts := (List.range w.length).flatMap fun i => [Cut.mk i false,Cut.mk i true]
  (cuts.foldl (fun (state : Nat × Cut) c =>
    let score := wordCode (c.apply w)
    if score < state.1 then (score,c) else state) (wordCode w,⟨0,false⟩)).2

def wordArray : Array (List Nat) := wordBank.val.toArray

def wordScores : Array Nat := wordArray.map (fun w => 1000000*w.length + wordCode w)

def search : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel+1, lo, hi, value =>
    if lo ≥ hi then lo else
    let mid := (lo+hi)/2
    if wordScores[mid]?.getD 0 < value then search fuel (mid+1) hi value
    else search fuel lo mid value

def recognized (w : List Nat) : Bool :=
  let c := chooseCut w
  let v := c.apply w
  let i := search 16 0 wordScores.size (1000000*v.length+wordCode v)
  decide (c.offset < w.length ∧ wordArray[i]? = some v) && decide (c.Slots w)

theorem recognized_sound (w : List Nat) (h : recognized w = true) :
    (chooseCut w).offset < w.length ∧ (chooseCut w).apply w ∈ wordBank.val ∧
      (chooseCut w).Binds w := by
  unfold recognized at h
  obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp h
  have h' := of_decide_eq_true hc
  have mem := Array.mem_of_getElem? h'.2
  exact ⟨h'.1,by simpa [wordArray] using mem,slots_bind _ _ (of_decide_eq_true hb)⟩

/-- Construct total-constrained ternary suffixes without using a function
powerset or materializing words outside the permitted sum. -/
def suffixes : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | n+1, total => ([0,1,2] : List Nat).flatMap fun d =>
      if d ≤ total ∧ total-d ≤ 2*n then (suffixes n (total-d)).map (d :: ·) else []

theorem sum_le_twice_length (w : List Nat) (h : ∀ d ∈ w, d ≤ 2) :
    w.sum ≤ 2*w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (by simp)
    have hw := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simp only [List.sum_cons,List.length_cons]
    omega

theorem suffixes_complete (w : List Nat) (h : ∀ d ∈ w, d ≤ 2) :
    w ∈ suffixes w.length w.sum := by
  induction w with
  | nil => simp [suffixes]
  | cons a w ih =>
    have ha := h a (by simp)
    have hw : ∀ d ∈ w, d ≤ 2 := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hav : a ∈ ([0,1,2] : List Nat) := by interval_cases a <;> simp
    have hs := sum_le_twice_length w hw
    simp only [List.length_cons,List.sum_cons,suffixes]
    apply List.mem_flatMap.mpr
    refine ⟨a,hav,?_⟩
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨w,ih hw,rfl⟩

def «prefix» (a b c : Fin 3) : List Nat := [a.val,b.val,c.val]

def prefixCheck (n : Nat) (a b c : Fin 3) : Bool :=
  let p := «prefix» a b c
  (suffixes (n-3) (14-p.sum)).all (fun tail => recognized (p ++ tail))

theorem coverage_of_prefixes (k : Nat) (hk : 3 ≤ k)
    (checked : ∀ a b c : Fin 3, prefixCheck k a b c = true)
    (w : List Nat) (hsize : w.length = k) (htotal : w.sum = 14)
    (hdigits : ∀ d ∈ w, d ≤ 2) : recognized w = true := by
  rcases w with _|⟨a,tail⟩
  · simp at hsize; omega
  rcases tail with _|⟨b,tail⟩
  · simp at hsize; omega
  rcases tail with _|⟨c,rest⟩
  · simp at hsize; omega
  have ha := hdigits a (by simp)
  have hb := hdigits b (by simp)
  have hc := hdigits c (by simp)
  let a' : Fin 3 := ⟨a,by omega⟩
  let b' : Fin 3 := ⟨b,by omega⟩
  let c' : Fin 3 := ⟨c,by omega⟩
  have hrest := suffixes_complete rest (fun d hd => hdigits d (by simp [hd]))
  have len : rest.length = k-3 := by simp at hsize; omega
  have sum : rest.sum = 14-(«prefix» a' b' c').sum := by
    simp only [List.sum_cons] at htotal
    simp [«prefix»,a',b',c']
    omega
  rw [len,sum] at hrest
  exact List.all_eq_true.mp (checked a' b' c') _ hrest

end DiskCovering.N27.Classification.Area14
