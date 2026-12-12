module

public import DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WordCells
open Geometry.Basic (length)
open DiskCovering.N28.Lower.B16.LowDegree.SupportHistogram
def supported (w : List Nat) := decide ((16,w.length,singles w,multiples w)∈Classification.SupportPrice.originalRows)
/-- Accumulate the exact endpoint frequencies in one pass. -/
def counts (w : List Nat) : Vector Nat 16 :=
  (List.finRange w.length).foldl (fun acc i =>
    let a := endpoint w i
    acc.set a.val (acc[a.val] + 1) a.isLt) (Vector.replicate 16 0)

theorem counts_get (w : List Nat) (a : Fin 16) : (counts w).get a = frequency w a := by
  let step (acc : Vector Nat 16) (i : Fin w.length) :=
    acc.set (endpoint w i).val (acc[(endpoint w i).val] + 1) (endpoint w i).isLt
  have aux (xs : List (Fin w.length)) (acc : Vector Nat 16) :
      (xs.foldl step acc)[a.val] =
        acc[a.val] + xs.countP (fun i => decide (endpoint w i = a)) := by
    induction xs generalizing acc with
    | nil => simp
    | cons i rest ih =>
      rw [List.foldl_cons, ih]
      by_cases h : endpoint w i = a
      · simp [step, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      · have hv : (endpoint w i).val ≠ a.val := fun eq => h (Fin.ext eq)
        simp [step, h, hv]
  let l := (List.finRange w.length).filter (fun i => decide (endpoint w i = a))
  have hlo : l.toFinset = Finset.univ.filter (fun i => endpoint w i = a) := by
    ext i
    simp [l]
  change ((List.finRange w.length).foldl step (Vector.replicate 16 0))[a.val] =
    (Finset.univ.filter (fun i => endpoint w i = a)).card
  rw [aux, Vector.getElem_replicate, Nat.zero_add, List.countP_eq_length_filter,
    ← hlo, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]

def supportedFast (w : List Nat) : Bool :=
  let counts := counts w
  let single := (Finset.univ.filter (fun a : Fin 16 => counts.get a = 1)).card
  let multiple := (Finset.univ.filter (fun a : Fin 16 => 2 ≤ counts.get a)).card
  decide ((16,w.length,single,multiple)∈Classification.SupportPrice.originalRows)

@[csimp] theorem supported_eq_fast : supported = supportedFast := by
  funext w
  simp only [supported, supportedFast, counts_get, singles, multiples]
  exact decide_eq_decide.mpr Iff.rfl

end DiskCovering.N28.Lower.B16.LowDegree.WordCells

namespace DiskCovering.N28.Lower.B16.LowDegree.RingResidual
open Geometry.Basic (length)
open Classification.AnnularCensus DiskCovering.N28.Lower.Energy.Area.BandWords
/- The words with an unpriced mark are checked below against all supported
raw words, including the analytically recovered ten-shell mark. -/
def bank (k : Nat) (keys : List Nat) : List (List Nat) :=
  let raw:=keys.filterMap fun key => Id.run do
    let suffix := if key/256%256=101 then 2 else 3
    let stem := key/256^suffix
    if key/256^(suffix-1)%256=101 && stem/256^k=ascii "ring:" then
      return some (List.ofFn fun j : Fin k=>stem/256^(k-1-j.val)%256-48)
    return none
  (raw.mergeSort (fun a b=>decide (pack4 a≤pack4 b))).eraseReps

def banks (k : Nat) :=
  if k=9 then bank 9 DiskCovering.N28.Lower.B16.LowDegree.Marked9.keyGroups.flatten
  else if k=10 then bank 10 DiskCovering.N28.Lower.B16.LowDegree.Marked10.keyGroups.flatten
  else bank 11 DiskCovering.N28.Lower.B16.LowDegree.Marked11.keyGroups.flatten

def acceptedWord (k : Nat) : List Nat → Bool :=
  let u := DiskCovering.N28.Lower.B16.LowDegree.RingDomain.weak k
  let ix := lookupIndex pack4 u
  let v := banks k
  let jx := lookupIndex pack4 v
  fun w => present (keys:=u) pack4 ix w || present (keys:=v) pack4 jx w

def cell (k a : Nat) : Bool :=
  let accept := acceptedWord k
  (words digits (k-1) (16-a)).all fun t =>
    let w:=a::t
    let m:=selectMove w
    (decide (m.turn<k) && accept (m.word w)) || !WordCells.supported w

/-- Reject unsupported histograms before performing the dihedral lookup. -/
def cellFast (k a : Nat) : Bool :=
  let u := DiskCovering.N28.Lower.B16.LowDegree.RingDomain.weak k
  let ix := lookupIndex pack4 u
  let v := banks k
  let jx := lookupIndex pack4 v
  (words digits (k-1) (16-a)).all fun t =>
    let w := a::t
    !WordCells.supported w ||
      let m := selectMove w
      let w' := m.word w
      decide (m.turn<k) && (present (keys:=u) pack4 ix w' || present (keys:=v) pack4 jx w')

@[csimp] theorem cell_eq_fast : cell = cellFast := by
  funext k a
  simp only [cell, cellFast, acceptedWord, Bool.or_comm]

private theorem c9_0 : cell 9 0=true := by native_decide
private theorem c9_1 : cell 9 1=true := by native_decide
private theorem c9_2 : cell 9 2=true := by native_decide
private theorem c9_3 : cell 9 3=true := by native_decide
private theorem c10_0 : cell 10 0=true := by native_decide
private theorem c10_1 : cell 10 1=true := by native_decide
private theorem c10_2 : cell 10 2=true := by native_decide
private theorem c10_3 : cell 10 3=true := by native_decide
private theorem c11_0 : cell 11 0=true := by native_decide
private theorem c11_1 : cell 11 1=true := by native_decide
private theorem c11_2 : cell 11 2=true := by native_decide
private theorem c11_3 : cell 11 3=true := by native_decide
attribute [local irreducible] cell

private theorem cells {k : Nat} (size : k=9 ∨ k=10 ∨ k=11) : ∀ a∈digits,cell k a=true := by
  intro a ha
  simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases size with h | h | h
  · have ck : ∀ a∈digits, cell 9 a = true := by
      intro a ha
      simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with e | e | e | e
      · exact e.symm ▸ c9_0
      · exact e.symm ▸ c9_1
      · exact e.symm ▸ c9_2
      · exact e.symm ▸ c9_3
    exact h.symm ▸ ck a (by simpa only [digits,List.mem_cons,List.not_mem_nil,or_false] using ha)
  · have ck : ∀ a∈digits, cell 10 a = true := by
      intro a ha
      simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with e | e | e | e
      · exact e.symm ▸ c10_0
      · exact e.symm ▸ c10_1
      · exact e.symm ▸ c10_2
      · exact e.symm ▸ c10_3
    exact h.symm ▸ ck a (by simpa only [digits,List.mem_cons,List.not_mem_nil,or_false] using ha)
  · have ck : ∀ a∈digits, cell 11 a = true := by
      intro a ha
      simp only [digits,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with e | e | e | e
      · exact e.symm ▸ c11_0
      · exact e.symm ▸ c11_1
      · exact e.symm ▸ c11_2
      · exact e.symm ▸ c11_3
    exact h.symm ▸ ck a (by simpa only [digits,List.mem_cons,List.not_mem_nil,or_false] using ha)
theorem lookup {k : Nat} (w : List Nat) (hk : k=9 ∨ k=10 ∨ k=11)
    (len : w.length=k) (sum : w.sum=16) (dom : ∀ x∈w,x≤3) (ok : DiskCovering.N28.Lower.B16.LowDegree.WordCells.supported w=true) :
    ∃ m : Move,m.turn<w.length ∧
      ((m.word w∈DiskCovering.N28.Lower.B16.LowDegree.WeakNine.sourceWords ∨ m.word w∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked10.keyGroups.flatten ∨ m.word w∈DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.keyGroups.flatten) ∨
       m.word w∈banks k) := by
  cases w with
  | nil => simp only [List.length_nil] at len; omega
  | cons a t =>
    have digitIn {x : Nat} (h : x≤3) : x∈digits := by simp [digits]; omega
    have v:=digitIn (dom a List.mem_cons_self)
    have entries:=complete digits t (fun x hx=>digitIn (dom x (List.mem_cons_of_mem _ hx)))
    have count : t.length=k-1 := by simp only [List.length_cons] at len; omega
    have budget : t.sum=16-a := by simp only [List.sum_cons] at sum; omega
    rw [count,budget] at entries
    have hc := cells hk a v
    unfold cell at hc
    have route := List.all_eq_true.mp hc t entries
    simp only [ok,Bool.not_true,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at route
    let m:=selectMove (a::t)
    refine ⟨m,len.symm ▸ route.1,?_⟩
    rcases Bool.or_eq_true_iff.mp route.2 with paid|rest
    · have hit:=present_mem (keys:=DiskCovering.N28.Lower.B16.LowDegree.RingDomain.weak k) pack4 (lookupIndex pack4 _) paid
      rcases hk with rfl|rfl|rfl
      · exact Or.inl (Or.inl hit)
      · exact Or.inl (Or.inr (Or.inl hit))
      · exact Or.inl (Or.inr (Or.inr hit))
    · exact Or.inr (present_mem (keys:=banks k) pack4 (lookupIndex pack4 _) rest)

end DiskCovering.N28.Lower.B16.LowDegree.RingResidual
