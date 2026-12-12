module

public import DiskCovering.N17.Lower.Classification.DisjointEarExclusion
meta import DiskCovering.N17.Lower.Classification.DisjointEarExclusion
public import DiskCovering.N17.Lower.Classification.ActualCollarInput
meta import DiskCovering.N17.Lower.Classification.ActualCollarInput

@[expose] public section

/-! The complete positive B12 collar domain before imposing any ear
count, guard-at-ear, or ordinary-unit-fan restriction.

There are 14,415 literal parameters.  A single scalar certificate
language reduces them to the original 1,145.  In particular none of the
three structural restrictions is a geometric premise of this reduction.
The original 56 F/G/Q price table supplies every numerical constant.
-/

namespace DiskCovering.N17.Lower.Classification.ExpandedDomain
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.CollarChains

def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: as => (subsets as).map (a :: ·) ++ subsets as

theorem filter_mem_subsets (xs : List ℕ) (p : ℕ → Bool) :
    xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a as ih =>
      by_cases ha : p a = true
      · simp only [List.filter_cons,ha,ite_true,subsets,List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨as.filter p,ih,rfl⟩)
      · have hf : p a = false := Bool.eq_false_iff.mpr ha
        simp only [List.filter_cons,hf,Bool.false_eq_true,ite_false,subsets,List.mem_append]
        exact Or.inr ih

def physicalDomain : List Parameter := (words 5).flatMap (fun fan =>
  if 6 ≤ fan.sum ∧ fan.sum ≤ 12 then
    ((subsets (List.range fan.sum)).filter (fun es => decide (fan.sum + es.length = 12))).map
      (fun es => ⟨fan,es⟩)
  else [])

theorem words_complete (fan : List ℕ) (hlen : fan.length = 5)
    (hb : ∀ k ∈ fan,1 ≤ k ∧ k ≤ 4) : fan ∈ words 5 := by
  have aux : ∀ xs : List ℕ,(∀ k ∈ xs,1 ≤ k ∧ k ≤ 4) → xs ∈ words xs.length := by
    intro xs
    induction xs with
    | nil => intro _; simp [words]
    | cons a as ih =>
        intro hb
        have ha := hb a (by simp)
        have haa : a ∈ [1,2,3,4] := by simp only [List.mem_cons]; omega
        have has := ih (fun k hk => hb k (List.mem_cons_of_mem _ hk))
        simp only [List.length_cons,words,List.mem_flatMap]
        exact ⟨a,haa,List.mem_map.mpr ⟨as,has,rfl⟩⟩
  simpa only [hlen] using aux fan hb

theorem physicalDomain_complete (fan : List ℕ) (ear : ℕ → Bool)
    (hlen : fan.length = 5) (hb : ∀ k ∈ fan,1 ≤ k ∧ k ≤ 4)
    (hm : 6 ≤ fan.sum ∧ fan.sum ≤ 12)
    (hsum : fan.sum + ((List.range fan.sum).filter ear).length = 12) :
    (⟨fan,(List.range fan.sum).filter ear⟩ : Parameter) ∈ physicalDomain := by
  unfold physicalDomain
  apply List.mem_flatMap.mpr
  refine ⟨fan,words_complete fan hlen hb,?_⟩
  rw [ite_eq_left hm]
  apply List.mem_map.mpr
  refine ⟨(List.range fan.sum).filter ear,?_,rfl⟩
  exact List.mem_filter.mpr ⟨filter_mem_subsets _ _,by simpa only [decide_eq_true_eq] using hsum⟩

def guards (p : Parameter) : List ℕ := (List.range 5).map (guard p)

def ordinaryUnits (p : Parameter) : List ℕ :=
  (List.range 5).filter (fun i =>
    p.fan[i]?.getD 0 == 1 && !(p.ears.contains («prefix» p i)))

def disjointEarPair (p : Parameter) : Option (ℕ × ℕ) :=
  ((earMiddle p).flatMap (fun m => (earMiddle p).map (fun n => (m,n)))).find?
    (fun mn => decide (Disjoint (earBlock mn.1).toFinset (earBlock mn.2).toFinset))

def guardlessEar (p : Parameter) : Option ℕ :=
  (earMiddle p).find? (fun m => (guards p).all (fun g => !(earBlock m).contains g))

def finish (p : Parameter) (terms : List DiskCovering.N17.Lower.Classification.WeakScalar.Term) (q : ℚ) : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  let c : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate := ⟨terms,q,0⟩
  ⟨terms,q,DiskCovering.N17.Lower.Classification.WeakScalar.capacity (ofParameter p) c⟩

def noGuard (p : Parameter) (m : ℕ) : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  finish p ((List.range 5).map (fun i => ⟨.f i (9/5),1⟩) ++
    [⟨.earArc m,9/5⟩]) (9/5)

def adjacentUnits (p : Parameter) (u : ℕ) : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  let i := (u+4)%5
  let last := (i+2)%5
  let rest := (List.range 5).filter (fun j => decide
    (j ≠ i ∧ j ≠ (i+1)%5 ∧ j ≠ last))
  finish p ([⟨.route i 3,1⟩,⟨.g i (13/5),1/2⟩,⟨.g last (13/5),1/2⟩] ++
    rest.map (fun j => ⟨.f j (4/5),1⟩)) (4/5)

def separateUnits (p : Parameter) (u v : ℕ) : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  let i := (u+4)%5
  let j := (v+4)%5
  let ends := [i,u,j,v]
  let rest := (List.range 5).filter (fun k => !(ends.contains k))
  finish p ([⟨.route i 2,1⟩,⟨.route j 2,1⟩] ++
    ends.map (fun k => ⟨.g k (13/5),1/2⟩) ++
    rest.map (fun k => ⟨.f k (4/5),1⟩)) (4/5)

def twoUnits (p : Parameter) (u v : ℕ) : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  if (u+1)%5=v then adjacentUnits p u
  else if (v+1)%5=u then adjacentUnits p v
  else separateUnits p u v

/-- Scalar alternatives after the disjoint-ear check. -/
def certificate (p : Parameter) : Option DiskCovering.N17.Lower.Classification.WeakScalar.Certificate :=
  match guardlessEar p with
  | some m => some (noGuard p m)
  | none => match ordinaryUnits p with
    | u :: v :: _ => some (twoUnits p u v)
    | _ => none

def originalParameter (p : Parameter) : Bool :=
  (([0, 1, 2] : List ℕ).flatMap earChoices).contains p.ears && localParameterCheck p

private theorem originalParameter_iff (p : Parameter) (hfan : p.fan ∈ words 5) :
    originalParameter p = true ↔ p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.domain := by
  constructor
  · intro hc
    obtain ⟨he, hlocal⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨e, he, hears⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp he)
    apply List.mem_flatMap.mpr
    refine ⟨e, he, List.mem_flatMap.mpr ⟨p.ears, hears, ?_⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨p.fan, hfan, ?_⟩
    change (if localParameterCheck p = true then some p else none) = some p
    rw [ite_eq_left hlocal]
  · intro hc
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨ears, hears, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨fan, _, hfound⟩ := List.mem_filterMap.mp hc
    change (if localParameterCheck ⟨fan, ears⟩ = true then
      some (⟨fan, ears⟩ : Parameter) else none) = some p at hfound
    split at hfound
    next hlocal =>
      cases Option.some.inj hfound
      exact Bool.and_eq_true_iff.mpr
        ⟨List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨e, he, hears⟩), hlocal⟩
    next => simp at hfound

/-- The large disjoint-ear family now uses only responsibility resources.
The other three families retain their original complete scalar certificate. -/
def outcomeCheck (p : Parameter) : Bool :=
  originalParameter p ||
    (match disjointEarPair p with
    | some (m,n) => DiskCovering.N17.Lower.Classification.DisjointEar.check (ofParameter p) m n
    | none => match certificate p with
      | some c => c.check (ofParameter p)
      | none => false)

def rowCheck (p : Parameter) : Bool :=
  directBinding p && fullFaceCheck (fullFaces p) && outcomeCheck p

def check : Bool := decide (physicalDomain.length = 14415) && physicalDomain.all rowCheck

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : check = true := by native_decide

theorem checked_binding {p : Parameter} (hp : p ∈ physicalDomain) : directBinding p = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 p hp
  simp only [rowCheck,Bool.and_eq_true] at h
  tauto

/-- An actual parameter is either in the original domain, has two
geometrically valid disjoint ears, or has one of the other scalar witnesses.
The disjoint-ear alternative does not manufacture a winding assumption. -/
theorem checked_outcome {p : Parameter} (hp : p ∈ physicalDomain) :
    p ∈ DiskCovering.N17.Lower.Classification.DirectCertificate.domain ∨
      (∃ m n : ℕ, DiskCovering.N17.Lower.Classification.DisjointEar.check (ofParameter p) m n = true) ∨
      ∃ c : DiskCovering.N17.Lower.Classification.WeakScalar.Certificate, c.check (ofParameter p) = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 p hp
  have ho : outcomeCheck p = true := by
    simp only [rowCheck, Bool.and_eq_true] at h
    tauto
  unfold outcomeCheck at ho
  rcases Bool.or_eq_true_iff.mp ho with hd | hc
  · have hfan : p.fan ∈ words 5 := by
      obtain ⟨fan, hfan, h⟩ := List.mem_flatMap.mp hp
      split at h
      · obtain ⟨ears, _, rfl⟩ := List.mem_map.mp h
        exact hfan
      · simp at h
    exact Or.inl ((originalParameter_iff p hfan).mp hd)
  · right
    cases he : disjointEarPair p with
    | some pair =>
        rcases pair with ⟨m,n⟩
        exact Or.inl ⟨m,n,by simpa only [he] using hc⟩
    | none =>
        right
        cases hh : certificate p with
        | none => simp [he, hh] at hc
        | some c => exact ⟨c,by simpa only [he, hh] using hc⟩

end DiskCovering.N17.Lower.Classification.ExpandedDomain
