module

public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core

abbrev Label := Fin 11
abbrev Edge := Fin 55
abbrev Face := Fin 165

def subs (k : Nat) : List (Finset Label) :=
  if k=2 then (List.finRange 11).flatMap fun i => (List.finRange 11).filterMap fun j =>
    if i<j then some {i,j} else none
  else (List.finRange 11).flatMap fun i => (List.finRange 11).flatMap fun j =>
    (List.finRange 11).filterMap fun k => if i<j ∧ j<k then some {i,j,k} else none

def pairVec : Vector (Finset Label) 55 := Vector.ofFn fun i => (subs 2).getD i.val ∅
def tripleVec : Vector (Finset Label) 165 := Vector.ofFn fun i => (subs 3).getD i.val ∅
def pair (e : Edge) := pairVec.get e
def triple (f : Face) := tripleVec.get f

def edgesVec : Vector (List Edge) 165 := Vector.ofFn fun f => (List.finRange 55).filter (fun e => decide (pair e ⊆ triple f))
def facesVec : Vector (List Face) 55 := Vector.ofFn fun e => (List.finRange 165).filter (fun f => decide (pair e ⊆ triple f))
def edges (f : Face) := edgesVec.get f
def faces (e : Edge) := facesVec.get e

set_option maxRecDepth 10000 in
theorem finiteShape :
    (∀ f : Face, (edges f).toFinset.card=3 ∧ (triple f).card=3) ∧
    (∀ (e : Edge) (f : Face), (e∈edges f ↔ pair e⊆triple f) ∧ (f∈faces e ↔ e∈edges f)) ∧
    Function.Injective pair ∧ Function.Injective triple ∧
    (∀ s : Finset Label, s.card=2 → ∃ e, pair e=s) ∧
    (∀ s : Finset Label, s.card=3 → ∃ f, triple f=s) := by native_decide

def incident (s : Finset Face) (e : Edge) := s.filter (fun f => e∈edges f)
def count (s : Finset Face) (e : Edge) := (incident s e).card
def counts (s : Finset Face) := Vector.ofFn (count s)

def degree (s : Finset Face) (v : Label) : Nat :=
  ((List.finRange 55).filter fun e => decide (v∈pair e ∧ 0<count s e)).length

def Good (r : Edge → Bool) (s : Finset Face) (e : Edge) :=
  if r e then count s e=1 else count s e=0 ∨ count s e=2

def capAt (r : Edge → Bool) (e : Edge) := if r e then 1 else 2

def need (r : Edge → Bool) (c : Vector Nat 55) (e : Edge) : Bool :=
  if r e then c.get e==0 else c.get e==1

def fits (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 55) (f : Face) : Bool :=
  decide (f∉s) && (edges f).all (fun e => c.get e < capAt r e)

def smaller (a b : List Face) : List Face := if b.length<a.length then b else a

def choices (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 55) : List Edge → List Face
  | [] => (List.finRange 165).filter (fits r s c)
  | e::es =>
    let opts := fun v => (faces v).filter (fits r s c)
    (es.map opts).foldl smaller (opts e)

variable {r : Edge → Bool}

private theorem inc_mono {s t : Finset Face} (h : s⊆t) (e : Edge) : incident s e⊆incident t e :=
  Finset.filter_subset_filter _ h

private theorem inc_insert (s : Finset Face) (f : Face) (e : Edge) (he : e∈edges f)
    (hf : f∉s) : count (insert f s) e=count s e+1 := by
  unfold count incident
  rw [Finset.filter_insert,ite_eq_left he,Finset.card_insert_of_notMem]
  exact fun h => hf (Finset.mem_filter.mp h).1

private theorem capacity_le {t : Finset Face} (ht : ∀ e, Good r t e) (e : Edge) : count t e≤capAt r e := by
  have h := ht e
  cases hh : r e <;> simp [Good,hh,capAt] at h ⊢ <;> omega

private theorem fits_of_mem {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e)
    {f : Face} (hf : f∈t) (hs : f∉s) : fits r s (counts s) f=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hs,List.all_eq_true.mpr (fun e he => ?_)⟩
  have hsub := Finset.card_le_card (inc_mono (Finset.insert_subset hf st) e)
  change count (insert f s) e ≤ count t e at hsub
  rw [inc_insert _ _ _ he hs] at hsub
  have hh := capacity_le ht e
  simp only [counts,Exact.Certificate.FiniteTable.vector_get_ofFn,decide_eq_true_eq]
  omega

private theorem missing {α : Type*} [DecidableEq α] {s t : Finset α} (h : s.card<t.card) :
    ∃ f∈t, f∉s := by
  by_contra! hin
  exact (not_le_of_gt h) (Finset.card_le_card (fun i hi => hin i hi))

private theorem extra {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e) (e : Edge)
    (hn : need r (counts s) e=true) : ∃ f∈t, f∉s ∧ e∈edges f := by
  have hlt : count s e<count t e := by
    have hle := Finset.card_le_card (inc_mono st e)
    change count s e≤count t e at hle
    have h := ht e
    cases hr : r e <;> simp [need,counts,Exact.Certificate.FiniteTable.vector_get_ofFn,Good,hr] at h hn <;> omega
  obtain ⟨f,hf₁,hf₂⟩ := missing hlt
  obtain ⟨htf,he⟩ := Finset.mem_filter.mp hf₁
  exact ⟨f,htf,fun hs => hf₂ (Finset.mem_filter.mpr ⟨hs,he⟩),he⟩

private theorem need_count {s t : Finset Face} (st : s⊆t) (ht : ∀ e, Good r t e) :
    ((List.finRange 55).filter (need r (counts s))).length≤3*(t.card-s.card) := by
  let N := (List.finRange 55).filter (need r (counts s))
  have subset : N.toFinset ⊆ (t\s).biUnion (fun f => (edges f).toFinset) := by
    intro e he
    obtain ⟨f,ft,fs,h⟩ := extra st ht e (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_sdiff.mpr ⟨ft,fs⟩,List.mem_toFinset.mpr h⟩
  have hcard : N.toFinset.card=N.length :=
    List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange 55))
  have h := (Finset.card_le_card subset).trans (Finset.card_biUnion_le)
  rw [hcard] at h
  have each (f : Face) : (edges f).toFinset.card=3 := (finiteShape.1 f).1
  simp only [each,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset st] at h
  simpa [Nat.mul_comm] using h

private theorem keep_option {P : Face → Prop} (st : List (List Face)) (head : List Face)
    (hh : ∃ f∈head,P f) (hs : ∀ l∈st,∃ f∈l,P f) : ∃ f∈st.foldl smaller head,P f := by
  induction st generalizing head with
  | nil => exact hh
  | cons l st ih =>
    apply ih _ _ (fun t h => hs t (.tail _ h))
    unfold smaller
    split
    · exact hs l (.head _)
    · exact hh

def forced (s : Finset Face) (c : Vector Nat 55) : Option Face :=
  (List.finRange 165).find? fun f => decide (f∉s) && (edges f).all (fun e => 0<c.get e)

private theorem forced_mem {s t : Finset Face} (st : s⊆t)
    (triangles : ∀f,(∀e∈edges f,0<count t e) → f∈t)
    {f : Face} (hit : forced s (counts s)=some f) : f∈t ∧ f∉s := by
  have val := List.find?_some hit
  obtain ⟨absent,each⟩ := Bool.and_eq_true_iff.mp val
  refine ⟨triangles f (fun e he => ?_),of_decide_eq_true absent⟩
  have here := List.all_eq_true.mp each e he
  have lower : 0<count s e := by simpa [counts,Exact.Certificate.FiniteTable.vector_get_ofFn] using here
  exact lower.trans_le (Finset.card_le_card (inc_mono st e))

/-- Enumerate only additions compatible with already exposed half-edges.
At a leaf all edge counts, three-cycles, and deep degrees are checked. -/
def enumerate (r : Edge → Bool) (valid : Finset Face → Bool) : Nat → Finset Face → List (Finset Face)
  | 0,s => if valid s then [s] else []
  | fuel+1,s =>
    let c := counts s
    let needed := (List.finRange 55).filter (need r c)
    if 3*(fuel+1)<needed.length then []
    else match forced s c with
      | some f => if fits r s c f then enumerate r valid fuel (insert f s) else []
      | none => (choices r s c needed).flatMap fun f => enumerate r valid fuel (insert f s)

private def addCounts (c : Vector Nat 55) (f : Face) : Vector Nat 55 :=
  (edges f).foldl (fun out e => out.set e.val (c.get e + 1) e.isLt) c

private theorem addCounts_get (c : Vector Nat 55) (l : List Edge) (e : Edge) :
    (l.foldl (fun out (i : Edge) => out.set i.val (c.get i + 1) i.isLt) c).get e =
      if e ∈ l then c.get e + 1 else c.get e := by
  have get (out : Vector Nat 55) :
      (l.foldl (fun out (i : Edge) => out.set i.val (c.get i + 1) i.isLt) out).get e =
        if e ∈ l then c.get e + 1 else out.get e := by
    induction l generalizing out with
    | nil => simp
    | cons i is ih =>
      rw [List.foldl_cons, ih]
      have set_get : (out.set i.val (c.get i + 1) i.isLt).get e =
          if i = e then c.get e + 1 else out.get e := by
        change (out.set i.val (c.get i + 1) i.isLt)[e.val]'e.isLt = _
        by_cases same : i = e
        · subst i
          rw [Vector.getElem_set_self, ite_eq_left rfl]
        · rw [Vector.getElem_set_ne i.isLt e.isLt (fun h => same (Fin.ext h)), ite_eq_right same]
          rfl
      rw [set_get]
      by_cases he : e ∈ is
      · simp only [List.mem_cons, he, or_true, ite_true]
      · by_cases same : i = e
        · subst i
          simp only [List.mem_cons, true_or, ite_true, he, ite_false]
        · simp only [List.mem_cons, same, Ne.symm same, he, or_false, ite_false]

  exact get c

private theorem addCounts_eq (s : Finset Face) (f : Face) (hf : f ∉ s) :
    addCounts (counts s) f = counts (insert f s) := by
  apply Vector.ext
  intro i hi
  let e : Edge := ⟨i, hi⟩
  change (addCounts (counts s) f).get e = (counts (insert f s)).get e
  rw [addCounts, addCounts_get]
  simp only [counts, Exact.Certificate.FiniteTable.vector_get_ofFn]
  by_cases he : e ∈ edges f
  · simpa only [he, ite_true] using (inc_insert s f e he hf).symm
  · simp only [he, ite_false, count, incident, Finset.filter_insert]

private theorem forced_absent {s : Finset Face} {c : Vector Nat 55} {f : Face}
    (h : forced s c = some f) : f ∉ s := by
  unfold forced at h
  have hit := List.find?_some h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1

private theorem choices_absent {r : Edge → Bool} {s : Finset Face} {c : Vector Nat 55}
    {l : List Edge} {f : Face} (h : f ∈ choices r s c l) : f ∉ s := by
  have subset (opts : List Face) (xs : List (List Face))
      (ho : ∀ x ∈ opts, x ∉ s) (hx : ∀ ys ∈ xs, ∀ x ∈ ys, x ∉ s) :
      ∀ x ∈ xs.foldl smaller opts, x ∉ s := by
    induction xs generalizing opts with
    | nil => exact ho
    | cons ys xs ih =>
      apply ih _ ?_ (fun zs hz => hx zs (.tail _ hz))
      unfold smaller
      split
      · exact hx ys (.head _)
      · exact ho
  have keep (opts : List Face) (x : Face) (hx : x ∈ opts.filter (fits r s c)) : x ∉ s :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).1
  cases l with
  | nil => exact keep _ f h
  | cons e es =>
    apply subset _ _ (keep _) _ f h
    intro ys hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact keep _

private def edgeMask (l : Finset Edge) : Nat :=
  Exact.Certificate.FiniteBitset.foldUnion l (fun e => 2^e.val)

private theorem edgeMask_bit (l : Finset Edge) (i : Nat) :
    (edgeMask l).testBit i = true ↔ ∃ e ∈ l, e.val = i := by
  unfold edgeMask Exact.Certificate.FiniteBitset.foldUnion
  rw [Exact.Certificate.FiniteBitset.testBit_fold_lor]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]

private theorem edgeMask_subset (seen : Nat) (l : Finset Edge) :
    seen &&& edgeMask l = edgeMask l ↔ ∀ e ∈ l, seen.testBit e.val = true := by
  constructor
  · intro h e he
    have atBit := congrArg (fun x : Nat => x.testBit e.val) h
    simpa only [Nat.testBit_and, (edgeMask_bit l e.val).mpr ⟨e,he,rfl⟩,
      Bool.and_true] using atBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hb : (edgeMask l).testBit i
    · exact Bool.and_false _
    · obtain ⟨e,he,rfl⟩ := (edgeMask_bit l i).mp hb
      rw [h e he, Bool.true_and]

private def faceMasks : Vector Nat 165 :=
  Vector.ofFn fun f => edgeMask (edges f).toFinset

private def seenMask (c : Vector Nat 55) : Nat :=
  edgeMask (Finset.univ.filter fun e => 0<c.get e)

private def forcedCached (s : Finset Face) (seen : Nat) : Option Face :=
  (List.finRange 165).find? fun f =>
    let mask := faceMasks.get f
    (seen &&& mask == mask) && decide (f∉s)

private theorem forcedCached_eq (s : Finset Face) (c : Vector Nat 55) (seen : Nat)
    (read : ∀ e : Edge, seen.testBit e.val = decide (0<c.get e)) :
    forcedCached s seen = forced s c := by
  unfold forcedCached forced
  refine congrArg (fun p : Face → Bool => (List.finRange 165).find? p) ?_
  funext f
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, faceMasks, Exact.Certificate.FiniteTable.vector_get_ofFn, beq_iff_eq,
    edgeMask_subset, List.all_eq_true, List.mem_toFinset, read, decide_eq_true_eq, and_comm]

private theorem edgeMask_disjoint (seen : Nat) (l : Finset Edge) :
    seen &&& edgeMask l = 0 ↔ ∀ e ∈ l, seen.testBit e.val = false := by
  constructor
  · intro h e he
    have atBit := congrArg (fun x : Nat => x.testBit e.val) h
    simpa only [Nat.testBit_and, (edgeMask_bit l e.val).mpr ⟨e,he,rfl⟩,
      Bool.and_true, Nat.zero_testBit] using atBit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hb : (edgeMask l).testBit i
    · exact Bool.and_false _
    · obtain ⟨e,he,rfl⟩ := (edgeMask_bit l i).mp hb
      rw [h e he, Bool.false_and]

private def fullMask (r : Edge → Bool) (c : Vector Nat 55) : Nat :=
  edgeMask (Finset.univ.filter fun e => capAt r e ≤ c.get e)

private def fitsCached (full : Nat) (s : Finset Face) (f : Face) : Bool :=
  (full &&& faceMasks.get f == 0) && decide (f∉s)

private theorem readMask (P : Edge → Prop) [DecidablePred P] (e : Edge) :
    (edgeMask (Finset.univ.filter P)).testBit e.val = decide (P e) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, edgeMask_bit]
  constructor
  · rintro ⟨i,hi,h⟩
    have eq : i = e := Fin.ext h
    subst i
    exact (Finset.mem_filter.mp hi).2
  · intro h
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ e,h⟩,rfl⟩

private theorem fitsCached_eq (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 55)
    (full : Nat) (read : ∀ e : Edge, full.testBit e.val = decide (capAt r e ≤ c.get e))
    (f : Face) : fitsCached full s f = fits r s c f := by
  rw [Bool.eq_iff_iff]
  simp only [fitsCached, fits, Bool.and_eq_true, faceMasks, Exact.Certificate.FiniteTable.vector_get_ofFn,
    beq_iff_eq, edgeMask_disjoint, List.mem_toFinset, read, decide_eq_false_iff_not,
    not_le, List.all_eq_true, decide_eq_true_eq, and_comm]

private def selectChoices (check : Face → Bool) : List Edge → List Face
  | [] => (List.finRange 165).filter check
  | e::es =>
    let opts := fun v => (faces v).filter check
    es.foldl (fun best v => if best.isEmpty then best else smaller best (opts v)) (opts e)

private theorem selectChoices_eq (r : Edge → Bool) (s : Finset Face) (c : Vector Nat 55)
    (es : List Edge) (full : Nat) (read : ∀ e : Edge, full.testBit e.val = decide (capAt r e ≤ c.get e)) :
    selectChoices (fitsCached full s) es = choices r s c es := by
  have eq : fitsCached full s = fits r s c := funext (fitsCached_eq r s c full read)
  rw [eq]
  cases es with
  | nil => rfl
  | cons e es =>
    let opts := fun v => (faces v).filter (fits r s c)
    have fold (best : List Face) :
        es.foldl (fun current v => if current.isEmpty then current else smaller current (opts v)) best =
          (es.map opts).foldl smaller best := by
      induction es generalizing best with
      | nil => rfl
      | cons v vs ih =>
        rw [List.foldl_cons, List.map_cons, List.foldl_cons]
        cases best with
        | nil =>
          have h : smaller [] (opts v) = [] := by simp [smaller]
          rw [h]
          exact ih []
        | cons f fs => exact ih _
    exact fold (opts e)

private def rimMask (r : Edge → Bool) : Nat :=
  edgeMask (Finset.univ.filter (fun e => r e = true))

private def saturatedAfter (rim seen full : Nat) (f : Face) : Nat :=
  full ||| (faceMasks.get f &&& (seen ||| rim))

private def neededCached (rim seen full : Nat) (e : Edge) : Bool :=
  !full.testBit e.val && (rim.testBit e.val || seen.testBit e.val)

private theorem neededCached_eq (r : Edge → Bool) (c : Vector Nat 55) (rim seen full : Nat)
    (hr : ∀ e : Edge, rim.testBit e.val = r e)
    (hs : ∀ e : Edge, seen.testBit e.val = decide (0<c.get e))
    (hf : ∀ e : Edge, full.testBit e.val = decide (capAt r e ≤ c.get e)) :
    neededCached rim seen full = need r c := by
  funext e
  rw [Bool.eq_iff_iff]
  cases h : r e <;> simp [neededCached, need, capAt, hr, hs, hf, h]
  omega

private def enumerateCached (rim : Nat) (valid : Finset Face → Bool) :
    Nat → Finset Face → Nat → Nat → List (Finset Face)
  | 0, s, _, _ => if valid s then [s] else []
  | fuel+1, s, seen, full =>
    let needed := (List.finRange 55).filter (neededCached rim seen full)
    if 3*(fuel+1)<needed.length then []
    else
      let descend := fun f => enumerateCached rim valid fuel (insert f s)
        (seen ||| faceMasks.get f) (saturatedAfter rim seen full f)
      match forcedCached s seen with
      | some f => if fitsCached full s f then descend f else []
      | none => (selectChoices (fitsCached full s) needed).flatMap descend

private theorem enumerateCached_eq (r : Edge → Bool) (valid : Finset Face → Bool) (rim : Nat)
    (hr : ∀ e : Edge, rim.testBit e.val = r e)
    (fuel : Nat) (s : Finset Face) (seen full : Nat)
    (hs : ∀ e : Edge, seen.testBit e.val = decide (0<(counts s).get e))
    (hf : ∀ e : Edge, full.testBit e.val = decide (capAt r e ≤ (counts s).get e)) :
    enumerateCached rim valid fuel s seen full = enumerate r valid fuel s := by
  induction fuel generalizing s seen full with
  | zero => rfl
  | succ fuel ih =>
    have descend (f : Face) (absent : f ∉ s) :
        enumerateCached rim valid fuel (insert f s) (seen ||| faceMasks.get f) (saturatedAfter rim seen full f)
          = enumerate r valid fuel (insert f s) := by
      have updated (e : Edge) : (counts (insert f s)).get e =
          if e ∈ edges f then (counts s).get e + 1 else (counts s).get e := by
        rw [← addCounts_eq s f absent, addCounts, addCounts_get]
      have face (e : Edge) : (faceMasks.get f).testBit e.val = decide (e ∈ edges f) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, faceMasks, Exact.Certificate.FiniteTable.vector_get_ofFn, edgeMask_bit]
        simp only [List.mem_toFinset]
        exact ⟨fun ⟨i,hi,h⟩ => (Fin.ext h : i = e) ▸ hi, fun h => ⟨e,h,rfl⟩⟩
      apply ih
      · intro e
        rw [Nat.testBit_or, hs, face, updated, Bool.eq_iff_iff]
        by_cases h : e ∈ edges f <;> simp [h]
      · intro e
        rw [saturatedAfter, Nat.testBit_or, Nat.testBit_and, Nat.testBit_or, hf, face, hs, hr, updated,
          Bool.eq_iff_iff]
        by_cases h : e ∈ edges f <;> cases hv : r e <;> simp [h, capAt, hv]
        omega
    simp only [enumerateCached, enumerate, neededCached_eq r (counts s) rim seen full hr hs hf,
      forcedCached_eq s (counts s) seen hs, fitsCached_eq r s (counts s) full hf,
      selectChoices_eq r s (counts s) _ full hf]
    split
    · rfl
    · split
      · rename_i f h
        rw [descend f (forced_absent h)]
      · apply List.flatMap_congr
        intro f h
        exact descend f (choices_absent h)

theorem enumerate_complete (valid : Finset Face → Bool) (fuel : Nat) {s t : Finset Face}
    (st : s⊆t) (ht : ∀ e, Good r t e) (triangles : ∀f,(∀e∈edges f,0<count t e) → f∈t)
    (hv : valid t=true) (n : t.card=s.card+fuel) :
    t∈enumerate r valid fuel s := by
  induction fuel generalizing s with
  | zero =>
    have eq := Finset.eq_of_subset_of_card_le st (by omega)
    subst s
    simp [enumerate,hv]
  | succ fuel ih =>
    let c := counts s
    let N := (List.finRange 55).filter (need r c)
    have count : ¬3*(fuel+1)<N.length := by have := need_count st ht; dsimp [N,c]; omega
    rw [enumerate,ite_eq_right count]
    cases found : forced s c with
    | some f =>
      obtain ⟨ft,fs⟩ := forced_mem st triangles found
      change t ∈ (if fits r s c f then enumerate r valid fuel (insert f s) else [])
      rw [ite_eq_left (fits_of_mem st ht ft fs)]
      exact ih (Finset.insert_subset ft st) (by rw [Finset.card_insert_of_notMem fs]; omega)
    | none =>
      have opt (e : Edge) (he : e∈N) : ∃ f∈(faces e).filter (fits r s c), f∈t ∧ f∉s := by
        obtain ⟨f,ft,fs,ef⟩ := extra st ht e (List.mem_filter.mp he).2
        exact ⟨f,List.mem_filter.mpr ⟨(finiteShape.2.1 e f).2.mpr ef,fits_of_mem st ht ft fs⟩,ft,fs⟩
      have next : ∃ f∈choices r s c N, f∈t ∧ f∉s := by
        cases hN : N with
        | nil =>
          obtain ⟨f,ft,fs⟩ := missing (show s.card<t.card by omega)
          exact ⟨f,List.mem_filter.mpr ⟨List.mem_finRange _,fits_of_mem st ht ft fs⟩,ft,fs⟩
        | cons e es =>
          apply keep_option _ _ (opt e (by rw [hN]; simp))
          intro ls hls
          obtain ⟨e',he',rfl⟩ := List.mem_map.mp hls
          exact opt e' (by rw [hN]; exact .tail _ he')
      obtain ⟨f,hf,ft,fs⟩ := next
      exact List.mem_flatMap.mpr ⟨f,hf,ih (Finset.insert_subset ft st) (by rw [Finset.card_insert_of_notMem fs]; omega)⟩

def boundary (k : Nat) (e : Edge) : Bool :=
  (List.finRange k).any fun i =>
    decide (pair e=({⟨i.val%11,by omega⟩,⟨(finRotate k i).val%11,by omega⟩} : Finset Label))

def valid (k : Nat) (s : Finset Face) : Bool :=
  let c := counts s
  (List.finRange 55).all (fun e => if boundary k e then c.get e==1 else c.get e==0 || c.get e==2) &&
    ((List.finRange 165).all (fun f => !((edges f).all (fun e => 0<c.get e)) || decide (f∈s)) &&
    (List.finRange 11).all (fun v => decide (v.val<k ∨ 4≤degree s v)))

private def validAt (k : Nat) (rim : Edge → Bool) (s : Finset Face) (c : Vector Nat 55) : Bool :=
  (List.finRange 55).all (fun e => if rim e then c.get e==1 else c.get e==0 || c.get e==2) &&
    ((List.finRange 165).all (fun f => !((edges f).all (fun e => 0<c.get e)) || decide (f∈s)) &&
    (List.finRange 11).all (fun v => decide (v.val<k ∨
      4≤((List.finRange 55).filter fun e => decide (v∈pair e ∧ 0<c.get e)).length)))

private theorem validAt_eq (k : Nat) (s : Finset Face) :
    validAt k (boundary k) s (counts s) = valid k s := by
  simp only [validAt, valid, counts, Exact.Certificate.FiniteTable.vector_get_ofFn, degree]
  rfl

@[no_expose] def cachedEnumeration (k : Nat) (fuel : Nat) (s : Finset Face) : List (Finset Face) :=
  let flags := Vector.ofFn (boundary k)
  let c := counts s
  enumerateCached (rimMask flags.get) (fun t => validAt k flags.get t (counts t))
    fuel s (seenMask c) (fullMask flags.get c)

theorem cachedEnumeration_eq (k : Nat) (fuel : Nat) (s : Finset Face) :
    cachedEnumeration k fuel s = enumerate (boundary k) (valid k) fuel s := by
  simp only [cachedEnumeration, Exact.Certificate.FiniteTable.vector_get_ofFn, validAt_eq]
  apply enumerateCached_eq
  · intro e
    rw [rimMask, readMask]
    cases boundary k e <;> rfl
  · exact readMask _
  · exact readMask _

structure Shape (k : Nat) (s : Finset Face) : Prop where
  size : s.card=20-k
  incidence : ∀ e, Good (boundary k) s e
  triangles : ∀ f, (∀e∈edges f,0<count s e) → f∈s
  deep : ∀ v : Label,k≤v.val → 4≤degree s v

theorem Shape.valid {k : Nat} {s : Finset Face} (h : Shape k s) : valid k s=true := by
  unfold B15Core.valid
  simp only [Bool.and_eq_true,counts,Exact.Certificate.FiniteTable.vector_get_ofFn,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · intro e _
    have H := h.incidence e
    cases b : boundary k e <;> simpa [Good,b] using H
  · intro f _
    by_cases all : (edges f).all (fun e => decide (0<count s e))=true
    · exact Or.inr (h.triangles f (fun e he => of_decide_eq_true (List.all_eq_true.mp all e he)))
    · exact Or.inl (Bool.eq_false_of_not_eq_true all)
  · intro v _
    exact (lt_or_ge v.val k).imp id (h.deep v)

def fillings (k : Nat) := enumerate (boundary k) (valid k) (20-k) ∅

theorem listed {k : Nat} {s : Finset Face} (h : Shape k s) : s∈fillings k :=
  enumerate_complete _ _ (Finset.empty_subset s) h.incidence h.triangles h.valid (by simp [h.size])

end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
