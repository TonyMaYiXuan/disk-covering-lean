module

public import DiskCovering.N28.Lower.Classification.PatchBits
public import DiskCovering.Exact.Certificate.FiniteBitset
import Std.Data.HashMap.Lemmas

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
open Exact.Certificate.FiniteBitset
variable {v : Nat}

private def edgeKey (e : Tile v) : Nat :=
  foldUnion e (fun i => 2 ^ i.val)

private theorem edgeKey_injective : Function.Injective (edgeKey (v:=v)) := by
  have decode (e : Tile v) : members v (edgeKey e) = e := by
    apply Finset.ext
    intro i
    rw [mem_members, edgeKey, mem_foldUnion]
    simp only [Exact.Certificate.FiniteBitset.mem, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun ⟨j, hj, eq⟩ => (Fin.ext eq) ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  intro a b h
  rw [← decode a, ← decode b, h]

private def cacheOn {α : Type} (es : List (Tile v)) (f : Tile v → α) : Tile v → α :=
  let vals := es.foldl (fun m e => m.insert (edgeKey e) (f e)) (∅ : Std.HashMap Nat α)
  fun e => match vals[edgeKey e]? with
    | some x => x
    | none => f e

private theorem cacheOn_eq {α : Type} (es : List (Tile v)) (f : Tile v → α) : cacheOn es f = f := by
  funext e
  let read (m : Std.HashMap Nat α) := m[edgeKey e]?
  have fold (l : List (Tile v)) (m : Std.HashMap Nat α)
      (hm : ∀ x, read m = some x → x = f e) :
      ∀ x, read (l.foldl (fun acc t => acc.insert (edgeKey t) (f t)) m) = some x → x = f e := by
    induction l generalizing m with
    | nil => exact hm
    | cons t ts ih =>
      apply ih
      intro x hx
      change (m.insert (edgeKey t) (f t))[edgeKey e]? = some x at hx
      rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      · rename_i same
        have he := edgeKey_injective (beq_iff_eq.mp same)
        exact (Option.some.inj hx).symm.trans (congrArg f he)
      · exact hm x hx
  unfold cacheOn
  split
  · rename_i x hx
    exact fold es ∅ (by intro x hx; simp [read] at hx) x hx
  · rfl

private def memoSpace (s : Space (Tile v) (Tile v)) : Space (Tile v) (Tile v) :=
  {s with rim := cacheOn s.edges s.rim, cap := cacheOn s.edges s.cap}

private theorem memoSpace_eq (s : Space (Tile v) (Tile v)) : memoSpace s = s := by
  simp only [memoSpace, cacheOn_eq]

private abbrev Counts := Std.HashMap Nat Nat

private def count (c : Counts) (e : Tile v) := c.getD (edgeKey e) 0

private def add (old : Counts) (borders : List (Cell v)) : Counts :=
  borders.foldl (fun c e => c.insert (edgeKey e.edge) (count old e.edge + 1)) old

private theorem count_add (old : Counts) (l : List (Cell v)) (e : Tile v) :
    count (add old l) e = if ∃ c ∈ l, c.edge = e then count old e + 1 else count old e := by
  have loop (init : Counts) :
      count (l.foldl (fun c (r : Cell v) => c.insert (edgeKey r.edge) (count old r.edge + 1)) init) e =
        if ∃ c ∈ l, c.edge = e then count old e + 1 else count init e := by
    induction l generalizing init with
    | nil => simp
    | cons r l ih =>
      rw [List.foldl_cons, ih]
      have splitMem : (∃ b ∈ r :: l, b.edge = e) ↔ r.edge = e ∨ ∃ b ∈ l, b.edge = e := by
        constructor
        · rintro ⟨b,hb,eq⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Or.inl eq
          · exact Or.inr ⟨b,hb,eq⟩
        · rintro (eq | ⟨b,hb,eq⟩)
          · exact ⟨r,.head _,eq⟩
          · exact ⟨b,.tail _ hb,eq⟩
      simp only [splitMem]
      by_cases h : r.edge = e
      · simp [h, count]
      · have ne : edgeKey r.edge ≠ edgeKey e := fun eq => h (edgeKey_injective eq)
        by_cases ht : ∃ c ∈ l, c.edge = e
        · simp [ht]
        · simp [h, ht, count, Std.HashMap.getD_insert, ne]
  exact loop old

private def activeCached {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (c : C) (e : Tile v) :=
  let k := read c e
  (s.rim e || decide (0<k)) && decide (k<s.cap e)

private def growCached {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (p : Plan v) (h : Hint) (c : C) :=
  match pick p h with
  | some r => if activeCached read s c r.cell.edge then r.steps else p.all
  | none => p.all

private def legalCached {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (X : Finset (Tile v)) (c : C) (m : Step v) :=
  (decide (m.face∉X) && s.allowed (insert m.face X)) &&
    m.borders.all (fun e => decide (read c e.edge<e.cap))

private def closedCached {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (c : C) :=
  s.edges.all (fun e =>
    let k := read c e
    decide (s.rim e=true ∨ 0<k → k=s.cap e))

private def shortageCached {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (p : Plan v) (h : Hint)
    (c : C) (n : Nat) : Bool :=
  if n>4 || !p.triangular || pop (3*n+1) h.wait ≤ 3*n then false else
    let l := suspects p h n
    decide (3*n<l.toFinset.card) && l.all (activeCached read s c)

@[specialize] private def runCachedAux {C : Type} (read : C → Tile v → Nat)
    (push : C → List (Cell v) → C) (s : Space (Tile v) (Tile v)) (p : Plan v)
    (finish : Finset (Tile v) → Bool) : Nat → Finset (Tile v) → Hint → C → Bool
  | 0, X, h, c => shortageCached read s p h c 0 || !closedCached read s c || finish X
  | n+1, X, h, c => shortageCached read s p h c (n+1) || (growCached read s p h c).all (fun m =>
      !legalCached read s X c m ||
        runCachedAux read push s p finish n (insert m.face X) (after h m) (push c m.borders))

private def compactKey (e : Tile v) : Nat :=
  let bits := edgeKey e
  let high := bits.log2
  high*(high-1)/2 + (bits ^^^ (2^high)).log2

private structure PackedCounts where
  once : Nat
  twice : Nat

private def packedRead (c : PackedCounts) (e : Tile v) : Nat :=
  let i := compactKey e
  if c.twice.testBit i then 2 else if c.once.testBit i then 1 else 0

private def packedMask (cs : List (Cell v)) : Nat :=
  Exact.Certificate.FiniteBitset.union (cs.map (fun e => 2^(compactKey e.edge)))

private def packedPush (c : PackedCounts) (cs : List (Cell v)) : PackedCounts :=
  let mask := packedMask cs
  ⟨c.once ||| mask, c.twice ||| (c.once &&& mask)⟩

private theorem packedPush_eq (s : Space (Tile v) (Tile v))
    (keys : (s.edges.map compactKey).Nodup) (c : PackedCounts) (cs : List (Cell v)) (e : Tile v)
    (mem : e ∈ s.edges)
    (caps : ∀ b ∈ cs, b.edge ∈ s.edges ∧ packedRead c b.edge < 2) :
    packedRead (packedPush c cs) e =
      if ∃ b ∈ cs, b.edge = e then packedRead c e + 1 else packedRead c e := by
  have flag : (packedMask cs).testBit (compactKey e) = true ↔ ∃ b ∈ cs, b.edge = e := by
    change Exact.Certificate.FiniteBitset.mem (packedMask cs) (compactKey e) = true ↔ _
    rw [packedMask, mem_union]
    constructor
    · rintro ⟨mask,hm,hit⟩
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have same : compactKey b.edge = compactKey e := by
        simpa only [Exact.Certificate.FiniteBitset.mem, Nat.testBit_two_pow, decide_eq_true_eq] using hit
      exact ⟨b,hb,List.inj_on_of_nodup_map keys (caps b hb).1 mem same⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,List.mem_map_of_mem hb,by simp [Exact.Certificate.FiniteBitset.mem]⟩
  by_cases h : ∃ b ∈ cs, b.edge = e
  · have lo : packedRead c e < 2 := by
      obtain ⟨b,hb,rfl⟩ := h
      exact (caps b hb).2
    have one := flag.mpr h
    cases h₂ : c.twice.testBit (compactKey e) <;> cases h₁ : c.once.testBit (compactKey e)
    all_goals simp [packedRead, packedPush, Nat.testBit_or, Nat.testBit_and, one, h₁, h₂, h] at lo ⊢
  · have zero := Bool.eq_false_iff.mpr (flag.not.mpr h)
    simp [packedRead, packedPush, Nat.testBit_or, Nat.testBit_and, zero, h]

private theorem pick_mem (p : Plan v) (h : Hint) {r : Rim v} (hr : pick p h = some r) : r ∈ p.rim := by
  let step := fun (best : Option (Rim v) × Nat) (c : Rim v) =>
    if best.2=0 ∨ h.wait &&& c.cell.flag=0 then best else
      let n := pop 11 (h.free &&& c.cell.flags)
      if n<best.2 then (some c,n) else best
  have keep (l : List (Rim v)) (seed : Option (Rim v) × Nat)
      (he : (l.foldl step seed).1 = some r) : r ∈ l ∨ seed.1=some r := by
    induction l generalizing seed with
    | nil => exact Or.inr he
    | cons c l ih =>
      rcases ih (step seed c) he with hc | hc
      · exact Or.inl (.tail _ hc)
      · dsimp [step] at hc
        split at hc
        · exact Or.inr hc
        · split at hc
          · exact Or.inl (List.mem_cons.mpr (Or.inl (Option.some.inj hc).symm))
          · exact Or.inr hc
  exact (keep p.rim (none,12) hr).resolve_right (by simp)

private theorem rim_edge (s : Space (Tile v) (Tile v)) {r : Rim v}
    (hr : r ∈ (build s).rim) : r.cell.edge ∈ s.edges := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact he

private theorem rim_step (s : Space (Tile v) (Tile v)) {r : Rim v} {m : Step v}
    (hr : r ∈ (build s).rim) (hm : m ∈ r.steps) : m ∈ (build s).all := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  exact (List.mem_filter.mp hm).1

private theorem grow_step (s : Space (Tile v) (Tile v)) (h : Hint) (X : Finset (Tile v))
    {m : Step v} (hm : m ∈ grow s (build s) h X) : m ∈ (build s).all := by
  cases hp : pick (build s) h with
  | none => simpa only [grow, hp] using hm
  | some r =>
    by_cases ha : active s X r.cell.edge = true
    · have sm : m ∈ r.steps := by simpa only [grow, hp, ha, ite_true] using hm
      exact rim_step s (pick_mem _ _ hp) sm
    · simpa only [grow, hp, ha, Bool.false_eq_true, ite_false] using hm

private theorem borders (s : Space (Tile v) (Tile v)) {m : Step v}
    (hm : m ∈ (build s).all) (e : Tile v) :
    (∃ b ∈ m.borders, b.edge = e) ↔ e ∈ s.edges ∧ s.incident e m.face = true := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hm
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hb,inc⟩ := List.mem_filter.mp hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact ⟨ha,inc⟩
  · rintro ⟨he,inc⟩
    refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,he,rfl⟩,inc⟩, rfl⟩

private theorem shortageCached_eq {C : Type} (read : C → Tile v → Nat)
    (s : Space (Tile v) (Tile v)) (X : Finset (Tile v))
    (c : C) (hc : ∀ e ∈ s.edges, read c e = (s.atEdge X e).card) (h : Hint) (n : Nat) :
    shortageCached read s (build s) h c n = shortage s (build s) h X n := by
  unfold shortageCached shortage
  split
  · rfl
  · dsimp only
    refine congrArg (fun b : Bool => decide (3*n < (suspects (build s) h n).toFinset.card) && b) ?_
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun e => imp_congr_right fun he => ?_
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    have mem := (List.mem_filter.mp (List.mem_of_mem_take hr)).1
    simp only [activeCached, active, hc _ (rim_edge s mem)]

private theorem runCachedAux_eq {C : Type} (read : C → Tile v → Nat)
    (push : C → List (Cell v) → C) (s : Space (Tile v) (Tile v))
    (step : ∀ (c : C) (l : List (Cell v)) (e : Tile v), e ∈ s.edges →
      (∀ b ∈ l, b.edge ∈ s.edges ∧ read c b.edge < b.cap ∧ b.cap = s.cap b.edge) →
      read (push c l) e = if ∃ b ∈ l, b.edge = e then read c e + 1 else read c e)
    (finish : Finset (Tile v) → Bool) (n : Nat) (X : Finset (Tile v)) (h : Hint) (c : C)
    (hc : ∀ e ∈ s.edges, read c e = (s.atEdge X e).card) :
    runCachedAux read push s (build s) finish n X h c =
      run s (build s) (fun Y => !s.closed Y || finish Y) n X h := by
  induction n generalizing X h c with
  | zero =>
    have closed_eq : closedCached read s c = s.closed X := by
      rw [closedCached, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.closed, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun e => ?_
      exact imp_congr_right fun he => by rw [hc e he]
    simp only [runCachedAux, run, shortageCached_eq read s X c hc, closed_eq, Bool.or_assoc]
  | succ n ih =>
    have grow_eq : growCached read s (build s) h c = grow s (build s) h X := by
      cases hp : pick (build s) h with
      | none => simp only [growCached, grow, hp]
      | some r =>
        simp only [growCached, grow, hp, activeCached, active, hc _ (rim_edge s (pick_mem _ _ hp))]
        rfl
    simp only [runCachedAux, run, shortageCached_eq read s X c hc, grow_eq]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun m => imp_congr_right fun hm => ?_
    have orig := grow_step s h X hm
    have legal_eq : legalCached read s X c m = legal s X m := by
      unfold legalCached legal
      congr 1
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall_congr' fun b => imp_congr_right fun hb => ?_
      rw [hc _ ((borders s orig b.edge).mp ⟨b,hb,rfl⟩).1]
    rw [legal_eq]
    cases hl : legal s X m
    · simp only [Bool.not_false, Bool.true_or]
    · have absent : m.face ∉ X :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).1).1
      simp only [Bool.not_true, Bool.false_or]
      refine Iff.of_eq (congrArg (· = true) (ih _ _ _ ?_))
      intro e he
      have good := Bool.and_eq_true_iff.mp (legal_eq.trans hl)
      have each (b : Cell v) (hb : b ∈ m.borders) :
          b.edge ∈ s.edges ∧ read c b.edge < b.cap ∧ b.cap = s.cap b.edge := by
        have edge := (borders s orig b.edge).mp ⟨b,hb,rfl⟩
        have cap : b.cap = s.cap b.edge := by
          obtain ⟨f,_,rfl⟩ := List.mem_map.mp orig
          obtain ⟨hb,_⟩ := List.mem_filter.mp hb
          obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
          rfl
        exact ⟨edge.1, of_decide_eq_true (List.all_eq_true.mp good.2 b hb), cap⟩
      simp only [step c m.borders e he each, borders s orig, hc e he, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge, Finset.filter_insert]
      by_cases hit : s.incident e m.face = true
      · rw [ite_eq_left ⟨he,hit⟩, ite_eq_left hit, Finset.card_insert_of_notMem]
        exact fun inFilter => absent (Finset.mem_filter.mp inFilter).1
      · rw [ite_eq_right (fun h => hit h.2), ite_eq_right hit]

private def missingRim (s : Space (Tile v) (Tile v)) : Bool :=
  s.edges.any (fun e => s.rim e && (s.cap e != 0) && !(s.faces.any (s.incident e)))

private theorem missingRim_accepts (s : Space (Tile v) (Tile v)) (found : missingRim s = true)
    (finish : Finset (Tile v) → Bool) (n : Nat) (h : Hint) :
    run s (build s) (fun X => !s.closed X || finish X) n ∅ h = true := by
  obtain ⟨e,he,pass⟩ := List.any_eq_true.mp found
  obtain ⟨both,none⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨rim,positive⟩ := Bool.and_eq_true_iff.mp both
  have cap := bne_iff_ne.mp positive
  have none' : s.faces.any (s.incident e) = false := by
    cases hit : s.faces.any (s.incident e) with
    | false => rfl
    | true => simp only [hit, Bool.not_true, Bool.false_eq_true] at none
  have noFace (f : Tile v) (hf : f ∈ s.faces) : s.incident e f ≠ true :=
    fun hit => Bool.eq_false_iff.mp none' (List.any_eq_true.mpr ⟨f,hf,hit⟩)
  have go (k : Nat) (X : Finset (Tile v)) (h : Hint) (listed : ∀ f ∈ X, f ∈ s.faces) :
      run s (build s) (fun Y => !s.closed Y || finish Y) k X h = true := by
    induction k generalizing X h with
    | zero =>
      have empty : s.atEdge X e = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hf
        exact noFace f (listed f mem) hit
      have notClosed : s.closed X = false := by
        apply Bool.eq_false_iff.mpr
        intro closed
        have eq := of_decide_eq_true (List.all_eq_true.mp closed e he)
        exact cap (by simpa only [empty, Finset.card_empty] using (eq (Or.inl rim)).symm)
      simp only [run, notClosed, Bool.not_false, Bool.true_or, Bool.or_true]
    | succ k ih =>
      rw [run]
      apply Bool.or_eq_true_iff.mpr
      right
      apply List.all_eq_true.mpr
      intro m hm
      have orig := grow_step s h X hm
      obtain ⟨f,hf,hfm⟩ := List.mem_map.mp orig
      have face : m.face ∈ s.faces := by simpa only [← hfm] using hf
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (ih _ _ fun g hg => (Finset.mem_insert.mp hg).elim
        (fun eq => eq ▸ face) (listed g))
  exact go n ∅ h (by simp)

/-- Evaluate the original search with the current incidence counts carried
along each branch. The original unrestricted check remains the proof interface. -/
@[no_expose] def runClosedCached (s : Space (Tile v) (Tile v)) (finish : Finset (Tile v) → Bool)
    (n : Nat) : Bool :=
  let cached := memoSpace s
  if missingRim cached then true else
    let p := build cached
    let hint : Hint := ⟨p.waiting,p.free⟩
    if (cached.edges.map compactKey).Nodup && cached.edges.all (fun e => decide (cached.cap e ≤ 2)) then
      runCachedAux packedRead packedPush cached p finish n ∅ hint ⟨0,0⟩
    else
      runCachedAux count add cached p finish n ∅ hint ∅

theorem runClosedCached_eq (s : Space (Tile v) (Tile v)) (finish : Finset (Tile v) → Bool)
    (n : Nat) : runClosedCached s finish n =
      run s (build s) (fun X => !s.closed X || finish X) n ∅ ⟨(build s).waiting,(build s).free⟩ := by
  simp only [runClosedCached, memoSpace_eq]
  split
  · rename_i missing
    exact (missingRim_accepts s missing finish n _).symm
  · split
    · rename_i packed
      obtain ⟨keys,bounds⟩ := Bool.and_eq_true_iff.mp packed
      apply runCachedAux_eq
      · intro c l e he good
        exact packedPush_eq s (of_decide_eq_true keys) c l e he
          (fun b hb => ⟨(good b hb).1, (good b hb).2.1.trans_le
            ((good b hb).2.2 ▸ of_decide_eq_true (List.all_eq_true.mp bounds b.edge (good b hb).1))⟩)
      · intro e _
        simp [packedRead, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge]
    · apply runCachedAux_eq
      · intro c l e _ _
        exact count_add c l e
      · intro e _
        simp [count, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge]

private theorem rejected_leaf (s : Space (Tile v) (Tile v)) (finish : Finset (Tile v) → Bool)
    (hered : ∀ {X Y}, Y ⊆ X → s.allowed X = true → s.allowed Y = true)
    (n : Nat) (X : Finset (Tile v)) (h : Hint)
    (listed : ∀ f ∈ X, f ∈ s.faces)
    (allowed : n = 0 → s.allowed X = true)
    (reject : run s (build s) (fun Y => !s.closed Y || finish Y) n X h = false) :
    ∃ Y, Y.card = X.card+n ∧ s.Represents Y ∧ finish Y=false := by
  induction n generalizing X h with
  | zero =>
    simp only [run,Bool.or_eq_false_iff,Bool.not_eq_false'] at reject
    obtain ⟨_,closed,bad⟩ := reject
    have exacts (e : Tile v) (mem : e ∈ s.edges) :
        s.rim e = true ∨ 0 < (s.atEdge X e).card → (s.atEdge X e).card = s.cap e :=
      of_decide_eq_true (List.all_eq_true.mp closed e mem)
    have lim (e : Tile v) (mem : e ∈ s.edges) : (s.atEdge X e).card ≤ s.cap e := by
      by_cases pos : 0 < (s.atEdge X e).card
      · exact (exacts e mem (Or.inr pos)).le
      · omega
    exact ⟨X,by simp,⟨listed,fun Y sub => hered sub (allowed rfl),lim,exacts⟩,bad⟩
  | succ n ih =>
    simp only [run,Bool.or_eq_false_iff] at reject
    obtain ⟨m,hm,bad⟩ := List.all_eq_false.mp reject.2
    have no := Bool.eq_false_iff.mpr bad
    rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at no
    obtain ⟨pass,more⟩ := no
    obtain ⟨new,allowedNew⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1
    have absent : m.face ∉ X := of_decide_eq_true new
    have inSpace : m.face ∈ s.faces := by
      obtain ⟨f,hf,eq⟩ := List.mem_map.mp (grow_step s h X hm)
      exact (congrArg Step.face eq) ▸ hf
    have listedNew (f : Tile v) (mem : f ∈ insert m.face X) : f ∈ s.faces :=
      (Finset.mem_insert.mp mem).elim (fun eq => eq ▸ inSpace) (listed f)
    obtain ⟨Y,count,rep,failed⟩ := ih _ _ listedNew (fun _ => allowedNew) more
    exact ⟨Y,by rw [count,Finset.card_insert_of_notMem absent]; omega,rep,failed⟩

theorem runClosed_spec (s : Space (Tile v) (Tile v)) (finish : Finset (Tile v) → Bool)
    (hered : ∀ {X Y}, Y ⊆ X → s.allowed X = true → s.allowed Y = true)
    (n : Nat) (empty : n = 0 → s.allowed ∅ = true) :
    runClosedCached s finish n = true ↔
      ∀ X, X.card = n → s.Represents X → finish X=true := by
  rw [runClosedCached_eq]
  constructor
  · intro checked X size actual
    have test := sound s actual (fun Y => !s.closed Y || finish Y) (size.symm ▸ checked)
    simpa [s.closed_of_represents actual] using test
  · intro correct
    let p := build s
    let initial : Hint := ⟨p.waiting,p.free⟩
    change run s p (fun Y => !s.closed Y || finish Y) n ∅ initial = true
    by_contra h
    have bad := Bool.eq_false_iff.mpr h
    obtain ⟨Y,count,rep,no⟩ := rejected_leaf s finish hered n ∅ initial (by simp) empty bad
    have yes := correct Y (by simpa using count) rep
    exact Bool.false_ne_true (no.symm.trans yes)

end DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
