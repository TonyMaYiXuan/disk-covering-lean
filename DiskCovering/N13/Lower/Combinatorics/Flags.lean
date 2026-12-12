module

public import DiskCovering.N13.Lower.Combinatorics.Traversal
public import DiskCovering.N13.Lower.Combinatorics.Rigidity
public import DiskCovering.N13.Lower.Combinatorics.OrbitStabilizer
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.List.Basic

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit.Flag

abbrev Triangle := Nat × Nat × Nat

def rank (a b c : Nat) : Nat :=
  let x := min a (min b c)
  let z := max a (max b c)
  let y := a+b+c-x-z
  286 - (13-x).choose 3 + (12-x).choose 2 - (13-y).choose 2 + z-y-1

def orders (t : Triangle) : List Triangle := DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t

def neighbors {V : Type*} [DecidableEq V] (flags : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)) (v : V) : Finset V :=
  ((flags.filter (fun q => decide (q.1 = v))).map (·.2.1)).toFinset

theorem mem_neighbors {V : Type*} [DecidableEq V] (flags : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)) (a b : V) :
    b ∈ neighbors flags a ↔ ∃ c, (a,b,c) ∈ flags := by
  simp only [neighbors, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨u,v,w⟩, ⟨hm,hu⟩,hv⟩
    have h₁ : u=a := of_decide_eq_true hu
    change v=b at hv
    exact ⟨w, by simpa [h₁,hv] using hm⟩
  · rintro ⟨c,hm⟩
    exact ⟨(a,b,c), ⟨hm, by simp⟩, rfl⟩

theorem neighbors_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) {source : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)} {target : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri W)}
    (hflags : ∀ a b c, (f a,f b,f c) ∈ target ↔ (a,b,c) ∈ source) (v : V) :
    neighbors target (f v) = (neighbors source v).map f.toEmbedding := by
  ext w
  obtain ⟨u,rfl⟩ := f.surjective w
  rw [mem_neighbors, Finset.mem_map]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨z,rfl⟩ := f.surjective c
    exact ⟨u,(mem_neighbors _ _ _).mpr ⟨z,(hflags _ _ _).mp hc⟩,rfl⟩
  · rintro ⟨z,hz,he⟩
    change f z = f u at he
    have := f.injective he
    subst z
    obtain ⟨c,hm⟩ := (mem_neighbors _ _ _).mp hz
    exact ⟨f c,(hflags _ _ _).mpr hm⟩

def color (boundary : Nat) (flags : List Triangle) (v : Nat) : Nat :=
  (neighbors flags v).card + (if v < boundary then 0 else 16)

def colorTable (b : Nat) (flags : List Triangle) : Array Nat :=
  Array.ofFn (fun v : Fin 13 => color b flags v.val)

theorem colorTable_get (b : Nat) (flags : List Triangle) (v : Nat) :
    (colorTable b flags).getD v 0 = (if v < 13 then color b flags v else 0) := by
  by_cases hi : v < 13 <;> simp [colorTable, Array.getD, hi]

def score (colors : Array Nat) (t : Triangle) : Nat :=
  let (a,b,c) := t
  (colors.getD a 0 * 32 + colors.getD b 0) * 32 + colors.getD c 0

def nameBit {V : Type*} [DecidableEq V] (names : List V) (t : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) : Nat :=
  2^(rank (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.number t.1 names) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.number t.2.1 names) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.number t.2.2 names))

theorem nameBit_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (names : List V) (t : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) :
    nameBit (names.map f) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) = nameBit names t := by
  simp only [nameBit, DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap, DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.number_map hf]

def rootedEncoding {V : Type*} [DecidableEq V] (other : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V → Option V)
    (faces : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)) (t : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) : Option Nat :=
  let w := DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run other (2*faces.length+1) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start t)
  if w.names.length = 13 ∧ w.faces = faces.length ∧ w.queue.isEmpty = true then
    some ((faces.map (nameBit w.names)).sum)
  else none

def walkNames (flags faces : List Triangle) (t : Triangle) : List Nat :=
  (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.otherFromFlags flags) (2*faces.length+1) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start t)).names

def coversLabels (names : List Nat) : Bool :=
  (List.range 13).all (fun v => decide (v ∈ names))

theorem coversLabels_iff (names : List Nat) :
    coversLabels names = true ↔ ∀ v, v < 13 → v ∈ names := by
  simp [coversLabels, List.all_eq_true]

theorem coversLabels_map (f : Nat ≃ Nat) (hr : ∀ v, f v < 13 ↔ v < 13) (xs : List Nat) :
    coversLabels (xs.map f) = coversLabels xs := by
  apply Bool.eq_iff_iff.mpr
  rw [coversLabels_iff, coversLabels_iff]
  constructor
  · intro h v hv
    exact (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.mapped_mem f.injective v xs).mp (h _ ((hr v).mpr hv))
  · intro h v hv
    obtain ⟨w,rfl⟩ := f.surjective v
    exact (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.mapped_mem f.injective w xs).mpr (h _ ((hr w).mp hv))

theorem walkNames_map (f : Nat ≃ Nat) {src dst faces target : List Triangle}
    (hlen : target.length = faces.length)
    (hin : ∀ a b c, (f a,f b,f c) ∈ dst ↔ (a,b,c) ∈ src) (t : Triangle) :
    walkNames dst target (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) = (walkNames src faces t).map f := by
  unfold walkNames
  rw [hlen, ← DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start_map, DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run_map f.injective (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.otherFromFlags_map f hin)]
  rfl

def rootedCode (flags faces : List Triangle) (t : Triangle) : Option Nat :=
  if coversLabels (walkNames flags faces t) then rootedEncoding (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.otherFromFlags flags) faces t
  else none

private theorem fixed_of_names {f : Nat → Nat} {xs : List Nat} (h : xs.map f = xs) :
    ∀ x ∈ xs, f x = x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.cons.inj h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hp.1
    · exact ih hp.2 x hm

/-- An automorphism fixing one accepted ordered flag fixes every source
label. The naming list is equivariant and explicitly covers all 13 labels. -/
theorem fixed_labels_of_accepted_root (f : Nat ≃ Nat) (flags faces : List Triangle) (t : Triangle)
    (hf : ∀ a b c, (f a,f b,f c) ∈ flags ↔ (a,b,c) ∈ flags)
    (ht : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t = t) {key : Nat} (h : rootedCode flags faces t = some key) :
    ∀ v, v < 13 → f v = v := by
  have hw := walkNames_map f (src := flags) (dst := flags) (target := faces) rfl hf t
  rw [ht] at hw
  have hc : coversLabels (walkNames flags faces t) = true := by
    by_contra hn
    simp [rootedCode, hn] at h
  intro v hv
  exact fixed_of_names hw.symm v ((coversLabels_iff _).mp hc v hv)

/-- The physical encounter order fixes the names. Reordering the source
faces at the end or changing all vertex labels preserves the integer code. -/
theorem rootedEncoding_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {left : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V → Option V}
    {right : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri W → Option W}
    (hside : ∀ t, right (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) = (left t).map f)
    {faces : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)} {target : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri W)}
    (hp : target.Perm (faces.map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f))) (t : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) :
    rootedEncoding right target (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) = rootedEncoding left faces t := by
  have hlen : target.length = faces.length := by simpa using hp.length_eq
  let w := DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run left (2*faces.length+1) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start t)
  have hw : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run right (2*faces.length+1) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t)) =
      DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer f w := by
    rw [← DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.start_map]
    exact DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.run_map hf hside _ _
  have hsum : (target.map (nameBit (w.names.map f))).sum = (faces.map (nameBit w.names)).sum := by
    calc
      _ = ((faces.map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f)).map (nameBit (w.names.map f))).sum :=
        (hp.map _).sum_eq
      _ = _ := by simp [List.map_map, Function.comp_def, nameBit_map hf]
  unfold rootedEncoding
  rw [hlen, hw]
  change (if (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer f w).names.length = 13 ∧
      (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer f w).faces = faces.length ∧ (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer f w).queue.isEmpty = true
    then some ((target.map (nameBit (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer f w).names)).sum) else none) = _
  simp [DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.transfer, hsum, w]

theorem nameBit_order {V : Type*} [DecidableEq V] (ns : List V)
    (t u : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) (hu : u ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t) :
    nameBit ns u = nameBit ns t := by
  rcases t with ⟨a,b,c⟩
  simp only [DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [nameBit, rank, Nat.min_assoc, Nat.min_left_comm, Nat.min_comm,
      Nat.max_assoc, Nat.max_left_comm, Nat.max_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The input tables store triples in increasing order. Re-sorting each
triple after a change of labels does not alter any rooted face code. -/
theorem rootedEncoding_reorder {V : Type*} [DecidableEq V] (other : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V → Option V)
    (changeOrder : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V → DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)
    (hchange : ∀ t, changeOrder t ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t)
    {faces target : List (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V)} (hp : target.Perm (faces.map changeOrder))
    (t : DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.Tri V) :
    rootedEncoding other target t = rootedEncoding other faces t := by
  have hlen : target.length = faces.length := by simpa using hp.length_eq
  have hs (ns : List V) : (target.map (nameBit ns)).sum = (faces.map (nameBit ns)).sum := by
    calc
      _ = ((faces.map changeOrder).map (nameBit ns)).sum := (hp.map _).sum_eq
      _ = _ := by
        have he : (nameBit ns) ∘ changeOrder = nameBit ns :=
          funext fun x => nameBit_order ns x _ (hchange x)
        rw [List.map_map, he]
  simp only [rootedEncoding, hlen, hs]

def subsetRank : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, code =>
    let top := Nat.log2 code
    top.choose (k+1) + subsetRank k (code ^^^ 2^top)

def leastValue (seed : Nat) (xs : List Nat) : Nat := xs.toFinset.fold min seed id

theorem leastValue_perm (seed : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    leastValue seed xs = leastValue seed ys := by
  have he : xs.toFinset = ys.toFinset := by
    ext v
    simpa using (h.mem_iff : v ∈ xs ↔ v ∈ ys)
  simp only [leastValue, he]

def chooseFlags {A : Type*} (cost : A → Nat) (roots : List A) : List A :=
  let least := leastValue (32^3) (roots.map cost)
  roots.filter fun t => cost t == least

def codeSummary (size n : Nat) (codes : List Nat) : Option (Nat × Nat) :=
  if codes.length = n ∧ 0 < n then
    let key := leastValue (2^286) codes
    some (subsetRank size key, (codes.filter (· == key)).length)
  else none

theorem codeSummary_perm (size n : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    codeSummary size n xs = codeSummary size n ys := by
  have hl := h.length_eq
  have hmin := leastValue_perm (2^286) h
  have hn := (h.filter (fun k => k == leastValue (2^286) ys)).length_eq
  simp only [codeSummary, hl, hmin, hn]

def classifyFlags {A : Type*} (size : Nat) (roots : List A) (cost : A → Nat)
    (encode : A → Option Nat) : Option (Nat × Nat) :=
  let selected := chooseFlags cost roots
  codeSummary size selected.length (selected.filterMap encode)

private theorem filterRoots_map {A B : Type*} (f : A → B) (p : A → Bool) (q : B → Bool)
    (hp : ∀ t, q (f t) = p t) (xs : List A) :
    (xs.map f).filter q = (xs.filter p).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a <;> simp [List.filter, ha, hp, ih]

private theorem encodeRoots_map {A B : Type*} (f : A → B) (p : A → Option Nat) (q : B → Option Nat)
    (hp : ∀ t, q (f t) = p t) (xs : List A) :
    (xs.map f).filterMap q = xs.filterMap p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a <;> simp [List.filterMap, ha, hp, ih]

theorem classifyFlags_map {A B : Type*} (size : Nat) (f : A → B)
    {roots : List A} {target : List B} (hp : target.Perm (roots.map f))
    (costA : A → Nat) (costB : B → Nat) (hcost : ∀ x, costB (f x) = costA x)
    (encA : A → Option Nat) (encB : B → Option Nat) (henc : ∀ x, encB (f x) = encA x) :
    classifyFlags size target costB encB = classifyFlags size roots costA encA := by
  have he : costB ∘ f = costA := funext hcost
  have hs : (target.map costB).Perm (roots.map costA) := by
    simpa only [List.map_map, he] using hp.map costB
  have hmin := leastValue_perm (32^3) hs
  let m := leastValue (32^3) (roots.map costA)
  have hfilter := hp.filter (fun t => costB t == m)
  have eqFilter := filterRoots_map f (fun t => costA t == m) (fun t => costB t == m)
    (fun t => by rw [hcost]) roots
  have selected : (chooseFlags costB target).Perm ((chooseFlags costA roots).map f) := by
    simpa only [chooseFlags, hmin, eqFilter, m] using hfilter
  have hcodes := selected.filterMap encB
  rw [encodeRoots_map f encA encB henc] at hcodes
  have hlen : (chooseFlags costB target).length = (chooseFlags costA roots).length := by
    simpa only [List.length_map] using selected.length_eq
  simp only [classifyFlags, hlen]
  exact codeSummary_perm _ _ hcodes

def multiplicity (boundary : Nat) (faces : List Triangle) : Option (Nat × Nat) :=
  let flags := faces.flatMap orders
  let colors := colorTable boundary flags
  classifyFlags faces.length flags (score colors) (rootedCode flags faces)

theorem filterMap_count {A : Type*} (enc : A → Option Nat) (k : Nat) (xs : List A) :
    ((xs.filterMap enc).filter (· == k)).length =
      (xs.filter (fun t => enc t == some k)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases he : enc a with
    | none => simp [List.filterMap, List.filter, he, ih]
    | some n =>
      by_cases hn : n = k
      · subst n
        simp [List.filterMap, List.filter, he, ih]
      · have hb : (n == k) = false := beq_false_of_ne hn
        simp [List.filterMap, List.filter, he, hb, ih]

theorem checked_winners {A : Type*} {size key stab : Nat} {roots : List A}
    {cost : A → Nat} {encode : A → Option Nat}
    (h : classifyFlags size roots cost encode = some (key,stab)) (hpos : 0 < stab) :
    ∃ k, let selected := chooseFlags cost roots
      let wins := selected.filter (fun t => encode t == some k)
      wins.length = stab ∧ ∃ root ∈ selected, encode root = some k := by
  let selected := chooseFlags cost roots
  let codes := selected.filterMap encode
  let k := leastValue (2^286) codes
  change codeSummary size selected.length codes = some (key,stab) at h
  unfold codeSummary at h
  split at h
  · have hcount : (codes.filter (· == k)).length = stab :=
      congrArg Prod.snd (Option.some.inj h)
    rw [show (codes.filter (· == k)).length =
        (selected.filter (fun t => encode t == some k)).length from filterMap_count _ _ _] at hcount
    refine ⟨k, hcount, ?_⟩
    have hn : (selected.filter (fun t => encode t == some k)) ≠ [] := by
      intro he
      rw [he] at hcount
      simp at hcount
      omega
    have hw : ∃ t, t ∈ selected.filter (fun z => encode z == some k) := by
      cases hp : selected.filter (fun z => encode z == some k) with
      | nil => exact False.elim (hn hp)
      | cons t rest => exact ⟨t,List.mem_cons_self⟩
    obtain ⟨t,ht⟩ := hw
    have hm := List.mem_filter.mp ht
    exact ⟨t, hm.1, eq_of_beq hm.2⟩
  · contradiction

/-- Cardinal bound using positions in the original winning list. Repeated
positions, if any, can only increase the upper bound. -/
theorem card_le_of_injected_list {A B : Type*} [Fintype A] (image : A → B)
    (hinj : Function.Injective image) (xs : List B) (mem : ∀ a, image a ∈ xs) :
    Fintype.card A ≤ xs.length := by
  classical
  choose index hidx using fun a => List.get_of_mem (mem a)
  have hi : Function.Injective index := by
    intro a b he
    apply hinj
    exact (hidx a).symm.trans ((congrArg xs.get he).trans (hidx b))
  simpa using Fintype.card_le_of_injective index hi

theorem transported_observations (b : Nat) (f : Nat ≃ Nat)
    (hf13 : ∀ v, f v < 13 ↔ v < 13) (hfb : ∀ v, f v < b ↔ v < b)
    {faces target : List Triangle} (reorder : Triangle → Triangle)
    (horder : ∀ t, reorder t ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t)
    (hfaces : target.Perm ((faces.map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f)).map reorder))
    (hflags : (target.flatMap orders).Perm ((faces.flatMap orders).map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f))) :
    (∀ t, score (colorTable b (target.flatMap orders)) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) =
      score (colorTable b (faces.flatMap orders)) t) ∧
    (∀ t, rootedCode (target.flatMap orders) target (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) =
      rootedCode (faces.flatMap orders) faces t) := by
  let src := faces.flatMap orders
  let dst := target.flatMap orders
  have hmem (a v c : Nat) : (f a,f v,f c) ∈ dst ↔ (a,v,c) ∈ src := by
    exact (hflags.mem_iff).trans (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.mapped_mem (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.tri_injective f.injective) (a,v,c) src)
  have hc (v : Nat) : (colorTable b dst).getD (f v) 0 = (colorTable b src).getD v 0 := by
    have hn := neighbors_map f hmem v
    simp only [colorTable_get, hf13, color, hfb, hn, Finset.card_map]
  have hscore (t : Triangle) : score (colorTable b dst) (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) =
      score (colorTable b src) t := by
    simp only [score, DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap, hc]
  have hlen : target.length = faces.length := by simpa only [List.length_map] using hfaces.length_eq
  have henc (t : Triangle) : rootedCode dst target (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f t) = rootedCode src faces t := by
    unfold rootedCode
    rw [walkNames_map f hlen hmem, coversLabels_map f hf13]
    split
    · exact (rootedEncoding_reorder (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.otherFromFlags dst) reorder horder hfaces _).trans
        (rootedEncoding_map f.injective (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.otherFromFlags_map f hmem) (List.Perm.refl _) t)
    · rfl
  exact ⟨hscore,henc⟩

/-- A relabelling preserves the computed canonical key and its winning
flag count. Faces are allowed to be permuted and their three vertices
reordered. The flag hypothesis is the action on their oriented incidences. -/
theorem multiplicity_relabel (b : Nat) (f : Nat ≃ Nat)
    (hf13 : ∀ v, f v < 13 ↔ v < 13) (hfb : ∀ v, f v < b ↔ v < b)
    {faces target : List Triangle} (reorder : Triangle → Triangle)
    (horder : ∀ t, reorder t ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t)
    (hfaces : target.Perm ((faces.map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f)).map reorder))
    (hflags : (target.flatMap orders).Perm ((faces.flatMap orders).map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f))) :
    multiplicity b target = multiplicity b faces := by
  let src := faces.flatMap orders
  let dst := target.flatMap orders
  obtain ⟨hscore,henc⟩ := transported_observations b f hf13 hfb reorder horder hfaces hflags
  have hlen : target.length = faces.length := by simpa only [List.length_map] using hfaces.length_eq
  change classifyFlags target.length dst _ _ = classifyFlags faces.length src _ _
  rw [hlen]
  exact classifyFlags_map _ _ hflags _ _ hscore _ _ henc

/-- The data transported by a vertex permutation, including re-sorting
the three vertex names and reordering the list of faces. -/
structure Relabel (b : Nat) (source target : List Triangle) (f : Nat ≃ Nat) where
  labels : ∀ v, f v < 13 ↔ v < 13
  boundary : ∀ v, f v < b ↔ v < b
  reorder : Triangle → Triangle
  reorder_mem : ∀ t, reorder t ∈ DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.orders t
  faces : target.Perm ((source.map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f)).map reorder)
  flags : (target.flatMap orders).Perm ((source.flatMap orders).map (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap f))

theorem Relabel.key {b : Nat} {xs ys : List Triangle} {f : Nat ≃ Nat} (d : Relabel b xs ys f) :
    multiplicity b ys = multiplicity b xs :=
  multiplicity_relabel b f d.labels d.boundary d.reorder d.reorder_mem d.faces d.flags

theorem Relabel.flag_mem {b : Nat} {xs ys : List Triangle} {f : Nat ≃ Nat} (d : Relabel b xs ys f)
    (a u c : Nat) : (f a,f u,f c) ∈ ys.flatMap orders ↔ (a,u,c) ∈ xs.flatMap orders :=
  d.flags.mem_iff.trans (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.mapped_mem (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.tri_injective f.injective) (a,u,c) _)

private theorem agree_of_names {f g : Nat → Nat} {xs : List Nat} (h : xs.map f = xs.map g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.cons.inj h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact hp.1
    · exact ih hp.2 x hm

/-- An accepted per-row multiplicity bounds the cardinality of any
faithful family of actual symmetry permutations. Each symmetry takes an
accepted root to a winning flag. Equality of the images forces agreement
on the entire ordered naming list, which contains all thirteen labels. -/
theorem stabilizer_card_le_checked {b key stab : Nat} {faces : List Triangle}
    (h : multiplicity b faces = some (key,stab)) (hpos : 0 < stab)
    {A : Type*} [Fintype A] (act : A → (Nat ≃ Nat))
    (rep : ∀ a, Relabel b faces faces (act a))
    (faithful : ∀ a d, (∀ v, v < 13 → act a v = act d v) → a = d) :
    Fintype.card A ≤ stab := by
  let flags := faces.flatMap orders
  let cost := score (colorTable b flags)
  let enc := rootedCode flags faces
  change classifyFlags faces.length flags cost enc = some (key,stab) at h
  obtain ⟨k, hsize, t, hselected, henc⟩ := checked_winners h hpos
  let selected := chooseFlags cost flags
  let wins := selected.filter (fun z => enc z == some k)
  change wins.length = stab at hsize
  change t ∈ selected at hselected
  change rootedCode flags faces t = some k at henc
  let image := fun a : A => DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap (act a) t
  have observations (a : A) :
      (∀ z, cost (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap (act a) z) = cost z) ∧
      (∀ z, enc (DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal.triMap (act a) z) = enc z) :=
    transported_observations b (act a) (rep a).labels (rep a).boundary
      (rep a).reorder (rep a).reorder_mem (rep a).faces (rep a).flags
  have member (a : A) : image a ∈ wins := by
    obtain ⟨hm, hscore⟩ := List.mem_filter.mp hselected
    have ht : image a ∈ flags := (rep a).flags.mem_iff.mpr
      (List.mem_map.mpr ⟨t,hm,rfl⟩)
    have hs : image a ∈ selected := List.mem_filter.mpr
      ⟨ht, by simpa only [image,(observations a).1] using hscore⟩
    exact List.mem_filter.mpr ⟨hs, by simp only [image, (observations a).2, enc, henc, beq_self_eq_true]⟩
  have hc : coversLabels (walkNames flags faces t) = true := by
    by_contra hn
    simp [rootedCode, hn] at henc
  have injective : Function.Injective image := by
    intro a d he
    have ha := walkNames_map (act a) (src := flags) (dst := flags)
      (faces := faces) (target := faces) rfl (rep a).flag_mem t
    have hd := walkNames_map (act d) (src := flags) (dst := flags)
      (faces := faces) (target := faces) rfl (rep d).flag_mem t
    have same : (walkNames flags faces t).map (act a) =
        (walkNames flags faces t).map (act d) :=
      ha.symm.trans ((congrArg (walkNames flags faces) he).trans hd)
    exact faithful a d (fun v hv => agree_of_names same v ((coversLabels_iff _).mp hc v hv))
  rw [← hsize]
  exact card_le_of_injected_list image injective wins member

/-- A linear scan of sorted values is sufficient to certify injectivity of
a finite list of integer keys. Equal rooted face sets always have equal compressed keys. -/
def rising : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: rest => decide (a < b) && rising b rest

theorem rising_spec {a : Nat} {ks : List Nat} (h : rising a ks = true) :
    (∀ k ∈ ks, a < k) ∧ ks.Nodup := by
  induction ks generalizing a with
  | nil => simp
  | cons b ks ih =>
    obtain ⟨hab, hnext⟩ := Bool.and_eq_true_iff.mp h
    have hab' : a < b := of_decide_eq_true hab
    obtain ⟨hb, hnd⟩ := ih hnext
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hm
      · exact hab'
      · exact lt_trans hab' (hb k hm)
    · exact List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl b) (hb b hm), hnd⟩

def distinctKeys (ks : List Nat) : Bool :=
  match ks.mergeSort (· ≤ ·) with
  | [] => true
  | k :: rest => rising k rest

theorem distinctKeys_sound {ks : List Nat} (h : distinctKeys ks = true) : ks.Nodup := by
  apply (List.mergeSort_perm ks (· ≤ ·)).nodup_iff.mp
  unfold distinctKeys at h
  cases he : ks.mergeSort (· ≤ ·) with
  | nil => simp
  | cons k rest =>
    rw [he] at h
    obtain ⟨hk, hn⟩ := rising_spec h
    exact List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl k) (hk k hm), hn⟩

end DiskCovering.N13.Lower.Combinatorics.Orbit.Flag
