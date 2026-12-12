module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal

abbrev Tri (V : Type*) := V × V × V

def triMap {V W : Type*} (f : V → W) (t : Tri V) : Tri W := (f t.1, f t.2.1, f t.2.2)

def orders {V : Type*} (t : Tri V) : List (Tri V) :=
  let (a,b,c) := t
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

theorem orders_map {V W : Type*} (f : V → W) (t : Tri V) :
    (orders t).map (triMap f) = orders (triMap f t) := by
  rcases t with ⟨a,b,c⟩
  rfl

theorem tri_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (triMap f) := by
  rintro ⟨a,b,c⟩ ⟨d,e,k⟩ he
  simp only [triMap, Prod.mk.injEq] at he ⊢
  exact ⟨hf he.1, hf he.2.1, hf he.2.2⟩

theorem mapped_mem {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (v : V) (xs : List V) : f v ∈ xs.map f ↔ v ∈ xs := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := List.mem_map.mp h
    exact hf he ▸ hz
  · intro h
    exact List.mem_map_of_mem h

def uniqueValue {V : Type*} [DecidableEq V] : List V → Option V
  | [] => none
  | a :: rest => if rest.all (fun b => decide (b=a)) then some a else none

theorem uniqueValue_some {V : Type*} [DecidableEq V] (xs : List V) (x : V) :
    uniqueValue xs = some x ↔ x ∈ xs ∧ ∀ z ∈ xs, z = x := by
  cases xs with
  | nil => simp [uniqueValue]
  | cons a xs =>
    by_cases hall : xs.all (fun b => decide (b=a)) = true
    · have he (z : V) (hz : z ∈ xs) : z = a := of_decide_eq_true (List.all_eq_true.mp hall z hz)
      constructor
      · intro h
        have ha : a = x := by simpa [uniqueValue,hall] using h
        subst x
        exact ⟨List.mem_cons_self, fun z hz => (List.mem_cons.mp hz).elim id (he z)⟩
      · intro h
        simpa [uniqueValue,hall] using h.2 a List.mem_cons_self
    · constructor
      · simp [uniqueValue,hall]
      · intro h
        exfalso
        apply hall
        apply List.all_eq_true.mpr
        intro z hz
        exact decide_eq_true ((h.2 z (List.mem_cons_of_mem _ hz)).trans (h.2 a List.mem_cons_self).symm)

def candidates {V : Type*} [DecidableEq V] (flags : List (Tri V)) (t : Tri V) : List V :=
  (flags.filter fun q => decide (q.1 = t.1 ∧ q.2.1 = t.2.1 ∧ q.2.2 ≠ t.2.2)).map (·.2.2)

theorem mem_candidates {V : Type*} [DecidableEq V] (flags : List (Tri V)) (a b c x : V) :
    x ∈ candidates flags (a,b,c) ↔ (a,b,x) ∈ flags ∧ x ≠ c := by
  constructor
  · intro h
    obtain ⟨⟨u,v,w⟩, hm, hx⟩ := List.mem_map.mp h
    obtain ⟨hm, hs⟩ := List.mem_filter.mp hm
    obtain ⟨hu,hv,hw⟩ := of_decide_eq_true hs
    change u = a at hu
    change v = b at hv
    change w = x at hx
    subst u
    subst v
    subst w
    exact ⟨hm, hw⟩
  · rintro ⟨hm,hx⟩
    exact List.mem_map.mpr ⟨(a,b,x), List.mem_filter.mpr ⟨hm, decide_eq_true ⟨rfl,rfl,hx⟩⟩,rfl⟩

def otherFromFlags {V : Type*} [DecidableEq V] (flags : List (Tri V)) (t : Tri V) : Option V :=
  uniqueValue (candidates flags t)

theorem otherFromFlags_some {V : Type*} [DecidableEq V] (flags : List (Tri V)) (a b c x : V) :
    otherFromFlags flags (a,b,c) = some x ↔
      ((a,b,x) ∈ flags ∧ x ≠ c) ∧ ∀ z, ((a,b,z) ∈ flags ∧ z ≠ c) → z = x := by
  simp only [otherFromFlags, uniqueValue_some, mem_candidates]

/-- Incidence with the other face is intrinsic. The enumerating list may
be permuted, including after a reordering of each source triangle. -/
theorem otherFromFlags_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ≃ W) {source : List (Tri V)} {target : List (Tri W)}
    (hflags : ∀ a b c, (f a,f b,f c) ∈ target ↔ (a,b,c) ∈ source) (t : Tri V) :
    otherFromFlags target (triMap f t) = (otherFromFlags source t).map f := by
  rcases t with ⟨a,b,c⟩
  have hvalid (x : V) : otherFromFlags target (f a,f b,f c) = some (f x) ↔
      otherFromFlags source (a,b,c) = some x := by
    rw [otherFromFlags_some, otherFromFlags_some]
    constructor
    · rintro ⟨⟨hm,hx⟩,hunique⟩
      refine ⟨⟨(hflags _ _ _).mp hm, fun he => hx (congrArg f he)⟩, ?_⟩
      rintro z ⟨hz,hn⟩
      exact f.injective (hunique (f z) ⟨(hflags _ _ _).mpr hz, fun he => hn (f.injective he)⟩)
    · rintro ⟨⟨hm,hx⟩,hunique⟩
      refine ⟨⟨(hflags _ _ _).mpr hm, fun he => hx (f.injective he)⟩, ?_⟩
      rintro z ⟨hz,hn⟩
      obtain ⟨w,rfl⟩ := f.surjective z
      exact congrArg f (hunique w ⟨(hflags _ _ _).mp hz, fun he => hn (congrArg f he)⟩)
  change otherFromFlags target (f a,f b,f c) = (otherFromFlags source (a,b,c)).map f
  cases hs : otherFromFlags source (a,b,c) with
  | some x => exact (hvalid x).mpr hs
  | none =>
    cases ht : otherFromFlags target (f a,f b,f c) with
    | none => rfl
    | some y =>
      obtain ⟨x,rfl⟩ := f.surjective y
      have := (hvalid x).mp ht
      simp [hs] at this

structure State (V : Type*) where
  names : List V
  seen : List (Tri V)
  faces : Nat
  queue : List (Tri V)

def transfer {V W : Type*} (f : V → W) (s : State V) : State W :=
  ⟨s.names.map f, s.seen.map (triMap f), s.faces, s.queue.map (triMap f)⟩

def start {V : Type*} (t : Tri V) : State V :=
  let (a,b,c) := t
  ⟨[a,b,c], orders t, 1, [(a,b,c),(b,c,a),(c,a,b)]⟩

theorem start_map {V W : Type*} (f : V → W) (t : Tri V) :
    transfer f (start t) = start (triMap f t) := by
  rcases t with ⟨a,b,c⟩
  rfl

def step {V : Type*} [DecidableEq V] (other : Tri V → Option V) (s : State V) : State V :=
  match s.queue with
  | [] => s
  | (a,b,c) :: rest =>
    match other (a,b,c) with
    | none => {s with queue := rest}
    | some x =>
      if (a,b,x) ∈ s.seen then {s with queue := rest}
      else
        let ns := if x ∈ s.names then s.names else s.names ++ [x]
        ⟨ns, orders (a,b,x) ++ s.seen, s.faces+1, rest ++ [(b,x,a),(x,a,b)]⟩

theorem step_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {left : Tri V → Option V}
    {right : Tri W → Option W}
    (hside : ∀ t, right (triMap f t) = (left t).map f)
    (s : State V) : step right (transfer f s) = transfer f (step left s) := by
  rcases s with ⟨ns, seen, count, q⟩
  cases q with
  | nil => rfl
  | cons t rest =>
    rcases t with ⟨a,b,c⟩
    have hside' : right (f a,f b,f c) = (left (a,b,c)).map f := hside (a,b,c)
    cases hs : left (a,b,c) with
    | none => simp [step, transfer, triMap, hs, hside']
    | some x =>
      have hseen : (f a,f b,f x) ∈ seen.map (triMap f) ↔ (a,b,x) ∈ seen :=
        mapped_mem (tri_injective hf) (a,b,x) seen
      by_cases ht : (a,b,x) ∈ seen
      · simp [step, transfer, triMap, hs, hside', ht, hseen]
      · by_cases hn : x ∈ ns
        · simp [step, transfer, triMap, hs, hside', ht, hseen, hn, mapped_mem hf, orders]
        · simp [step, transfer, triMap, hs, hside', ht, hseen, hn, mapped_mem hf, orders]

def run {V : Type*} [DecidableEq V] (other : Tri V → Option V) : Nat → State V → State V
  | 0, s => s
  | n+1, s => run other n (step other s)

theorem run_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {left : Tri V → Option V}
    {right : Tri W → Option W} (hside : ∀ t, right (triMap f t) = (left t).map f)
    (n : Nat) (s : State V) : run right n (transfer f s) = transfer f (run left n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [run, step_map hf hside, ih]

/-- A label assigned by first encounter is unchanged by any injective change
of names. Its value for an absent vertex is the list length in both frames. -/
def number {V : Type*} [DecidableEq V] (v : V) : List V → Nat
  | [] => 0
  | a :: xs => if v = a then 0 else number v xs + 1

theorem number_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (v : V) (xs : List V) :
    number (f v) (xs.map f) = number v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases he : v = a
    · simp [number, he]
    · have hne : f v ≠ f a := fun h => he (hf h)
      simp [number, he, hne, ih]

end DiskCovering.N13.Lower.Combinatorics.Orbit.Traversal
