module

public import DiskCovering.N29.Lower.B17.SectorCascade
public import DiskCovering.N29.Lower.B17.SectorProbe

@[expose] public section

/-! A word can use several different sector templates, each installed on its
own true rod graph with its own initial chord, in the same lifted cycle. The
slice certificates depend only on the source template. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

structure Recipe where
  span : Nat
  firstLegs : Nat
  slices : List Slice
  deriving Inhabited, Repr

structure Ticket where
  recipe : Nat
  points : Embedding
  initialPath : Nat
  deriving Inhabited, Repr

def first (r : Recipe) (path : Nat) : Initial := if r.firstLegs=0 then .gaps else .chord r.firstLegs path

def stages (M : Embedding) (ss : List Slice) : List Stage := ss.map fun s => ⟨s,M,false⟩

def checked (r : Recipe) : Bool := linked r.span (firstUpper r.span (first r 0)) (stages #[] r.slices)

def final (r : Recipe) : ℚ := finalUpper (firstUpper r.span (first r 0)) (stages #[] r.slices)

private theorem linked_invariant (k : Nat) (u : ℚ) (xs : List Slice) (M : Embedding) :
    linked k u (stages M xs) = linked k u (stages #[] xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons s ss ih =>
    change (_ && _ && linked k s.lo (stages M ss)) = (_ && _ && linked k s.lo (stages #[] ss))
    rw [ih]

private theorem final_invariant (u : ℚ) (xs : List Slice) (M : Embedding) :
    finalUpper u (stages M xs) = finalUpper u (stages #[] xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons s ss ih => exact ih s.lo

private theorem first_invariant (r : Recipe) (v : Nat) :
    firstUpper r.span (first r v) = firstUpper r.span (first r 0) := by
  by_cases e : r.firstLegs=0 <;> simp [first,firstUpper,e]

def placed (r : Recipe) (ticket : Ticket) (es : List (Nat × Nat)) (start : Nat) : Bool :=
  initialCheck es start r.span (first r ticket.initialPath) &&
    (stages ticket.points r.slices).all (fitted es start)

theorem bound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (r : Recipe) (ticket : Ticket)
    (es : List (Nat × Nat)) (start : Nat)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : checked r = true)
    (inst : placed r ticket es start = true) : u (start+r.span)-u start ≤ (final r:ℝ) := by
  obtain ⟨hi,installed⟩ := Bool.and_eq_true_iff.mp inst
  have lnk : linked r.span (firstUpper r.span (first r ticket.initialPath)) (stages ticket.points r.slices)=true := by
    rw [first_invariant,linked_invariant]
    exact cert
  have lim := arc_upper h es start r.span _ (stages ticket.points r.slices) edges disk hi lnk installed
  rwa [final_invariant,first_invariant] at lim

def recipeOf (recipes : Array Recipe) (tickets : Array Ticket) (q : Step) :=
  recipes.getD (tickets.getD q.ref default).recipe default

def chargeWith (recipes : Array Recipe) (tickets : Array Ticket) (q : Step) : ℚ :=
  if q.kind=12 then final (recipeOf recipes tickets q) else charge q

def chargeSum (recipes : Array Recipe) (tickets : Array Ticket) (s : List Step) : ℚ :=
  (s.map (chargeWith recipes tickets)).sum

def verifyStep (recipes : Array Recipe) (tickets : Array Ticket) (paths : Array Nat)
    (es : List (Nat × Nat)) (start : Nat) (q : Step) : Bool :=
  if q.kind=12 then
    let ticket := tickets.getD q.ref default
    let r := recipeOf recipes tickets q
    decide (q.ref<tickets.size ∧ ticket.recipe<recipes.size ∧ q.span=r.span) && placed r ticket es start
  else stepWith probeMaps paths es start q

def chain (recipes : Array Recipe) (tickets : Array Ticket) (paths : Array Nat) (es : List (Nat × Nat)) :
    Nat → List Step → Bool
  | _,[] => true
  | start,s::ss => verifyStep recipes tickets paths es start s && chain recipes tickets paths es (start+s.span) ss

theorem chain_upper {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (disk : ∀ j, sqNorm (p j) ≤ 1)
    (recipes : Array Recipe) (tickets : Array Ticket) (paths : Array Nat) (es : List (Nat × Nat))
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (all : ∀ j : Fin recipes.size, checked recipes[j] = true)
    (start : Nat) (ss : List Step) (ok : chain recipes tickets paths es start ss = true) :
    u (start+segmentSpan ss)-u start ≤ (chargeSum recipes tickets ss:ℝ) := by
  induction ss generalizing start with
  | nil => simp [chargeSum,segmentSpan]
  | cons s ss ih =>
    obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp ok
    have after := ih _ tail
    have now : u (start+s.span)-u start ≤ (chargeWith recipes tickets s:ℝ) := by
      by_cases c : s.kind=12
      · simp only [verifyStep,ite_eq_left c,Bool.and_eq_true,decide_eq_true_eq] at valid
        obtain ⟨⟨_,index,span⟩,primitive⟩ := valid
        let j : Fin recipes.size := ⟨(tickets.getD s.ref default).recipe,index⟩
        have recipeEq : recipeOf recipes tickets s = recipes[j] := by
          exact (Array.getElem_eq_getD default).symm
        rw [chargeWith,ite_eq_left c,span]
        exact bound h _ _ es start edges disk (recipeEq.symm ▸ all j) primitive
      · rw [chargeWith,ite_eq_right c]
        exact step_bound probeMaps paths h disk es (by norm_num [upperBound]) edges start s
          (by simpa only [verifyStep,ite_eq_right c] using valid)
    simp only [chargeSum,segmentSpan] at after
    simp only [chargeSum,segmentSpan,List.map_cons,List.sum_cons,Rat.cast_add]
    rw [← Nat.add_assoc]
    linarith only [now,after]

theorem excludes {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (disk : ∀ j, sqNorm (p j) ≤ 1)
    (recipes : Array Recipe) (tickets : Array Ticket) (paths : Array Nat) (es : List (Nat × Nat))
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (all : ∀ j : Fin recipes.size, checked recipes[j] = true)
    (start : Nat) (ss : List Step) (ok : chain recipes tickets paths es start ss = true)
    (short : (segmentSpan ss=17 ∧ chargeSum recipes tickets ss<1) ∨
      (segmentSpan ss=34 ∧ chargeSum recipes tickets ss<2)) : False := by
  have b := chain_upper h disk recipes tickets paths es edges all start ss ok
  rcases short with ⟨sp,c⟩ | ⟨sp,c⟩
  · rw [sp,h.period] at b
    have c' : (chargeSum recipes tickets ss:ℝ)<1 := by exact_mod_cast c
    linarith
  · rw [sp,show start+34=(start+17)+17 by omega,h.period,h.period] at b
    have c' : (chargeSum recipes tickets ss:ℝ)<2 := by exact_mod_cast c
    linarith

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff
