module

public import DiskCovering.N29.Lower.B17.SectorTariff
public import DiskCovering.N29.Lower.B17.RadialChord

@[expose] public section

/-! Several original arc prices can be spent on the same circuit. Each local
price may independently count its shell path forwards or backwards. The
eight-rod refinement has three actual paths meeting at one middle vertex. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

structure Ticket where
  which : Nat
  localPrice : DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.Ticket
  reverse : Bool
  deriving Repr, Inhabited

structure Data where
  recipes : Array DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.Recipe
  tickets : Array Ticket
  radiusPaths : Array DiskCovering.N29.Lower.B17.B17Unit22.RadialChord.Witness
  chords : Array Nat
  deriving Repr, Inhabited

def recipeOf (data : Data) (ticket : Ticket) := data.recipes.getD ticket.which default

def boundValue (data : Data) (s : Step) : ℚ :=
  if s.kind=14 then DiskCovering.N29.Lower.B17.B17Unit22.RadialChord.tariff else if s.kind=12 then
    DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.final (recipeOf data (data.tickets.getD s.ref default)) else charge s

def installed (es : List (Nat × Nat)) (start : Nat) (r : DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.Recipe) (t : Ticket) : Bool :=
  if t.reverse then DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.placed r t.localPrice (reverseEdges (start+r.span) es) 0
  else DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.placed r t.localPrice es start

def checkStep (data : Data) (es : List (Nat × Nat)) (start : Nat) (s : Step) : Bool :=
  if s.kind=14 then DiskCovering.N29.Lower.B17.B17Unit22.RadialChord.check (data.radiusPaths.getD s.ref default) es start s.span
  else if s.kind=12 then
    let t := data.tickets.getD s.ref default
    let r := recipeOf data t
    decide (s.ref<data.tickets.size ∧ t.which<data.recipes.size ∧ s.span=r.span) && installed es start r t
  else stepWith probeMaps data.chords es start s

private theorem local_bound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (r : DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.Recipe) (t : Ticket) (es : List (Nat × Nat)) (start : Nat)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked r=true)
    (ok : installed es start r t=true) : u (start+r.span)-u start ≤ (DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.final r:ℝ) := by
  cases rev : t.reverse with
  | false => exact DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.bound h r t.localPrice es start edges disk cert (by simpa [installed,rev] using ok)
  | true =>
    let n := start+r.span
    have disk' (j : Nat) : sqNorm (reversePoints n p j) ≤ 1 := by
      rw [reversePoints,Geometry.Basic.OrthogonalPhase.reflect_norm]
      exact disk _
    have b := DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.bound (reversed_lift h n) r t.localPrice (reverseEdges n es) 0
      (reversed_edges n es edges) disk' cert (by simpa [installed,rev,n] using ok)
    simpa only [n,Nat.zero_add,reversed_span h] using b

theorem bound_step {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (data : Data)
    (es : List (Nat × Nat)) (start : Nat) (s : Step)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : ∀ j : Fin data.recipes.size, DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked data.recipes[j]=true)
    (ok : checkStep data es start s=true) : u (start+s.span)-u start ≤ (boundValue data s:ℝ) := by
  by_cases radius : s.kind=14
  · simpa [boundValue,radius] using DiskCovering.N29.Lower.B17.B17Unit22.RadialChord.sound h (data.radiusPaths.getD s.ref default) es start
      s.span edges (by simpa [checkStep,radius] using ok)
  by_cases special : s.kind=12
  · simp only [checkStep,ite_eq_right radius,ite_eq_left special,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,idx,sz⟩,yes⟩ := ok
    let t := data.tickets.getD s.ref default
    let j : Fin data.recipes.size := ⟨t.which,idx⟩
    have ident : recipeOf data t = data.recipes[j] := (Array.getElem_eq_getD default).symm
    have b := local_bound h (recipeOf data t) t es start edges disk (ident.symm ▸ cert j) yes
    simpa only [boundValue,ite_eq_right radius,ite_eq_left special,sz,t] using b
  · simpa [boundValue,radius,special] using step_bound probeMaps data.chords h disk es
      (by norm_num [upperBound]) edges start s (by simpa [checkStep,radius,special] using ok)

def total (data : Data) (xs : List Step) := (xs.map (boundValue data)).sum

def trace (data : Data) (es : List (Nat × Nat)) : Nat → List Step → Bool
  | _,[] => true
  | start,s::ss => checkStep data es start s && trace data es (start+s.span) ss

theorem bound_cycle {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (data : Data)
    (es : List (Nat × Nat)) (start : Nat) (ss : List Step)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : ∀ j : Fin data.recipes.size, DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked data.recipes[j]=true)
    (ok : trace data es start ss=true) : u (start+segmentSpan ss)-u start ≤ (total data ss:ℝ) := by
  induction ss generalizing start with
  | nil => simp [total,segmentSpan]
  | cons q ss ih =>
    obtain ⟨one,after⟩ := Bool.and_eq_true_iff.mp ok
    have now := bound_step h data es start q edges disk cert one
    have tail := ih (start+q.span) after
    simp only [total,segmentSpan,List.map_cons,List.sum_cons,Rat.cast_add] at tail ⊢
    rw [← Nat.add_assoc]
    linarith

theorem excludes {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (data : Data)
    (es : List (Nat × Nat)) (start : Nat) (ss : List Step)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (cert : ∀ j : Fin data.recipes.size, DiskCovering.N29.Lower.B17.B17Unit22.Sector.Tariff.checked data.recipes[j]=true)
    (ok : trace data es start ss=true)
    (short : (segmentSpan ss=17 ∧ total data ss<1) ∨ (segmentSpan ss=34 ∧ total data ss<2)) : False := by
  have b := bound_cycle h data es start ss edges disk cert ok
  rcases short with ⟨len,sum⟩ | ⟨len,sum⟩
  · rw [len,h.period] at b
    have lim : (total data ss:ℝ)<1 := by exact_mod_cast sum
    linarith
  · rw [len,show start+34=(start+17)+17 by omega,h.period,h.period] at b
    have lim : (total data ss:ℝ)<2 := by exact_mod_cast sum
    linarith

end DiskCovering.N29.Lower.B17.B17Unit22.Sector.Mixed
