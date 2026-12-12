module

public import DiskCovering.N29.Lower.B17.SectorReflection

@[expose] public section

/-! Consecutive affine exclusions squeeze the actual arc through the complete
list of original slices. The first upper bound comes from all its actual
gaps or one explicit physical short chord. Each stage reuses the common
directed sector, and can re-embed its local linear rows. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

inductive Initial where
  | gaps
  | chord (legs packed : Nat)
  deriving Repr, Inhabited

def firstUpper (k : Nat) : Initial → ℚ
  | .gaps => (k : ℚ)*turnCap
  | .chord legs _ => cost legs

def initialCheck (es : List (Nat × Nat)) (start k : Nat) : Initial → Bool
  | .gaps => true
  | .chord legs packed => trace #[packed] es [(k,legs)] start (if legs=2 then 1 else 65536)

private theorem initial_sound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (es : List (Nat × Nat)) (start k : Nat) (a : Initial)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (ok : initialCheck es start k a = true) : u (start+k)-u start ≤ (firstUpper k a : ℝ) := by
  cases a with
  | gaps => simpa [firstUpper] using (lift_span h start k).2
  | chord legs packed =>
    have b := trace_sound h (by norm_num [upperBound] : 0 ≤ (upperBound:ℝ)) le_rfl edges
      [(k,legs)] start _ ok
    simpa [spanTotal,costTotal,firstUpper] using b

structure Stage where
  slice : Slice
  embedding : Embedding
  reflected : Bool
  deriving Inhabited, Repr

def linked (k : Nat) : ℚ → List Stage → Bool
  | _,[] => true
  | u,s::ss => decide (s.slice.span=k ∧ s.slice.hi=u ∧ s.slice.lo<u) &&
      checks s.slice && linked k s.slice.lo ss

def fitted (es : List (Nat × Nat)) (start : Nat) (s : Stage) : Bool :=
  if s.reflected then places s.slice s.embedding (reverseEdges (start+s.slice.span) es) 0
  else places s.slice s.embedding es start

def finalUpper : ℚ → List Stage → ℚ
  | u,[] => u
  | _,s::ss => finalUpper s.slice.lo ss

private theorem cascade_bound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (es : List (Nat × Nat)) (start k : Nat) (stages : List Stage)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (initial : ℚ)
    (hi : u (start+k)-u start ≤ (initial:ℝ)) (shape : linked k initial stages = true)
    (mapping : stages.all (fitted es start) = true) :
    u (start+k)-u start ≤ (finalUpper initial stages : ℝ) := by
  induction stages generalizing initial with
  | nil => exact hi
  | cons s ss ih =>
    obtain ⟨phase,tail⟩ := Bool.and_eq_true_iff.mp shape
    obtain ⟨matching,sound⟩ := Bool.and_eq_true_iff.mp phase
    obtain ⟨span,upp,_⟩ := of_decide_eq_true matching
    have atS := List.all_eq_true.mp mapping s (by simp)
    have mapped := List.all_eq_true.mpr (fun x (hx : x ∈ ss) =>
      List.all_eq_true.mp mapping x (by simp [hx]))
    apply ih s.slice.lo _ tail mapped
    by_contra! bad
    have range : (s.slice.lo:ℝ) ≤ u (start+s.slice.span)-u start ∧
        u (start+s.slice.span)-u start ≤ (s.slice.hi:ℝ) := by rw [span,upp]; exact ⟨bad.le,hi⟩
    cases e : s.reflected with
    | false =>
      exact excluded h s.slice s.embedding es start edges disk sound (by simpa [fitted,e] using atS) range
    | true =>
      exact excluded_reversed h s.slice s.embedding es start edges disk sound (by simpa [fitted,e] using atS) range

theorem arc_upper {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (es : List (Nat × Nat)) (start k : Nat) (initial : Initial) (stages : List Stage)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1) (prior : initialCheck es start k initial = true)
    (certificates : linked k (firstUpper k initial) stages = true)
    (mapping : stages.all (fitted es start) = true) :
    u (start+k)-u start ≤ (finalUpper (firstUpper k initial) stages : ℝ) :=
  cascade_bound h es start k stages edges disk _ (initial_sound h es start k initial edges prior) certificates mapping

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
