module

public import DiskCovering.N27.Lower.Posterior.Check
public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Sound
public import DiskCovering.N27.Lower.Residual.PhaseCyclicBounds
public import DiskCovering.N27.Lower.PhaseClosure.FramedSourceFamily

@[expose] public section

namespace DiskCovering.N27.Posterior

open Residual PhaseClosure PhaseClosure.CompactOrdinaryKernel

theorem checkedPiece_eq {n : Nat} (p : TypedPacked n) (target : ℚ) :
    checkedPiece p target = p.packed.check target := by
  by_cases h : n=15 ∨ n=16
  · rw [checkedPiece, ite_eq_left h]
    apply PhaseBatchReplay.check_eq
    rcases h with rfl | rfl
    · exact SourcePathDomain.Cyclic.check_sixteen
    · exact PhaseBatch.check_seventeen
  · simp only [checkedPiece, ite_eq_right h]

def KeyExcluded (n key : Nat) : Prop :=
  ∀ d : Data, CompactSources.ordinaryData (n+1) key = some d →
    FramedSourceFamily.Excluded n d

theorem ordinary_excluded {n : Nat} (key : Nat) (ref : Data) (p : TypedPacked n)
    (h : entryCheck (key, ref, [p]) = true) : FramedSourceFamily.Excluded n ref := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  change (decide (p.source = ref ∧ p.cutRows = 0) && checkedPiece p (upperRadiusQ^2)) = true at hp
  rw [checkedPiece_eq] at hp
  obtain ⟨he, hn⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
  have hx : FramedSourceFamily.Excluded n p.source :=
    FramedSourceFamily.ordinary p.packed (Bool.and_eq_true_iff.mp hp).2 hn
  rw [← he]
  intro R C hcount frame hframe I
  exact hx C hcount frame hframe I

theorem key_of_checked {n : Nat} {rows : List (Entry n)}
    (hc : rows.all entryCheck = true) {key : Nat} (hk : key ∈ ordinaryKeys rows) :
    KeyExcluded n key := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
  obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
  rcases r with ⟨k, ref, parts⟩
  change (parts.length == 1) = true at hs
  have hh := List.all_eq_true.mp hc _ hr
  intro d hd
  cases parts with
  | nil => simp at hs
  | cons p ps =>
    cases ps with
    | cons q qs => simp at hs
    | nil =>
      have hbind := (Bool.and_eq_true_iff.mp hh).1
      change (match CompactSources.ordinaryData (n+1) k with
        | none => true | some found => decide (ref = found)) = true at hbind
      change CompactSources.ordinaryData (n+1) k = some d at hd
      rw [hd] at hbind
      have he : ref = d := of_decide_eq_true hbind
      rw [← he]
      intro R C hcount frame hframe I
      exact ordinary_excluded k ref p hh C hcount frame hframe I

abbrev KeyBlock (n : Nat) := { keys : List Nat // ∀ k ∈ keys, KeyExcluded n k }

def checkedKeys (n : Nat) (code : String) (keys : List Nat)
    (h : accepts n code keys = true) : KeyBlock n := by
  refine ⟨keys, ?_⟩
  intro k hk
  cases hp : readBlock n code with
  | none => simp [accepts, hp] at h
  | some rows =>
    rw [accepts, hp] at h
    obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp h
    have eqKeys : ordinaryKeys rows = keys := of_decide_eq_true he
    exact key_of_checked hc (eqKeys.symm ▸ hk)

def joinKeys {n : Nat} (xs : List (KeyBlock n)) : KeyBlock n :=
  ⟨xs.flatMap Subtype.val, by
    intro k hk
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hk
    exact b.property k hb⟩

end DiskCovering.N27.Posterior
