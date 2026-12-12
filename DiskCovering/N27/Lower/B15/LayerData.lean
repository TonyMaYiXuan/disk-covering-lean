module

public import DiskCovering.N27.Lower.B15.Bundle00
meta import DiskCovering.N27.Lower.B15.Bundle00
public import DiskCovering.N27.Lower.Classification.ShortPathBounds
meta import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace DiskCovering.N27.Lower.B15.Classification.B15LayerData
open scoped BigOperators Matrix
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Classification.ShortPaths

def AllowedChord (w : Fin 15) (a b : Fin 9) : Prop :=
  a ≠ b ∧ next a ≠ b ∧ next b ≠ a ∧
  ∀ u ∈ ({Elimination.Residual.B15SupportTargets.support w (prev a), Elimination.Residual.B15SupportTargets.support w a} : Finset (Fin 15)),
  ∀ v ∈ ({Elimination.Residual.B15SupportTargets.support w (prev b), Elimination.Residual.B15SupportTargets.support w b} : Finset (Fin 15)),
    cyclicSpan u v ≤ 5

def ProperColors (w : Fin 15) (c : Fin 9 → Fin 3) : Prop :=
  ∀ e : Fin 178, pairWord e=w → c (pairEnds e).1 ≠ c (pairEnds e).2

instance (w : Fin 15) (a b : Fin 9) : Decidable (AllowedChord w a b) := by
  unfold AllowedChord; infer_instance
instance (w : Fin 15) (c : Fin 9 → Fin 3) : Decidable (ProperColors w c) := by
  unfold ProperColors; infer_instance

def ChordsComplete : Prop := ∀ w a b, AllowedChord w a b →
  ∃ e : Fin 107, chordWord e=w ∧
    ((chordEnds e=(a,b)) ∨ (chordEnds e=(b,a)))

/-- Native evaluation uses this decision without unfolding it during kernel reflection. -/
opaque ChordsComplete.decision : Decidable ChordsComplete := by
  unfold ChordsComplete
  infer_instance

def checkChords : Bool := @decide ChordsComplete ChordsComplete.decision

def ColorsComplete : Prop := ∀ w c, ProperColors w c →
  ∃ s : Fin 20, ∃ p : Fin 6, stateWord s=w ∧ c=fun j => colorPerm p (colors s j)

opaque ColorsComplete.decision : Decidable ColorsComplete := by
  unfold ColorsComplete
  infer_instance

def checkColors : Bool := @decide ColorsComplete ColorsComplete.decision

def EarsComplete : Prop := ∀ s : Fin 20, ∀ e : Fin 15,
  (∀ j : Fin 9, Elimination.Residual.B15SupportTargets.support (stateWord s) j ≠ e) →
  ∃ r : Fin 122, earState r=s ∧ earOwner r=e

opaque EarsComplete.decision : Decidable EarsComplete := by
  unfold EarsComplete
  infer_instance

def checkEars : Bool := @decide EarsComplete EarsComplete.decision

theorem chords_checked : checkChords=true := by native_decide

private theorem chords_decided : ChordsComplete :=
  @of_decide_eq_true ChordsComplete ChordsComplete.decision chords_checked

theorem colors_checked : checkColors=true := by native_decide

private theorem colors_decided : ColorsComplete :=
  @of_decide_eq_true ColorsComplete ColorsComplete.decision colors_checked

theorem ears_checked : checkEars=true := by native_decide

private theorem ears_decided : EarsComplete :=
  @of_decide_eq_true EarsComplete EarsComplete.decision ears_checked

theorem chords_complete (w : Fin 15) (a b : Fin 9) (h : AllowedChord w a b) :
    ∃ e : Fin 107, chordWord e=w ∧ (chordEnds e=(a,b) ∨ chordEnds e=(b,a)) := by
  exact chords_decided w a b h

theorem colors_complete (w : Fin 15) (c : Fin 9 → Fin 3) (h : ProperColors w c) :
    ∃ s : Fin 20, ∃ p : Fin 6, stateWord s=w ∧ c=fun j => colorPerm p (colors s j) := by
  exact colors_decided w c h

theorem ears_complete (s : Fin 20) (e : Fin 15)
    (h : ∀ j : Fin 9, Elimination.Residual.B15SupportTargets.support (stateWord s) j ≠ e) :
    ∃ r : Fin 122, earState r=s ∧ earOwner r=e := by
  exact ears_decided s e h

theorem colorPerm_bijective (p : Fin 6) : Function.Bijective (colorPerm p) := by
  have h : ∀ p : Fin 6, Function.Bijective (colorPerm p) := by native_decide
  exact h p

theorem colors_surjective (s : Fin 20) : Function.Surjective (colors s) := by
  have h : ∀ s : Fin 20, Function.Surjective (colors s) := by native_decide
  exact h s

theorem switch_complete (s : Fin 20) (j : Fin 9) :
    colors s (prev j) ≠ colors s j ↔ ∃ t : Fin 3, switches s t=j := by
  have h : ∀ s : Fin 20, ∀ j : Fin 9,
    colors s (prev j) ≠ colors s j ↔ ∃ t : Fin 3, switches s t=j := by native_decide
  exact h s j

theorem switches_injective (s : Fin 20) : Function.Injective (switches s) := by
  have h : ∀ s : Fin 20, Function.Injective (switches s) := by native_decide
  exact h s

theorem coreChoice_state (s : Fin 20) (k : Fin 4) : coreState (coreChoice s k)=s := by
  have h : ∀ s : Fin 20, ∀ k : Fin 4, coreState (coreChoice s k)=s := by native_decide
  exact h s k

theorem proper_colors_surjective (w : Fin 15) (c : Fin 9 → Fin 3)
    (h : ProperColors w c) : Function.Surjective c := by
  obtain ⟨s,p,_,rfl⟩ := colors_complete w c h
  exact (colorPerm_bijective p).2.comp (colors_surjective s)



end DiskCovering.N27.Lower.B15.Classification.B15LayerData
