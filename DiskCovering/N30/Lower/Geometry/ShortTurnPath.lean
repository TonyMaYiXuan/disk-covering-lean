module

public import DiskCovering.Geometry.Basic.PrincipalAngleLift

@[expose] public section

/-! A finite path of actual nonzero points has an integer angular jump
relative to the principal endpoint turn. A strict bound below one full
turn proves that integer is zero. The lift is constructed from the same
points; no independent angle branch or winding premise is supplied. -/
namespace DiskCovering.N30.Lower.Geometry.ShortTurnPath
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Basic.PrincipalAngleLift DiskCovering.Geometry.Basic.SignedAngle
open scoped BigOperators
noncomputable section

theorem prefix_sub_turn_integer {p:ℕ→Point} {n:ℕ}
    (hp:∀i,i≤n→0<length (p i)) :
    ∃k:ℤ,«prefix» p n-DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)=(k:ℝ) := by
  let L:=DiskCovering.Geometry.Basic.PrincipalAngleLift.actual p hp
  obtain ⟨k,hk⟩:=L.chord_integer (i:=0) (j:=n) (by omega) le_rfl
    (hp 0 (by omega)) (hp n le_rfl)
  have ht:=L.total
  refine ⟨-k,?_⟩
  push_cast
  linarith

theorem prefix_abs_le {p:ℕ→Point} {n:ℕ} {F:ℝ}
    (he:∀i,i<n→|DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1))|≤F) :
    |«prefix» p n|≤(n:ℝ)*F := by
  unfold «prefix»
  calc
    _≤∑i∈Finset.range n,|DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑i∈Finset.range n,F :=
      Finset.sum_le_sum (fun i hi=>he i (Finset.mem_range.mp hi))
    _=(n:ℝ)*F := by simp

theorem prefix_eq_turn {p:ℕ→Point} {n:ℕ} {L G:ℝ}
    (hp:∀i,i≤n→0<length (p i))
    (hpath:|«prefix» p n|≤L) (hend:|DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)|≤G)
    (hsmall:L+G<1) : «prefix» p n=DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n) := by
  obtain ⟨k,hk⟩:=prefix_sub_turn_integer hp
  have hdiff:|«prefix» p n-DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)|<1 := by
    calc
      _=|«prefix» p n+ -DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)| := rfl
      _≤|«prefix» p n|+|-DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)| := abs_add_le _ _
      _≤L+G := by rw [abs_neg]; exact add_le_add hpath hend
      _<1 := hsmall
  rw [hk] at hdiff
  have hr:=abs_lt.mp hdiff
  have hi:(-1:ℤ)<k ∧ k<1 := by exact_mod_cast hr
  have hk0:k=0:=by omega
  rw [hk0,Int.cast_zero] at hk
  linarith

/-- Uniform local edge and endpoint bounds remove every integer jump. -/
theorem prefix_eq_turn_of_edge_bound {p:ℕ→Point} {n:ℕ} {F G:ℝ}
    (hp:∀i,i≤n→0<length (p i))
    (he:∀i,i<n→|DiskCovering.Geometry.Basic.SignedAngle.turn (p i) (p (i+1))|≤F)
    (hend:|DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n)|≤G)
    (hsmall:(n:ℝ)*F+G<1) : «prefix» p n=DiskCovering.Geometry.Basic.SignedAngle.turn (p 0) (p n) :=
  prefix_eq_turn hp (prefix_abs_le he) hend hsmall


end
end DiskCovering.N30.Lower.Geometry.ShortTurnPath
