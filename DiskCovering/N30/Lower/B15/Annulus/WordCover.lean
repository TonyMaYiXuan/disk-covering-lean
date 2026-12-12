module

public import DiskCovering.N30.Lower.B15.Annulus.AnchorFloor
public import DiskCovering.N30.Lower.B15.Annulus.Choices8
public import DiskCovering.N30.Lower.B15.Annulus.Choices9
public import DiskCovering.N30.Lower.B15.Annulus.Choices10
public import DiskCovering.N30.Lower.B15.Annulus.Choices11
public import DiskCovering.N30.Lower.B15.Annulus.Choices12

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus
open Geometry.Basic (length)

/-- Every original ordered shell word exposes a certified annular shape
or one of the two residual physical K11 rings. -/
theorem receiver_cover (w : List Nat) (hk : w.length=11 ∨ w.length=12)
    (hs : w.sum=15) (hd : ∀ d ∈ w, d≤2) : Resolved w := by
  rcases hk with hk | hk
  · exact choices_sound 11 _ Choices11.accepted w hk hs hd
  · exact choices_sound 12 _ Choices12.accepted w hk hs hd

/-- All true ordered words of length at most ten have an original priced
window. A complete alternating ten-shell cycle uses its eighteen central
faces jointly with the seventy-five physical rods of the same annulus. -/
theorem short_cover (w : List ℕ) (small : w.length≤10) (total : w.sum=15)
    (bound : ∀ d∈w,d≤2) : ∃ i : Fin 176,∃ b r,Fits w (entry i).word b r := by
  have upper (v : List ℕ) (h : ∀ x∈v,x≤2) : v.sum≤2*v.length := by
    induction v with
    | nil => simp
    | cons x v ih =>
      have first:=h x List.mem_cons_self
      have rest:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons]
      omega
  have lower:=upper w bound
  have cases : w.length=8 ∨ w.length=9 ∨ w.length=10:=by omega
  have answer : Resolved w:=by
    rcases cases with h|h|h
    · exact choices_sound 8 _ Choices8.accepted w h total bound
    · exact choices_sound 9 _ Choices9.accepted w h total bound
    · exact choices_sound 10 _ Choices10.accepted w h total bound
  rcases answer with hit|⟨b,r,hit⟩|⟨b,r,hit⟩
  · exact hit
  · have e:=hit.2.1 (by decide : full firstResidual=true)
    have len : firstResidual.length=11:=by decide
    omega
  · have e:=hit.2.1 (by decide : full secondResidual=true)
    have len : secondResidual.length=11:=by decide
    omega

end DiskCovering.N30.Lower.B15.Annulus
