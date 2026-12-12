module

public import DiskCovering.N29.Lower.Residual.Orbit00Winding
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver

def mirror (p : Point) : Point := (p.1,-p.2)

theorem mirror_rotate_reverse (p : Point) (u : ℝ) :
    mirror p=DiskCovering.N29.Lower.Residual.Receiver00.rotate u (mirror (DiskCovering.N29.Lower.Residual.Receiver00.rotate u p)) := by
  have h := Real.sin_sq_add_cos_sq u
  have hx := congrArg (fun a : ℝ => a*p.1) h
  have hy := congrArg (fun a : ℝ => a*p.2) h
  ext <;> dsimp [mirror,DiskCovering.N29.Lower.Residual.Receiver00.rotate] <;> nlinarith only [hx,hy]

end DiskCovering.N29.Lower.Residual.Receiver

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical
noncomputable section
def hand (f : Bool) (i : Anchor) : Anchor := if f then -i-1 else i

def orient (f : Bool) (p : Point) := if f then mirror p else p
theorem dist_orient (f : Bool) (p q : Point) : sqDist (orient f p) (orient f q)=sqDist p q := by
  exact Geometry.Basic.OrthogonalPhase.reflected_distance f p q

theorem ordering (f : Bool) (q : Anchor→Point) (g : Anchor→ℝ) (h : OrderedAnchors q g) :
    ∃ G : Anchor→ℝ,OrderedAnchors (fun i => orient f (q (hand f i))) G := by
  cases f with
  | false => exact ⟨g,h⟩
  | true =>
    let t := fun i : Anchor => hand true (next i)
    have bij : Function.Bijective t := by decide
    let e := Equiv.ofBijective t bij
    refine ⟨g ∘ t,fun i => ?_,fun i => h.nonnegative _,fun i => h.capped _,
      (Equiv.sum_comp e g).trans h.degree_one,fun i => ?_⟩
    · simpa [orient,mirror,normSq] using h.unit_length (hand true i)
    · have eq := (by decide : ∀ k,next (hand true (next k))=hand true k) i
      have step := h.transport (t i)
      change q (next (hand true (next i)))=_ at step
      rw [eq] at step
      change mirror (q (t i))=rotate (g (t i)) (mirror (q (hand true i)))
      rw [step]
      exact mirror_rotate_reverse _ _

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
