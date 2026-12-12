module

public import DiskCovering.N16.Lower.Classification.TwoCoreWActual

@[expose] public section

/-! A unit-fan price applies in either orientation of the actual core
ring. Its two supporting faces justify reversal of the principal angles. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_face_increment_swap (ρ : ℝ) (s : TwoCoreInput ρ)
    (b : Fin s.B) (u v : Fin 16) (h : Fin s.faces.length)
    (hb : b.val ∈ faceVertices (s.faces.get h))
    (hu : u.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) :
    signedIncrement (s.centers u) (s.centers v) =
      -signedIncrement (s.centers v) (s.centers u) := by
  have hu0 := pointComplex_ne_zero (twoCore_face_site_nonzero ρ s b u h hb hu)
  have hzero : signedIncrement (s.centers u) (s.centers u) = 0 := by
    simp [signedIncrement,hu0]
  have hturn := twoCore_face_detour ρ s b u v u h hb hu hv hu
  rw [hzero] at hturn
  linarith

/-- `W` with right guard first in the core orientation and left guard
second. The width still belongs to the original left/right anchor pair. -/
theorem twoCore_unit_fan_W_price_reverse (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (u v w : Fin 16) (h₁ h₂ h₃ : Fin s.faces.length)
    (h₁c : ic.val ∈ faceVertices (s.faces.get h₁))
    (h₁u : u.val ∈ faceVertices (s.faces.get h₁))
    (h₁v : v.val ∈ faceVertices (s.faces.get h₁))
    (h₂b : ib.val ∈ faceVertices (s.faces.get h₂))
    (h₂c : ic.val ∈ faceVertices (s.faces.get h₂))
    (h₂v : v.val ∈ faceVertices (s.faces.get h₂))
    (h₃b : ib.val ∈ faceVertices (s.faces.get h₃))
    (h₃v : v.val ∈ faceVertices (s.faces.get h₃))
    (h₃w : w.val ∈ faceVertices (s.faces.get h₃))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hbranch : a < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨ic.val+1,by omega⟩ -
      s.boundary.angle ⟨ib.val,by omega⟩) = Real.cos (2*Real.pi*a)) :
    |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| <
        2*Real.pi*(10628/10000-3*a) := by
  have h1 := twoCore_face_increment_swap ρ s ic u v h₁ h₁c h₁u h₁v
  have h2 := twoCore_face_increment_swap ρ s ib v w h₃ h₃b h₃v h₃w
  have hp := twoCore_unit_fan_W_price ρ s ib ic w v u h₃ h₂ h₁
    h₃b h₃w h₃v h₂b h₂c h₂v h₁c h₁v h₁u a ha0 ha1 hbranch hangle
  have he : signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w) =
    -(signedIncrement (s.centers w) (s.centers v) +
      signedIncrement (s.centers v) (s.centers u)) := by linarith
  rw [he,abs_neg]
  exact hp

/-- The same reversal preserves the L net price. -/
theorem twoCore_unit_fan_L_price_reverse (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (u v w : Fin 16) (h₁ h₂ h₃ : Fin s.faces.length)
    (h₁c : ic.val ∈ faceVertices (s.faces.get h₁))
    (h₁u : u.val ∈ faceVertices (s.faces.get h₁))
    (h₁v : v.val ∈ faceVertices (s.faces.get h₁))
    (h₂b : ib.val ∈ faceVertices (s.faces.get h₂))
    (h₂c : ic.val ∈ faceVertices (s.faces.get h₂))
    (h₂v : v.val ∈ faceVertices (s.faces.get h₂))
    (h₃b : ib.val ∈ faceVertices (s.faces.get h₃))
    (h₃v : v.val ∈ faceVertices (s.faces.get h₃))
    (h₃w : w.val ∈ faceVertices (s.faces.get h₃)) :
    |signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w)| <
        2*Real.pi*(5266/10000-(3/5)*(twoCoreArc ρ s ib+twoCoreArc ρ s ic)) := by
  have h1 := twoCore_face_increment_swap ρ s ic u v h₁ h₁c h₁u h₁v
  have h2 := twoCore_face_increment_swap ρ s ib v w h₃ h₃b h₃v h₃w
  have hp := twoCore_unit_fan_net_price ρ s ib ic w v u h₃ h₂ h₁
    h₃b h₃w h₃v h₂b h₂c h₂v h₁c h₁v h₁u
  have he : signedIncrement (s.centers u) (s.centers v) +
      signedIncrement (s.centers v) (s.centers w) =
    -(signedIncrement (s.centers w) (s.centers v) +
      signedIncrement (s.centers v) (s.centers u)) := by linarith
  rw [he,abs_neg]
  exact hp

end
end DiskCovering.N16.Lower.Classification
