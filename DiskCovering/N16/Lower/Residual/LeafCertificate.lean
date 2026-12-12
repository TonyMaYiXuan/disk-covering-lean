module

public import DiskCovering.N16.Lower.Classification.CaseRealization
public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Residual.Semantics
public import DiskCovering.N16.Lower.Residual.ArcSemantics

@[expose] public section

namespace DiskCovering.N16.Lower.Residual.Forest
open Exact.Root (ClosedBox)
open Geometry.Basic (dot length)

open DiskCovering.N16.Lower.Classification
noncomputable section

/-- Four finite bounds at the fixed endpoints of one leaf arc. -/
structure Cap.BoundsOn (a : Cap) (lo hi : ℝ) : Prop where
  width : 0 ≤ hi - lo ∧ hi - lo ≤ 1 / 2
  support : (a.offset : ℝ) ≤
    1000 * ((10^15 : ℝ) * Real.cos (Real.pi * (hi - lo)) - 2)
  normal_x : |(a.normal.x : ℝ) - (10^15 : ℝ) *
    Real.cos (2 * Real.pi * ((lo + hi) / 2))| ≤ 1
  normal_y : |(a.normal.y : ℝ) - (10^15 : ℝ) *
    Real.sin (2 * Real.pi * ((lo + hi) / 2))| ≤ 1

theorem Cap.boundsOn_sound (a : Cap) (lo hi : ℝ) (h : a.BoundsOn lo hi) :
    ∀ t, lo ≤ t → t ≤ hi →
      (a.offset : ℝ) ≤ 1000 * dot a.normal.real (unitTurnPoint t) :=
  cap_arc_of_midpoint_bounds lo hi a.normal a.offset
    h.width h.support h.normal_x h.normal_y


def forceCapCoordinate (k : Fin 176) (c : ForceCertificate) (hc : c.Valid)
    (hb : c.boundary = Classification.Input.caseBoundary k) (i : Fin c.caps.length) :
    Fin (Classification.Input.caseBoundary k) :=
  ⟨i.val + 1, by
    have hlen := hc.2.2.2.1
    have hi := i.isLt
    omega⟩

/-- All fields are finite conditions on the chosen box and force record.
No field asserts a conclusion for arbitrary angles or geometric realizations. -/
structure LeafCertificateFacts (k : Fin 176)
    (box : ClosedBox (Classification.Input.caseBoundary k)) (c : ForceCertificate) : Prop where
  valid : c.Valid
  boundary : c.boundary = Classification.Input.caseBoundary k
  rods : ∀ e ∈ c.rods,
    ∃ a ∈ auxiliary (Classification.Input.caseBoundary k) (Classification.Input.caseFaces k),
      e.source = a.1 ∧ e.target = a.2
  caps : ∀ i : Fin c.caps.length,
    (c.caps.get i).BoundsOn
      (box.lower (forceCapCoordinate k c valid boundary i))
      (box.upper (forceCapCoordinate k c valid boundary i))

theorem LeafCertificateFacts.cap_semantics
    {k : Fin 176} {box : ClosedBox (Classification.Input.caseBoundary k)}
    {c : ForceCertificate} (h : LeafCertificateFacts k box c)
    (u : Fin 16 → ℝ) (z : ℕ → Point) (ρ : ℝ)
    (hcase : CaseRealization k u z ρ)
    (hbox : box.Contains (caseBoundaryRestriction k u)) :
    ∀ i : Fin c.caps.length,
      ((c.caps.get i).offset : ℝ) ≤
        1000 * dot (c.caps.get i).normal.real (z (i.val + 1)) := by
  intro i
  let j := forceCapCoordinate k c h.valid h.boundary i
  let jj : Fin 16 := ⟨j.val, lt_of_lt_of_le j.isLt (case_boundary_le_sixteen k)⟩
  have hp : z (i.val + 1) = unitTurnPoint (caseBoundaryRestriction k u j) :=
    hcase.2.2.1 jj j.isLt
  rw [hp]
  exact (c.caps.get i).boundsOn_sound _ _ (h.caps i) _ (hbox j).1 (hbox j).2

end
end DiskCovering.N16.Lower.Residual.Forest
