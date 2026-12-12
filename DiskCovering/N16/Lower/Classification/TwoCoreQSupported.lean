module

public import DiskCovering.N16.Lower.Classification.TwoCoreSupportCapacity
public import DiskCovering.N16.Lower.Classification.TwoCoreQAnchor
public import DiskCovering.N16.Lower.Classification.TwoCoreQEar

@[expose] public section

/-! Q for a core edge whose guard is either endpoint of one actual BB face. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem TwoCoreSupportedCycle.actual_Q_price_from_endpoint {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (edge : Fin n) (left right : Fin s.B) (h : Fin s.faces.length)
    (hleft : left.val ∈ faceVertices (s.faces.get h))
    (hright : right.val ∈ faceVertices (s.faces.get h))
    (hguard : c.guardIndex edge = left ∨ c.guardIndex edge = right)
    (width : ℝ) (h0 : 0 ≤ width) (h1 : width ≤ 1)
    (hbranch : width < 1-21143/100000)
    (hangle : Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
      s.boundary.angle ⟨left.val,by omega⟩) = Real.cos (2*Real.pi*width)) :
    |signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))| <
      2*Real.pi*(865/1000-3*width) := by
  let u := twoCoreInnerSite ρ s n hn edge
  let v := twoCoreInnerSite ρ s n hn (next edge)
  have hu : u.val ∈ faceVertices (s.faces.get (c.face edge)) := by
    rw [c.face_eq edge]
    simp [u]
  have hv : v.val ∈ faceVertices (s.faces.get (c.face edge)) := by
    rw [c.face_eq edge]
    simp [v]
  have hg : (c.guardIndex edge).val ∈ faceVertices (s.faces.get (c.face edge)) := by
    rw [c.face_eq edge]
    simp [TwoCoreSupportedCycle.guardIndex]
  rcases hguard with he | he
  · have hg' : left.val ∈ faceVertices (s.faces.get (c.face edge)) := by simpa [he] using hg
    have hp := twoCore_price_Q_outer_anchors ρ s left right u v (c.face edge) h
      hg' hu hv hleft hright width h0 h1 hbranch hangle
    simpa only [c.point_eq,u,v] using hp
  · have hg' : right.val ∈ faceVertices (s.faces.get (c.face edge)) := by simpa [he] using hg
    have hp := twoCore_price_Q_outer_anchors_right ρ s left right u v (c.face edge) h
      hg' hu hv hleft hright width h0 h1 hbranch hangle
    simpa only [c.point_eq,u,v] using hp

end
end DiskCovering.N16.Lower.Classification
