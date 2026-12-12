module

public import DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
public import DiskCovering.N21.Lower.Classification.CyclicBoundary

@[expose] public section

/-! Physical source-layout transport in a common cyclic frame.
Only true site labels and true face memberships are incidence fields;
all rods and anchor distances follow from this same actual cover. -/

namespace DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.N21.Lower.Classification.OwnerFaceNetwork
open scoped BigOperators
noncomputable section

variable {R : ℝ} {a : ℕ} [NeZero a] (D : StrictVoronoiCover R) (hB : D.B = a)
    {c f v e : ℕ} (d : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Data a c f v e)
    (offset : Fin a) (reversed : Bool)

def site (inner : Fin c → Fin D.m) (s : Fin (c+a)) : Fin D.m :=
  if hs : s.val<c then inner ⟨s.val,hs⟩
  else DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed ⟨s.val-c,by omega⟩

/-- Only original site and face identities are fields.  In particular no
rod, energy, arbitrary anchor placement, or deficit field is supplied. -/
structure Incidences where
  inner : Fin c → Fin D.m
  faces : Fin f → D.Face
  face_mem : ∀ q h, site D hB offset reversed inner (d.faceSite q h)∈(faces q).val

namespace Incidences

variable {D hB d offset reversed}
    (L : Incidences D hB d offset reversed)

def interpret : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex a c f → Point
  | .anchor i => DiskCovering.N21.Lower.Classification.CyclicBoundary.actualAnchor D hB offset reversed i
  | .center s => D.center (site D hB offset reversed L.inner s)
  | .face q => D.witness (L.faces q)

def position (i : Fin v) : Point := L.interpret (d.vertex i)

theorem anchor_owner_bound {p : Fin a} {s : Fin (c+a)}
    (h : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.anchorOwner p s) :
    sqDist (L.interpret (.anchor p)) (L.interpret (.center s))≤D.rho^2 := by
  obtain ⟨hs, hp⟩ := h
  let i : Fin a := ⟨s.val - c, by omega⟩
  change sqDist (DiskCovering.N21.Lower.Classification.CyclicBoundary.actualAnchor D hB offset reversed p)
    (D.center (site D hB offset reversed L.inner s)) ≤ D.rho ^ 2
  rw [show site D hB offset reversed L.inner s = DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB offset reversed i
    from dite_eq_right (not_lt.mpr hs)]
  rcases hp with hp | hp
  · rw [show p = i from Fin.ext hp]
    exact (DiskCovering.N21.Lower.Classification.CyclicBoundary.owner_rods D hB offset reversed i).1
  · have hnext : p = i + 1 := by
      apply Fin.ext
      change p.val = (i.val + 1 % a) % a
      rw [Nat.add_mod_mod]
      exact hp
    rw [hnext]
    exact (DiskCovering.N21.Lower.Classification.CyclicBoundary.owner_rods D hB offset reversed i).2

theorem face_center_bound {q : Fin f} {s : Fin (c+a)}
    (h : ∃ k, d.faceSite q k=s) :
    sqDist (L.interpret (.face q)) (L.interpret (.center s))≤D.rho^2 := by
  obtain ⟨k,rfl⟩ := h
  exact D.witness_rods (L.faces q) (L.face_mem q k)

theorem incidence_bound {u w : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.Vertex a c f}
    (h : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.rodIncidence d u w) :
    sqDist (L.interpret u) (L.interpret w)≤D.rho^2 := by
  exact Geometry.Rod.OwnerFaceRod.bound L.interpret sqDist DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap
    (fun _ _ => L.anchor_owner_bound) (fun _ _ => L.face_center_bound) h

theorem rods_from_cover (hd : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check d=true) (k : Fin e) :
    sqDist (L.position (d.rods k).1) (L.position (d.rods k).2)≤D.rho^2 := by
  have h : (∀ i, d.vertex (d.anchor i)=.anchor i) ∧
      ∀ k, DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.rodIncidence d (d.vertex (d.rods k).1)
        (d.vertex (d.rods k).2) := by
    simpa only [DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check,decide_eq_true_eq] using hd
  exact L.incidence_bound (h.2 k)

theorem position_anchor (hd : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check d=true) (i : Fin a) :
    L.position (d.anchor i)=DiskCovering.N21.Lower.Classification.CyclicBoundary.actualAnchor D hB offset reversed i := by
  have h : (∀ i, d.vertex (d.anchor i)=.anchor i) ∧
      ∀ k, DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.rodIncidence d (d.vertex (d.rods k).1)
        (d.vertex (d.rods k).2) := by
    simpa only [DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check,decide_eq_true_eq] using hd
  simp only [position,h.1 i,interpret]

theorem anchor_distances {p : ℕ} (hR : R≤(upperRadius : ℝ))
    (hd : DiskCovering.N21.Lower.Classification.OwnerFaceNetwork.check d=true)
    (angles : Residual.AngleEnergy.Data a a p)
    (cap : ℚ) (hcap : boundaryArcCap≤cap) (reference : Fin a → ℚ)
    (hbase : ∀ i, angles.base i=(i.val : ℚ)*cap-reference i)
    (hdisplacement : ∀ i h, angles.displacement i h=reference i-
      ((a : ℚ)*cap-1)*(if h.val < i.val then 1 else 0)) (i j : Fin a) :
    sqDist (L.position (d.anchor i)) (L.position (d.anchor j))=
      sqDist (Residual.AngleEnergy.point angles
        (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap offset reversed) i)
      (Residual.AngleEnergy.point angles
        (DiskCovering.N21.Lower.Classification.CyclicBoundary.deficit D hB cap offset reversed) j) := by
  rw [L.position_anchor hd i,L.position_anchor hd j]
  exact DiskCovering.N21.Lower.Classification.CyclicBoundary.residual_distances D hB hR angles cap hcap reference
    offset reversed hbase hdisplacement i j

end Incidences
end
end DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork

