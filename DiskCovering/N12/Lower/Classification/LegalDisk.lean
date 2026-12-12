module

public import DiskCovering.N12.Lower.Energy.Catalog
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-! The finite object to which the actual Voronoi diagram is transported.
All connectivity statements retain the complete face set and full links.
No table membership or numerical count appears in `LegalDisk`. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Energy.Metric

def faceVertices (f : Face) : Finset ℕ := {f.a, f.b, f.c}

def containsVertex (fs : List Face) (i : Fin fs.length) (v : ℕ) : Prop :=
  v ∈ faceVertices (fs.get i)

instance (fs : List Face) (i : Fin fs.length) (v : ℕ) :
    Decidable (containsVertex fs i v) := by
  unfold containsVertex
  infer_instance

def siteAdj (N : ℕ) (fs : List Face) (u v : Fin N) : Prop :=
  u ≠ v ∧ ∃ k : Fin fs.length,
    containsVertex fs k u.val ∧ containsVertex fs k v.val

instance (N : ℕ) (fs : List Face) : DecidableRel (siteAdj N fs) := by
  intro u v
  unfold siteAdj
  infer_instance

def siteGraph (N : ℕ) (fs : List Face) : SimpleGraph (Fin N) where
  Adj := siteAdj N fs
  symm := ⟨by
    intro u v h
    obtain ⟨hne,k,hu,hv⟩ := h
    exact ⟨hne.symm,k,hv,hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

def faceGraph (fs : List Face) : SimpleGraph (Fin fs.length) where
  Adj i j := i ≠ j ∧
    ((faceVertices (fs.get i)) ∩ faceVertices (fs.get j)).card = 2
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

instance (fs : List Face) : DecidableRel (faceGraph fs).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ _)
  infer_instance

def linkGraph (N : ℕ) (fs : List Face) (v : Fin N) :
    SimpleGraph {u : Fin N // siteAdj N fs v u} where
  Adj u w := u ≠ w ∧ ∃ k : Fin fs.length,
    containsVertex fs k v.val ∧ containsVertex fs k u.val.val ∧
      containsVertex fs k w.val.val
  symm := ⟨by
    intro u w h
    obtain ⟨hne,k,hv,hu,hw⟩ := h
    exact ⟨hne.symm,k,hv,hw,hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

instance (N : ℕ) (fs : List Face) (v : Fin N) :
    DecidableRel (linkGraph N fs v).Adj := by
  intro u w
  change Decidable (u ≠ w ∧ ∃ k : Fin fs.length, _)
  infer_instance

def boundaryPair (B u v : ℕ) : Prop :=
  u < B ∧ v < B ∧ ((u+1)%B = v ∨ (v+1)%B = u)

instance (B u v : ℕ) : Decidable (boundaryPair B u v) := by
  unfold boundaryPair
  infer_instance

def pairFaceCount (fs : List Face) (u v : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin fs.length =>
    containsVertex fs k u ∧ containsVertex fs k v)).card

structure LegalDisk (B I : ℕ) (fs : List Face) : Prop where
  boundary_ge_three : 3 ≤ B
  sorted_faces : ∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I
  nodup : fs.Nodup
  all_vertices : ∀ v : Fin (B+I), ∃ k : Fin fs.length, containsVertex fs k v.val
  pair_incidence : ∀ u v : Fin (B+I), u ≠ v →
    pairFaceCount fs u.val v.val =
      if boundaryPair B u.val v.val then 1
      else if siteAdj (B+I) fs u v then 2 else 0
  faces_connected : (faceGraph fs).Connected
  links_connected : ∀ v : Fin (B+I), (linkGraph (B+I) fs v).Connected
  euler_faces : fs.length + B + 2 = 2*(B+I)

end DiskCovering.N12.Lower.Classification
