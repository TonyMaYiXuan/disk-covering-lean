module

public import DiskCovering.N26.Configuration
public import DiskCovering.Geometry.FiniteComplex.FiniteRadialFan
public import DiskCovering.Geometry.Rod.MeshCertificate
public import DiskCovering.Geometry.Basic.QuadrilateralFiveDisks

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (InTriangle disk_contains_barycentric switching_triangle_covered)

open Geometry.Rod.MeshCertificate
noncomputable section

def next (i : Fin 16) := Geometry.FiniteComplex.FiniteRadialFan.next (by decide : 0 < 16) i
def owner (i : Fin 16) : Fin 26 := ⟨i.val, by omega⟩

def vertex (x : Root.Variables) (n : ℕ) : Point :=
  if h : n < 26 then centersAt x ⟨n,h⟩
  else if k : n < 42 then anchorsAt x ⟨n-26,by omega⟩ else (0,0)

@[simp] theorem vertex_center (x : Root.Variables) (i : Fin 26) :
    vertex x i.val = centersAt x i := by simp [vertex,i.isLt]

@[simp] theorem vertex_anchor (x : Root.Variables) (i : Fin 16) :
    vertex x (26+i.val) = anchorsAt x i := by
  have hn : ¬26+i.val < 26 := by omega
  have hk : 26+i.val < 42 := by omega
  simp [vertex,hn,hk]

@[simp] theorem vertex_origin (x : Root.Variables) : vertex x 42 = (0,0) := by
  norm_num [vertex]

inductive Patch where
  | inner (i j k : Fin 26)
  | switching (i : Fin 16) (reverse : Bool)
  | belt (i : Fin 16) (reverse : Bool)
  deriving DecidableEq, Repr

def Patch.face : Patch → Face
  | .inner i j k => (Geometry.Rod.MeshCertificate.Face.mk i.val j.val k.val).normalize
  | .switching i false => (Geometry.Rod.MeshCertificate.Face.mk (owner i).val (owner (next i)).val (26+i.val)).normalize
  | .switching i true => (Geometry.Rod.MeshCertificate.Face.mk (owner (next i)).val (owner i).val (26+i.val)).normalize
  | .belt i false => (Geometry.Rod.MeshCertificate.Face.mk (owner (next i)).val (26+i.val) (26+(next i).val)).normalize
  | .belt i true => (Geometry.Rod.MeshCertificate.Face.mk (owner (next i)).val (26+(next i).val) (26+i.val)).normalize

/-- A mesh stores a cyclically normalized face. Its geometric witnesses use
the ordered labels of the original face, including the two wraparound edges. -/
theorem normalized_vertices (v : ℕ → Point) (a b c : ℕ) (p : Point) :
    (Geometry.Rod.MeshCertificate.Face.mk a b c).normalize.Contains v p ↔ InTriangle (v a) (v b) (v c) p :=
  Geometry.Rod.MeshCertificate.Face.contains_normalize v (Geometry.Rod.MeshCertificate.Face.mk a b c) p

def Endpoints (x : Root.Variables) (r : ℝ) : Prop := ∀ i : Fin 16,
  sqDist (anchorsAt x i) (centersAt x (owner i)) ≤ r^2 ∧
  sqDist (anchorsAt x i) (centersAt x (owner (next i))) ≤ r^2

def InnerWitness (x : Root.Variables) (r : ℝ) (i j k : Fin 26) : Prop :=
  ∃ w : Point, sqDist w (centersAt x i) ≤ r^2 ∧ sqDist w (centersAt x j) ≤ r^2 ∧
    sqDist w (centersAt x k) ≤ r^2

private theorem single_disk_triangle {a b c p : Point} {r : ℝ}
    (hb : sqDist b a ≤ r^2) (hc : sqDist c a ≤ r^2) (hp : InTriangle a b c p) :
    sqDist p a ≤ r^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  apply disk_contains_barycentric w ![a,b,c] p a r hw hs hx hy
  intro i
  fin_cases i
  · simpa [sqDist] using sq_nonneg r
  · simpa using hb
  · simpa using hc

theorem patch_covered {x : Root.Variables} {r : ℝ} (segments : Endpoints x r)
    (patch : Patch)
    (inner : ∀ i j k, patch = .inner i j k → InnerWitness x r i j k)
    {p : Point} (hp : patch.face.Contains (vertex x) p) :
    ∃ i : Fin 26, sqDist p (centersAt x i) ≤ r^2 := by
  cases patch with
  | inner i j k =>
    obtain ⟨w,ha,hb,hc⟩ := inner i j k rfl
    simp only [Patch.face, normalized_vertices, vertex_center] at hp
    have h := Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness ha hb hc hp
    rcases h with h|h|h
    · exact ⟨i,h⟩
    · exact ⟨j,h⟩
    · exact ⟨k,h⟩
  | switching i rev =>
    obtain ⟨ha,hb⟩ := segments i
    cases rev
    · simp only [Patch.face, normalized_vertices, vertex_center, vertex_anchor] at hp
      have h := switching_triangle_covered ha hb hp
      exact h.elim (fun h => ⟨owner i,h⟩) (fun h => ⟨owner (next i),h⟩)
    · simp only [Patch.face, normalized_vertices, vertex_center, vertex_anchor] at hp
      have h := switching_triangle_covered hb ha hp
      exact h.elim (fun h => ⟨owner (next i),h⟩) (fun h => ⟨owner i,h⟩)
  | belt i rev =>
    refine ⟨owner (next i),?_⟩
    cases rev
    · simp only [Patch.face, normalized_vertices, vertex_center, vertex_anchor] at hp
      exact single_disk_triangle (segments i).2 (segments (next i)).1 hp
    · simp only [Patch.face, normalized_vertices, vertex_center, vertex_anchor] at hp
      exact single_disk_triangle (segments (next i)).1 (segments i).2 hp

end
end DiskCovering.N26.Upper
