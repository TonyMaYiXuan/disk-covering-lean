module

public import DiskCovering.N17.Lower.Classification.ExpandedDomain
meta import DiskCovering.N17.Lower.Classification.ExpandedDomain

@[expose] public section

/-! Face provenance for the enlarged B12 domain.

The finite gate records a constructor for every original sorted face
row.  Its continuous consumer proves that constructor is an original
Voronoi face.  This avoids relying on a face-sort implementation in the
geometric argument and retains every actual witness row.
-/

namespace DiskCovering.N17.Lower.Classification.DirectTableRows
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate

inductive Row where
  | ear (e : ℕ)
  | bbi (i h : ℕ)
  | bii (i : ℕ)
  | core (i : ℕ)
  deriving DecidableEq, Repr

def rowFace (p : Parameter) : Row → Face
  | .ear e => sortedFace (active p e) (active p e+1)
      (active p ((e+1)%activeCount p))
  | .bbi i h => sortedFace (active p ((«prefix» p i+h)%activeCount p))
      (active p ((«prefix» p i+h+1)%activeCount p)) (12+i)
  | .bii i => sortedFace (guard p i) (12+i) (12+(i+1)%5)
  | .core i => sortedFace 12 (13+i) (14+i)

def rows (p : Parameter) : List Row :=
  p.ears.map Row.ear ++
  (List.range 5).flatMap (fun i =>
    (List.range (p.fan[i]?.getD 0)).map (Row.bbi i) ++ [.bii i]) ++
  (List.range 3).map Row.core

def check : Bool := DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain.all (fun p =>
  decide ((fullFaces p).length=20) &&
  (fullFaces p).all (fun f => decide (faceWellFormed f) &&
    (rows p).any (fun r => decide (rowFace p r=f))))

set_option maxHeartbeats 0 in
theorem checked : check = true := by native_decide

theorem face_constructor {p : Parameter} (hp : p∈DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain)
    {f : Face} (hf : f∈fullFaces p) :
    faceWellFormed f ∧ ∃ r∈rows p,rowFace p r=f := by
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)).2
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f hf)
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hh.2
  exact ⟨of_decide_eq_true hh.1,r,hr,of_decide_eq_true he⟩

private theorem sorted_members_checked : ∀ a b c : Fin 17,
    (faceVertices (sortedFace a.val b.val c.val)).toFinset = {a.val,b.val,c.val} := by
  native_decide

theorem sorted_members {a b c v : ℕ} (ha : a<17) (hb : b<17) (hc : c<17) :
    v∈faceVertices (sortedFace a b c) ↔ v=a ∨ v=b ∨ v=c := by
  rw [← List.mem_toFinset,sorted_members_checked ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩]
  simp only [Finset.mem_insert,Finset.mem_singleton]

theorem vertices_lt {f : Face} (hf : faceWellFormed f) {v : ℕ}
    (hv : v∈faceVertices f) : v<17 := by
  simp only [faceVertices,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> rcases hf with ⟨h0,h1,h2⟩ <;> omega

end DiskCovering.N17.Lower.Classification.DirectTableRows
