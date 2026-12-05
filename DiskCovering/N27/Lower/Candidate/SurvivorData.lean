module

public import DiskCovering.N27.Lower.Candidate.Network
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! Actual B15 retained graph: 24 annular and 13 central faces.  The
permutation is copied from the source's explicit vertex_map_to_source,
then checked on all 37 faces and all 21 selected candidate triples. -/
namespace DiskCovering.N27.Candidate.SurvivorData

def toCandidate : Fin 27 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 16, 17]
def fromCandidate : Fin 27 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 24, 25, 26, 15, 16, 17, 18, 19, 20, 21, 22, 23]
def faces : Fin 37 → Fin 3 → Fin 27 := ![![13, 14, 15],
  ![14, 0, 15],
  ![16, 15, 0],
  ![0, 1, 16],
  ![17, 16, 1],
  ![1, 2, 17],
  ![2, 3, 17],
  ![18, 17, 3],
  ![3, 4, 18],
  ![4, 5, 18],
  ![19, 18, 5],
  ![5, 6, 19],
  ![20, 19, 6],
  ![6, 7, 20],
  ![7, 8, 20],
  ![21, 20, 8],
  ![8, 9, 21],
  ![9, 10, 21],
  ![22, 21, 10],
  ![10, 11, 22],
  ![23, 22, 11],
  ![11, 12, 23],
  ![12, 13, 23],
  ![15, 23, 13],
  ![16, 17, 25],
  ![17, 18, 25],
  ![18, 19, 25],
  ![19, 20, 26],
  ![20, 21, 26],
  ![21, 22, 26],
  ![22, 23, 24],
  ![23, 15, 24],
  ![15, 16, 24],
  ![16, 25, 24],
  ![19, 26, 25],
  ![22, 24, 26],
  ![25, 26, 24]]
def originalFaces : Fin 37 → Fin 3 → Fin 27 := ![![0, 1, 19],
  ![0, 14, 18],
  ![0, 18, 19],
  ![1, 2, 20],
  ![1, 19, 20],
  ![2, 3, 20],
  ![3, 4, 21],
  ![3, 20, 21],
  ![4, 5, 21],
  ![5, 6, 22],
  ![5, 21, 22],
  ![6, 7, 23],
  ![6, 22, 23],
  ![7, 8, 23],
  ![8, 9, 24],
  ![8, 23, 24],
  ![9, 10, 24],
  ![10, 11, 25],
  ![10, 24, 25],
  ![11, 12, 26],
  ![11, 25, 26],
  ![12, 13, 26],
  ![13, 14, 18],
  ![13, 18, 26],
  ![15, 16, 17],
  ![15, 16, 19],
  ![15, 17, 25],
  ![15, 18, 19],
  ![15, 18, 26],
  ![15, 25, 26],
  ![16, 17, 22],
  ![16, 19, 20],
  ![16, 20, 21],
  ![16, 21, 22],
  ![17, 22, 23],
  ![17, 23, 24],
  ![17, 24, 25]]
def faceIndex : Fin 37 → Fin 37 := ![22, 1, 2, 0, 4, 3, 5, 7, 6, 8, 10, 9, 12, 11, 13, 15, 14, 16, 18, 17, 20, 19, 21, 23, 31, 32, 33, 34, 35, 36, 29, 28, 27, 25, 30, 26, 24]
def tightFace : Fin 21 → Fin 37 := ![1, 2, 5, 4, 7, 9, 10, 13, 12, 15, 17, 18, 21, 20, 23, 33, 35, 31, 34, 25, 28]
def tightCorner : Fin 21 → Fin 3 → Fin 3 := ![![1, 0, 2],
  ![2, 1, 0],
  ![0, 1, 2],
  ![2, 1, 0],
  ![2, 1, 0],
  ![0, 1, 2],
  ![2, 1, 0],
  ![0, 1, 2],
  ![2, 1, 0],
  ![2, 1, 0],
  ![0, 1, 2],
  ![2, 1, 0],
  ![0, 1, 2],
  ![2, 1, 0],
  ![2, 0, 1],
  ![2, 1, 0],
  ![1, 2, 0],
  ![2, 1, 0],
  ![2, 1, 0],
  ![2, 0, 1],
  ![2, 0, 1]]

def check : Bool := decide (
  (∀ i, toCandidate (fromCandidate i) = i) ∧
  (∀ i, fromCandidate (toCandidate i) = i) ∧
  (∀ i : Anchor, fromCandidate (owner i) = owner i) ∧
  Function.Bijective faceIndex ∧
  (∀ f, Finset.univ.image (fun j => toCandidate (faces f j)) =
    Finset.univ.image (originalFaces (faceIndex f))) ∧
  (∀ f j, toCandidate (faces (tightFace f) (tightCorner f j)) = faceCorner f j))

theorem actual_check : check = true := by decide +kernel

theorem to_from (i : Fin 27) : toCandidate (fromCandidate i) = i :=
  (of_decide_eq_true actual_check).1 i

theorem from_to (i : Fin 27) : fromCandidate (toCandidate i) = i :=
  (of_decide_eq_true actual_check).2.1 i

theorem owners_fixed (i : Anchor) : fromCandidate (owner i) = owner i :=
  (of_decide_eq_true actual_check).2.2.1 i

theorem complete_face_binding : Function.Bijective faceIndex ∧
    ∀ f, Finset.univ.image (fun j => toCandidate (faces f j)) =
      Finset.univ.image (originalFaces (faceIndex f)) :=
  ⟨(of_decide_eq_true actual_check).2.2.2.1,
    (of_decide_eq_true actual_check).2.2.2.2.1⟩

theorem tight_binding (f : Face) (j : Fin 3) :
    fromCandidate (faceCorner f j) = faces (tightFace f) (tightCorner f j) := by
  have h := (of_decide_eq_true actual_check).2.2.2.2.2 f j
  have hh := congrArg fromCandidate h
  rw [from_to] at hh
  exact hh.symm

end DiskCovering.N27.Candidate.SurvivorData
