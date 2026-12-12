module

public import DiskCovering.N20.Root.System
meta import DiskCovering.N20.Root.System

@[expose] public section

/-! Exact combinatorial face table and the six rational circumcenter proposals.
The 19 other center faces use the corresponding witness of the SAME actual
198-variable root.  The rational proposals below are verified against X80. -/

namespace DiskCovering.N20.Upper.FaceData

abbrev CenterFace := Fin 3 → Fin 20

def allFacesData : Array CenterFace := #[
  ![0, 1, 16],
  ![0, 12, 15],
  ![0, 15, 16],
  ![1, 2, 16],
  ![2, 3, 16],
  ![3, 4, 17],
  ![3, 16, 17],
  ![4, 5, 17],
  ![5, 6, 18],
  ![5, 17, 18],
  ![6, 7, 18],
  ![7, 8, 19],
  ![7, 18, 19],
  ![8, 9, 19],
  ![9, 10, 14],
  ![9, 14, 19],
  ![10, 11, 14],
  ![11, 12, 15],
  ![11, 14, 15],
  ![13, 14, 15],
  ![13, 14, 19],
  ![13, 15, 16],
  ![13, 16, 17],
  ![13, 17, 18],
  ![13, 18, 19]]

def allFaces : Fin 25 → CenterFace := fun i => allFacesData.getD i.val (fun _ => 0)

def activeFacesData : Array CenterFace := #[
  ![0, 15, 16],
  ![1, 2, 16],
  ![3, 16, 17],
  ![4, 5, 17],
  ![5, 17, 18],
  ![6, 7, 18],
  ![7, 8, 19],
  ![7, 18, 19],
  ![8, 9, 19],
  ![9, 10, 14],
  ![9, 14, 19],
  ![11, 12, 15],
  ![11, 14, 15],
  ![13, 14, 15],
  ![13, 14, 19],
  ![13, 15, 16],
  ![13, 16, 17],
  ![13, 17, 18],
  ![13, 18, 19]]

def activeFaces : Fin 19 → CenterFace := fun i => activeFacesData.getD i.val (fun _ => 0)

def slackFaces : Fin 6 → CenterFace := ![
  ![0, 1, 16],
  ![0, 12, 15],
  ![2, 3, 16],
  ![3, 4, 17],
  ![5, 6, 18],
  ![10, 11, 14]]

def slackWitness : Fin 6 → ℚ × ℚ := ![
  ((625516495057 / 1000000000000), (50875200263 / 500000000000)),
  ((623105962399 / 1000000000000), (-84074210371 / 250000000000)),
  ((398008736291 / 1000000000000), (493166377029 / 1000000000000)),
  ((2023169869 / 125000000000), (88485048183 / 125000000000)),
  ((-287360016147 / 500000000000), (22181681993 / 50000000000)),
  ((20206117761 / 200000000000), (-718962267481 / 1000000000000))]

def activeWitness (i : Fin 19) : Root.Vertex := Root.witnessVertex i

theorem allFaces_partition : ∀ f : Fin 25,
    (∃ a : Fin 19, allFaces f = activeFaces a) ∨
      (∃ a : Fin 6, allFaces f = slackFaces a) := by native_decide

theorem active_rods : ∀ i : Fin 19, ∀ j : Fin 3,
    ∃ e : Root.Rod, Root.edges e =
      (activeWitness i, Root.centerVertex (activeFaces i j)) := by native_decide

end DiskCovering.N20.Upper.FaceData
