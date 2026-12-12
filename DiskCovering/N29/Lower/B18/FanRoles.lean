module

public import DiskCovering.N29.Lower.B18.Ears

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim cyclicEdges diskEdges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open scoped BigOperators Classical
noncomputable section
namespace Marked

def InnerThirds {n m : ℕ} (F : FaceSet n) (Q : Finset (Fin n)) (v : Fin m→Fin n) :=
  ∀ i,∃ x∈Q,({v i,v (finRotate m i),x}:Finset (Fin n))∈F

def RingIncidence {n m : ℕ} (F : FaceSet n) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop :=
  ∀ e∈onBlock (diskEdges F) Q, ((onBlock F Q).filter (fun f => e⊆f)).card =
    if e∈cyclicEdges v then 1 else 2

end Marked
namespace Chord

def starOnly {n : ℕ} (F : FaceSet n) (x y : Fin n) := F.filter fun f => x∈f ∧ y∉f
def noDeep {n : ℕ} (F : FaceSet n) (x y : Fin n) := F.filter fun f => x∉f ∧ y∉f

/-- Counts on the actual eleven original faces. Each DSS sector count
is exactly the associated original degree minus two. SSS counts are the
actual all-shell faces, with no predetermined vertex order or dummy ear. -/
def FanCounts {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  let S := shell Q (positiveOwners d) D.labels.1
    let F := onBlock D.labels.1 Q
    let nx := (starOnly F x y).card
    let ny := (starOnly F y x).card
    let ears := (F.filter (fun f => f⊆S)).card
    2≤nx ∧ 2≤ny ∧ nx+2=(neighbors D.labels.1 x).card ∧ ny+2=(neighbors D.labels.1 y).card ∧
      nx+ny+ears=9

end Chord
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen
