module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.B14.Residual.B14TenTargets
meta import DiskCovering.N27.Lower.B14.Residual.B14TenTargets
public import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Catalog
meta import DiskCovering.N27.Lower.B14.Residual.AdditionalOrdinary.Ten.Catalog
public import DiskCovering.N27.Lower.Classification.BoundarySourceRealization
meta import DiskCovering.N27.Lower.Classification.BoundarySourceRealization

@[expose] public section

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace DiskCovering.N27.Classification.B14TenLayerData
open Residual ShortPaths
open scoped BigOperators Matrix

abbrev next := B14TenRelabel.nextShell
def prev (j : Fin 10) : Fin 10 := ⟨(j.val+9)%10,by omega⟩

def chordWord : Fin 125 → Fin 18 := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17]
def chordEnds : Fin 125 → Fin 10 × Fin 10 := ![(0, 2), (1, 3), (1, 4), (1, 9), (2, 4), (3, 5), (4, 6), (6, 8), (0, 2), (1, 3), (1, 4), (1, 9), (2, 4), (3, 5), (4, 6), (0, 2), (1, 3), (1, 4), (1, 9), (2, 4), (3, 5), (7, 9), (0, 2), (1, 3), (1, 9), (3, 5), (4, 6), (5, 7), (6, 8), (0, 2), (1, 3), (1, 9), (3, 5), (4, 6), (5, 7), (0, 2), (1, 3), (1, 9), (3, 5), (5, 7), (6, 8), (7, 9), (0, 2), (3, 5), (5, 7), (7, 9), (0, 2), (1, 3), (1, 9), (3, 5), (4, 6), (5, 7), (6, 8), (0, 2), (1, 3), (1, 9), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (0, 2), (1, 3), (1, 4), (2, 4), (3, 5), (4, 6), (6, 8), (0, 2), (1, 3), (1, 4), (1, 9), (2, 4), (3, 5), (4, 6), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (0, 2), (1, 3), (1, 9), (2, 4), (3, 5), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (5, 7), (6, 8), (7, 9), (0, 2), (1, 9), (2, 4), (3, 5), (5, 7), (7, 9), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (0, 2), (1, 3), (1, 9), (3, 5), (4, 6), (5, 7), (7, 9), (0, 2), (1, 3), (1, 9), (2, 4), (4, 6), (5, 7), (6, 8), (7, 9)]
def remainingWord : Fin 4 → Fin 18 := ![6, 6, 14, 16]
def remainingEnds : Fin 4 → Fin 10 × Fin 10 := ![(1, 3), (1, 9), (1, 3), (2, 4)]
def caseWord : Fin 22 → Fin 18 := ![0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 15, 16, 16, 17]
def caseFlags : Fin 22 → Fin 4 → Bool := ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]]
def innerSize : Fin 22 → ℕ := ![10, 10, 10, 10, 10, 10, 10, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 9, 10, 10, 9, 10]
theorem innerSize_bound : ∀ c : Fin 22,innerSize c≤10 := by native_decide
def boundary : Fin 22 → Fin 10 → Fin 10 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 3, 4, 5, 6, 7, 8, 9, 0], ![1, 2, 3, 4, 5, 6, 7, 8, 9, 1], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 3, 4, 5, 6, 7, 8, 9, 0], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9], ![0, 1, 2, 4, 5, 6, 7, 8, 9, 0], ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]
def innerNext (c : Fin 22) (j : Fin 10) : Fin 10 := if h : j.val+1 < innerSize c then ⟨j.val+1,by have hsize := innerSize_bound c; omega⟩ else 0
def innerA (c : Fin 22) (j : Fin 10) : Fin 10 := boundary c j
def innerB (c : Fin 22) (j : Fin 10) : Fin 10 := boundary c (innerNext c j)
def pairCase : Fin 307 → Fin 22 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21]
def pairEnds : Fin 307 → Fin 10 × Fin 10 := ![(2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9), (2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9), (0, 3), (0, 5), (0, 7), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (5, 7), (5, 9), (6, 9), (0, 3), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 3), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9), (0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9), (0, 2), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 5), (2, 6), (3, 6), (3, 8), (5, 8), (0, 3), (0, 4), (0, 7), (1, 4), (1, 6), (1, 8), (3, 6), (3, 7), (3, 8), (4, 7), (6, 8), (0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (4, 7), (4, 8), (5, 8), (5, 9), (7, 9), (2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9), (0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9), (0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9), (0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9), (0, 2), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 5), (2, 6), (3, 6), (3, 8), (5, 8), (0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 3), (0, 6), (0, 7), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9), (0, 2), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (0, 3), (0, 4), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (5, 8), (5, 9), (6, 9)]
def incompatible : Fin 22 → List (Fin 10 × Fin 10) := ![[(2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9)], [(2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9)], [(0, 3), (0, 5), (0, 7), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (5, 7), (5, 9), (6, 9)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)], [(0, 2), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 5), (2, 6), (3, 6), (3, 8), (5, 8)], [(0, 3), (0, 4), (0, 7), (1, 4), (1, 6), (1, 8), (3, 6), (3, 7), (3, 8), (4, 7), (6, 8)], [(0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (4, 7), (4, 8), (5, 8), (5, 9), (7, 9)], [(2, 5), (2, 7), (2, 9), (5, 7), (5, 9), (7, 9)], [(0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 6), (0, 7), (1, 4), (1, 7), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 6), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)], [(0, 2), (0, 5), (0, 6), (1, 3), (1, 6), (1, 8), (2, 5), (2, 6), (3, 6), (3, 8), (5, 8)], [(0, 3), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 3), (0, 6), (0, 7), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)], [(0, 2), (0, 4), (0, 5), (0, 6), (1, 3), (1, 5), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8)], [(0, 3), (0, 4), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (5, 8), (5, 9), (6, 9)]]
def finalColors : Fin 10 → Fin 3 := ![0,1,1,1,1,2,2,2,0,0]
def colorPerm : Fin 6 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]


def chordSource (i : Fin 125) : Fin 556 := ⟨122+i.val,by omega⟩
def pairSource (i : Fin 307) : Fin 556 := ⟨248+i.val,by omega⟩
def AllowedChord (w : Fin 18) (a b : Fin 10) : Prop :=
  a≠b ∧ next a≠b ∧ next b≠a ∧
  ∀ x∈({B14TenTargets.support w (prev a),B14TenTargets.support w a} : Finset (Fin 14)),
  ∀ y∈({B14TenTargets.support w (prev b),B14TenTargets.support w b} : Finset (Fin 14)),
    cyclicSpan x y≤4
instance (w : Fin 18) (a b : Fin 10) : Decidable (AllowedChord w a b) := by
  unfold AllowedChord; infer_instance
def GoodFlags (w : Fin 18) (flags : Fin 4 → Bool) : Prop :=
  (∀ i,flags i=true → remainingWord i=w) ∧ ¬(flags 0=true ∧ flags 1=true)
instance (w : Fin 18) (flags : Fin 4 → Bool) : Decidable (GoodFlags w flags) := by
  unfold GoodFlags; infer_instance
def Chord (c : Fin 22) (a b : Fin 10) : Prop :=
  ∃ i : Fin 4,caseFlags c i=true ∧ (remainingEnds i=(a,b) ∨ remainingEnds i=(b,a))
instance (c : Fin 22) (a b : Fin 10) : Decidable (Chord c a b) := by
  unfold Chord; infer_instance
def Edge (c : Fin 22) (a b : Fin 10) : Prop :=
  a≠b ∧ (next a=b ∨ next b=a ∨ Chord c a b)
instance (c : Fin 22) (a b : Fin 10) : Decidable (Edge c a b) := by
  unfold Edge; infer_instance
def ProperColors (c : Fin 22) (colors : Fin 10 → Fin 3) : Prop :=
  ∀ p∈incompatible c,colors p.1≠colors p.2
instance (c : Fin 22) (colors : Fin 10 → Fin 3) : Decidable (ProperColors c colors) := by
  unfold ProperColors; infer_instance

theorem chords_complete : ∀ w a b,AllowedChord w a b →
    (∃ e : Fin 125,chordWord e=w ∧ (chordEnds e=(a,b) ∨ chordEnds e=(b,a))) ∨
    (∃ e : Fin 4,remainingWord e=w ∧ (remainingEnds e=(a,b) ∨ remainingEnds e=(b,a))) := by
  native_decide
theorem flags_complete : ∀ w flags,GoodFlags w flags →
    ∃ c : Fin 22,caseWord c=w ∧ flags=caseFlags c := by native_decide
theorem remaining_noncycle : ∀ i : Fin 4,
    (remainingEnds i).1≠(remainingEnds i).2 ∧
      next (remainingEnds i).1≠(remainingEnds i).2 ∧
      next (remainingEnds i).2≠(remainingEnds i).1 := by native_decide
theorem caseFlags_word : ∀ c i,caseFlags c i=true → remainingWord i=caseWord c := by native_decide
theorem next_prev : ∀ j : Fin 10,next (prev j)=j := by native_decide
theorem inner_edge_options : ∀ c j,j.val < innerSize c →
    innerA c j≠innerB c j ∧ Edge c (innerA c j) (innerB c j) ∧
    ((next (innerA c j)=innerB c j ∧
      ∀ t,t≠innerA c j → t≠innerB c j →
        Edge c (innerA c j) t → Edge c (innerB c j) t → False) ∨
     (next (next (innerA c j))=innerB c j ∧
      next (innerA c j)≠innerB c j ∧ next (innerB c j)≠innerA c j ∧
      ∀ t,t≠innerA c j → t≠innerB c j →
        Edge c (innerA c j) t → Edge c (innerB c j) t → t=next (innerA c j))) := by
  native_decide
theorem pair_bounds : ∀ e : Fin 307,
    (pairEnds e).1.val < innerSize (pairCase e) ∧ (pairEnds e).2.val < innerSize (pairCase e) := by native_decide
theorem incompatible_complete : ∀ c p,p∈incompatible c →
    ∃ e : Fin 307,pairCase e=c ∧ pairEnds e=p := by native_decide
theorem colors_complete : ∀ c colors,ProperColors c colors →
    c=19 ∧ ∃ p : Fin 6,colors=fun j => colorPerm p (finalColors j) := by native_decide
theorem final_size : innerSize 19=10 := by rfl

def supportFaces (w : Fin 18) : Finset (Finset ℕ) :=
  Finset.univ.image fun j : Fin 10 => {14+j.val,14+(next j).val,(B14TenTargets.support w j).val}
def chordFace (p : Fin 10 × Fin 10) : Finset ℕ := {14+p.1.val,14+p.2.val}
def caseChordFaces (c : Fin 22) : Finset (Finset ℕ) :=
  (Finset.univ.filter fun i : Fin 4 => caseFlags c i=true).image fun i => chordFace (remainingEnds i)
def baseFaces (c : Fin 22) : Finset (Finset ℕ) := supportFaces (caseWord c) ∪ caseChordFaces c
def innerFace (c : Fin 22) (j : Fin 10) (d : Fin 3) : Finset ℕ :=
  {14+(innerA c j).val,14+(innerB c j).val,24+d.val}
def sourceFaces (i : Fin 556) : Finset (Finset ℕ) :=
  BoundarySourceRealization.source (AdditionalOrdinary.B14Ten.data i)
theorem chord_source_faces : ∀ e : Fin 125,
    sourceFaces (chordSource e)=supportFaces (chordWord e) ∪ {chordFace (chordEnds e)} := by native_decide
theorem double_source_faces : sourceFaces 247=supportFaces 6 ∪
    {chordFace (remainingEnds 0),chordFace (remainingEnds 1)} := by native_decide
theorem pair_source_faces : ∀ e : Fin 307,
    sourceFaces (pairSource e)=baseFaces (pairCase e) ∪
      {innerFace (pairCase e) (pairEnds e).1 0,innerFace (pairCase e) (pairEnds e).2 0} := by native_decide
theorem final_source_faces : sourceFaces 555=baseFaces 19 ∪
    Finset.univ.image (fun j : Fin 10 => innerFace 19 j (finalColors j)) := by native_decide

private theorem sourceGraph_owner_frame (d : Residual.Data) (r : B14TenRelabel.Data) :
    BoundarySourceRealization.graph (B14TenRelabel.toBoundary r) d =
      BoundarySourceRealization.graph
        (B14TenRelabel.toBoundary ⟨r.ownerReverse,r.ownerBase,false,0⟩) d := by
  cases r
  rfl

theorem source_map_check (i : Fin 556) (r : B14TenRelabel.Data) :
    (BoundarySourceRealization.mapping (AdditionalOrdinary.B14Ten.data i)).check
      (BoundarySourceRealization.graph (B14TenRelabel.toBoundary r) (AdditionalOrdinary.B14Ten.data i))
        (AdditionalOrdinary.B14Ten.data i)=true := by
  have h : ∀ i : Fin 556,∀ reverse : Bool,∀ base : Fin 14,
      (BoundarySourceRealization.mapping (AdditionalOrdinary.B14Ten.data i)).check
        (BoundarySourceRealization.graph (B14TenRelabel.toBoundary ⟨reverse,base,false,0⟩)
          (AdditionalOrdinary.B14Ten.data i)) (AdditionalOrdinary.B14Ten.data i)=true := by native_decide
  rw [sourceGraph_owner_frame (AdditionalOrdinary.B14Ten.data i) r]
  exact h i r.ownerReverse r.ownerBase



end DiskCovering.N27.Classification.B14TenLayerData
