module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! The actual regular seven-wheel, using the bridge label ordering.
The 47-node order is 13 cyclic anchors, 20 supported centres, 14 active
interior witnesses.  This file proves finite label identities only. -/

namespace DiskCovering.N21.Candidate.Data

def outerOrder : Fin 13 → Fin 21 := ![0, 1, 2, 3, 4, 5, 6, 20, 19, 7, 8, 9, 10]
def circleOrder : Fin 7 → Fin 21 := ![14, 15, 16, 11, 18, 12, 13]
def deepCenter : Fin 21 := 17
def reflection : Fin 21 → Fin 21 := ![10, 9, 8, 7, 19, 20, 6, 3, 2, 1, 0, 18, 16, 15, 14, 13, 12, 17, 11, 4, 5]
def supportedCenter : Fin 20 → Fin 21 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20]
def fullFace : Fin 27 → Fin 3 → Fin 21 :=
  ![![14, 15, 17],
  ![0, 14, 15],
  ![0, 10, 14],
  ![15, 16, 17],
  ![2, 15, 16],
  ![0, 1, 15],
  ![1, 2, 15],
  ![11, 16, 17],
  ![4, 11, 16],
  ![2, 3, 16],
  ![3, 4, 16],
  ![11, 17, 18],
  ![6, 11, 18],
  ![4, 5, 11],
  ![5, 6, 11],
  ![12, 17, 18],
  ![12, 18, 19],
  ![6, 18, 20],
  ![18, 19, 20],
  ![12, 13, 17],
  ![8, 12, 13],
  ![7, 12, 19],
  ![7, 8, 12],
  ![13, 14, 17],
  ![10, 13, 14],
  ![8, 9, 13],
  ![9, 10, 13]]
def activeFace : Fin 14 → Fin 3 → Fin 21 :=
  ![![0, 1, 15],
  ![9, 10, 13],
  ![2, 3, 16],
  ![7, 8, 12],
  ![2, 15, 16],
  ![8, 12, 13],
  ![4, 11, 16],
  ![12, 18, 19],
  ![5, 6, 11],
  ![6, 18, 20],
  ![6, 11, 18],
  ![11, 17, 18],
  ![12, 13, 17],
  ![15, 16, 17]]
def activeToFull : Fin 14 → Fin 27 := ![5, 26, 9, 22, 4, 20, 8, 16, 14, 17, 12, 11, 19, 3]
def boundaryPair : Fin 13 → Fin 2 → Fin 21 :=
  ![![0, 10],
  ![0, 1],
  ![1, 2],
  ![2, 3],
  ![3, 4],
  ![4, 5],
  ![5, 6],
  ![6, 20],
  ![19, 20],
  ![7, 19],
  ![7, 8],
  ![8, 9],
  ![9, 10]]
/-- Cyclic anchor position to the a_j label used by the exact root. -/
def anchorLabel : Fin 13 → Fin 13 := ![0, 1, 3, 5, 7, 9, 11, 12, 10, 8, 6, 4, 2]
def rodCenterIndex : Fin 68 → Fin 20 := ![0, 1, 14, 9, 10, 13, 2, 3, 15, 7, 8, 12, 2, 14, 15, 8, 12, 13, 4, 11, 15, 12, 17, 18, 5, 6, 11, 6, 17, 19, 6, 11, 17, 11, 16, 17, 12, 13, 16, 14, 15, 16, 0, 10, 0, 1, 9, 10, 1, 2, 8, 9, 2, 3, 7, 8, 3, 4, 7, 18, 4, 5, 18, 19, 5, 6, 6, 19]
/-- 0..12 are cyclic anchors; 13..26 are active witnesses. -/
def rodEndpoint : Fin 68 → Fin 27 := ![13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 0, 0, 1, 1, 12, 12, 2, 2, 11, 11, 3, 3, 10, 10, 4, 4, 9, 9, 5, 5, 8, 8, 6, 6, 7, 7]

def anchorNode (i : Fin 13) : Fin 47 := ⟨i.val, by omega⟩
def centerNode (i : Fin 20) : Fin 47 := ⟨13 + i.val, by omega⟩
def witnessNode (i : Fin 14) : Fin 47 := ⟨33 + i.val, by omega⟩
def endpointNode (i : Fin 27) : Fin 47 :=
  if h : i.val < 13 then anchorNode ⟨i.val, h⟩
  else witnessNode ⟨i.val - 13, by omega⟩
def rod (k : Fin 68) : Fin 47 × Fin 47 :=
  (centerNode (rodCenterIndex k), endpointNode (rodEndpoint k))

def previous (j : Fin 13) : Fin 13 := ⟨(j.val + 12) % 13, by omega⟩
def check : Bool := decide (
  Function.Injective supportedCenter ∧
  (∀ i : Fin 20, supportedCenter i ≠ 14) ∧
  Function.Injective fullFace ∧ Function.Injective activeFace ∧
  (∀ f h, activeFace f h = fullFace (activeToFull f) h) ∧
  (∀ j : Fin 13, ∀ i : Fin 21,
    (∃ h : Fin 2, boundaryPair j h = i) ↔
      i = outerOrder (previous j) ∨ i = outerOrder j) ∧
  Function.Injective anchorLabel ∧ Function.Injective rod ∧
  (∀ k : Fin 68,
    if h : (rodEndpoint k).val < 13 then
      ∃ s : Fin 2, boundaryPair ⟨(rodEndpoint k).val, h⟩ s =
        supportedCenter (rodCenterIndex k)
    else ∃ s : Fin 3,
      activeFace ⟨(rodEndpoint k).val - 13, by omega⟩ s =
        supportedCenter (rodCenterIndex k)))

theorem actual_check : check = true := by native_decide

theorem active_is_actual_face (f : Fin 14) (h : Fin 3) :
    activeFace f h = fullFace (activeToFull f) h := by
  have H := of_decide_eq_true actual_check
  exact H.2.2.2.2.1 f h

theorem rod_incidence (k : Fin 68) :
    if h : (rodEndpoint k).val < 13 then
      ∃ s : Fin 2, boundaryPair ⟨(rodEndpoint k).val, h⟩ s =
        supportedCenter (rodCenterIndex k)
    else ∃ s : Fin 3,
      activeFace ⟨(rodEndpoint k).val - 13, by omega⟩ s =
        supportedCenter (rodCenterIndex k) := by
  have H := of_decide_eq_true actual_check
  exact H.2.2.2.2.2.2.2.2 k

end DiskCovering.N21.Candidate.Data
