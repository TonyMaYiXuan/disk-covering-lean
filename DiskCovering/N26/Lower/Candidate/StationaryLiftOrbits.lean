module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftSection

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift

def seedPairImpl : Fin 16 → Fin 4 := (fun k => match k.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 2
  | _ => 1)
@[simp] theorem seedPairImpl_0 : seedPairImpl 0 = 0 := rfl
@[simp] theorem seedPairImpl_1 : seedPairImpl 1 = 0 := rfl
@[simp] theorem seedPairImpl_2 : seedPairImpl 2 = 1 := rfl
@[simp] theorem seedPairImpl_3 : seedPairImpl 3 = 2 := rfl
@[simp] theorem seedPairImpl_4 : seedPairImpl 4 = 3 := rfl
@[simp] theorem seedPairImpl_5 : seedPairImpl 5 = 3 := rfl
@[simp] theorem seedPairImpl_6 : seedPairImpl 6 = 2 := rfl
@[simp] theorem seedPairImpl_7 : seedPairImpl 7 = 1 := rfl
@[simp] theorem seedPairImpl_8 : seedPairImpl 8 = 0 := rfl
@[simp] theorem seedPairImpl_9 : seedPairImpl 9 = 0 := rfl
@[simp] theorem seedPairImpl_10 : seedPairImpl 10 = 1 := rfl
@[simp] theorem seedPairImpl_11 : seedPairImpl 11 = 2 := rfl
@[simp] theorem seedPairImpl_12 : seedPairImpl 12 = 3 := rfl
@[simp] theorem seedPairImpl_13 : seedPairImpl 13 = 3 := rfl
@[simp] theorem seedPairImpl_14 : seedPairImpl 14 = 2 := rfl
@[simp] theorem seedPairImpl_15 : seedPairImpl 15 = 1 := rfl
def seedPair : Fin 16 → Fin 4 := seedPairImpl
def movePairImpl : Fin 16 → Fin 4 := (fun k => match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 3
  | 13 => 1
  | 14 => 1
  | _ => 1)
@[simp] theorem movePairImpl_0 : movePairImpl 0 = 0 := rfl
@[simp] theorem movePairImpl_1 : movePairImpl 1 = 1 := rfl
@[simp] theorem movePairImpl_2 : movePairImpl 2 = 0 := rfl
@[simp] theorem movePairImpl_3 : movePairImpl 3 = 0 := rfl
@[simp] theorem movePairImpl_4 : movePairImpl 4 = 0 := rfl
@[simp] theorem movePairImpl_5 : movePairImpl 5 = 2 := rfl
@[simp] theorem movePairImpl_6 : movePairImpl 6 = 2 := rfl
@[simp] theorem movePairImpl_7 : movePairImpl 7 = 2 := rfl
@[simp] theorem movePairImpl_8 : movePairImpl 8 = 2 := rfl
@[simp] theorem movePairImpl_9 : movePairImpl 9 = 3 := rfl
@[simp] theorem movePairImpl_10 : movePairImpl 10 = 3 := rfl
@[simp] theorem movePairImpl_11 : movePairImpl 11 = 3 := rfl
@[simp] theorem movePairImpl_12 : movePairImpl 12 = 3 := rfl
@[simp] theorem movePairImpl_13 : movePairImpl 13 = 1 := rfl
@[simp] theorem movePairImpl_14 : movePairImpl 14 = 1 := rfl
@[simp] theorem movePairImpl_15 : movePairImpl 15 = 1 := rfl
def movePair : Fin 16 → Fin 4 := movePairImpl
def slotPairImpl : Fin 16 → Fin 2 → Fin 2 := (fun k => match k.val with
  | 0 => ![0,1]
  | 1 => ![0,1]
  | 2 => ![0,1]
  | 3 => ![0,1]
  | 4 => ![0,1]
  | 5 => ![1,0]
  | 6 => ![1,0]
  | 7 => ![1,0]
  | 8 => ![1,0]
  | 9 => ![0,1]
  | 10 => ![0,1]
  | 11 => ![0,1]
  | 12 => ![0,1]
  | 13 => ![1,0]
  | 14 => ![1,0]
  | _ => ![1,0])
@[simp] theorem slotPairImpl_0 : slotPairImpl 0 = ![0,1] := rfl
@[simp] theorem slotPairImpl_1 : slotPairImpl 1 = ![0,1] := rfl
@[simp] theorem slotPairImpl_2 : slotPairImpl 2 = ![0,1] := rfl
@[simp] theorem slotPairImpl_3 : slotPairImpl 3 = ![0,1] := rfl
@[simp] theorem slotPairImpl_4 : slotPairImpl 4 = ![0,1] := rfl
@[simp] theorem slotPairImpl_5 : slotPairImpl 5 = ![1,0] := rfl
@[simp] theorem slotPairImpl_6 : slotPairImpl 6 = ![1,0] := rfl
@[simp] theorem slotPairImpl_7 : slotPairImpl 7 = ![1,0] := rfl
@[simp] theorem slotPairImpl_8 : slotPairImpl 8 = ![1,0] := rfl
@[simp] theorem slotPairImpl_9 : slotPairImpl 9 = ![0,1] := rfl
@[simp] theorem slotPairImpl_10 : slotPairImpl 10 = ![0,1] := rfl
@[simp] theorem slotPairImpl_11 : slotPairImpl 11 = ![0,1] := rfl
@[simp] theorem slotPairImpl_12 : slotPairImpl 12 = ![0,1] := rfl
@[simp] theorem slotPairImpl_13 : slotPairImpl 13 = ![1,0] := rfl
@[simp] theorem slotPairImpl_14 : slotPairImpl 14 = ![1,0] := rfl
@[simp] theorem slotPairImpl_15 : slotPairImpl 15 = ![1,0] := rfl
def slotPair : Fin 16 → Fin 2 → Fin 2 := slotPairImpl
def seedTriImpl : Fin 20 → Fin 5 := (fun k => match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 3
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 2
  | 13 => 3
  | 14 => 0
  | 15 => 1
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | _ => 4)
@[simp] theorem seedTriImpl_0 : seedTriImpl 0 = 0 := rfl
@[simp] theorem seedTriImpl_1 : seedTriImpl 1 = 1 := rfl
@[simp] theorem seedTriImpl_2 : seedTriImpl 2 = 2 := rfl
@[simp] theorem seedTriImpl_3 : seedTriImpl 3 = 3 := rfl
@[simp] theorem seedTriImpl_4 : seedTriImpl 4 = 2 := rfl
@[simp] theorem seedTriImpl_5 : seedTriImpl 5 = 3 := rfl
@[simp] theorem seedTriImpl_6 : seedTriImpl 6 = 0 := rfl
@[simp] theorem seedTriImpl_7 : seedTriImpl 7 = 1 := rfl
@[simp] theorem seedTriImpl_8 : seedTriImpl 8 = 0 := rfl
@[simp] theorem seedTriImpl_9 : seedTriImpl 9 = 1 := rfl
@[simp] theorem seedTriImpl_10 : seedTriImpl 10 = 2 := rfl
@[simp] theorem seedTriImpl_11 : seedTriImpl 11 = 3 := rfl
@[simp] theorem seedTriImpl_12 : seedTriImpl 12 = 2 := rfl
@[simp] theorem seedTriImpl_13 : seedTriImpl 13 = 3 := rfl
@[simp] theorem seedTriImpl_14 : seedTriImpl 14 = 0 := rfl
@[simp] theorem seedTriImpl_15 : seedTriImpl 15 = 1 := rfl
@[simp] theorem seedTriImpl_16 : seedTriImpl 16 = 4 := rfl
@[simp] theorem seedTriImpl_17 : seedTriImpl 17 = 4 := rfl
@[simp] theorem seedTriImpl_18 : seedTriImpl 18 = 4 := rfl
@[simp] theorem seedTriImpl_19 : seedTriImpl 19 = 4 := rfl
def seedTri : Fin 20 → Fin 5 := seedTriImpl
def moveTriImpl : Fin 20 → Fin 4 := (fun k => match k.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 3
  | 9 => 3
  | 10 => 3
  | 11 => 3
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 0
  | 17 => 2
  | 18 => 3
  | _ => 1)
@[simp] theorem moveTriImpl_0 : moveTriImpl 0 = 0 := rfl
@[simp] theorem moveTriImpl_1 : moveTriImpl 1 = 0 := rfl
@[simp] theorem moveTriImpl_2 : moveTriImpl 2 = 0 := rfl
@[simp] theorem moveTriImpl_3 : moveTriImpl 3 = 0 := rfl
@[simp] theorem moveTriImpl_4 : moveTriImpl 4 = 2 := rfl
@[simp] theorem moveTriImpl_5 : moveTriImpl 5 = 2 := rfl
@[simp] theorem moveTriImpl_6 : moveTriImpl 6 = 2 := rfl
@[simp] theorem moveTriImpl_7 : moveTriImpl 7 = 2 := rfl
@[simp] theorem moveTriImpl_8 : moveTriImpl 8 = 3 := rfl
@[simp] theorem moveTriImpl_9 : moveTriImpl 9 = 3 := rfl
@[simp] theorem moveTriImpl_10 : moveTriImpl 10 = 3 := rfl
@[simp] theorem moveTriImpl_11 : moveTriImpl 11 = 3 := rfl
@[simp] theorem moveTriImpl_12 : moveTriImpl 12 = 1 := rfl
@[simp] theorem moveTriImpl_13 : moveTriImpl 13 = 1 := rfl
@[simp] theorem moveTriImpl_14 : moveTriImpl 14 = 1 := rfl
@[simp] theorem moveTriImpl_15 : moveTriImpl 15 = 1 := rfl
@[simp] theorem moveTriImpl_16 : moveTriImpl 16 = 0 := rfl
@[simp] theorem moveTriImpl_17 : moveTriImpl 17 = 2 := rfl
@[simp] theorem moveTriImpl_18 : moveTriImpl 18 = 3 := rfl
@[simp] theorem moveTriImpl_19 : moveTriImpl 19 = 1 := rfl
def moveTri : Fin 20 → Fin 4 := moveTriImpl
def slotTriImpl : Fin 20 → Fin 3 → Fin 3 := (fun k => match k.val with
  | 0 => ![0,1,2]
  | 1 => ![0,1,2]
  | 2 => ![0,1,2]
  | 3 => ![0,1,2]
  | 4 => ![1,0,2]
  | 5 => ![0,2,1]
  | 6 => ![1,0,2]
  | 7 => ![0,2,1]
  | 8 => ![0,1,2]
  | 9 => ![0,1,2]
  | 10 => ![0,1,2]
  | 11 => ![0,1,2]
  | 12 => ![1,0,2]
  | 13 => ![0,2,1]
  | 14 => ![1,0,2]
  | 15 => ![0,1,2]
  | 16 => ![0,1,2]
  | 17 => ![1,0,2]
  | 18 => ![0,1,2]
  | _ => ![1,0,2])
@[simp] theorem slotTriImpl_0 : slotTriImpl 0 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_1 : slotTriImpl 1 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_2 : slotTriImpl 2 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_3 : slotTriImpl 3 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_4 : slotTriImpl 4 = ![1,0,2] := rfl
@[simp] theorem slotTriImpl_5 : slotTriImpl 5 = ![0,2,1] := rfl
@[simp] theorem slotTriImpl_6 : slotTriImpl 6 = ![1,0,2] := rfl
@[simp] theorem slotTriImpl_7 : slotTriImpl 7 = ![0,2,1] := rfl
@[simp] theorem slotTriImpl_8 : slotTriImpl 8 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_9 : slotTriImpl 9 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_10 : slotTriImpl 10 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_11 : slotTriImpl 11 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_12 : slotTriImpl 12 = ![1,0,2] := rfl
@[simp] theorem slotTriImpl_13 : slotTriImpl 13 = ![0,2,1] := rfl
@[simp] theorem slotTriImpl_14 : slotTriImpl 14 = ![1,0,2] := rfl
@[simp] theorem slotTriImpl_15 : slotTriImpl 15 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_16 : slotTriImpl 16 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_17 : slotTriImpl 17 = ![1,0,2] := rfl
@[simp] theorem slotTriImpl_18 : slotTriImpl 18 = ![0,1,2] := rfl
@[simp] theorem slotTriImpl_19 : slotTriImpl 19 = ![1,0,2] := rfl
def slotTri : Fin 20 → Fin 3 → Fin 3 := slotTriImpl

theorem p_sites : ∀ j k, ownersOfPair j k = Upper.perm (movePair j)
    (ownersOfPair (basePair (seedPair j)) (slotPair j k)) := by decide +kernel

theorem p_anchor : ∀ j, anchorOfPair j =
    Upper.anchorPerm (movePair j) (anchorOfPair (basePair (seedPair j))) := by decide +kernel

theorem t_sites : ∀ j k, ownersOfTriple j k = Upper.perm (moveTri j)
    (ownersOfTriple (baseTriple (seedTri j)) (slotTri j k)) := by decide +kernel

theorem p_inj : ∀ j, Function.Injective (slotPair j) := by decide +kernel
theorem t_inj : ∀ j, Function.Injective (slotTri j) := by decide +kernel

noncomputable def pEquiv (j : Fin 16) : Fin 2 ≃ Fin 2 :=
  Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (p_inj j))
noncomputable def tEquiv (j : Interior) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp (t_inj j))

end DiskCovering.N26.Lower.Candidate.StationaryLift
