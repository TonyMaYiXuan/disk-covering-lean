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

namespace DiskCovering.N21.Lower.Candidate.Data

def outerOrder : Fin 13 → Fin 21 := ![0, 1, 2, 3, 4, 5, 6, 20, 19, 7, 8, 9, 10]
def circleOrder : Fin 7 → Fin 21 := ![14, 15, 16, 11, 18, 12, 13]
def deepCenter : Fin 21 := 17
def reflectionImpl : Fin 21 → Fin 21 := (fun k => match k.val with
  | 0 => 10
  | 1 => 9
  | 2 => 8
  | 3 => 7
  | 4 => 19
  | 5 => 20
  | 6 => 6
  | 7 => 3
  | 8 => 2
  | 9 => 1
  | 10 => 0
  | 11 => 18
  | 12 => 16
  | 13 => 15
  | 14 => 14
  | 15 => 13
  | 16 => 12
  | 17 => 17
  | 18 => 11
  | 19 => 4
  | _ => 5)
@[simp] theorem reflectionImpl_0 : reflectionImpl 0 = 10 := rfl
@[simp] theorem reflectionImpl_1 : reflectionImpl 1 = 9 := rfl
@[simp] theorem reflectionImpl_2 : reflectionImpl 2 = 8 := rfl
@[simp] theorem reflectionImpl_3 : reflectionImpl 3 = 7 := rfl
@[simp] theorem reflectionImpl_4 : reflectionImpl 4 = 19 := rfl
@[simp] theorem reflectionImpl_5 : reflectionImpl 5 = 20 := rfl
@[simp] theorem reflectionImpl_6 : reflectionImpl 6 = 6 := rfl
@[simp] theorem reflectionImpl_7 : reflectionImpl 7 = 3 := rfl
@[simp] theorem reflectionImpl_8 : reflectionImpl 8 = 2 := rfl
@[simp] theorem reflectionImpl_9 : reflectionImpl 9 = 1 := rfl
@[simp] theorem reflectionImpl_10 : reflectionImpl 10 = 0 := rfl
@[simp] theorem reflectionImpl_11 : reflectionImpl 11 = 18 := rfl
@[simp] theorem reflectionImpl_12 : reflectionImpl 12 = 16 := rfl
@[simp] theorem reflectionImpl_13 : reflectionImpl 13 = 15 := rfl
@[simp] theorem reflectionImpl_14 : reflectionImpl 14 = 14 := rfl
@[simp] theorem reflectionImpl_15 : reflectionImpl 15 = 13 := rfl
@[simp] theorem reflectionImpl_16 : reflectionImpl 16 = 12 := rfl
@[simp] theorem reflectionImpl_17 : reflectionImpl 17 = 17 := rfl
@[simp] theorem reflectionImpl_18 : reflectionImpl 18 = 11 := rfl
@[simp] theorem reflectionImpl_19 : reflectionImpl 19 = 4 := rfl
@[simp] theorem reflectionImpl_20 : reflectionImpl 20 = 5 := rfl
def reflection : Fin 21 → Fin 21 := reflectionImpl
def supportedCenterImpl : Fin 20 → Fin 21 := (fun k => match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 10
  | 11 => 11
  | 12 => 12
  | 13 => 13
  | 14 => 15
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | _ => 20)
@[simp] theorem supportedCenterImpl_0 : supportedCenterImpl 0 = 0 := rfl
@[simp] theorem supportedCenterImpl_1 : supportedCenterImpl 1 = 1 := rfl
@[simp] theorem supportedCenterImpl_2 : supportedCenterImpl 2 = 2 := rfl
@[simp] theorem supportedCenterImpl_3 : supportedCenterImpl 3 = 3 := rfl
@[simp] theorem supportedCenterImpl_4 : supportedCenterImpl 4 = 4 := rfl
@[simp] theorem supportedCenterImpl_5 : supportedCenterImpl 5 = 5 := rfl
@[simp] theorem supportedCenterImpl_6 : supportedCenterImpl 6 = 6 := rfl
@[simp] theorem supportedCenterImpl_7 : supportedCenterImpl 7 = 7 := rfl
@[simp] theorem supportedCenterImpl_8 : supportedCenterImpl 8 = 8 := rfl
@[simp] theorem supportedCenterImpl_9 : supportedCenterImpl 9 = 9 := rfl
@[simp] theorem supportedCenterImpl_10 : supportedCenterImpl 10 = 10 := rfl
@[simp] theorem supportedCenterImpl_11 : supportedCenterImpl 11 = 11 := rfl
@[simp] theorem supportedCenterImpl_12 : supportedCenterImpl 12 = 12 := rfl
@[simp] theorem supportedCenterImpl_13 : supportedCenterImpl 13 = 13 := rfl
@[simp] theorem supportedCenterImpl_14 : supportedCenterImpl 14 = 15 := rfl
@[simp] theorem supportedCenterImpl_15 : supportedCenterImpl 15 = 16 := rfl
@[simp] theorem supportedCenterImpl_16 : supportedCenterImpl 16 = 17 := rfl
@[simp] theorem supportedCenterImpl_17 : supportedCenterImpl 17 = 18 := rfl
@[simp] theorem supportedCenterImpl_18 : supportedCenterImpl 18 = 19 := rfl
@[simp] theorem supportedCenterImpl_19 : supportedCenterImpl 19 = 20 := rfl
def supportedCenter : Fin 20 → Fin 21 := supportedCenterImpl
def fullFaceImpl : Fin 27 → Fin 3 → Fin 21 := (fun k => match k.val with
  | 0 => ![14, 15, 17]
  | 1 => ![0, 14, 15]
  | 2 => ![0, 10, 14]
  | 3 => ![15, 16, 17]
  | 4 => ![2, 15, 16]
  | 5 => ![0, 1, 15]
  | 6 => ![1, 2, 15]
  | 7 => ![11, 16, 17]
  | 8 => ![4, 11, 16]
  | 9 => ![2, 3, 16]
  | 10 => ![3, 4, 16]
  | 11 => ![11, 17, 18]
  | 12 => ![6, 11, 18]
  | 13 => ![4, 5, 11]
  | 14 => ![5, 6, 11]
  | 15 => ![12, 17, 18]
  | 16 => ![12, 18, 19]
  | 17 => ![6, 18, 20]
  | 18 => ![18, 19, 20]
  | 19 => ![12, 13, 17]
  | 20 => ![8, 12, 13]
  | 21 => ![7, 12, 19]
  | 22 => ![7, 8, 12]
  | 23 => ![13, 14, 17]
  | 24 => ![10, 13, 14]
  | 25 => ![8, 9, 13]
  | _ => ![9, 10, 13])
@[simp] theorem fullFaceImpl_0 : fullFaceImpl 0 = ![14, 15, 17] := rfl
@[simp] theorem fullFaceImpl_1 : fullFaceImpl 1 = ![0, 14, 15] := rfl
@[simp] theorem fullFaceImpl_2 : fullFaceImpl 2 = ![0, 10, 14] := rfl
@[simp] theorem fullFaceImpl_3 : fullFaceImpl 3 = ![15, 16, 17] := rfl
@[simp] theorem fullFaceImpl_4 : fullFaceImpl 4 = ![2, 15, 16] := rfl
@[simp] theorem fullFaceImpl_5 : fullFaceImpl 5 = ![0, 1, 15] := rfl
@[simp] theorem fullFaceImpl_6 : fullFaceImpl 6 = ![1, 2, 15] := rfl
@[simp] theorem fullFaceImpl_7 : fullFaceImpl 7 = ![11, 16, 17] := rfl
@[simp] theorem fullFaceImpl_8 : fullFaceImpl 8 = ![4, 11, 16] := rfl
@[simp] theorem fullFaceImpl_9 : fullFaceImpl 9 = ![2, 3, 16] := rfl
@[simp] theorem fullFaceImpl_10 : fullFaceImpl 10 = ![3, 4, 16] := rfl
@[simp] theorem fullFaceImpl_11 : fullFaceImpl 11 = ![11, 17, 18] := rfl
@[simp] theorem fullFaceImpl_12 : fullFaceImpl 12 = ![6, 11, 18] := rfl
@[simp] theorem fullFaceImpl_13 : fullFaceImpl 13 = ![4, 5, 11] := rfl
@[simp] theorem fullFaceImpl_14 : fullFaceImpl 14 = ![5, 6, 11] := rfl
@[simp] theorem fullFaceImpl_15 : fullFaceImpl 15 = ![12, 17, 18] := rfl
@[simp] theorem fullFaceImpl_16 : fullFaceImpl 16 = ![12, 18, 19] := rfl
@[simp] theorem fullFaceImpl_17 : fullFaceImpl 17 = ![6, 18, 20] := rfl
@[simp] theorem fullFaceImpl_18 : fullFaceImpl 18 = ![18, 19, 20] := rfl
@[simp] theorem fullFaceImpl_19 : fullFaceImpl 19 = ![12, 13, 17] := rfl
@[simp] theorem fullFaceImpl_20 : fullFaceImpl 20 = ![8, 12, 13] := rfl
@[simp] theorem fullFaceImpl_21 : fullFaceImpl 21 = ![7, 12, 19] := rfl
@[simp] theorem fullFaceImpl_22 : fullFaceImpl 22 = ![7, 8, 12] := rfl
@[simp] theorem fullFaceImpl_23 : fullFaceImpl 23 = ![13, 14, 17] := rfl
@[simp] theorem fullFaceImpl_24 : fullFaceImpl 24 = ![10, 13, 14] := rfl
@[simp] theorem fullFaceImpl_25 : fullFaceImpl 25 = ![8, 9, 13] := rfl
@[simp] theorem fullFaceImpl_26 : fullFaceImpl 26 = ![9, 10, 13] := rfl
def fullFace : Fin 27 → Fin 3 → Fin 21 := fullFaceImpl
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
def rodCenterIndexImpl : Fin 68 → Fin 20 := (fun k => match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 14
  | 3 => 9
  | 4 => 10
  | 5 => 13
  | 6 => 2
  | 7 => 3
  | 8 => 15
  | 9 => 7
  | 10 => 8
  | 11 => 12
  | 12 => 2
  | 13 => 14
  | 14 => 15
  | 15 => 8
  | 16 => 12
  | 17 => 13
  | 18 => 4
  | 19 => 11
  | 20 => 15
  | 21 => 12
  | 22 => 17
  | 23 => 18
  | 24 => 5
  | 25 => 6
  | 26 => 11
  | 27 => 6
  | 28 => 17
  | 29 => 19
  | 30 => 6
  | 31 => 11
  | 32 => 17
  | 33 => 11
  | 34 => 16
  | 35 => 17
  | 36 => 12
  | 37 => 13
  | 38 => 16
  | 39 => 14
  | 40 => 15
  | 41 => 16
  | 42 => 0
  | 43 => 10
  | 44 => 0
  | 45 => 1
  | 46 => 9
  | 47 => 10
  | 48 => 1
  | 49 => 2
  | 50 => 8
  | 51 => 9
  | 52 => 2
  | 53 => 3
  | 54 => 7
  | 55 => 8
  | 56 => 3
  | 57 => 4
  | 58 => 7
  | 59 => 18
  | 60 => 4
  | 61 => 5
  | 62 => 18
  | 63 => 19
  | 64 => 5
  | 65 => 6
  | 66 => 6
  | _ => 19)
@[simp] theorem rodCenterIndexImpl_0 : rodCenterIndexImpl 0 = 0 := rfl
@[simp] theorem rodCenterIndexImpl_1 : rodCenterIndexImpl 1 = 1 := rfl
@[simp] theorem rodCenterIndexImpl_2 : rodCenterIndexImpl 2 = 14 := rfl
@[simp] theorem rodCenterIndexImpl_3 : rodCenterIndexImpl 3 = 9 := rfl
@[simp] theorem rodCenterIndexImpl_4 : rodCenterIndexImpl 4 = 10 := rfl
@[simp] theorem rodCenterIndexImpl_5 : rodCenterIndexImpl 5 = 13 := rfl
@[simp] theorem rodCenterIndexImpl_6 : rodCenterIndexImpl 6 = 2 := rfl
@[simp] theorem rodCenterIndexImpl_7 : rodCenterIndexImpl 7 = 3 := rfl
@[simp] theorem rodCenterIndexImpl_8 : rodCenterIndexImpl 8 = 15 := rfl
@[simp] theorem rodCenterIndexImpl_9 : rodCenterIndexImpl 9 = 7 := rfl
@[simp] theorem rodCenterIndexImpl_10 : rodCenterIndexImpl 10 = 8 := rfl
@[simp] theorem rodCenterIndexImpl_11 : rodCenterIndexImpl 11 = 12 := rfl
@[simp] theorem rodCenterIndexImpl_12 : rodCenterIndexImpl 12 = 2 := rfl
@[simp] theorem rodCenterIndexImpl_13 : rodCenterIndexImpl 13 = 14 := rfl
@[simp] theorem rodCenterIndexImpl_14 : rodCenterIndexImpl 14 = 15 := rfl
@[simp] theorem rodCenterIndexImpl_15 : rodCenterIndexImpl 15 = 8 := rfl
@[simp] theorem rodCenterIndexImpl_16 : rodCenterIndexImpl 16 = 12 := rfl
@[simp] theorem rodCenterIndexImpl_17 : rodCenterIndexImpl 17 = 13 := rfl
@[simp] theorem rodCenterIndexImpl_18 : rodCenterIndexImpl 18 = 4 := rfl
@[simp] theorem rodCenterIndexImpl_19 : rodCenterIndexImpl 19 = 11 := rfl
@[simp] theorem rodCenterIndexImpl_20 : rodCenterIndexImpl 20 = 15 := rfl
@[simp] theorem rodCenterIndexImpl_21 : rodCenterIndexImpl 21 = 12 := rfl
@[simp] theorem rodCenterIndexImpl_22 : rodCenterIndexImpl 22 = 17 := rfl
@[simp] theorem rodCenterIndexImpl_23 : rodCenterIndexImpl 23 = 18 := rfl
@[simp] theorem rodCenterIndexImpl_24 : rodCenterIndexImpl 24 = 5 := rfl
@[simp] theorem rodCenterIndexImpl_25 : rodCenterIndexImpl 25 = 6 := rfl
@[simp] theorem rodCenterIndexImpl_26 : rodCenterIndexImpl 26 = 11 := rfl
@[simp] theorem rodCenterIndexImpl_27 : rodCenterIndexImpl 27 = 6 := rfl
@[simp] theorem rodCenterIndexImpl_28 : rodCenterIndexImpl 28 = 17 := rfl
@[simp] theorem rodCenterIndexImpl_29 : rodCenterIndexImpl 29 = 19 := rfl
@[simp] theorem rodCenterIndexImpl_30 : rodCenterIndexImpl 30 = 6 := rfl
@[simp] theorem rodCenterIndexImpl_31 : rodCenterIndexImpl 31 = 11 := rfl
@[simp] theorem rodCenterIndexImpl_32 : rodCenterIndexImpl 32 = 17 := rfl
@[simp] theorem rodCenterIndexImpl_33 : rodCenterIndexImpl 33 = 11 := rfl
@[simp] theorem rodCenterIndexImpl_34 : rodCenterIndexImpl 34 = 16 := rfl
@[simp] theorem rodCenterIndexImpl_35 : rodCenterIndexImpl 35 = 17 := rfl
@[simp] theorem rodCenterIndexImpl_36 : rodCenterIndexImpl 36 = 12 := rfl
@[simp] theorem rodCenterIndexImpl_37 : rodCenterIndexImpl 37 = 13 := rfl
@[simp] theorem rodCenterIndexImpl_38 : rodCenterIndexImpl 38 = 16 := rfl
@[simp] theorem rodCenterIndexImpl_39 : rodCenterIndexImpl 39 = 14 := rfl
@[simp] theorem rodCenterIndexImpl_40 : rodCenterIndexImpl 40 = 15 := rfl
@[simp] theorem rodCenterIndexImpl_41 : rodCenterIndexImpl 41 = 16 := rfl
@[simp] theorem rodCenterIndexImpl_42 : rodCenterIndexImpl 42 = 0 := rfl
@[simp] theorem rodCenterIndexImpl_43 : rodCenterIndexImpl 43 = 10 := rfl
@[simp] theorem rodCenterIndexImpl_44 : rodCenterIndexImpl 44 = 0 := rfl
@[simp] theorem rodCenterIndexImpl_45 : rodCenterIndexImpl 45 = 1 := rfl
@[simp] theorem rodCenterIndexImpl_46 : rodCenterIndexImpl 46 = 9 := rfl
@[simp] theorem rodCenterIndexImpl_47 : rodCenterIndexImpl 47 = 10 := rfl
@[simp] theorem rodCenterIndexImpl_48 : rodCenterIndexImpl 48 = 1 := rfl
@[simp] theorem rodCenterIndexImpl_49 : rodCenterIndexImpl 49 = 2 := rfl
@[simp] theorem rodCenterIndexImpl_50 : rodCenterIndexImpl 50 = 8 := rfl
@[simp] theorem rodCenterIndexImpl_51 : rodCenterIndexImpl 51 = 9 := rfl
@[simp] theorem rodCenterIndexImpl_52 : rodCenterIndexImpl 52 = 2 := rfl
@[simp] theorem rodCenterIndexImpl_53 : rodCenterIndexImpl 53 = 3 := rfl
@[simp] theorem rodCenterIndexImpl_54 : rodCenterIndexImpl 54 = 7 := rfl
@[simp] theorem rodCenterIndexImpl_55 : rodCenterIndexImpl 55 = 8 := rfl
@[simp] theorem rodCenterIndexImpl_56 : rodCenterIndexImpl 56 = 3 := rfl
@[simp] theorem rodCenterIndexImpl_57 : rodCenterIndexImpl 57 = 4 := rfl
@[simp] theorem rodCenterIndexImpl_58 : rodCenterIndexImpl 58 = 7 := rfl
@[simp] theorem rodCenterIndexImpl_59 : rodCenterIndexImpl 59 = 18 := rfl
@[simp] theorem rodCenterIndexImpl_60 : rodCenterIndexImpl 60 = 4 := rfl
@[simp] theorem rodCenterIndexImpl_61 : rodCenterIndexImpl 61 = 5 := rfl
@[simp] theorem rodCenterIndexImpl_62 : rodCenterIndexImpl 62 = 18 := rfl
@[simp] theorem rodCenterIndexImpl_63 : rodCenterIndexImpl 63 = 19 := rfl
@[simp] theorem rodCenterIndexImpl_64 : rodCenterIndexImpl 64 = 5 := rfl
@[simp] theorem rodCenterIndexImpl_65 : rodCenterIndexImpl 65 = 6 := rfl
@[simp] theorem rodCenterIndexImpl_66 : rodCenterIndexImpl 66 = 6 := rfl
@[simp] theorem rodCenterIndexImpl_67 : rodCenterIndexImpl 67 = 19 := rfl
def rodCenterIndex : Fin 68 → Fin 20 := rodCenterIndexImpl
/-- 0..12 are cyclic anchors; 13..26 are active witnesses. -/
def rodEndpointImpl : Fin 68 → Fin 27 := (fun k => match k.val with
  | 0 => 13
  | 1 => 13
  | 2 => 13
  | 3 => 14
  | 4 => 14
  | 5 => 14
  | 6 => 15
  | 7 => 15
  | 8 => 15
  | 9 => 16
  | 10 => 16
  | 11 => 16
  | 12 => 17
  | 13 => 17
  | 14 => 17
  | 15 => 18
  | 16 => 18
  | 17 => 18
  | 18 => 19
  | 19 => 19
  | 20 => 19
  | 21 => 20
  | 22 => 20
  | 23 => 20
  | 24 => 21
  | 25 => 21
  | 26 => 21
  | 27 => 22
  | 28 => 22
  | 29 => 22
  | 30 => 23
  | 31 => 23
  | 32 => 23
  | 33 => 24
  | 34 => 24
  | 35 => 24
  | 36 => 25
  | 37 => 25
  | 38 => 25
  | 39 => 26
  | 40 => 26
  | 41 => 26
  | 42 => 0
  | 43 => 0
  | 44 => 1
  | 45 => 1
  | 46 => 12
  | 47 => 12
  | 48 => 2
  | 49 => 2
  | 50 => 11
  | 51 => 11
  | 52 => 3
  | 53 => 3
  | 54 => 10
  | 55 => 10
  | 56 => 4
  | 57 => 4
  | 58 => 9
  | 59 => 9
  | 60 => 5
  | 61 => 5
  | 62 => 8
  | 63 => 8
  | 64 => 6
  | 65 => 6
  | 66 => 7
  | _ => 7)
@[simp] theorem rodEndpointImpl_0 : rodEndpointImpl 0 = 13 := rfl
@[simp] theorem rodEndpointImpl_1 : rodEndpointImpl 1 = 13 := rfl
@[simp] theorem rodEndpointImpl_2 : rodEndpointImpl 2 = 13 := rfl
@[simp] theorem rodEndpointImpl_3 : rodEndpointImpl 3 = 14 := rfl
@[simp] theorem rodEndpointImpl_4 : rodEndpointImpl 4 = 14 := rfl
@[simp] theorem rodEndpointImpl_5 : rodEndpointImpl 5 = 14 := rfl
@[simp] theorem rodEndpointImpl_6 : rodEndpointImpl 6 = 15 := rfl
@[simp] theorem rodEndpointImpl_7 : rodEndpointImpl 7 = 15 := rfl
@[simp] theorem rodEndpointImpl_8 : rodEndpointImpl 8 = 15 := rfl
@[simp] theorem rodEndpointImpl_9 : rodEndpointImpl 9 = 16 := rfl
@[simp] theorem rodEndpointImpl_10 : rodEndpointImpl 10 = 16 := rfl
@[simp] theorem rodEndpointImpl_11 : rodEndpointImpl 11 = 16 := rfl
@[simp] theorem rodEndpointImpl_12 : rodEndpointImpl 12 = 17 := rfl
@[simp] theorem rodEndpointImpl_13 : rodEndpointImpl 13 = 17 := rfl
@[simp] theorem rodEndpointImpl_14 : rodEndpointImpl 14 = 17 := rfl
@[simp] theorem rodEndpointImpl_15 : rodEndpointImpl 15 = 18 := rfl
@[simp] theorem rodEndpointImpl_16 : rodEndpointImpl 16 = 18 := rfl
@[simp] theorem rodEndpointImpl_17 : rodEndpointImpl 17 = 18 := rfl
@[simp] theorem rodEndpointImpl_18 : rodEndpointImpl 18 = 19 := rfl
@[simp] theorem rodEndpointImpl_19 : rodEndpointImpl 19 = 19 := rfl
@[simp] theorem rodEndpointImpl_20 : rodEndpointImpl 20 = 19 := rfl
@[simp] theorem rodEndpointImpl_21 : rodEndpointImpl 21 = 20 := rfl
@[simp] theorem rodEndpointImpl_22 : rodEndpointImpl 22 = 20 := rfl
@[simp] theorem rodEndpointImpl_23 : rodEndpointImpl 23 = 20 := rfl
@[simp] theorem rodEndpointImpl_24 : rodEndpointImpl 24 = 21 := rfl
@[simp] theorem rodEndpointImpl_25 : rodEndpointImpl 25 = 21 := rfl
@[simp] theorem rodEndpointImpl_26 : rodEndpointImpl 26 = 21 := rfl
@[simp] theorem rodEndpointImpl_27 : rodEndpointImpl 27 = 22 := rfl
@[simp] theorem rodEndpointImpl_28 : rodEndpointImpl 28 = 22 := rfl
@[simp] theorem rodEndpointImpl_29 : rodEndpointImpl 29 = 22 := rfl
@[simp] theorem rodEndpointImpl_30 : rodEndpointImpl 30 = 23 := rfl
@[simp] theorem rodEndpointImpl_31 : rodEndpointImpl 31 = 23 := rfl
@[simp] theorem rodEndpointImpl_32 : rodEndpointImpl 32 = 23 := rfl
@[simp] theorem rodEndpointImpl_33 : rodEndpointImpl 33 = 24 := rfl
@[simp] theorem rodEndpointImpl_34 : rodEndpointImpl 34 = 24 := rfl
@[simp] theorem rodEndpointImpl_35 : rodEndpointImpl 35 = 24 := rfl
@[simp] theorem rodEndpointImpl_36 : rodEndpointImpl 36 = 25 := rfl
@[simp] theorem rodEndpointImpl_37 : rodEndpointImpl 37 = 25 := rfl
@[simp] theorem rodEndpointImpl_38 : rodEndpointImpl 38 = 25 := rfl
@[simp] theorem rodEndpointImpl_39 : rodEndpointImpl 39 = 26 := rfl
@[simp] theorem rodEndpointImpl_40 : rodEndpointImpl 40 = 26 := rfl
@[simp] theorem rodEndpointImpl_41 : rodEndpointImpl 41 = 26 := rfl
@[simp] theorem rodEndpointImpl_42 : rodEndpointImpl 42 = 0 := rfl
@[simp] theorem rodEndpointImpl_43 : rodEndpointImpl 43 = 0 := rfl
@[simp] theorem rodEndpointImpl_44 : rodEndpointImpl 44 = 1 := rfl
@[simp] theorem rodEndpointImpl_45 : rodEndpointImpl 45 = 1 := rfl
@[simp] theorem rodEndpointImpl_46 : rodEndpointImpl 46 = 12 := rfl
@[simp] theorem rodEndpointImpl_47 : rodEndpointImpl 47 = 12 := rfl
@[simp] theorem rodEndpointImpl_48 : rodEndpointImpl 48 = 2 := rfl
@[simp] theorem rodEndpointImpl_49 : rodEndpointImpl 49 = 2 := rfl
@[simp] theorem rodEndpointImpl_50 : rodEndpointImpl 50 = 11 := rfl
@[simp] theorem rodEndpointImpl_51 : rodEndpointImpl 51 = 11 := rfl
@[simp] theorem rodEndpointImpl_52 : rodEndpointImpl 52 = 3 := rfl
@[simp] theorem rodEndpointImpl_53 : rodEndpointImpl 53 = 3 := rfl
@[simp] theorem rodEndpointImpl_54 : rodEndpointImpl 54 = 10 := rfl
@[simp] theorem rodEndpointImpl_55 : rodEndpointImpl 55 = 10 := rfl
@[simp] theorem rodEndpointImpl_56 : rodEndpointImpl 56 = 4 := rfl
@[simp] theorem rodEndpointImpl_57 : rodEndpointImpl 57 = 4 := rfl
@[simp] theorem rodEndpointImpl_58 : rodEndpointImpl 58 = 9 := rfl
@[simp] theorem rodEndpointImpl_59 : rodEndpointImpl 59 = 9 := rfl
@[simp] theorem rodEndpointImpl_60 : rodEndpointImpl 60 = 5 := rfl
@[simp] theorem rodEndpointImpl_61 : rodEndpointImpl 61 = 5 := rfl
@[simp] theorem rodEndpointImpl_62 : rodEndpointImpl 62 = 8 := rfl
@[simp] theorem rodEndpointImpl_63 : rodEndpointImpl 63 = 8 := rfl
@[simp] theorem rodEndpointImpl_64 : rodEndpointImpl 64 = 6 := rfl
@[simp] theorem rodEndpointImpl_65 : rodEndpointImpl 65 = 6 := rfl
@[simp] theorem rodEndpointImpl_66 : rodEndpointImpl 66 = 7 := rfl
@[simp] theorem rodEndpointImpl_67 : rodEndpointImpl 67 = 7 := rfl
def rodEndpoint : Fin 68 → Fin 27 := rodEndpointImpl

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

end DiskCovering.N21.Lower.Candidate.Data
