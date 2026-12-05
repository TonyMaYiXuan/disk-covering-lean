module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.ContactRows00
public import DiskCovering.N24.Lower.Candidate.CenterBalance.ContactRows08
public import DiskCovering.N24.Lower.Candidate.CenterBalance.ContactRows17
public import DiskCovering.N24.Lower.Candidate.CenterBalance.ContactRows26

/-! Local balance and the force sums at individual centers. -/

@[expose] public section

namespace DiskCovering.N24.Candidate
open VirtualWork
open scoped BigOperators
noncomputable section

private theorem work_checked (r : Fin 35) (j : Fin 23) :
    contactWork (contacts r) (Fin.castSucc j) = workTable r j := by
  fin_cases r
  · exact work_row_0 j
  · exact work_row_1 j
  · exact work_row_2 j
  · exact work_row_3 j
  · exact work_row_4 j
  · exact work_row_5 j
  · exact work_row_6 j
  · exact work_row_7 j
  · exact work_row_8 j
  · exact work_row_9 j
  · exact work_row_10 j
  · exact work_row_11 j
  · exact work_row_12 j
  · exact work_row_13 j
  · exact work_row_14 j
  · exact work_row_15 j
  · exact work_row_16 j
  · exact work_row_17 j
  · exact work_row_18 j
  · exact work_row_19 j
  · exact work_row_20 j
  · exact work_row_21 j
  · exact work_row_22 j
  · exact work_row_23 j
  · exact work_row_24 j
  · exact work_row_25 j
  · exact work_row_26 j
  · exact work_row_27 j
  · exact work_row_28 j
  · exact work_row_29 j
  · exact work_row_30 j
  · exact work_row_31 j
  · exact work_row_32 j
  · exact work_row_33 j
  · exact work_row_34 j

theorem local_checked (r : Fin 35) (j : Fin 23) :
    (Root.gradientExpr (orbitAddress r).1 (Fin.castSucc j)).eval Root.exactRoot +
      2*(Root.gradientExpr (orbitAddress r).1 23).eval Root.exactRoot*workTable r j = 0 := by
  have h := local_balance r j
  rwa [work_checked] at h

def atCenter (i : Fin 23) : Finset Rod :=
  (![{0,3,6,9,12,15},
  {1,18,21},
  {4,24,27},
  {7,10,30,33,36},
  {13,16,39,42,45},
  {5,14,25,40,48},
  {8,17,31,43,51,54},
  {2,11,19,34,57},
  {44,46,52,60,62},
  {32,37,55,64,66},
  {28,68,70},
  {22,69,72},
  {20,58,74,76},
  {26,49,78,80},
  {41,82,84},
  {47,61,83},
  {38,65,86},
  {35,87,88},
  {53,56,63,67},
  {23,73,75},
  {50,79,85},
  {59,77,89},
  {29,71,81}] : Fin 23 → Finset Rod) i

private theorem fiber (i : Fin 23) :
    Finset.univ.filter (fun e : Rod => (edges e).1 = centerVertex i) = ∅ ∧
    Finset.univ.filter (fun e : Rod => (edges e).2 = centerVertex i) = atCenter i := by
  revert i
  decide +kernel

private theorem scaled_port (e : Rod) :
    -weightedForce edges criticalWeight criticalNodes e =
      vsmul (orbitMass (orbitAddress (rodAddress e).source).1 / ((orbitAddress (rodAddress e).source).2 : ℝ)) (port e) := by
  rw [rod_force]
  apply Prod.ext <;> dsimp [vsmul,vsub,port,criticalWeight] <;> ring

theorem center_component (i : Fin 23) :
    nodeForce criticalNodes (centerVertex i) =
      (∑ e ∈ atCenter i, (orbitMass (orbitAddress (rodAddress e).source).1 / ((orbitAddress (rodAddress e).source).2 : ℝ))*(port e).1,
       ∑ e ∈ atCenter i, (orbitMass (orbitAddress (rodAddress e).source).1 / ((orbitAddress (rodAddress e).source).2 : ℝ))*(port e).2) := by
  apply Prod.ext <;> simp only [nodeForce,divergence,scalarDivergence,←Finset.sum_filter,(fiber i).1,(fiber i).2,Finset.sum_empty,zero_sub,←Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl; intro e _; exact congrArg Prod.fst (scaled_port e)
  · apply Finset.sum_congr rfl; intro e _; exact congrArg Prod.snd (scaled_port e)

def fiberSum (F : Rod → ℝ) : Fin 23 → ℝ :=
  ![F 0 + F 3 + F 6 + F 9 + F 12 + F 15,
  F 1 + F 18 + F 21,
  F 4 + F 24 + F 27,
  F 7 + F 10 + F 30 + F 33 + F 36,
  F 13 + F 16 + F 39 + F 42 + F 45,
  F 5 + F 14 + F 25 + F 40 + F 48,
  F 8 + F 17 + F 31 + F 43 + F 51 + F 54,
  F 2 + F 11 + F 19 + F 34 + F 57,
  F 44 + F 46 + F 52 + F 60 + F 62,
  F 32 + F 37 + F 55 + F 64 + F 66,
  F 28 + F 68 + F 70,
  F 22 + F 69 + F 72,
  F 20 + F 58 + F 74 + F 76,
  F 26 + F 49 + F 78 + F 80,
  F 41 + F 82 + F 84,
  F 47 + F 61 + F 83,
  F 38 + F 65 + F 86,
  F 35 + F 87 + F 88,
  F 53 + F 56 + F 63 + F 67,
  F 23 + F 73 + F 75,
  F 50 + F 79 + F 85,
  F 59 + F 77 + F 89,
  F 29 + F 71 + F 81]

set_option maxHeartbeats 1000000 in
theorem sum_atCenter (i : Fin 23) (F : Rod → ℝ) :
    (∑ e ∈ atCenter i, F e) = fiberSum F i := by
  fin_cases i <;> norm_num [atCenter,fiberSum,Finset.sum_insert,add_assoc,add_comm,add_left_comm]

theorem sum_kkt (f : Fin 18 → ℝ) :
    (∑ k, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp [Fin.sum_univ_succ,add_assoc]

end
end DiskCovering.N24.Candidate
