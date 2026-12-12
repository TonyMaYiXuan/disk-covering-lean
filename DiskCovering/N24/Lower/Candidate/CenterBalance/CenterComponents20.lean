module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.Local
public import DiskCovering.N24.Lower.Candidate.CenterBalance.Mirror

/-! Exact coordinate-wise force balance at the centers. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem center_21_0 : (nodeForce criticalNodes (centerVertex 20)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 50).1 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 79).1 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 85).1 = 0
  have h_0 := local_checked 0 21
  change ((Root.gradientExpr 0 21).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 21
  change ((Root.gradientExpr 1 21).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 21
  change ((Root.gradientExpr 2 21).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 21
  change ((Root.gradientExpr 3 21).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 21
  change ((Root.gradientExpr 4 21).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_9 := local_checked 9 21
  change ((Root.gradientExpr 5 21).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 79).1) = 0 at h_9
  have h_11 := local_checked 11 21
  change ((Root.gradientExpr 6 21).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 21
  change ((Root.gradientExpr 7 21).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 85).1) = 0 at h_12
  have h_15 := local_checked 15 21
  change ((Root.gradientExpr 8 21).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 21
  change ((Root.gradientExpr 9 21).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 21
  change ((Root.gradientExpr 10 21).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 21
  change ((Root.gradientExpr 11 21).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 21
  change ((Root.gradientExpr 12 21).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 21
  change ((Root.gradientExpr 13 21).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 21
  change ((Root.gradientExpr 14 21).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 21
  change ((Root.gradientExpr 15 21).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 21
  change ((Root.gradientExpr 16 21).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 50).1) = 0 at h_31
  have h_32 := local_checked 32 21
  change ((Root.gradientExpr 17 21).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 21
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 21).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_9 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_21_1 : (nodeForce criticalNodes (centerVertex 20)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 50).2 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 79).2 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 85).2 = 0
  have h_0 := local_checked 0 22
  change ((Root.gradientExpr 0 22).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 22
  change ((Root.gradientExpr 1 22).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 22
  change ((Root.gradientExpr 2 22).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 22
  change ((Root.gradientExpr 3 22).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 22
  change ((Root.gradientExpr 4 22).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_9 := local_checked 9 22
  change ((Root.gradientExpr 5 22).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 79).2) = 0 at h_9
  have h_11 := local_checked 11 22
  change ((Root.gradientExpr 6 22).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 22
  change ((Root.gradientExpr 7 22).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 85).2) = 0 at h_12
  have h_15 := local_checked 15 22
  change ((Root.gradientExpr 8 22).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 22
  change ((Root.gradientExpr 9 22).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 22
  change ((Root.gradientExpr 10 22).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 22
  change ((Root.gradientExpr 11 22).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 22
  change ((Root.gradientExpr 12 22).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 22
  change ((Root.gradientExpr 13 22).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 22
  change ((Root.gradientExpr 14 22).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 22
  change ((Root.gradientExpr 15 22).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 22
  change ((Root.gradientExpr 16 22).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 50).2) = 0 at h_31
  have h_32 := local_checked 32 22
  change ((Root.gradientExpr 17 22).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 22
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 22).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_9 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_22_0 : (nodeForce criticalNodes (centerVertex 21)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 59).1 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 77).1 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 89).1 = 0
  have h_0 := local_checked 0 21
  change ((Root.gradientExpr 0 21).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 21
  change ((Root.gradientExpr 1 21).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 21
  change ((Root.gradientExpr 2 21).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 21
  change ((Root.gradientExpr 3 21).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 21
  change ((Root.gradientExpr 4 21).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 21
  change ((Root.gradientExpr 5 21).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 77).1) = 0 at h_8
  have h_11 := local_checked 11 21
  change ((Root.gradientExpr 6 21).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_14 := local_checked 14 21
  change ((Root.gradientExpr 7 21).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 89).1) = 0 at h_14
  have h_15 := local_checked 15 21
  change ((Root.gradientExpr 8 21).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 21
  change ((Root.gradientExpr 9 21).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 21
  change ((Root.gradientExpr 10 21).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 21
  change ((Root.gradientExpr 11 21).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 21
  change ((Root.gradientExpr 12 21).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 21
  change ((Root.gradientExpr 13 21).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 21
  change ((Root.gradientExpr 14 21).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 21
  change ((Root.gradientExpr 15 21).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 21
  change ((Root.gradientExpr 16 21).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 59).1) = 0 at h_34
  have h_32 := local_checked 32 21
  change ((Root.gradientExpr 17 21).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 21
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 21).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 21).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_14 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_22_1 : (nodeForce criticalNodes (centerVertex 21)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 59).2 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 77).2 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 89).2 = 0
  have h_0 := local_checked 0 22
  change ((Root.gradientExpr 0 22).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 22
  change ((Root.gradientExpr 1 22).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 22
  change ((Root.gradientExpr 2 22).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 22
  change ((Root.gradientExpr 3 22).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 22
  change ((Root.gradientExpr 4 22).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 22
  change ((Root.gradientExpr 5 22).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(-(port 77).2) = 0 at h_8
  have h_11 := local_checked 11 22
  change ((Root.gradientExpr 6 22).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_14 := local_checked 14 22
  change ((Root.gradientExpr 7 22).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(-(port 89).2) = 0 at h_14
  have h_15 := local_checked 15 22
  change ((Root.gradientExpr 8 22).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 22
  change ((Root.gradientExpr 9 22).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 22
  change ((Root.gradientExpr 10 22).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 22
  change ((Root.gradientExpr 11 22).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 22
  change ((Root.gradientExpr 12 22).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 22
  change ((Root.gradientExpr 13 22).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 22
  change ((Root.gradientExpr 14 22).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 22
  change ((Root.gradientExpr 15 22).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 22
  change ((Root.gradientExpr 16 22).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(-(port 59).2) = 0 at h_34
  have h_32 := local_checked 32 22
  change ((Root.gradientExpr 17 22).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 22
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 22).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 22).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_14 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_23_0 : (nodeForce criticalNodes (centerVertex 22)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 29).1 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 71).1 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 81).1 = 0
  have h_0 := local_checked 0 19
  change ((Root.gradientExpr 0 19).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 19
  change ((Root.gradientExpr 1 19).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 19
  change ((Root.gradientExpr 2 19).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 19
  change ((Root.gradientExpr 3 19).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 71).1) = 0 at h_5
  have h_10 := local_checked 10 19
  change ((Root.gradientExpr 4 19).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 81).1) = 0 at h_10
  have h_8 := local_checked 8 19
  change ((Root.gradientExpr 5 19).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 19
  change ((Root.gradientExpr 6 19).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 19
  change ((Root.gradientExpr 7 19).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 19
  change ((Root.gradientExpr 8 19).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 19
  change ((Root.gradientExpr 9 19).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 19
  change ((Root.gradientExpr 10 19).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 19
  change ((Root.gradientExpr 11 19).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_24 := local_checked 24 19
  change ((Root.gradientExpr 12 19).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 29).1) = 0 at h_24
  have h_25 := local_checked 25 19
  change ((Root.gradientExpr 13 19).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 19
  change ((Root.gradientExpr 14 19).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 19
  change ((Root.gradientExpr 15 19).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 19
  change ((Root.gradientExpr 16 19).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 19
  change ((Root.gradientExpr 17 19).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 19
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 19).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 19).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_10 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_23_1 : (nodeForce criticalNodes (centerVertex 22)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 29).2 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 71).2 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 81).2 = 0
  have h_0 := local_checked 0 20
  change ((Root.gradientExpr 0 20).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 20
  change ((Root.gradientExpr 1 20).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 20
  change ((Root.gradientExpr 2 20).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 20
  change ((Root.gradientExpr 3 20).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 71).2) = 0 at h_5
  have h_10 := local_checked 10 20
  change ((Root.gradientExpr 4 20).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 81).2) = 0 at h_10
  have h_8 := local_checked 8 20
  change ((Root.gradientExpr 5 20).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 20
  change ((Root.gradientExpr 6 20).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 20
  change ((Root.gradientExpr 7 20).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 20
  change ((Root.gradientExpr 8 20).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 20
  change ((Root.gradientExpr 9 20).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 20
  change ((Root.gradientExpr 10 20).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 20
  change ((Root.gradientExpr 11 20).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_24 := local_checked 24 20
  change ((Root.gradientExpr 12 20).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 29).2) = 0 at h_24
  have h_25 := local_checked 25 20
  change ((Root.gradientExpr 13 20).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 20
  change ((Root.gradientExpr 14 20).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 20
  change ((Root.gradientExpr 15 20).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 20
  change ((Root.gradientExpr 16 20).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 20
  change ((Root.gradientExpr 17 20).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 20
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 20).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 20).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_10 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
