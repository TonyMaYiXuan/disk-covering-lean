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

theorem center_16_0 : (nodeForce criticalNodes (centerVertex 15)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 47).1 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 61).1 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 83).1 = 0
  have h_0 := local_checked 0 17
  change ((Root.gradientExpr 0 17).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 61).1) = 0 at h_0
  have h_1 := local_checked 1 17
  change ((Root.gradientExpr 1 17).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 17
  change ((Root.gradientExpr 2 17).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 17
  change ((Root.gradientExpr 3 17).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 17
  change ((Root.gradientExpr 4 17).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 17
  change ((Root.gradientExpr 5 17).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 17
  change ((Root.gradientExpr 6 17).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 83).1) = 0 at h_11
  have h_12 := local_checked 12 17
  change ((Root.gradientExpr 7 17).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 17
  change ((Root.gradientExpr 8 17).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 17
  change ((Root.gradientExpr 9 17).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 17
  change ((Root.gradientExpr 10 17).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 17
  change ((Root.gradientExpr 11 17).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 17
  change ((Root.gradientExpr 12 17).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 17
  change ((Root.gradientExpr 13 17).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 17
  change ((Root.gradientExpr 14 17).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_30 := local_checked 30 17
  change ((Root.gradientExpr 15 17).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 47).1) = 0 at h_30
  have h_31 := local_checked 31 17
  change ((Root.gradientExpr 16 17).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 17
  change ((Root.gradientExpr 17 17).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 17
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 17).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_16_1 : (nodeForce criticalNodes (centerVertex 15)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 47).2 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 61).2 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 83).2 = 0
  have h_0 := local_checked 0 18
  change ((Root.gradientExpr 0 18).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 61).2) = 0 at h_0
  have h_1 := local_checked 1 18
  change ((Root.gradientExpr 1 18).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 18
  change ((Root.gradientExpr 2 18).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 18
  change ((Root.gradientExpr 3 18).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 18
  change ((Root.gradientExpr 4 18).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 18
  change ((Root.gradientExpr 5 18).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 18
  change ((Root.gradientExpr 6 18).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 83).2) = 0 at h_11
  have h_12 := local_checked 12 18
  change ((Root.gradientExpr 7 18).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 18
  change ((Root.gradientExpr 8 18).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 18
  change ((Root.gradientExpr 9 18).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 18
  change ((Root.gradientExpr 10 18).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 18
  change ((Root.gradientExpr 11 18).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 18
  change ((Root.gradientExpr 12 18).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 18
  change ((Root.gradientExpr 13 18).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 18
  change ((Root.gradientExpr 14 18).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_30 := local_checked 30 18
  change ((Root.gradientExpr 15 18).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 47).2) = 0 at h_30
  have h_31 := local_checked 31 18
  change ((Root.gradientExpr 16 18).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 18
  change ((Root.gradientExpr 17 18).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 18
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 18).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_17_0 : (nodeForce criticalNodes (centerVertex 16)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 38).1 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 65).1 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 86).1 = 0
  have h_2 := local_checked 2 17
  change ((Root.gradientExpr 0 17).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 65).1) = 0 at h_2
  have h_1 := local_checked 1 17
  change ((Root.gradientExpr 1 17).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 17
  change ((Root.gradientExpr 2 17).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 17
  change ((Root.gradientExpr 3 17).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 17
  change ((Root.gradientExpr 4 17).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 17
  change ((Root.gradientExpr 5 17).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_13 := local_checked 13 17
  change ((Root.gradientExpr 6 17).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 86).1) = 0 at h_13
  have h_12 := local_checked 12 17
  change ((Root.gradientExpr 7 17).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 17
  change ((Root.gradientExpr 8 17).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 17
  change ((Root.gradientExpr 9 17).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 17
  change ((Root.gradientExpr 10 17).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 17
  change ((Root.gradientExpr 11 17).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 17
  change ((Root.gradientExpr 12 17).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 17
  change ((Root.gradientExpr 13 17).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 17
  change ((Root.gradientExpr 14 17).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 17
  change ((Root.gradientExpr 15 17).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 38).1) = 0 at h_27
  have h_31 := local_checked 31 17
  change ((Root.gradientExpr 16 17).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 17
  change ((Root.gradientExpr 17 17).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 17
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 17).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 17).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_2 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_13 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_17_1 : (nodeForce criticalNodes (centerVertex 16)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 38).2 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 65).2 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 86).2 = 0
  have h_2 := local_checked 2 18
  change ((Root.gradientExpr 0 18).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(-(port 65).2) = 0 at h_2
  have h_1 := local_checked 1 18
  change ((Root.gradientExpr 1 18).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 18
  change ((Root.gradientExpr 2 18).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 18
  change ((Root.gradientExpr 3 18).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 18
  change ((Root.gradientExpr 4 18).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 18
  change ((Root.gradientExpr 5 18).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_13 := local_checked 13 18
  change ((Root.gradientExpr 6 18).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(-(port 86).2) = 0 at h_13
  have h_12 := local_checked 12 18
  change ((Root.gradientExpr 7 18).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 18
  change ((Root.gradientExpr 8 18).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 18
  change ((Root.gradientExpr 9 18).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 18
  change ((Root.gradientExpr 10 18).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 18
  change ((Root.gradientExpr 11 18).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 18
  change ((Root.gradientExpr 12 18).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 18
  change ((Root.gradientExpr 13 18).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 18
  change ((Root.gradientExpr 14 18).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 18
  change ((Root.gradientExpr 15 18).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(-(port 38).2) = 0 at h_27
  have h_31 := local_checked 31 18
  change ((Root.gradientExpr 16 18).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 18
  change ((Root.gradientExpr 17 18).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 18
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 18).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 18).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_2 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_13 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_18_0 : (nodeForce criticalNodes (centerVertex 17)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 35).1 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 87).1 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 88).1 = 0
  have h_0 := local_checked 0 15
  change ((Root.gradientExpr 0 15).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 15
  change ((Root.gradientExpr 1 15).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 15
  change ((Root.gradientExpr 2 15).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 15
  change ((Root.gradientExpr 3 15).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 15
  change ((Root.gradientExpr 4 15).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 15
  change ((Root.gradientExpr 5 15).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_13 := local_checked 13 15
  change ((Root.gradientExpr 6 15).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 87).1) = 0 at h_13
  have h_14 := local_checked 14 15
  change ((Root.gradientExpr 7 15).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 88).1) = 0 at h_14
  have h_15 := local_checked 15 15
  change ((Root.gradientExpr 8 15).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 15
  change ((Root.gradientExpr 9 15).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 15
  change ((Root.gradientExpr 10 15).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 15
  change ((Root.gradientExpr 11 15).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 15
  change ((Root.gradientExpr 12 15).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 15
  change ((Root.gradientExpr 13 15).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 15
  change ((Root.gradientExpr 14 15).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 35).1) = 0 at h_26
  have h_27 := local_checked 27 15
  change ((Root.gradientExpr 15 15).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 15
  change ((Root.gradientExpr 16 15).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 15
  change ((Root.gradientExpr 17 15).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 15
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 15).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_13 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_14 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_18_1 : (nodeForce criticalNodes (centerVertex 17)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 35).2 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 87).2 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 88).2 = 0
  have h_0 := local_checked 0 16
  change ((Root.gradientExpr 0 16).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 16
  change ((Root.gradientExpr 1 16).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 16
  change ((Root.gradientExpr 2 16).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 16
  change ((Root.gradientExpr 3 16).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 16
  change ((Root.gradientExpr 4 16).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 16
  change ((Root.gradientExpr 5 16).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_13 := local_checked 13 16
  change ((Root.gradientExpr 6 16).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(-(port 87).2) = 0 at h_13
  have h_14 := local_checked 14 16
  change ((Root.gradientExpr 7 16).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(-(port 88).2) = 0 at h_14
  have h_15 := local_checked 15 16
  change ((Root.gradientExpr 8 16).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 16
  change ((Root.gradientExpr 9 16).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 16
  change ((Root.gradientExpr 10 16).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 16
  change ((Root.gradientExpr 11 16).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 16
  change ((Root.gradientExpr 12 16).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 16
  change ((Root.gradientExpr 13 16).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 16
  change ((Root.gradientExpr 14 16).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(-(port 35).2) = 0 at h_26
  have h_27 := local_checked 27 16
  change ((Root.gradientExpr 15 16).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 16
  change ((Root.gradientExpr 16 16).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 16
  change ((Root.gradientExpr 17 16).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 16
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 16).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_13 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_14 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_19_0 : (nodeForce criticalNodes (centerVertex 18)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 53).1 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 56).1 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 63).1 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 67).1 = 0
  have h_0 := local_checked 0 2
  change ((Root.gradientExpr 0 2).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 2
  change ((Root.gradientExpr 1 2).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*((port 63).1) = 0 at h_1
  have h_3 := local_checked 3 2
  change ((Root.gradientExpr 1 2).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*((port 67).1) = 0 at h_3
  have h_4 := local_checked 4 2
  change ((Root.gradientExpr 2 2).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 2
  change ((Root.gradientExpr 3 2).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 2
  change ((Root.gradientExpr 4 2).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 2
  change ((Root.gradientExpr 5 2).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 2
  change ((Root.gradientExpr 6 2).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 2
  change ((Root.gradientExpr 7 2).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 2
  change ((Root.gradientExpr 8 2).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 2
  change ((Root.gradientExpr 9 2).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 2
  change ((Root.gradientExpr 10 2).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 2
  change ((Root.gradientExpr 11 2).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 2
  change ((Root.gradientExpr 12 2).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 2
  change ((Root.gradientExpr 13 2).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 2
  change ((Root.gradientExpr 14 2).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 2
  change ((Root.gradientExpr 15 2).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 2
  change ((Root.gradientExpr 16 2).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 2
  change ((Root.gradientExpr 17 2).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 53).1) = 0 at h_32
  have h_33 := local_checked 33 2
  change ((Root.gradientExpr 17 2).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 56).1) = 0 at h_33
  have hk := Root.stationarity_components 2
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 2).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 2).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(2:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_3 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(2:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(2:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(2:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(2:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(2:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(2:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(2:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(2:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(2:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(2:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(2:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(2:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(2:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(2:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(2:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_33 - (1/(2:ℝ))*hk

theorem center_19_1 : (nodeForce criticalNodes (centerVertex 18)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 53).2 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 56).2 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 63).2 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 67).2 = 0
  rw [mirror_53_56_1,mirror_63_67_1]
  ring

theorem center_20_0 : (nodeForce criticalNodes (centerVertex 19)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 23).1 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 73).1 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 75).1 = 0
  have h_0 := local_checked 0 19
  change ((Root.gradientExpr 0 19).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 19
  change ((Root.gradientExpr 1 19).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 19
  change ((Root.gradientExpr 2 19).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_6 := local_checked 6 19
  change ((Root.gradientExpr 3 19).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 73).1) = 0 at h_6
  have h_7 := local_checked 7 19
  change ((Root.gradientExpr 4 19).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 75).1) = 0 at h_7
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
  have h_22 := local_checked 22 19
  change ((Root.gradientExpr 12 19).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 23).1) = 0 at h_22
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
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_6 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_20_1 : (nodeForce criticalNodes (centerVertex 19)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 23).2 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 73).2 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 75).2 = 0
  have h_0 := local_checked 0 20
  change ((Root.gradientExpr 0 20).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 20
  change ((Root.gradientExpr 1 20).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 20
  change ((Root.gradientExpr 2 20).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_6 := local_checked 6 20
  change ((Root.gradientExpr 3 20).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(-(port 73).2) = 0 at h_6
  have h_7 := local_checked 7 20
  change ((Root.gradientExpr 4 20).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(-(port 75).2) = 0 at h_7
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
  have h_22 := local_checked 22 20
  change ((Root.gradientExpr 12 20).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(-(port 23).2) = 0 at h_22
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
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_6 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
