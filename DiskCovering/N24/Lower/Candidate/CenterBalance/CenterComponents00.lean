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

theorem center_0_0 : (nodeForce criticalNodes (centerVertex 0)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 0).1 + (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 3).1 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 6).1 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 9).1 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 12).1 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 15).1 = 0
  have h_0 := local_checked 0 0
  change ((Root.gradientExpr 0 0).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 0
  change ((Root.gradientExpr 1 0).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 0
  change ((Root.gradientExpr 2 0).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 0
  change ((Root.gradientExpr 3 0).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 0
  change ((Root.gradientExpr 4 0).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 0
  change ((Root.gradientExpr 5 0).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 0
  change ((Root.gradientExpr 6 0).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 0
  change ((Root.gradientExpr 7 0).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 0
  change ((Root.gradientExpr 8 0).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 0).1) = 0 at h_15
  have h_16 := local_checked 16 0
  change ((Root.gradientExpr 8 0).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 3).1) = 0 at h_16
  have h_17 := local_checked 17 0
  change ((Root.gradientExpr 9 0).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 6).1) = 0 at h_17
  have h_20 := local_checked 20 0
  change ((Root.gradientExpr 9 0).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 15).1) = 0 at h_20
  have h_18 := local_checked 18 0
  change ((Root.gradientExpr 10 0).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 9).1) = 0 at h_18
  have h_19 := local_checked 19 0
  change ((Root.gradientExpr 10 0).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 12).1) = 0 at h_19
  have h_21 := local_checked 21 0
  change ((Root.gradientExpr 11 0).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 0
  change ((Root.gradientExpr 12 0).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 0
  change ((Root.gradientExpr 13 0).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 0
  change ((Root.gradientExpr 14 0).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 0
  change ((Root.gradientExpr 15 0).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 0
  change ((Root.gradientExpr 16 0).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 0
  change ((Root.gradientExpr 17 0).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 0
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 0).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 0).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(2:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(2:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(2:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(2:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(2:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(2:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(2:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(2:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_16 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_20 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_19 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(2:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(2:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(2:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(2:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(2:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(2:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(2:ℝ))*h_32 - (1/(2:ℝ))*hk

theorem center_0_1 : (nodeForce criticalNodes (centerVertex 0)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 0).2 + (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 3).2 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 6).2 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 9).2 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 12).2 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 15).2 = 0
  rw [mirror_0_3_1,mirror_6_15_1,mirror_9_12_1]
  ring

theorem center_1_0 : (nodeForce criticalNodes (centerVertex 1)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 1).1 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 18).1 + (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 21).1 = 0
  have h_0 := local_checked 0 3
  change ((Root.gradientExpr 0 3).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 3
  change ((Root.gradientExpr 1 3).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 3
  change ((Root.gradientExpr 2 3).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 3
  change ((Root.gradientExpr 3 3).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 3
  change ((Root.gradientExpr 4 3).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 3
  change ((Root.gradientExpr 5 3).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 3
  change ((Root.gradientExpr 6 3).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 3
  change ((Root.gradientExpr 7 3).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 3
  change ((Root.gradientExpr 8 3).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 1).1) = 0 at h_15
  have h_17 := local_checked 17 3
  change ((Root.gradientExpr 9 3).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 3
  change ((Root.gradientExpr 10 3).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 3
  change ((Root.gradientExpr 11 3).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 18).1) = 0 at h_21
  have h_22 := local_checked 22 3
  change ((Root.gradientExpr 12 3).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 21).1) = 0 at h_22
  have h_25 := local_checked 25 3
  change ((Root.gradientExpr 13 3).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 3
  change ((Root.gradientExpr 14 3).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 3
  change ((Root.gradientExpr 15 3).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 3
  change ((Root.gradientExpr 16 3).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 3
  change ((Root.gradientExpr 17 3).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 3
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 3).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_1_1 : (nodeForce criticalNodes (centerVertex 1)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 1).2 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 18).2 + (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 21).2 = 0
  have h_0 := local_checked 0 4
  change ((Root.gradientExpr 0 4).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 4
  change ((Root.gradientExpr 1 4).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 4
  change ((Root.gradientExpr 2 4).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 4
  change ((Root.gradientExpr 3 4).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 4
  change ((Root.gradientExpr 4 4).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 4
  change ((Root.gradientExpr 5 4).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 4
  change ((Root.gradientExpr 6 4).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 4
  change ((Root.gradientExpr 7 4).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 4
  change ((Root.gradientExpr 8 4).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(-(port 1).2) = 0 at h_15
  have h_17 := local_checked 17 4
  change ((Root.gradientExpr 9 4).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 4
  change ((Root.gradientExpr 10 4).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 4
  change ((Root.gradientExpr 11 4).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(-(port 18).2) = 0 at h_21
  have h_22 := local_checked 22 4
  change ((Root.gradientExpr 12 4).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(-(port 21).2) = 0 at h_22
  have h_25 := local_checked 25 4
  change ((Root.gradientExpr 13 4).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 4
  change ((Root.gradientExpr 14 4).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 4
  change ((Root.gradientExpr 15 4).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 4
  change ((Root.gradientExpr 16 4).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 4
  change ((Root.gradientExpr 17 4).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 4
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 4).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_3_0 : (nodeForce criticalNodes (centerVertex 2)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 4).1 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 24).1 + (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 27).1 = 0
  have h_0 := local_checked 0 3
  change ((Root.gradientExpr 0 3).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 3
  change ((Root.gradientExpr 1 3).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 3
  change ((Root.gradientExpr 2 3).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 3
  change ((Root.gradientExpr 3 3).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 3
  change ((Root.gradientExpr 4 3).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 3
  change ((Root.gradientExpr 5 3).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 3
  change ((Root.gradientExpr 6 3).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 3
  change ((Root.gradientExpr 7 3).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_16 := local_checked 16 3
  change ((Root.gradientExpr 8 3).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 4).1) = 0 at h_16
  have h_17 := local_checked 17 3
  change ((Root.gradientExpr 9 3).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 3
  change ((Root.gradientExpr 10 3).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_23 := local_checked 23 3
  change ((Root.gradientExpr 11 3).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 24).1) = 0 at h_23
  have h_24 := local_checked 24 3
  change ((Root.gradientExpr 12 3).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 27).1) = 0 at h_24
  have h_25 := local_checked 25 3
  change ((Root.gradientExpr 13 3).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 3
  change ((Root.gradientExpr 14 3).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 3
  change ((Root.gradientExpr 15 3).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 3
  change ((Root.gradientExpr 16 3).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 3
  change ((Root.gradientExpr 17 3).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 3
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 3).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 3).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_16 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_3_1 : (nodeForce criticalNodes (centerVertex 2)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 4).2 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 24).2 + (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 27).2 = 0
  have h_0 := local_checked 0 4
  change ((Root.gradientExpr 0 4).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 4
  change ((Root.gradientExpr 1 4).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 4
  change ((Root.gradientExpr 2 4).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 4
  change ((Root.gradientExpr 3 4).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 4
  change ((Root.gradientExpr 4 4).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 4
  change ((Root.gradientExpr 5 4).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 4
  change ((Root.gradientExpr 6 4).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 4
  change ((Root.gradientExpr 7 4).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_16 := local_checked 16 4
  change ((Root.gradientExpr 8 4).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 4).2) = 0 at h_16
  have h_17 := local_checked 17 4
  change ((Root.gradientExpr 9 4).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 4
  change ((Root.gradientExpr 10 4).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_23 := local_checked 23 4
  change ((Root.gradientExpr 11 4).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 24).2) = 0 at h_23
  have h_24 := local_checked 24 4
  change ((Root.gradientExpr 12 4).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 27).2) = 0 at h_24
  have h_25 := local_checked 25 4
  change ((Root.gradientExpr 13 4).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 4
  change ((Root.gradientExpr 14 4).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 4
  change ((Root.gradientExpr 15 4).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 4
  change ((Root.gradientExpr 16 4).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 4
  change ((Root.gradientExpr 17 4).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 4
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 4).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 4).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_16 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_4_0 : (nodeForce criticalNodes (centerVertex 3)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 7).1 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 10).1 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 30).1 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 33).1 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 36).1 = 0
  have h_0 := local_checked 0 5
  change ((Root.gradientExpr 0 5).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 5
  change ((Root.gradientExpr 1 5).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 5
  change ((Root.gradientExpr 2 5).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 5
  change ((Root.gradientExpr 3 5).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 5
  change ((Root.gradientExpr 4 5).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 5
  change ((Root.gradientExpr 5 5).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 5
  change ((Root.gradientExpr 6 5).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 5
  change ((Root.gradientExpr 7 5).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 5
  change ((Root.gradientExpr 8 5).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 5
  change ((Root.gradientExpr 9 5).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 7).1) = 0 at h_17
  have h_18 := local_checked 18 5
  change ((Root.gradientExpr 10 5).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 10).1) = 0 at h_18
  have h_21 := local_checked 21 5
  change ((Root.gradientExpr 11 5).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 5
  change ((Root.gradientExpr 12 5).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 5
  change ((Root.gradientExpr 13 5).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 30).1) = 0 at h_25
  have h_26 := local_checked 26 5
  change ((Root.gradientExpr 14 5).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 33).1) = 0 at h_26
  have h_27 := local_checked 27 5
  change ((Root.gradientExpr 15 5).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 36).1) = 0 at h_27
  have h_31 := local_checked 31 5
  change ((Root.gradientExpr 16 5).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 5
  change ((Root.gradientExpr 17 5).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 5
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 5).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_4_1 : (nodeForce criticalNodes (centerVertex 3)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 7).2 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 10).2 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 30).2 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 33).2 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 36).2 = 0
  have h_0 := local_checked 0 6
  change ((Root.gradientExpr 0 6).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 6
  change ((Root.gradientExpr 1 6).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 6
  change ((Root.gradientExpr 2 6).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 6
  change ((Root.gradientExpr 3 6).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 6
  change ((Root.gradientExpr 4 6).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 6
  change ((Root.gradientExpr 5 6).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 6
  change ((Root.gradientExpr 6 6).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 6
  change ((Root.gradientExpr 7 6).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 6
  change ((Root.gradientExpr 8 6).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 6
  change ((Root.gradientExpr 9 6).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(-(port 7).2) = 0 at h_17
  have h_18 := local_checked 18 6
  change ((Root.gradientExpr 10 6).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(-(port 10).2) = 0 at h_18
  have h_21 := local_checked 21 6
  change ((Root.gradientExpr 11 6).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 6
  change ((Root.gradientExpr 12 6).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 6
  change ((Root.gradientExpr 13 6).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(-(port 30).2) = 0 at h_25
  have h_26 := local_checked 26 6
  change ((Root.gradientExpr 14 6).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(-(port 33).2) = 0 at h_26
  have h_27 := local_checked 27 6
  change ((Root.gradientExpr 15 6).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(-(port 36).2) = 0 at h_27
  have h_31 := local_checked 31 6
  change ((Root.gradientExpr 16 6).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 6
  change ((Root.gradientExpr 17 6).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 6
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 6).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_5_0 : (nodeForce criticalNodes (centerVertex 4)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 13).1 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 16).1 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 39).1 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 42).1 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 45).1 = 0
  have h_0 := local_checked 0 5
  change ((Root.gradientExpr 0 5).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 5
  change ((Root.gradientExpr 1 5).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 5
  change ((Root.gradientExpr 2 5).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 5
  change ((Root.gradientExpr 3 5).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 5
  change ((Root.gradientExpr 4 5).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 5
  change ((Root.gradientExpr 5 5).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 5
  change ((Root.gradientExpr 6 5).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 5
  change ((Root.gradientExpr 7 5).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 5
  change ((Root.gradientExpr 8 5).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_20 := local_checked 20 5
  change ((Root.gradientExpr 9 5).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 16).1) = 0 at h_20
  have h_19 := local_checked 19 5
  change ((Root.gradientExpr 10 5).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 13).1) = 0 at h_19
  have h_21 := local_checked 21 5
  change ((Root.gradientExpr 11 5).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 5
  change ((Root.gradientExpr 12 5).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_29 := local_checked 29 5
  change ((Root.gradientExpr 13 5).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 42).1) = 0 at h_29
  have h_28 := local_checked 28 5
  change ((Root.gradientExpr 14 5).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 39).1) = 0 at h_28
  have h_30 := local_checked 30 5
  change ((Root.gradientExpr 15 5).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 45).1) = 0 at h_30
  have h_31 := local_checked 31 5
  change ((Root.gradientExpr 16 5).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 5
  change ((Root.gradientExpr 17 5).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 5
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 5).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 5).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_20 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_19 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_29 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_5_1 : (nodeForce criticalNodes (centerVertex 4)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 13).2 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 16).2 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 39).2 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 42).2 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 45).2 = 0
  have h_0 := local_checked 0 6
  change ((Root.gradientExpr 0 6).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 6
  change ((Root.gradientExpr 1 6).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 6
  change ((Root.gradientExpr 2 6).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 6
  change ((Root.gradientExpr 3 6).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 6
  change ((Root.gradientExpr 4 6).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 6
  change ((Root.gradientExpr 5 6).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 6
  change ((Root.gradientExpr 6 6).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 6
  change ((Root.gradientExpr 7 6).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 6
  change ((Root.gradientExpr 8 6).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_20 := local_checked 20 6
  change ((Root.gradientExpr 9 6).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 16).2) = 0 at h_20
  have h_19 := local_checked 19 6
  change ((Root.gradientExpr 10 6).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 13).2) = 0 at h_19
  have h_21 := local_checked 21 6
  change ((Root.gradientExpr 11 6).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 6
  change ((Root.gradientExpr 12 6).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_29 := local_checked 29 6
  change ((Root.gradientExpr 13 6).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 42).2) = 0 at h_29
  have h_28 := local_checked 28 6
  change ((Root.gradientExpr 14 6).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 39).2) = 0 at h_28
  have h_30 := local_checked 30 6
  change ((Root.gradientExpr 15 6).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 45).2) = 0 at h_30
  have h_31 := local_checked 31 6
  change ((Root.gradientExpr 16 6).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 6
  change ((Root.gradientExpr 17 6).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 6
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 6).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 6).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_20 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_19 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_29 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
