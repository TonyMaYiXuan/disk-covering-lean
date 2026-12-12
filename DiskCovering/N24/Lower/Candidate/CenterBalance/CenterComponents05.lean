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

theorem center_6_0 : (nodeForce criticalNodes (centerVertex 5)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 5).1 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 14).1 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 25).1 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 40).1 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 48).1 = 0
  have h_0 := local_checked 0 7
  change ((Root.gradientExpr 0 7).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 7
  change ((Root.gradientExpr 1 7).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 7
  change ((Root.gradientExpr 2 7).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 7
  change ((Root.gradientExpr 3 7).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 7
  change ((Root.gradientExpr 4 7).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 7
  change ((Root.gradientExpr 5 7).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 7
  change ((Root.gradientExpr 6 7).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 7
  change ((Root.gradientExpr 7 7).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_16 := local_checked 16 7
  change ((Root.gradientExpr 8 7).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 5).1) = 0 at h_16
  have h_17 := local_checked 17 7
  change ((Root.gradientExpr 9 7).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_19 := local_checked 19 7
  change ((Root.gradientExpr 10 7).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 14).1) = 0 at h_19
  have h_23 := local_checked 23 7
  change ((Root.gradientExpr 11 7).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 25).1) = 0 at h_23
  have h_22 := local_checked 22 7
  change ((Root.gradientExpr 12 7).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 7
  change ((Root.gradientExpr 13 7).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_28 := local_checked 28 7
  change ((Root.gradientExpr 14 7).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 40).1) = 0 at h_28
  have h_27 := local_checked 27 7
  change ((Root.gradientExpr 15 7).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 7
  change ((Root.gradientExpr 16 7).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 48).1) = 0 at h_31
  have h_32 := local_checked 32 7
  change ((Root.gradientExpr 17 7).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 7
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 7).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_16 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_19 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_6_1 : (nodeForce criticalNodes (centerVertex 5)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 5).2 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 14).2 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 25).2 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 40).2 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 48).2 = 0
  have h_0 := local_checked 0 8
  change ((Root.gradientExpr 0 8).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 8
  change ((Root.gradientExpr 1 8).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 8
  change ((Root.gradientExpr 2 8).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 8
  change ((Root.gradientExpr 3 8).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 8
  change ((Root.gradientExpr 4 8).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 8
  change ((Root.gradientExpr 5 8).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 8
  change ((Root.gradientExpr 6 8).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 8
  change ((Root.gradientExpr 7 8).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_16 := local_checked 16 8
  change ((Root.gradientExpr 8 8).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 5).2) = 0 at h_16
  have h_17 := local_checked 17 8
  change ((Root.gradientExpr 9 8).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_19 := local_checked 19 8
  change ((Root.gradientExpr 10 8).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 14).2) = 0 at h_19
  have h_23 := local_checked 23 8
  change ((Root.gradientExpr 11 8).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 25).2) = 0 at h_23
  have h_22 := local_checked 22 8
  change ((Root.gradientExpr 12 8).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 8
  change ((Root.gradientExpr 13 8).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_28 := local_checked 28 8
  change ((Root.gradientExpr 14 8).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 40).2) = 0 at h_28
  have h_27 := local_checked 27 8
  change ((Root.gradientExpr 15 8).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 8
  change ((Root.gradientExpr 16 8).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 48).2) = 0 at h_31
  have h_32 := local_checked 32 8
  change ((Root.gradientExpr 17 8).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 8
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 8).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_16 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_19 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_7_0 : (nodeForce criticalNodes (centerVertex 6)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 8).1 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 17).1 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 31).1 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 43).1 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 51).1 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 54).1 = 0
  have h_0 := local_checked 0 1
  change ((Root.gradientExpr 0 1).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 1
  change ((Root.gradientExpr 1 1).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 1
  change ((Root.gradientExpr 2 1).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 1
  change ((Root.gradientExpr 3 1).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 1
  change ((Root.gradientExpr 4 1).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 1
  change ((Root.gradientExpr 5 1).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 1
  change ((Root.gradientExpr 6 1).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 1
  change ((Root.gradientExpr 7 1).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 1
  change ((Root.gradientExpr 8 1).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 1
  change ((Root.gradientExpr 9 1).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 8).1) = 0 at h_17
  have h_20 := local_checked 20 1
  change ((Root.gradientExpr 9 1).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*((port 17).1) = 0 at h_20
  have h_18 := local_checked 18 1
  change ((Root.gradientExpr 10 1).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 1
  change ((Root.gradientExpr 11 1).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 1
  change ((Root.gradientExpr 12 1).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 1
  change ((Root.gradientExpr 13 1).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 31).1) = 0 at h_25
  have h_29 := local_checked 29 1
  change ((Root.gradientExpr 13 1).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 43).1) = 0 at h_29
  have h_26 := local_checked 26 1
  change ((Root.gradientExpr 14 1).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 1
  change ((Root.gradientExpr 15 1).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 1
  change ((Root.gradientExpr 16 1).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 1
  change ((Root.gradientExpr 17 1).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 51).1) = 0 at h_32
  have h_33 := local_checked 33 1
  change ((Root.gradientExpr 17 1).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 54).1) = 0 at h_33
  have hk := Root.stationarity_components 1
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 1).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 1).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(2:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(2:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(2:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(2:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(2:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(2:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(2:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(2:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(2:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_20 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(2:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(2:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(2:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_29 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(2:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(2:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(2:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_33 - (1/(2:ℝ))*hk

theorem center_7_1 : (nodeForce criticalNodes (centerVertex 6)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 8).2 + (((Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 23).eval Root.exactRoot)) / (2:ℝ))*(port 17).2 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 31).2 + (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 43).2 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 51).2 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 54).2 = 0
  rw [mirror_8_17_1,mirror_31_43_1,mirror_51_54_1]
  ring

theorem center_8_0 : (nodeForce criticalNodes (centerVertex 7)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 2).1 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 11).1 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 19).1 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 34).1 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 57).1 = 0
  have h_0 := local_checked 0 7
  change ((Root.gradientExpr 0 7).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 7
  change ((Root.gradientExpr 1 7).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 7
  change ((Root.gradientExpr 2 7).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 7
  change ((Root.gradientExpr 3 7).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 7
  change ((Root.gradientExpr 4 7).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 7
  change ((Root.gradientExpr 5 7).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 7
  change ((Root.gradientExpr 6 7).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 7
  change ((Root.gradientExpr 7 7).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 7
  change ((Root.gradientExpr 8 7).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*((port 2).1) = 0 at h_15
  have h_17 := local_checked 17 7
  change ((Root.gradientExpr 9 7).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 7
  change ((Root.gradientExpr 10 7).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*((port 11).1) = 0 at h_18
  have h_21 := local_checked 21 7
  change ((Root.gradientExpr 11 7).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 19).1) = 0 at h_21
  have h_22 := local_checked 22 7
  change ((Root.gradientExpr 12 7).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 7
  change ((Root.gradientExpr 13 7).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 7
  change ((Root.gradientExpr 14 7).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 34).1) = 0 at h_26
  have h_27 := local_checked 27 7
  change ((Root.gradientExpr 15 7).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 7
  change ((Root.gradientExpr 16 7).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 57).1) = 0 at h_34
  have h_32 := local_checked 32 7
  change ((Root.gradientExpr 17 7).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 7
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 7).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 7).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_8_1 : (nodeForce criticalNodes (centerVertex 7)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 23).eval Root.exactRoot)) / (2:ℝ))*(port 2).2 + (((Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 23).eval Root.exactRoot)) / (2:ℝ))*(port 11).2 + (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 19).2 + (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 34).2 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 57).2 = 0
  have h_0 := local_checked 0 8
  change ((Root.gradientExpr 0 8).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 8
  change ((Root.gradientExpr 1 8).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 8
  change ((Root.gradientExpr 2 8).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 8
  change ((Root.gradientExpr 3 8).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 8
  change ((Root.gradientExpr 4 8).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 8
  change ((Root.gradientExpr 5 8).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 8
  change ((Root.gradientExpr 6 8).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 8
  change ((Root.gradientExpr 7 8).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 8
  change ((Root.gradientExpr 8 8).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(-(port 2).2) = 0 at h_15
  have h_17 := local_checked 17 8
  change ((Root.gradientExpr 9 8).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 8
  change ((Root.gradientExpr 10 8).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(-(port 11).2) = 0 at h_18
  have h_21 := local_checked 21 8
  change ((Root.gradientExpr 11 8).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(-(port 19).2) = 0 at h_21
  have h_22 := local_checked 22 8
  change ((Root.gradientExpr 12 8).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 8
  change ((Root.gradientExpr 13 8).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 8
  change ((Root.gradientExpr 14 8).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(-(port 34).2) = 0 at h_26
  have h_27 := local_checked 27 8
  change ((Root.gradientExpr 15 8).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 8
  change ((Root.gradientExpr 16 8).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(-(port 57).2) = 0 at h_34
  have h_32 := local_checked 32 8
  change ((Root.gradientExpr 17 8).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 8
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 8).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 8).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_9_0 : (nodeForce criticalNodes (centerVertex 8)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 44).1 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 46).1 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 52).1 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 60).1 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 62).1 = 0
  have h_0 := local_checked 0 9
  change ((Root.gradientExpr 0 9).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 60).1) = 0 at h_0
  have h_1 := local_checked 1 9
  change ((Root.gradientExpr 1 9).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*((port 62).1) = 0 at h_1
  have h_4 := local_checked 4 9
  change ((Root.gradientExpr 2 9).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 9
  change ((Root.gradientExpr 3 9).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 9
  change ((Root.gradientExpr 4 9).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 9
  change ((Root.gradientExpr 5 9).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 9
  change ((Root.gradientExpr 6 9).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 9
  change ((Root.gradientExpr 7 9).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 9
  change ((Root.gradientExpr 8 9).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 9
  change ((Root.gradientExpr 9 9).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 9
  change ((Root.gradientExpr 10 9).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 9
  change ((Root.gradientExpr 11 9).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 9
  change ((Root.gradientExpr 12 9).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_29 := local_checked 29 9
  change ((Root.gradientExpr 13 9).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 44).1) = 0 at h_29
  have h_26 := local_checked 26 9
  change ((Root.gradientExpr 14 9).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_30 := local_checked 30 9
  change ((Root.gradientExpr 15 9).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 46).1) = 0 at h_30
  have h_31 := local_checked 31 9
  change ((Root.gradientExpr 16 9).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 9
  change ((Root.gradientExpr 17 9).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 52).1) = 0 at h_32
  have hk := Root.stationarity_components 9
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 9).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_29 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_9_1 : (nodeForce criticalNodes (centerVertex 8)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 44).2 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 46).2 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 52).2 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 60).2 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 62).2 = 0
  have h_0 := local_checked 0 10
  change ((Root.gradientExpr 0 10).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 60).2) = 0 at h_0
  have h_1 := local_checked 1 10
  change ((Root.gradientExpr 1 10).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*((port 62).2) = 0 at h_1
  have h_4 := local_checked 4 10
  change ((Root.gradientExpr 2 10).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 10
  change ((Root.gradientExpr 3 10).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 10
  change ((Root.gradientExpr 4 10).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 10
  change ((Root.gradientExpr 5 10).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 10
  change ((Root.gradientExpr 6 10).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 10
  change ((Root.gradientExpr 7 10).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 10
  change ((Root.gradientExpr 8 10).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 10
  change ((Root.gradientExpr 9 10).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 10
  change ((Root.gradientExpr 10 10).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 10
  change ((Root.gradientExpr 11 10).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 10
  change ((Root.gradientExpr 12 10).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_29 := local_checked 29 10
  change ((Root.gradientExpr 13 10).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 44).2) = 0 at h_29
  have h_26 := local_checked 26 10
  change ((Root.gradientExpr 14 10).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_30 := local_checked 30 10
  change ((Root.gradientExpr 15 10).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 46).2) = 0 at h_30
  have h_31 := local_checked 31 10
  change ((Root.gradientExpr 16 10).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 10
  change ((Root.gradientExpr 17 10).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 52).2) = 0 at h_32
  have hk := Root.stationarity_components 10
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 10).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_29 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_30 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_10_0 : (nodeForce criticalNodes (centerVertex 9)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 32).1 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 37).1 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 55).1 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 64).1 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 66).1 = 0
  have h_2 := local_checked 2 9
  change ((Root.gradientExpr 0 9).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*((port 64).1) = 0 at h_2
  have h_3 := local_checked 3 9
  change ((Root.gradientExpr 1 9).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*((port 66).1) = 0 at h_3
  have h_4 := local_checked 4 9
  change ((Root.gradientExpr 2 9).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 9
  change ((Root.gradientExpr 3 9).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 9
  change ((Root.gradientExpr 4 9).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 9
  change ((Root.gradientExpr 5 9).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 9
  change ((Root.gradientExpr 6 9).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 9
  change ((Root.gradientExpr 7 9).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 9
  change ((Root.gradientExpr 8 9).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 9
  change ((Root.gradientExpr 9 9).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 9
  change ((Root.gradientExpr 10 9).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 9
  change ((Root.gradientExpr 11 9).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 9
  change ((Root.gradientExpr 12 9).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 9
  change ((Root.gradientExpr 13 9).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*((port 32).1) = 0 at h_25
  have h_26 := local_checked 26 9
  change ((Root.gradientExpr 14 9).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 9
  change ((Root.gradientExpr 15 9).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*((port 37).1) = 0 at h_27
  have h_31 := local_checked 31 9
  change ((Root.gradientExpr 16 9).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_33 := local_checked 33 9
  change ((Root.gradientExpr 17 9).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*((port 55).1) = 0 at h_33
  have hk := Root.stationarity_components 9
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 9).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 9).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_2 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_3 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_33 - (1/(4:ℝ))*hk

theorem center_10_1 : (nodeForce criticalNodes (centerVertex 9)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 23).eval Root.exactRoot)) / (2:ℝ))*(port 32).2 + (((Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 23).eval Root.exactRoot)) / (2:ℝ))*(port 37).2 + (((Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 23).eval Root.exactRoot)) / (2:ℝ))*(port 55).2 + (((Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 23).eval Root.exactRoot)) / (2:ℝ))*(port 64).2 + (((Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 23).eval Root.exactRoot)) / (2:ℝ))*(port 66).2 = 0
  have h_2 := local_checked 2 10
  change ((Root.gradientExpr 0 10).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(-(port 64).2) = 0 at h_2
  have h_3 := local_checked 3 10
  change ((Root.gradientExpr 1 10).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(-(port 66).2) = 0 at h_3
  have h_4 := local_checked 4 10
  change ((Root.gradientExpr 2 10).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 10
  change ((Root.gradientExpr 3 10).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 10
  change ((Root.gradientExpr 4 10).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 10
  change ((Root.gradientExpr 5 10).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 10
  change ((Root.gradientExpr 6 10).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 10
  change ((Root.gradientExpr 7 10).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 10
  change ((Root.gradientExpr 8 10).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 10
  change ((Root.gradientExpr 9 10).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 10
  change ((Root.gradientExpr 10 10).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 10
  change ((Root.gradientExpr 11 10).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 10
  change ((Root.gradientExpr 12 10).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 10
  change ((Root.gradientExpr 13 10).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(-(port 32).2) = 0 at h_25
  have h_26 := local_checked 26 10
  change ((Root.gradientExpr 14 10).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 10
  change ((Root.gradientExpr 15 10).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(-(port 37).2) = 0 at h_27
  have h_31 := local_checked 31 10
  change ((Root.gradientExpr 16 10).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_33 := local_checked 33 10
  change ((Root.gradientExpr 17 10).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(-(port 55).2) = 0 at h_33
  have hk := Root.stationarity_components 10
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 10).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 10).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_2 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_3 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_33 - (-1/(4:ℝ))*hk

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
