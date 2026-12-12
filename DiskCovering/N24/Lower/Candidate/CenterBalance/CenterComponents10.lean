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

theorem center_11_0 : (nodeForce criticalNodes (centerVertex 10)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 28).1 + (((Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 23).eval Root.exactRoot)) / ((1 : ℕ) : ℝ))*(port 68).1 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 70).1 = 0
  norm_num only [Nat.cast_one]
  have h_0 := local_checked 0 11
  change ((Root.gradientExpr 0 11).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 11
  change ((Root.gradientExpr 1 11).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 11
  change ((Root.gradientExpr 2 11).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*((port 68).1 + (port 69).1) = 0 at h_4
  have h_5 := local_checked 5 11
  change ((Root.gradientExpr 3 11).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 70).1) = 0 at h_5
  have h_7 := local_checked 7 11
  change ((Root.gradientExpr 4 11).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 11
  change ((Root.gradientExpr 5 11).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 11
  change ((Root.gradientExpr 6 11).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 11
  change ((Root.gradientExpr 7 11).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 11
  change ((Root.gradientExpr 8 11).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 11
  change ((Root.gradientExpr 9 11).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 11
  change ((Root.gradientExpr 10 11).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 11
  change ((Root.gradientExpr 11 11).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_24 := local_checked 24 11
  change ((Root.gradientExpr 12 11).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 28).1) = 0 at h_24
  have h_25 := local_checked 25 11
  change ((Root.gradientExpr 13 11).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 11
  change ((Root.gradientExpr 14 11).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 11
  change ((Root.gradientExpr 15 11).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 11
  change ((Root.gradientExpr 16 11).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 11
  change ((Root.gradientExpr 17 11).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 11
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 11).eval Root.exactRoot) = 0 at hk
  rw [mirror_68_69_0] at *
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_11_1 : (nodeForce criticalNodes (centerVertex 10)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 28).2 + (((Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 23).eval Root.exactRoot)) / ((1 : ℕ) : ℝ))*(port 68).2 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 70).2 = 0
  norm_num only [Nat.cast_one]
  have h_0 := local_checked 0 12
  change ((Root.gradientExpr 0 12).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 12
  change ((Root.gradientExpr 1 12).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 12
  change ((Root.gradientExpr 2 12).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*((port 68).2 + -(port 69).2) = 0 at h_4
  have h_5 := local_checked 5 12
  change ((Root.gradientExpr 3 12).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 70).2) = 0 at h_5
  have h_7 := local_checked 7 12
  change ((Root.gradientExpr 4 12).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 12
  change ((Root.gradientExpr 5 12).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 12
  change ((Root.gradientExpr 6 12).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 12
  change ((Root.gradientExpr 7 12).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 12
  change ((Root.gradientExpr 8 12).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 12
  change ((Root.gradientExpr 9 12).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 12
  change ((Root.gradientExpr 10 12).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 12
  change ((Root.gradientExpr 11 12).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_24 := local_checked 24 12
  change ((Root.gradientExpr 12 12).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 28).2) = 0 at h_24
  have h_25 := local_checked 25 12
  change ((Root.gradientExpr 13 12).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 12
  change ((Root.gradientExpr 14 12).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 12
  change ((Root.gradientExpr 15 12).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 12
  change ((Root.gradientExpr 16 12).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 12
  change ((Root.gradientExpr 17 12).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 12
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 12).eval Root.exactRoot) = 0 at hk
  rw [mirror_68_69_1] at *
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_24 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_12_0 : (nodeForce criticalNodes (centerVertex 11)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 22).1 + (((Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 23).eval Root.exactRoot)) / ((1 : ℕ) : ℝ))*(port 69).1 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 72).1 = 0
  norm_num only [Nat.cast_one]
  have h_0 := local_checked 0 11
  change ((Root.gradientExpr 0 11).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 11
  change ((Root.gradientExpr 1 11).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 11
  change ((Root.gradientExpr 2 11).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*((port 68).1 + (port 69).1) = 0 at h_4
  have h_6 := local_checked 6 11
  change ((Root.gradientExpr 3 11).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*((port 72).1) = 0 at h_6
  have h_7 := local_checked 7 11
  change ((Root.gradientExpr 4 11).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 11
  change ((Root.gradientExpr 5 11).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 11
  change ((Root.gradientExpr 6 11).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 11
  change ((Root.gradientExpr 7 11).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 11
  change ((Root.gradientExpr 8 11).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 11
  change ((Root.gradientExpr 9 11).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 11
  change ((Root.gradientExpr 10 11).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 11
  change ((Root.gradientExpr 11 11).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 11
  change ((Root.gradientExpr 12 11).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*((port 22).1) = 0 at h_22
  have h_25 := local_checked 25 11
  change ((Root.gradientExpr 13 11).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 11
  change ((Root.gradientExpr 14 11).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 11
  change ((Root.gradientExpr 15 11).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 11
  change ((Root.gradientExpr 16 11).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 11
  change ((Root.gradientExpr 17 11).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 11
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 11).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 11).eval Root.exactRoot) = 0 at hk
  rw [mirror_68_69_0] at *
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_6 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_12_1 : (nodeForce criticalNodes (centerVertex 11)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 23).eval Root.exactRoot)) / (2:ℝ))*(port 22).2 + (((Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 23).eval Root.exactRoot)) / ((1 : ℕ) : ℝ))*(port 69).2 + (((Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 23).eval Root.exactRoot)) / (2:ℝ))*(port 72).2 = 0
  norm_num only [Nat.cast_one]
  have h_0 := local_checked 0 12
  change ((Root.gradientExpr 0 12).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 12
  change ((Root.gradientExpr 1 12).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 12
  change ((Root.gradientExpr 2 12).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*((port 68).2 + -(port 69).2) = 0 at h_4
  have h_6 := local_checked 6 12
  change ((Root.gradientExpr 3 12).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(-(port 72).2) = 0 at h_6
  have h_7 := local_checked 7 12
  change ((Root.gradientExpr 4 12).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(0) = 0 at h_7
  have h_8 := local_checked 8 12
  change ((Root.gradientExpr 5 12).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(0) = 0 at h_8
  have h_11 := local_checked 11 12
  change ((Root.gradientExpr 6 12).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 12
  change ((Root.gradientExpr 7 12).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 12
  change ((Root.gradientExpr 8 12).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 12
  change ((Root.gradientExpr 9 12).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 12
  change ((Root.gradientExpr 10 12).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 12
  change ((Root.gradientExpr 11 12).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(0) = 0 at h_21
  have h_22 := local_checked 22 12
  change ((Root.gradientExpr 12 12).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(-(port 22).2) = 0 at h_22
  have h_25 := local_checked 25 12
  change ((Root.gradientExpr 13 12).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 12
  change ((Root.gradientExpr 14 12).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 12
  change ((Root.gradientExpr 15 12).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 12
  change ((Root.gradientExpr 16 12).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 12
  change ((Root.gradientExpr 17 12).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 12
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 12).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 12).eval Root.exactRoot) = 0 at hk
  rw [mirror_68_69_1] at *
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_6 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_13_0 : (nodeForce criticalNodes (centerVertex 12)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 20).1 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 58).1 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 74).1 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 76).1 = 0
  have h_0 := local_checked 0 13
  change ((Root.gradientExpr 0 13).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 13
  change ((Root.gradientExpr 1 13).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 13
  change ((Root.gradientExpr 2 13).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 13
  change ((Root.gradientExpr 3 13).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 13
  change ((Root.gradientExpr 4 13).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 74).1) = 0 at h_7
  have h_8 := local_checked 8 13
  change ((Root.gradientExpr 5 13).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 76).1) = 0 at h_8
  have h_11 := local_checked 11 13
  change ((Root.gradientExpr 6 13).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 13
  change ((Root.gradientExpr 7 13).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 13
  change ((Root.gradientExpr 8 13).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 13
  change ((Root.gradientExpr 9 13).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 13
  change ((Root.gradientExpr 10 13).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 13
  change ((Root.gradientExpr 11 13).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 20).1) = 0 at h_21
  have h_22 := local_checked 22 13
  change ((Root.gradientExpr 12 13).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 13
  change ((Root.gradientExpr 13 13).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 13
  change ((Root.gradientExpr 14 13).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 13
  change ((Root.gradientExpr 15 13).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 13
  change ((Root.gradientExpr 16 13).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 58).1) = 0 at h_34
  have h_32 := local_checked 32 13
  change ((Root.gradientExpr 17 13).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 13
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 13).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_13_1 : (nodeForce criticalNodes (centerVertex 12)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 20).2 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 58).2 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 74).2 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 76).2 = 0
  have h_0 := local_checked 0 14
  change ((Root.gradientExpr 0 14).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 14
  change ((Root.gradientExpr 1 14).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 14
  change ((Root.gradientExpr 2 14).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 14
  change ((Root.gradientExpr 3 14).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_7 := local_checked 7 14
  change ((Root.gradientExpr 4 14).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*(-(port 74).2) = 0 at h_7
  have h_8 := local_checked 8 14
  change ((Root.gradientExpr 5 14).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*(-(port 76).2) = 0 at h_8
  have h_11 := local_checked 11 14
  change ((Root.gradientExpr 6 14).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 14
  change ((Root.gradientExpr 7 14).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 14
  change ((Root.gradientExpr 8 14).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 14
  change ((Root.gradientExpr 9 14).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 14
  change ((Root.gradientExpr 10 14).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_21 := local_checked 21 14
  change ((Root.gradientExpr 11 14).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*(-(port 20).2) = 0 at h_21
  have h_22 := local_checked 22 14
  change ((Root.gradientExpr 12 14).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 14
  change ((Root.gradientExpr 13 14).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 14
  change ((Root.gradientExpr 14 14).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 14
  change ((Root.gradientExpr 15 14).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_34 := local_checked 34 14
  change ((Root.gradientExpr 16 14).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(-(port 58).2) = 0 at h_34
  have h_32 := local_checked 32 14
  change ((Root.gradientExpr 17 14).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 14
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 14).eval Root.exactRoot) = 0 at hk
  linear_combination (-1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (-1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (-1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (-1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (-1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (-1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (-1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (-1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (-1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (-1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (-1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (-1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (-1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (-1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (-1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (-1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (-1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_34 + (-1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (-1/(4:ℝ))*hk

theorem center_14_0 : (nodeForce criticalNodes (centerVertex 13)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 26).1 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 49).1 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 78).1 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 80).1 = 0
  have h_0 := local_checked 0 13
  change ((Root.gradientExpr 0 13).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 13
  change ((Root.gradientExpr 1 13).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 13
  change ((Root.gradientExpr 2 13).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 13
  change ((Root.gradientExpr 3 13).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_10 := local_checked 10 13
  change ((Root.gradientExpr 4 13).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 80).1) = 0 at h_10
  have h_9 := local_checked 9 13
  change ((Root.gradientExpr 5 13).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 78).1) = 0 at h_9
  have h_11 := local_checked 11 13
  change ((Root.gradientExpr 6 13).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 13
  change ((Root.gradientExpr 7 13).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 13
  change ((Root.gradientExpr 8 13).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 13
  change ((Root.gradientExpr 9 13).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 13
  change ((Root.gradientExpr 10 13).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_23 := local_checked 23 13
  change ((Root.gradientExpr 11 13).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 26).1) = 0 at h_23
  have h_22 := local_checked 22 13
  change ((Root.gradientExpr 12 13).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 13
  change ((Root.gradientExpr 13 13).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 13
  change ((Root.gradientExpr 14 13).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 13
  change ((Root.gradientExpr 15 13).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 13
  change ((Root.gradientExpr 16 13).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 49).1) = 0 at h_31
  have h_32 := local_checked 32 13
  change ((Root.gradientExpr 17 13).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 13
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 13).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 13).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_10 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_9 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_14_1 : (nodeForce criticalNodes (centerVertex 13)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 23).eval Root.exactRoot)) / (2:ℝ))*(port 26).2 + (((Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 23).eval Root.exactRoot)) / (2:ℝ))*(port 49).2 + (((Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 23).eval Root.exactRoot)) / (2:ℝ))*(port 78).2 + (((Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 23).eval Root.exactRoot)) / (2:ℝ))*(port 80).2 = 0
  have h_0 := local_checked 0 14
  change ((Root.gradientExpr 0 14).eval Root.exactRoot) + 2*((Root.gradientExpr 0 23).eval Root.exactRoot)*(0) = 0 at h_0
  have h_1 := local_checked 1 14
  change ((Root.gradientExpr 1 14).eval Root.exactRoot) + 2*((Root.gradientExpr 1 23).eval Root.exactRoot)*(0) = 0 at h_1
  have h_4 := local_checked 4 14
  change ((Root.gradientExpr 2 14).eval Root.exactRoot) + 2*((Root.gradientExpr 2 23).eval Root.exactRoot)*(0) = 0 at h_4
  have h_5 := local_checked 5 14
  change ((Root.gradientExpr 3 14).eval Root.exactRoot) + 2*((Root.gradientExpr 3 23).eval Root.exactRoot)*(0) = 0 at h_5
  have h_10 := local_checked 10 14
  change ((Root.gradientExpr 4 14).eval Root.exactRoot) + 2*((Root.gradientExpr 4 23).eval Root.exactRoot)*((port 80).2) = 0 at h_10
  have h_9 := local_checked 9 14
  change ((Root.gradientExpr 5 14).eval Root.exactRoot) + 2*((Root.gradientExpr 5 23).eval Root.exactRoot)*((port 78).2) = 0 at h_9
  have h_11 := local_checked 11 14
  change ((Root.gradientExpr 6 14).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*(0) = 0 at h_11
  have h_12 := local_checked 12 14
  change ((Root.gradientExpr 7 14).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*(0) = 0 at h_12
  have h_15 := local_checked 15 14
  change ((Root.gradientExpr 8 14).eval Root.exactRoot) + 2*((Root.gradientExpr 8 23).eval Root.exactRoot)*(0) = 0 at h_15
  have h_17 := local_checked 17 14
  change ((Root.gradientExpr 9 14).eval Root.exactRoot) + 2*((Root.gradientExpr 9 23).eval Root.exactRoot)*(0) = 0 at h_17
  have h_18 := local_checked 18 14
  change ((Root.gradientExpr 10 14).eval Root.exactRoot) + 2*((Root.gradientExpr 10 23).eval Root.exactRoot)*(0) = 0 at h_18
  have h_23 := local_checked 23 14
  change ((Root.gradientExpr 11 14).eval Root.exactRoot) + 2*((Root.gradientExpr 11 23).eval Root.exactRoot)*((port 26).2) = 0 at h_23
  have h_22 := local_checked 22 14
  change ((Root.gradientExpr 12 14).eval Root.exactRoot) + 2*((Root.gradientExpr 12 23).eval Root.exactRoot)*(0) = 0 at h_22
  have h_25 := local_checked 25 14
  change ((Root.gradientExpr 13 14).eval Root.exactRoot) + 2*((Root.gradientExpr 13 23).eval Root.exactRoot)*(0) = 0 at h_25
  have h_26 := local_checked 26 14
  change ((Root.gradientExpr 14 14).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*(0) = 0 at h_26
  have h_27 := local_checked 27 14
  change ((Root.gradientExpr 15 14).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 14
  change ((Root.gradientExpr 16 14).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*((port 49).2) = 0 at h_31
  have h_32 := local_checked 32 14
  change ((Root.gradientExpr 17 14).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 14
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 14).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 14).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_10 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_9 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_23 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_26 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_15_0 : (nodeForce criticalNodes (centerVertex 14)).1 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 41).1 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 82).1 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 84).1 = 0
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
  have h_11 := local_checked 11 15
  change ((Root.gradientExpr 6 15).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 82).1) = 0 at h_11
  have h_12 := local_checked 12 15
  change ((Root.gradientExpr 7 15).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 84).1) = 0 at h_12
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
  have h_28 := local_checked 28 15
  change ((Root.gradientExpr 14 15).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 41).1) = 0 at h_28
  have h_27 := local_checked 27 15
  change ((Root.gradientExpr 15 15).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 15
  change ((Root.gradientExpr 16 15).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 15
  change ((Root.gradientExpr 17 15).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 15
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 15).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 15).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

theorem center_15_1 : (nodeForce criticalNodes (centerVertex 14)).2 = 0 := by
  rw [center_component]
  dsimp only
  rw [sum_atCenter]
  change (((Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 23).eval Root.exactRoot)) / (2:ℝ))*(port 41).2 + (((Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 23).eval Root.exactRoot)) / (2:ℝ))*(port 82).2 + (((Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 23).eval Root.exactRoot)) / (2:ℝ))*(port 84).2 = 0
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
  have h_11 := local_checked 11 16
  change ((Root.gradientExpr 6 16).eval Root.exactRoot) + 2*((Root.gradientExpr 6 23).eval Root.exactRoot)*((port 82).2) = 0 at h_11
  have h_12 := local_checked 12 16
  change ((Root.gradientExpr 7 16).eval Root.exactRoot) + 2*((Root.gradientExpr 7 23).eval Root.exactRoot)*((port 84).2) = 0 at h_12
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
  have h_28 := local_checked 28 16
  change ((Root.gradientExpr 14 16).eval Root.exactRoot) + 2*((Root.gradientExpr 14 23).eval Root.exactRoot)*((port 41).2) = 0 at h_28
  have h_27 := local_checked 27 16
  change ((Root.gradientExpr 15 16).eval Root.exactRoot) + 2*((Root.gradientExpr 15 23).eval Root.exactRoot)*(0) = 0 at h_27
  have h_31 := local_checked 31 16
  change ((Root.gradientExpr 16 16).eval Root.exactRoot) + 2*((Root.gradientExpr 16 23).eval Root.exactRoot)*(0) = 0 at h_31
  have h_32 := local_checked 32 16
  change ((Root.gradientExpr 17 16).eval Root.exactRoot) + 2*((Root.gradientExpr 17 23).eval Root.exactRoot)*(0) = 0 at h_32
  have hk := Root.stationarity_components 16
  rw [sum_kkt] at hk
  change (Root.exactRoot (Root.multiplierIndex 0))*((Root.gradientExpr 0 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 1))*((Root.gradientExpr 1 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 2))*((Root.gradientExpr 2 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 3))*((Root.gradientExpr 3 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 4))*((Root.gradientExpr 4 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 5))*((Root.gradientExpr 5 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 6))*((Root.gradientExpr 6 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 7))*((Root.gradientExpr 7 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 8))*((Root.gradientExpr 8 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 9))*((Root.gradientExpr 9 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 10))*((Root.gradientExpr 10 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 11))*((Root.gradientExpr 11 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 12))*((Root.gradientExpr 12 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 13))*((Root.gradientExpr 13 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 14))*((Root.gradientExpr 14 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 15))*((Root.gradientExpr 15 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 16))*((Root.gradientExpr 16 16).eval Root.exactRoot) + (Root.exactRoot (Root.multiplierIndex 17))*((Root.gradientExpr 17 16).eval Root.exactRoot) = 0 at hk
  linear_combination (1*(Root.exactRoot (Root.multiplierIndex 0))/(4:ℝ))*h_0 + (1*(Root.exactRoot (Root.multiplierIndex 1))/(4:ℝ))*h_1 + (1*(Root.exactRoot (Root.multiplierIndex 2))/(4:ℝ))*h_4 + (1*(Root.exactRoot (Root.multiplierIndex 3))/(4:ℝ))*h_5 + (1*(Root.exactRoot (Root.multiplierIndex 4))/(4:ℝ))*h_7 + (1*(Root.exactRoot (Root.multiplierIndex 5))/(4:ℝ))*h_8 + (1*(Root.exactRoot (Root.multiplierIndex 6))/(4:ℝ))*h_11 + (1*(Root.exactRoot (Root.multiplierIndex 7))/(4:ℝ))*h_12 + (1*(Root.exactRoot (Root.multiplierIndex 8))/(4:ℝ))*h_15 + (1*(Root.exactRoot (Root.multiplierIndex 9))/(4:ℝ))*h_17 + (1*(Root.exactRoot (Root.multiplierIndex 10))/(4:ℝ))*h_18 + (1*(Root.exactRoot (Root.multiplierIndex 11))/(4:ℝ))*h_21 + (1*(Root.exactRoot (Root.multiplierIndex 12))/(4:ℝ))*h_22 + (1*(Root.exactRoot (Root.multiplierIndex 13))/(4:ℝ))*h_25 + (1*(Root.exactRoot (Root.multiplierIndex 14))/(4:ℝ))*h_28 + (1*(Root.exactRoot (Root.multiplierIndex 15))/(4:ℝ))*h_27 + (1*(Root.exactRoot (Root.multiplierIndex 16))/(4:ℝ))*h_31 + (1*(Root.exactRoot (Root.multiplierIndex 17))/(4:ℝ))*h_32 - (1/(4:ℝ))*hk

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
