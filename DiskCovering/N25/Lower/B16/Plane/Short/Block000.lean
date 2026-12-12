module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B16.Plane.Actual

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Short.Block000

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/8)))) ([((-2523/100000),(2523/100000)), ((7/12500),(159/2500)), ((6371/100000),(3431/25000)), ((1707/12500),(19503/100000)), ((10033/50000),(25299/100000)), ((13641/50000),(6347/20000)), ((33791/100000),(19561/50000)), ((4099/10000),(2273/5000)), ((47263/100000),(52737/100000)), ((2727/5000),(5901/10000)), ((30439/50000),(66209/100000)), ((13653/20000),(36359/50000)), ((74701/100000),(39967/50000)), ((80497/100000),(10793/12500)), ((21569/25000),(93629/100000)), ((2341/2500),(12493/12500))]) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

theorem t0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 0=((15/32) + (-15/16)*P.X 0 + (-7/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have h := theta_zero P
  simp only [half] at h
  rw [show shellSlot 0 = (0 : Fin 8) by decide, show shellSlot 1 = (0 : Fin 8) by decide, show shellSlot 2 = (1 : Fin 8) by decide, show shellSlot 3 = (1 : Fin 8) by decide, show shellSlot 4 = (2 : Fin 8) by decide, show shellSlot 5 = (2 : Fin 8) by decide, show shellSlot 6 = (3 : Fin 8) by decide, show shellSlot 7 = (3 : Fin 8) by decide, show shellSlot 8 = (4 : Fin 8) by decide, show shellSlot 9 = (4 : Fin 8) by decide, show shellSlot 10 = (5 : Fin 8) by decide, show shellSlot 11 = (5 : Fin 8) by decide, show shellSlot 12 = (6 : Fin 8) by decide, show shellSlot 13 = (6 : Fin 8) by decide, show shellSlot 14 = (7 : Fin 8) by decide] at h
  norm_num at h
  linarith only [h]

theorem t1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 1=((15/32) + (1/16)*P.X 0 + (-7/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 0
  have hh : half P 0=P.X 0 := by
    simp only [half]
    rw [show shellSlot 0 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t0 P,step]

theorem t2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 2=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 1
  have hh : half P 1=P.Y 0 := by
    simp only [half]
    rw [show shellSlot 1 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t1 P,step]

theorem t3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 3=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 2
  have hh : half P 2=P.X 1 := by
    simp only [half]
    rw [show shellSlot 2 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t2 P,step]

theorem t4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 4=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 3
  have hh : half P 3=P.Y 1 := by
    simp only [half]
    rw [show shellSlot 3 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t3 P,step]

theorem t5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 5=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 4
  have hh : half P 4=P.X 2 := by
    simp only [half]
    rw [show shellSlot 4 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t4 P,step]

theorem t6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 6=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 5
  have hh : half P 5=P.Y 2 := by
    simp only [half]
    rw [show shellSlot 5 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t5 P,step]

theorem t7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 7=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 6
  have hh : half P 6=P.X 3 := by
    simp only [half]
    rw [show shellSlot 6 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t6 P,step]

theorem t8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 8=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 7
  have hh : half P 7=P.Y 3 := by
    simp only [half]
    rw [show shellSlot 7 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t7 P,step]

theorem t9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 9=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 8
  have hh : half P 8=P.X 4 := by
    simp only [half]
    rw [show shellSlot 8 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t8 P,step]

theorem t10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 10=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 9
  have hh : half P 9=P.Y 4 := by
    simp only [half]
    rw [show shellSlot 9 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t9 P,step]

theorem t11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 11=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 10
  have hh : half P 10=P.X 5 := by
    simp only [half]
    rw [show shellSlot 10 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t10 P,step]

theorem t12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 12=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 11
  have hh : half P 11=P.Y 5 := by
    simp only [half]
    rw [show shellSlot 11 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t11 P,step]

theorem t13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 13=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 12
  have hh : half P 12=P.X 6 := by
    simp only [half]
    rw [show shellSlot 12 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t12 P,step]

theorem t14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 14=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (7/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 13
  have hh : half P 13=P.Y 6 := by
    simp only [half]
    rw [show shellSlot 13 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t13 P,step]

theorem t15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) : theta P Finset.univ 15=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (7/8)*P.Y 6 + (15/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 14
  have hh : half P 14=P.X 7 := by
    simp only [half]
    rw [show shellSlot 14 = (7 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t14 P,step]

private theorem bound0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (-2523/100000)≤theta P Finset.univ 0 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q534 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 false false
  push_cast at q534
  have q537 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false false
  push_cast at q537
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3506603/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (944899/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (788649/2500000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (4123717/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (876283/10000000)))
      (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (8194103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (44741/125000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (1994911/5000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (6944103/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6319103/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1729083/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2235937/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1349377/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (592587/2500000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4444103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3819103/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3194103/10000000)))
      (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (2569103/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (573523/2500000)))
      (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (217659/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (365933/5000000)))
      (mul_le_mul_of_nonneg_left q534 (by norm_num : (0 : ℝ) ≤ (2941301/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q537 (by norm_num : (0 : ℝ) ≤ (729589/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1944103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (7/100000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (59/1000000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (21/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (21/500000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (21/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 0≤(2523/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q541 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 true true
  push_cast at q541
  have q551 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 true false
  push_cast at q551
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3506603/10000000)))
      (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (2569103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3194103/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (3819103/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4444103/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1349377/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (592587/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1729083/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2235937/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6319103/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (73857/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1994911/5000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7569103/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (365891/500000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (876283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (788649/2500000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (944899/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q541 (by norm_num : (0 : ℝ) ≤ (2941301/10000000)))
      (mul_le_mul_of_nonneg_left q551 (by norm_num : (0 : ℝ) ≤ (729589/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (292291/2000000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (1564503/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (217659/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (11319103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (21/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (21/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (21/1000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (59/1000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (7/12500)≤theta P Finset.univ 1 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q35 : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 true
  push_cast at q35
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q235 : P.X 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 true
  push_cast at q235
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q523 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true false
  push_cast at q523
  have q560 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+((1 : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false true
  push_cast at q560
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2947861/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (13453/156250))))
      (add_le_add (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (1064251/1250000)))
      (mul_le_mul_of_nonneg_left q35 (by norm_num : (0 : ℝ) ≤ (7/8)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (3847479/5000000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (187227/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (7959059/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (7956217/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (7331217/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (6706217/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (6081217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (890999/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4831217/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4145101/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (12223/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2739973/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1833461/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (561927/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q235 (by norm_num : (0 : ℝ) ≤ (442597/2500000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (537553/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q523 (by norm_num : (0 : ℝ) ≤ (33979/625000)))
      (mul_le_mul_of_nonneg_left q560 (by norm_num : (0 : ℝ) ≤ (560829/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1706217/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (19/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (23/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (7/100000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 1≤(159/2500) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q517 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q517
  have q519 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q519
  have q542 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true true
  push_cast at q542
  have q549 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true false
  push_cast at q549
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3715107/10000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (770107/2500000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (5109803/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5734803/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (29299/156250))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4484667/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (6984803/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (39111/200000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5654253/10000000)))
      (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (8234803/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (132089/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (1659361/10000000)))
      (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (39641/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (364827/1250000)))
      (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (2247/16000))))
      (add_le_add (mul_le_mul_of_nonneg_left q517 (by norm_num : (0 : ℝ) ≤ (952191/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q519 (by norm_num : (0 : ℝ) ≤ (126619/5000000)))
      (mul_le_mul_of_nonneg_left q542 (by norm_num : (0 : ℝ) ≤ (19943/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q549 (by norm_num : (0 : ℝ) ≤ (2855237/5000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (1074159/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (1011611/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (11359803/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (31783943/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (27/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (69/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (129/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (11/1000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (6371/100000)≤theta P Finset.univ 2 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q35 : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 true
  push_cast at q35
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q51 : P.Y 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 false
  push_cast at q51
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q239 : P.X 7+(((16/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 7 true
  push_cast at q239
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (357/1600)))
      (add_le_add (mul_le_mul_of_nonneg_left q35 (by norm_num : (0 : ℝ) ≤ (2784091/5000000)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (1903409/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q51 (by norm_num : (0 : ℝ) ≤ (7/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (409091/2000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1215909/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (3/4)))
      (add_le_add (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (2102273/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (5/8)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (9/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (3559783/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (815217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (3/8)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1/8)))))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q239 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (1/8))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1/8)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (107/1600)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (3/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (9/2000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (197/1600))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 2≤(3431/25000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q17 : P.Y 0+((0 : ℚ) : ℝ)/2*P.arc 0 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 0 false
  push_cast at q17
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q519 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q519
  have q535 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 false false
  push_cast at q535
  have q538 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q538
  have q549 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true false
  push_cast at q549
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (111/320)))
      (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (5524339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3850661/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1923077/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (3774897/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (624141/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2512019/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (2824519/5000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (166179/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (305393/500000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3449519/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (3762019/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (614507/5000000)))
      (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (881029/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2735043/10000000)))
      (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (1/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (741687/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q519 (by norm_num : (0 : ℝ) ≤ (39563/10000000)))
      (mul_le_mul_of_nonneg_left q535 (by norm_num : (0 : ℝ) ≤ (36809/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q538 (by norm_num : (0 : ℝ) ≤ (345553/10000000)))
      (mul_le_mul_of_nonneg_left q549 (by norm_num : (0 : ℝ) ≤ (1358173/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (1856303/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (5324519/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (13/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (13/100000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (27888623/100000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (1707/12500)≤theta P Finset.univ 3 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q239 : P.X 7+(((16/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 7 true
  push_cast at q239
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q554 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 true false
  push_cast at q554
  have q560 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+((1 : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false true
  push_cast at q560
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q568 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false false
  push_cast at q568
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2698997/10000000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (1911567/2500000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (148439/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (9238683/10000000)))
      (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (76693/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (8306911/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (803989/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7363683/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (6738683/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (6113683/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (5488683/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1222151/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (221997/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (1068753/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1664389/10000000)))
      (mul_le_mul_of_nonneg_left q239 (by norm_num : (0 : ℝ) ≤ (1039389/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (488683/10000000)))
      (mul_le_mul_of_nonneg_left q554 (by norm_num : (0 : ℝ) ≤ (15579/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q560 (by norm_num : (0 : ℝ) ≤ (2657/78125)))
      (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (124527/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q568 (by norm_num : (0 : ℝ) ≤ (1235407/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (2363683/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (11/100000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (11/500000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/31250000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (17/200000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 3≤(19503/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q17 : P.Y 0+((0 : ℚ) : ℝ)/2*P.arc 0 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 0 false
  push_cast at q17
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q534 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 false false
  push_cast at q534
  have q538 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q538
  have q549 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true false
  push_cast at q549
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (104259/250000)))
      (mul_le_mul_of_nonneg_left q17 (by norm_num : (0 : ℝ) ≤ (31367/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (8718633/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1477543/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3209957/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (48009/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4574097/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (460029/2500000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3358981/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5824097/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (488431/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4495373/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7074097/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7699097/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (112069/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (666817/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (441707/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1204427/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q534 (by norm_num : (0 : ℝ) ≤ (314953/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q538 (by norm_num : (0 : ℝ) ≤ (17721/156250)))
      (mul_le_mul_of_nonneg_left q549 (by norm_num : (0 : ℝ) ≤ (870799/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (1276417/5000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (10824097/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (13/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (21/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (9/250000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (10033/50000)≤theta P Finset.univ 4 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q445 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((11/5) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 6 ear6 true false true rfl
  push_cast at q445
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q561 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false true
  push_cast at q561
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q568 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false false
  push_cast at q568
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1940087/5000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (2142003/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (26483/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (732019/5000000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (1909091/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (626389/2500000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1142601/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (6028283/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1017601/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (955101/1000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (892601/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (830101/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7086123/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (34129/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (43823/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (102973/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (77973/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left q445 (by norm_num : (0 : ℝ) ≤ (9217/156250)))
      (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (1784007/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q561 (by norm_num : (0 : ℝ) ≤ (270201/5000000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (2166491/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q568 (by norm_num : (0 : ℝ) ≤ (554903/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (517601/1000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (11/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (21/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (73/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (247/2000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 4≤(25299/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q441 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  push_cast at q441
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q513 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 true true
  push_cast at q513
  have q537 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false false
  push_cast at q537
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1993069/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (2268679/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (2581179/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (2487513/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (23251/78125))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (450141/1250000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (393609/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (290039/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (313097/2500000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (179937/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (171129/312500)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (762641/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (4355997/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1091897/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (22837/200000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (158337/400000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (183337/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (450061/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (378113/10000000)))
      (mul_le_mul_of_nonneg_left q513 (by norm_num : (0 : ℝ) ≤ (149993/500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q537 (by norm_num : (0 : ℝ) ≤ (293891/1000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (596431/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (70749/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (576633/625000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (49/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (13641/50000)≤theta P Finset.univ 5 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q115 : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 false
  push_cast at q115
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q445 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((11/5) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 6 ear6 true false true rfl
  push_cast at q445
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q561 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false true
  push_cast at q561
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (730167/2000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (535929/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (725833/10000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (792883/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2056147/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (431373/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7117417/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (10806147/10000000)))
      (mul_le_mul_of_nonneg_left q115 (by norm_num : (0 : ℝ) ≤ (3438623/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (3303901/10000000)))
      (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (2104519/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (1862907/2500000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (8931147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (8306147/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (918921/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (329779/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (2547707/10000000)))
      (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (1922707/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q445 (by norm_num : (0 : ℝ) ≤ (329779/10000000)))
      (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (1787431/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (440113/10000000)))
      (mul_le_mul_of_nonneg_left q561 (by norm_num : (0 : ℝ) ≤ (64877/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (3048671/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (5181147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/12500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (61/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/31250000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 5≤(6347/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q111 : P.X 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 true
  push_cast at q111
  have q125 : P.Y 3+(((11/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 3 false
  push_cast at q125
  have q127 : P.Y 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 false
  push_cast at q127
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q313 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at q313
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q513 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 true true
  push_cast at q513
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q527 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 false true
  push_cast at q527
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (20051/80000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3486177/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (4111177/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (2780533/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (377861/5000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1295749/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q111 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q125 (by norm_num : (0 : ℝ) ≤ (3949/40000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q127 (by norm_num : (0 : ℝ) ≤ (1051/40000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (2449/20000)))
      (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (2551/20000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (311/1000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (457/2000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (291/1000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q313 (by norm_num : (0 : ℝ) ≤ (2140533/10000000)))
      (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (8/125))))
      (add_le_add (mul_le_mul_of_nonneg_left q513 (by norm_num : (0 : ℝ) ≤ (503197/10000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (349917/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q527 (by norm_num : (0 : ℝ) ≤ (1020177/10000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (87659/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (42929/312500)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (5/8))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (11/100000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (13/200000000))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (33791/100000)≤theta P Finset.univ 6 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
  have q93 : P.Y 2+(((11/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 2 false
  push_cast at q93
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q147 : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  push_cast at q147
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q525 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true false
  push_cast at q525
  have q532 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q532
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3738859/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (1311/6250))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (7363/50000)))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (2174357/10000000)))
      (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (1485177/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q93 (by norm_num : (0 : ℝ) ≤ (160369/5000000)))
      (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (187699/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (734591/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2638979/2500000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2482729/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q147 (by norm_num : (0 : ℝ) ≤ (2735233/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (6570683/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (2170229/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7640871/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (671603/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1433139/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (1120639/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (83009/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (1286047/10000000)))
      (mul_le_mul_of_nonneg_left q525 (by norm_num : (0 : ℝ) ≤ (513117/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q532 (by norm_num : (0 : ℝ) ≤ (409153/10000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (89587/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (2628723/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1388979/2500000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (9/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (9/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (17/200000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 6≤(19561/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q111 : P.X 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 true
  push_cast at q111
  have q127 : P.Y 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 false
  push_cast at q127
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q313 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at q313
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q513 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 true true
  push_cast at q513
  have q527 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 false true
  push_cast at q527
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (627199/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (223733/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (496373/2000000)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (422553/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (2385453/10000000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (7716509/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (9846499/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q111 (by norm_num : (0 : ℝ) ≤ (471499/10000000)))
      (mul_le_mul_of_nonneg_left q127 (by norm_num : (0 : ℝ) ≤ (1096499/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (1721499/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (44731/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (474797/2500000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2971499/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (679009/2500000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (353909/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1402087/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (546981/2000000)))
      (mul_le_mul_of_nonneg_left q313 (by norm_num : (0 : ℝ) ≤ (150499/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (880463/10000000)))
      (mul_le_mul_of_nonneg_left q513 (by norm_num : (0 : ℝ) ≤ (29191/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q527 (by norm_num : (0 : ℝ) ≤ (377801/2500000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (1315203/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (4226/78125)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (6096499/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (4099/10000)≤theta P Finset.univ 7 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q61 : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at q61
  have q77 : P.X 2+(((11/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 2 true
  push_cast at q77
  have q93 : P.Y 2+(((11/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 2 false
  push_cast at q93
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q147 : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  push_cast at q147
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q525 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true false
  push_cast at q525
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1308769/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1821043/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (1196043/10000000)))
      (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (44899/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q77 (by norm_num : (0 : ℝ) ≤ (1133751/10000000)))
      (mul_le_mul_of_nonneg_left q93 (by norm_num : (0 : ℝ) ≤ (73397/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (10897/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1060077/2500000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5243661/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (602203/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (8256767/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q147 (by norm_num : (0 : ℝ) ≤ (823397/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (3958637/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (3650333/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (1454951/2500000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (649793/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1202897/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (890397/5000000)))
      (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (582083/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (96249/1000000)))
      (mul_le_mul_of_nonneg_left q525 (by norm_num : (0 : ℝ) ≤ (112609/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (561663/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (1602347/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (448397/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/62500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (41/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (37/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (21/1000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 7≤(2273/5000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q141 : P.X 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 true
  push_cast at q141
  have q143 : P.X 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 true
  push_cast at q143
  have q157 : P.Y 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 false
  push_cast at q157
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q313 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at q313
  have q445 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((11/5) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 6 ear6 true false true rfl
  push_cast at q445
  have q513 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 0 ear0 true true
  push_cast at q513
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q544 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q544
  have q551 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 true false
  push_cast at q551
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2363459/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (2379/10000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (751/2500)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (1508587/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (6435101/10000000)))
      (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (7/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (742843/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (53629/156250)))
      (mul_le_mul_of_nonneg_left q141 (by norm_num : (0 : ℝ) ≤ (23081/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q143 (by norm_num : (0 : ℝ) ≤ (601919/10000000)))
      (mul_le_mul_of_nonneg_left q157 (by norm_num : (0 : ℝ) ≤ (1/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (2187619/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (493693/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (132209/625000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (342543/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q313 (by norm_num : (0 : ℝ) ≤ (1689899/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q445 (by norm_num : (0 : ℝ) ≤ (6533/10000000)))
      (mul_le_mul_of_nonneg_left q513 (by norm_num : (0 : ℝ) ≤ (312943/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (92933/1000000)))
      (mul_le_mul_of_nonneg_left q544 (by norm_num : (0 : ℝ) ≤ (583/15625))))
      (add_le_add (mul_le_mul_of_nonneg_left q551 (by norm_num : (0 : ℝ) ≤ (919/1000000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (1245813/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/25000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (77/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (11/250000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (37/500000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (47263/100000)≤theta P Finset.univ 8 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
  have q111 : P.X 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 true
  push_cast at q111
  have q127 : P.Y 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 false
  push_cast at q127
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q147 : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  push_cast at q147
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q441 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  push_cast at q441
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q519 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q519
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (398007/1250000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1212093/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (899593/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (2016919/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (745359/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (441799/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q111 (by norm_num : (0 : ℝ) ≤ (653759/5000000)))
      (mul_le_mul_of_nonneg_left q127 (by norm_num : (0 : ℝ) ≤ (341259/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (5028759/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q147 (by norm_num : (0 : ℝ) ≤ (2065571/2500000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1170233/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (200653/2000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7804253/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (1736183/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (1778383/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (3171761/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (2546761/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (270299/5000000)))
      (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (711903/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (262941/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q519 (by norm_num : (0 : ℝ) ≤ (1467733/10000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (1617/62500))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (2264251/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (2841259/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (11/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/6250000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (59/1000000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/6250000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/1000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (17/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (41/1000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (7/500000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 8≤(52737/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q115 : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 false
  push_cast at q115
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q143 : P.X 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 true
  push_cast at q143
  have q159 : P.Y 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 false
  push_cast at q159
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q313 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at q313
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q445 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((11/5) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 6 ear6 true false true rfl
  push_cast at q445
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q568 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false false
  push_cast at q568
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (398007/1250000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (2546761/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (3171761/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (1778383/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1736183/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (7947997/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (859521/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (4716259/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q115 (by norm_num : (0 : ℝ) ≤ (2065571/2500000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1795233/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q143 (by norm_num : (0 : ℝ) ≤ (341259/5000000)))
      (mul_le_mul_of_nonneg_left q159 (by norm_num : (0 : ℝ) ≤ (653759/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (966259/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (745359/5000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (526201/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (899593/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1212093/5000000)))
      (mul_le_mul_of_nonneg_left q313 (by norm_num : (0 : ℝ) ≤ (711903/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (262941/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q445 (by norm_num : (0 : ℝ) ≤ (270299/5000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (2264251/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (1617/62500)))
      (mul_le_mul_of_nonneg_left q568 (by norm_num : (0 : ℝ) ≤ (1467733/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (2528759/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/6250000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (11/50000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (41/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (17/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/6250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (59/1000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (2727/5000)≤theta P Finset.univ 9 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q109 : P.X 3+(((11/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 3 true
  push_cast at q109
  have q111 : P.X 3+(((16/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 3 true
  push_cast at q111
  have q125 : P.Y 3+(((11/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 3 false
  push_cast at q125
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q441 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  push_cast at q441
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q523 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true false
  push_cast at q523
  have q558 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q558
  have q562 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false false
  push_cast at q562
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2363459/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (342543/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (132209/625000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (493693/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (2187619/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (3/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q109 (by norm_num : (0 : ℝ) ≤ (648081/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q111 (by norm_num : (0 : ℝ) ≤ (601919/10000000)))
      (mul_le_mul_of_nonneg_left q125 (by norm_num : (0 : ℝ) ≤ (1/16)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (742843/1250000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (53629/156250))))
      (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (7/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (6435101/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (1508587/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (751/2500)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (2379/10000))))
      (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (6533/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (1689899/10000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (1245813/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q523 (by norm_num : (0 : ℝ) ≤ (38231/1000000)))
      (mul_le_mul_of_nonneg_left q558 (by norm_num : (0 : ℝ) ≤ (55621/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (312943/2500000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (583/15625)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (37/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (77/1000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (7/200000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 9≤(5901/10000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q115 : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 false
  push_cast at q115
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q173 : P.X 5+(((11/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 5 true
  push_cast at q173
  have q189 : P.Y 5+(((11/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 5 false
  push_cast at q189
  have q205 : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
  push_cast at q205
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q553 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 true false
  push_cast at q553
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1308769/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (890397/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (1202897/5000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (649793/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (2169471/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (3650333/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (760897/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (823397/1000000)))
      (mul_le_mul_of_nonneg_left q115 (by norm_num : (0 : ℝ) ≤ (602203/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (8256767/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2174639/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1283673/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (10897/1000000)))
      (mul_le_mul_of_nonneg_left q173 (by norm_num : (0 : ℝ) ≤ (73397/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q189 (by norm_num : (0 : ℝ) ≤ (1133751/10000000)))
      (mul_le_mul_of_nonneg_left q205 (by norm_num : (0 : ℝ) ≤ (44899/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (1196043/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1821043/10000000)))
      (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (582083/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (1602347/10000000)))
      (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (561663/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q553 (by norm_num : (0 : ℝ) ≤ (112609/2500000)))
      (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (96249/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (385897/1000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (21/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (53/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (53/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/62500000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (30439/50000)≤theta P Finset.univ 10 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q143 : P.X 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 true
  push_cast at q143
  have q159 : P.Y 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 false
  push_cast at q159
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q441 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  push_cast at q441
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q555 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false true
  push_cast at q555
  have q562 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false false
  push_cast at q562
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (627199/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3163/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (496373/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (353909/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1402087/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (679009/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2971499/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (44731/1000000)))
      (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (474797/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (1721499/10000000)))
      (mul_le_mul_of_nonneg_left q143 (by norm_num : (0 : ℝ) ≤ (1096499/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q159 (by norm_num : (0 : ℝ) ≤ (471499/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (9846499/10000000)))
      (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (7716509/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (2385453/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (422553/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (360053/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (880463/10000000)))
      (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (150499/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (1102247/10000000)))
      (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (150777/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q555 (by norm_num : (0 : ℝ) ≤ (275743/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (1138007/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (6721499/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (17/100000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/6250000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/80000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 10≤(66209/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q99 : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at q99
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q173 : P.X 5+(((11/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 5 true
  push_cast at q173
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q546 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+((1 : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 true true
  push_cast at q546
  have q553 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.Y 5+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 true false
  push_cast at q553
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3738859/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (1120639/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (1433139/5000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (671603/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (7640871/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (2170229/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q99 (by norm_num : (0 : ℝ) ≤ (2735233/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (6570683/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2482729/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (187699/250000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (609591/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (2795229/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (1485177/10000000)))
      (mul_le_mul_of_nonneg_left q173 (by norm_num : (0 : ℝ) ≤ (160369/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (2174357/10000000)))
      (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (7363/50000))))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (1311/6250)))
      (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (83009/2000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (2628723/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (89587/1000000)))
      (mul_le_mul_of_nonneg_left q546 (by norm_num : (0 : ℝ) ≤ (409153/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q553 (by norm_num : (0 : ℝ) ≤ (25991/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (1695199/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1232729/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/500000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (11/200000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (13653/20000)≤theta P Finset.univ 11 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q141 : P.X 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 true
  push_cast at q141
  have q143 : P.X 4+(((16/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 4 true
  push_cast at q143
  have q157 : P.Y 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 false
  push_cast at q157
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q441 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  push_cast at q441
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q555 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false true
  push_cast at q555
  have q562 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false false
  push_cast at q562
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (20051/80000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (291/1000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (457/2000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (311/1000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2449/20000))))
      (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (2551/20000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q141 (by norm_num : (0 : ℝ) ≤ (1449/40000)))
      (mul_le_mul_of_nonneg_left q143 (by norm_num : (0 : ℝ) ≤ (3551/40000))))
      (add_le_add (mul_le_mul_of_nonneg_left q157 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (377861/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1295749/2000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (2780533/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (4111177/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (3486177/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (8/125)))
      (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (2140533/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (42929/312500)))
      (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (87659/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q555 (by norm_num : (0 : ℝ) ≤ (1020177/10000000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (503197/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (349917/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (11/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (11/100000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (11/200000000))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 11≤(36359/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q115 : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 false
  push_cast at q115
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q147 : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  push_cast at q147
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q533 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 false true
  push_cast at q533
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (730167/2000000)))
      (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (1922707/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (2547707/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (329779/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (918921/1250000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (8306147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (8931147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q115 (by norm_num : (0 : ℝ) ≤ (2104519/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1862907/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (10181147/10000000)))
      (mul_le_mul_of_nonneg_left q147 (by norm_num : (0 : ℝ) ≤ (3438623/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3928901/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (431373/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7117417/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (2056147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (725833/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (792883/10000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (535929/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (329779/10000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (3048671/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (440113/10000000)))
      (mul_le_mul_of_nonneg_left q533 (by norm_num : (0 : ℝ) ≤ (64877/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (1787431/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (4556147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/31250000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (61/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (74701/100000)≤theta P Finset.univ 12 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q313 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at q313
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q544 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q544
  have q562 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 false false
  push_cast at q562
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1993069/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (183337/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (158337/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (22837/200000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4355997/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1091897/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (762641/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (171129/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (313097/2500000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (179937/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (264133/625000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (331109/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (290039/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (23251/78125)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (2487513/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2581179/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2268679/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q313 (by norm_num : (0 : ℝ) ≤ (450061/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (378113/10000000)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (70749/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (596431/2500000)))
      (mul_le_mul_of_nonneg_left q544 (by norm_num : (0 : ℝ) ≤ (293891/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (149993/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1231391/1250000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/25000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (49/2000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/100000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 12≤(39967/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q519 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q519
  have q533 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 false true
  push_cast at q533
  have q567 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+((1 : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 6 ear6 false false
  push_cast at q567
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1940087/5000000)))
      (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (77973/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (102973/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (34129/625000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (43823/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (7086123/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (830101/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (892601/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (955101/1000000)))
      (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (5403283/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1080101/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (1142601/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (1909091/2000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (626389/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (26483/5000000)))
      (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (732019/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (2142003/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (9217/156250)))
      (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (2166491/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q519 (by norm_num : (0 : ℝ) ≤ (554903/10000000)))
      (mul_le_mul_of_nonneg_left q533 (by norm_num : (0 : ℝ) ≤ (270201/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q567 (by norm_num : (0 : ℝ) ≤ (1784007/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (455101/1000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (9/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (11/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (247/2000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (73/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (21/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/80000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (80497/100000)≤theta P Finset.univ 13 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q225 : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 7 true
  push_cast at q225
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q521 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q521
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q541 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((197173/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 0 6 ear6 true true
  push_cast at q541
  have q545 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 6 ear6 true true
  push_cast at q545
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (104259/250000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (441707/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1204427/5000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (666817/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (112069/625000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7699097/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (488431/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5120373/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6449097/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (616279/2500000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3358981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5199097/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4574097/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (48009/1000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1477543/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3209957/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q225 (by norm_num : (0 : ℝ) ≤ (31367/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (8718633/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q521 (by norm_num : (0 : ℝ) ≤ (870799/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (1276417/5000000)))
      (mul_le_mul_of_nonneg_left q541 (by norm_num : (0 : ℝ) ≤ (314953/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q545 (by norm_num : (0 : ℝ) ≤ (17721/156250)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (11449097/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (29/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (21/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (11/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (3/100000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 13≤(10793/12500) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q237 : P.X 7+(((11/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 7 true
  push_cast at q237
  have q519 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q519
  have q525 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true false
  push_cast at q525
  have q526 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 0 ear0 true false
  push_cast at q526
  have q532 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q532
  have q561 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false true
  push_cast at q561
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2698997/10000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (1039389/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1664389/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (1336481/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4255281/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (287867/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5488683/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (6113683/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (6738683/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (647739/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7988683/10000000)))
      (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (76693/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (8306911/10000000)))
      (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (9238683/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (144639/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1752103/10000000)))
      (mul_le_mul_of_nonneg_left q237 (by norm_num : (0 : ℝ) ≤ (1/16))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q519 (by norm_num : (0 : ℝ) ≤ (168287/2500000)))
      (mul_le_mul_of_nonneg_left q525 (by norm_num : (0 : ℝ) ≤ (124527/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q526 (by norm_num : (0 : ℝ) ≤ (8071/250000)))
      (mul_le_mul_of_nonneg_left q532 (by norm_num : (0 : ℝ) ≤ (828779/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q561 (by norm_num : (0 : ℝ) ≤ (488683/10000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1738683/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (17/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (163/2000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (193/2000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (11/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (21569/25000)≤theta P Finset.univ 14 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at q19
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q225 : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 7 true
  push_cast at q225
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q521 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q521
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q542 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+((3 : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 6 ear6 true true
  push_cast at q542
  have q545 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 6 ear6 true true
  push_cast at q545
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q568 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false false
  push_cast at q568
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (111/320)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (2735043/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (614507/5000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (881029/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (3762019/5000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (791179/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (305393/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (3137019/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2824519/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2512019/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (3774897/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (624141/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1923077/10000000)))
      (mul_le_mul_of_nonneg_left q225 (by norm_num : (0 : ℝ) ≤ (5524339/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (3850661/10000000)))
      (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (1/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q521 (by norm_num : (0 : ℝ) ≤ (1358173/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (1856303/10000000)))
      (mul_le_mul_of_nonneg_left q542 (by norm_num : (0 : ℝ) ≤ (36809/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q545 (by norm_num : (0 : ℝ) ≤ (345553/10000000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (741687/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q568 (by norm_num : (0 : ℝ) ≤ (39563/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (5637019/5000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (13/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (13/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (27888623/100000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/200000000)))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 14≤(93629/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q131 : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at q131
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q195 : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 true
  push_cast at q195
  have q211 : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  push_cast at q211
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q518 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q518
  have q525 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 true false
  push_cast at q525
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (357/1600)))
      (add_le_add (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1/8)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (329023/2500000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (434783/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (25993/80000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7/16))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left q131 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (1477273/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (11/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (284091/2000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (1215909/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (13/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q195 (by norm_num : (0 : ℝ) ≤ (7/8)))
      (mul_le_mul_of_nonneg_left q211 (by norm_num : (0 : ℝ) ≤ (2784091/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1903409/5000000)))
      (mul_le_mul_of_nonneg_left q518 (by norm_num : (0 : ℝ) ≤ (139727/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q525 (by norm_num : (0 : ℝ) ≤ (16523/1250000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (197/1600)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (11/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (3/1000000000)))
      (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/500000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (107/1600))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : (2341/2500)≤theta P Finset.univ 15 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q223 : P.Y 6+(((16/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 6 false
  push_cast at q223
  have q443 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  push_cast at q443
  have q516 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q516
  have q521 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q521
  have q530 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 0 ear0 false true
  push_cast at q530
  have q535 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 1 0 ear0 false false
  push_cast at q535
  have q559 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 4 6 ear6 false true
  push_cast at q559
  have q568 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((5/2) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 6 6 ear6 false false
  push_cast at q568
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3715107/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (364827/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1659361/10000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (39641/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (132089/5000000)))
      (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (8234803/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (39111/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5654253/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (6984803/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (29299/156250)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4484667/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5734803/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (5109803/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (770107/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q223 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q443 (by norm_num : (0 : ℝ) ≤ (2247/16000))))
      (add_le_add (mul_le_mul_of_nonneg_left q516 (by norm_num : (0 : ℝ) ≤ (222653/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q521 (by norm_num : (0 : ℝ) ≤ (2716489/5000000)))
      (mul_le_mul_of_nonneg_left q530 (by norm_num : (0 : ℝ) ≤ (1863117/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q535 (by norm_num : (0 : ℝ) ≤ (148719/5000000)))
      (mul_le_mul_of_nonneg_left q559 (by norm_num : (0 : ℝ) ≤ (952191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q568 (by norm_num : (0 : ℝ) ≤ (126619/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (11984803/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (11/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (129/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (69/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (31783943/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t15 P
  linarith only [prices,th]

private theorem bound31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) : theta P Finset.univ 15≤(12493/12500) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q179 : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at q179
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q195 : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 true
  push_cast at q195
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q211 : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  push_cast at q211
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q532 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q532
  have q565 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact DiskCovering.N25.Lower.B16.LensEnvelope.ear_price P 3 6 ear6 false false
  push_cast at q565
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2947861/10000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (442597/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1833461/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (561927/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (2739973/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4206217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4770101/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (12223/2000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (5456217/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1515999/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (6706217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7331217/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7956217/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (3808489/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q195 (by norm_num : (0 : ℝ) ≤ (842679/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (3889311/10000000)))
      (mul_le_mul_of_nonneg_left q211 (by norm_num : (0 : ℝ) ≤ (7/8))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (13453/156250)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (1064251/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q532 (by norm_num : (0 : ℝ) ≤ (560829/10000000)))
      (mul_le_mul_of_nonneg_left q565 (by norm_num : (0 : ℝ) ≤ (1081217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (1081217/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (23/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/125000000)))))))))
  have th := t15 P
  linarith only [prices,th]

theorem bounds
    {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (domain : P.Profile [0, 6] none) :
    (-2523/100000)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(2523/100000) ∧
    (7/12500)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(159/2500) ∧
    (6371/100000)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(3431/25000) ∧
    (1707/12500)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(19503/100000) ∧
    (10033/50000)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(25299/100000) ∧
    (13641/50000)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(6347/20000) ∧
    (33791/100000)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(19561/50000) ∧
    (4099/10000)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(2273/5000) ∧
    (47263/100000)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(52737/100000) ∧
    (2727/5000)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(5901/10000) ∧
    (30439/50000)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(66209/100000) ∧
    (13653/20000)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(36359/50000) ∧
    (74701/100000)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(39967/50000) ∧
    (80497/100000)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(10793/12500) ∧
    (21569/25000)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(93629/100000) ∧
    (2341/2500)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(12493/12500) :=
  ⟨bound0 P domain, bound1 P domain, bound2 P domain, bound3 P domain, bound4 P domain, bound5 P domain, bound6 P domain, bound7 P domain, bound8 P domain, bound9 P domain, bound10 P domain, bound11 P domain, bound12 P domain, bound13 P domain, bound14 P domain, bound15 P domain, bound16 P domain, bound17 P domain, bound18 P domain, bound19 P domain, bound20 P domain, bound21 P domain, bound22 P domain, bound23 P domain, bound24 P domain, bound25 P domain, bound26 P domain, bound27 P domain, bound28 P domain, bound29 P domain, bound30 P domain, bound31 P domain⟩

end DiskCovering.N25.Lower.B16.Plane.Short.Block000
