module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B16.Plane.Actual

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/8)))) ([((49/4000),(487/10000)), ((119/3125),(1191/12500)), ((9223/100000),(15777/100000)), ((967/6250),(2649/12500)), ((2013/10000),(951/4000)), ((27251/100000),(30171/100000)), ((6851/20000),(37257/100000)), ((20591/50000),(43769/100000)), ((11837/25000),(2031/4000)), ((54337/100000),(1788/3125)), ((60727/100000),(64273/100000)), ((8473/12500),(70663/100000)), ((2969/4000),(19413/25000)), ((81231/100000),(41909/50000)), ((87743/100000),(18149/20000)), ((94829/100000),(97749/100000))]) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B16.Plane
open scoped BigOperators

theorem t0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 0=((15/32) + (-15/16)*P.X 0 + (-7/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have h := theta_zero P
  simp only [half] at h
  rw [show shellSlot 0 = (0 : Fin 8) by decide, show shellSlot 1 = (0 : Fin 8) by decide, show shellSlot 2 = (1 : Fin 8) by decide, show shellSlot 3 = (1 : Fin 8) by decide, show shellSlot 4 = (2 : Fin 8) by decide, show shellSlot 5 = (2 : Fin 8) by decide, show shellSlot 6 = (3 : Fin 8) by decide, show shellSlot 7 = (3 : Fin 8) by decide, show shellSlot 8 = (4 : Fin 8) by decide, show shellSlot 9 = (4 : Fin 8) by decide, show shellSlot 10 = (5 : Fin 8) by decide, show shellSlot 11 = (5 : Fin 8) by decide, show shellSlot 12 = (6 : Fin 8) by decide, show shellSlot 13 = (6 : Fin 8) by decide, show shellSlot 14 = (7 : Fin 8) by decide] at h
  norm_num at h
  linarith only [h]

theorem t1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 1=((15/32) + (1/16)*P.X 0 + (-7/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 0
  have hh : half P 0=P.X 0 := by
    simp only [half]
    rw [show shellSlot 0 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t0 P,step]

theorem t2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 2=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (-13/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 1
  have hh : half P 1=P.Y 0 := by
    simp only [half]
    rw [show shellSlot 1 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t1 P,step]

theorem t3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 3=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (-3/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 2
  have hh : half P 2=P.X 1 := by
    simp only [half]
    rw [show shellSlot 2 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t2 P,step]

theorem t4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 4=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (-11/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 3
  have hh : half P 3=P.Y 1 := by
    simp only [half]
    rw [show shellSlot 3 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t3 P,step]

theorem t5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 5=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (-5/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 4
  have hh : half P 4=P.X 2 := by
    simp only [half]
    rw [show shellSlot 4 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t4 P,step]

theorem t6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 6=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (-9/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 5
  have hh : half P 5=P.Y 2 := by
    simp only [half]
    rw [show shellSlot 5 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t5 P,step]

theorem t7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 7=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (-1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 6
  have hh : half P 6=P.X 3 := by
    simp only [half]
    rw [show shellSlot 6 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t6 P,step]

theorem t8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 8=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (-7/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 7
  have hh : half P 7=P.Y 3 := by
    simp only [half]
    rw [show shellSlot 7 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t7 P,step]

theorem t9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 9=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (-3/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 8
  have hh : half P 8=P.X 4 := by
    simp only [half]
    rw [show shellSlot 8 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t8 P,step]

theorem t10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 10=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (-5/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 9
  have hh : half P 9=P.Y 4 := by
    simp only [half]
    rw [show shellSlot 9 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t9 P,step]

theorem t11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 11=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (-1/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 10
  have hh : half P 10=P.X 5 := by
    simp only [half]
    rw [show shellSlot 10 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t10 P,step]

theorem t12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 12=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (-3/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 11
  have hh : half P 11=P.Y 5 := by
    simp only [half]
    rw [show shellSlot 11 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t11 P,step]

theorem t13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 13=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (-1/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 12
  have hh : half P 12=P.X 6 := by
    simp only [half]
    rw [show shellSlot 12 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t12 P,step]

theorem t14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 14=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (7/8)*P.Y 6 + (-1/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 13
  have hh : half P 13=P.Y 6 := by
    simp only [half]
    rw [show shellSlot 13 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t13 P,step]

theorem t15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) : theta P Finset.univ 15=((15/32) + (1/16)*P.X 0 + (1/8)*P.Y 0 + (3/16)*P.X 1 + (1/4)*P.Y 1 + (5/16)*P.X 2 + (3/8)*P.Y 2 + (7/16)*P.X 3 + (1/2)*P.Y 3 + (9/16)*P.X 4 + (5/8)*P.Y 4 + (11/16)*P.X 5 + (3/4)*P.Y 5 + (13/16)*P.X 6 + (7/8)*P.Y 6 + (15/16)*P.X 7) := by
  have step := theta_succ P Finset.univ 14
  have hh : half P 14=P.X 7 := by
    simp only [half]
    rw [show shellSlot 14 = (7 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t14 P,step]

private theorem bound0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (49/4000)≤theta P Finset.univ 0 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q390 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 true true
  push_cast at q390
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q407 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 false false
  push_cast at q407
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3482143/5000000)))
      (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (1624313/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1311813/5000000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (1/2)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (5825893/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5513393/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5200893/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4888393/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4508929/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4263393/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (758929/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3638393/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3325893/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (2870879/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (285027/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (4536859/10000000)))
      (mul_le_mul_of_nonneg_left q390 (by norm_num : (0 : ℝ) ≤ (512197/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (320663/10000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (2972859/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q407 (by norm_num : (0 : ℝ) ≤ (41867/1250000)))
      (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (214181/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (2700893/5000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (7/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (17/200000000)))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 0≤(487/10000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q61 : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at q61
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4451087/10000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (45471/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (70471/400000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (606237/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (1268763/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3622283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (413043/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (2330163/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2642663/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1267469/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (3267663/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (3580163/5000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (720109/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4205163/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (4517663/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (5095109/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (5142663/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (5455163/5000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1023551/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (5455163/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (5411233/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (11/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/125000000)))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (119/3125)≤theta P Finset.univ 1 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (9335397/10000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (1784057/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (5882369/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (4412741/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3/2)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1710513/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (965909/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (446907/2500000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6601647/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7182961/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1284099/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (346813/1000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6557961/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (875987/2000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (8110987/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5932961/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (5620461/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (9103/10000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (756461/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (4995461/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (1846591/2500000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (1128111/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (30193/2000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (4682961/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (9/100000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 1≤(1191/12500) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q11 : P.X 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 true
  push_cast at q11
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4698749/5000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (65027/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (366001/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (12149901/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (12774901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8310263/10000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2544819/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (13578121/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (446781/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (14649901/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (3192667/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (277799/312500)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (15899901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (13450551/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (61487/200000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (17149901/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (17774901/10000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (2740867/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (7829517/5000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1/4)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (7149901/10000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (18399901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (23/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (2636249/5000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (21/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (87/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (143/2000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (9223/100000)≤theta P Finset.univ 2 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q405 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false true
  push_cast at q405
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10301847/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3/2)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7967723/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (965909/5000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (3054349/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (11133567/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1038579/625000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1999033/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7369347/5000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (62857/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1842783/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (8845837/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (5271427/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (178899/500000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2478571/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (201051/156250)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1530283/1250000)))
      (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (1846591/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (148979/1250000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (1007819/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q405 (by norm_num : (0 : ℝ) ≤ (5/64)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (726079/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (9/100000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (13/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (18650569/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (17/500000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (69/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (13/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 2≤(15777/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q405 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false true
  push_cast at q405
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10301847/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1530283/1250000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (201051/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (178899/500000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2478571/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (882329/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (9470837/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (5271427/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7369347/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (62857/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1999033/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (3054349/5000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (10508567/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2155283/1250000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (7967723/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (965909/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (3/2)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (148979/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (1007819/10000000)))
      (mul_le_mul_of_nonneg_left q405 (by norm_num : (0 : ℝ) ≤ (5/64))))
      (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (1846591/2500000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (2311533/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (13/100000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (9/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (18650569/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (27/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (69/2000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (17/500000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (967/6250)≤theta P Finset.univ 3 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4698749/5000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (65027/2500000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2740867/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (7829517/5000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (17774901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (17149901/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (13450551/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (61487/200000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (3192667/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1189321/1250000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (15274901/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (14203121/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (446781/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (14024901/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (8310263/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2544819/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (12774901/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (12149901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (366001/1000000)))
      (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (7149901/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1/4)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (11524901/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (2636249/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (23/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (143/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (87/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (21/250000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 3≤(2649/12500) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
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
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (9335397/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (4412741/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1784057/5000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (5882369/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (4995461/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (5307961/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (9103/10000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (1068961/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (5932961/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (875987/2000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (8110987/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (6557961/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1284099/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (346813/1000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (446907/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (6289147/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (7495461/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1710513/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (965909/5000000)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (3/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (1128111/10000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (30193/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (1846591/2500000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (8120461/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (13/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1/250000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (2013/10000)≤theta P Finset.univ 4 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q11 : P.X 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 true
  push_cast at q11
  have q13 : P.X 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 true
  push_cast at q13
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q249 : P.Y 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 false
  push_cast at q249
  have q251 : P.Y 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 false
  push_cast at q251
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4451087/10000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (606237/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (1268763/10000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (70471/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (45471/400000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (5455163/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5142663/5000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (4830163/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (4470109/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1345109/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (3892663/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (3580163/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (3267663/5000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1267469/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2642663/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (2330163/5000000)))
      (mul_le_mul_of_nonneg_left q249 (by norm_num : (0 : ℝ) ≤ (3622283/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q251 (by norm_num : (0 : ℝ) ≤ (413043/10000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1023551/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (2017663/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (5411233/40000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (11/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 4≤(951/4000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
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
  have q243 : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  push_cast at q243
  have q315 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q315
  have q386 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true true
  push_cast at q386
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q411 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+((1 : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false false
  push_cast at q411
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3482143/5000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (1311813/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1624313/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2870879/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (285027/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3325893/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3638393/5000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3950893/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (1383929/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4508929/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4888393/5000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (5200893/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5513393/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (5825893/5000000)))
      (mul_le_mul_of_nonneg_left q243 (by norm_num : (0 : ℝ) ≤ (1/2))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q315 (by norm_num : (0 : ℝ) ≤ (4536859/10000000)))
      (mul_le_mul_of_nonneg_left q386 (by norm_num : (0 : ℝ) ≤ (147471/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (31783/156250)))
      (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (37493/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1414897/5000000)))
      (mul_le_mul_of_nonneg_left q411 (by norm_num : (0 : ℝ) ≤ (1167459/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6138393/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (7/100000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (27251/100000)≤theta P Finset.univ 5 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q13 : P.X 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 true
  push_cast at q13
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q249 : P.Y 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 false
  push_cast at q249
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1008211/2500000)))
      (mul_le_mul_of_nonneg_left q13 (by norm_num : (0 : ℝ) ≤ (71049/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (982539/10000000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (2959/78125)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (736291/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1053951/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (991451/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (928951/1000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (866451/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3474293/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (741451/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (2536793/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (68637/400000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1213931/2500000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1308787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (553951/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (3252377/10000000)))
      (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (831067/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q249 (by norm_num : (0 : ℝ) ≤ (428951/1000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (111291/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (727819/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (428951/1000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (7/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (29/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (25765509/100000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (31/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (87/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (21/400000000)))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 5≤(30171/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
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
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5073899/10000000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (47809/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (35573/625000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (2389393/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1559249/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1871749/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (59379/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (4071603/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (2496749/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (663141/5000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (536527/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (3121749/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2225641/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (3746749/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4059249/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (5877149/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (2866349/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))
      (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (4496099/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (14987/400000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1139393/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (4684249/5000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (21/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (7/125000000)))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (6851/20000)≤theta P Finset.univ 6 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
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
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4947077/10000000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (78461/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (454889/5000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (677083/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (203593/1250000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (669643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (2029453/2000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (763061/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (11048387/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (10423387/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (463381/1250000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6091339/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (9173387/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (148317/1000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (7923387/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (7298387/10000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (6673387/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (1048387/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (104167/10000000)))
      (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (15/64))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6048387/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (74670709/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (43/1000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (81/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (21/400000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 6≤(37257/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3482143/5000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (334311/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (352987/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (764639/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (306477/1000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (193523/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (8013393/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3325893/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3638393/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7142857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (758929/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4263393/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4508929/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4888393/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (5200893/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5513393/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (5031277/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (99327/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))
      (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (285339/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (3488859/10000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (3617113/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6138393/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/12500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (51/1000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (20591/50000)≤theta P Finset.univ 7 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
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
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2018229/5000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (1302083/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (677083/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (870797/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (558297/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8984179/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (753707/5000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (9660167/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (103213/5000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (4620797/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (4308297/5000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (64399/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1192911/2500000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (2385663/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (648817/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (3370797/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (3058297/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (509511/5000000)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1990489/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (245797/5000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (104167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (15/64)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (2745797/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (56458329/200000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (19/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (9/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (13/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (27/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (61/1000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (23/250000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 7≤(43769/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1427407/2500000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (1769069/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (220361/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (261443/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (12846543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (13471543/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4096543/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4721543/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (661051/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (2702339/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (820593/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (2689171/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (6596543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1289343/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (7846543/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (493849/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (4520751/10000000)))
      (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (625873/5000000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1335981/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (136443/500000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (9096543/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (71/2000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (11837/25000)≤theta P Finset.univ 8 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q109 : P.X 3+(((11/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 3 true
  push_cast at q109
  have q125 : P.Y 3+(((11/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 3 false
  push_cast at q125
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
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (364419/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (208169/2500000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (35091/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (3002107/10000000)))
      (mul_le_mul_of_nonneg_left q109 (by norm_num : (0 : ℝ) ≤ (2377107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q125 (by norm_num : (0 : ℝ) ≤ (1752107/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (11127107/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (10502107/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (5311889/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (9252107/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (7498779/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (141041/1250000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (8002107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (7377107/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (202811/500000)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (122359/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (168419/5000000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (94849/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (51919/1250000)))
      (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (15/64)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6752107/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (13453317/50000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (21/500000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (63/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (7/2000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/80000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 8≤(2031/4000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q29 : P.Y 0+(((11/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 0 false
  push_cast at q29
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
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
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q29 (by norm_num : (0 : ℝ) ≤ (538423/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (616489/5000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (117191/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (963819/5000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5996767/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (6309267/5000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (6621767/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3362069/10000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (253233/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (2246767/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (2871767/5000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (149323/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1554803/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (3496767/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3097783/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (4520751/10000000)))
      (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (340909/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (2162069/10000000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (390679/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (2292803/10000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (4121767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (3/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/15625000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (21/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (51/2000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (54337/100000)≤theta P Finset.univ 9 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (16481/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (10231/100000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (3854167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (3229167/10000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (2604167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1741071/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (47619/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (11354167/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10729167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (10104167/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (9479167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (4288949/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (8229167/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (3478911/10000000)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1521089/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (564693/10000000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (134071/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (3981/50000)))
      (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (452381/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (549851/5000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (7604167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (174279/1000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (27/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (23/2000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (61/2000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 9≤(1788/3125) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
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
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (751203/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (361277/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1766129/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (9955357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (10580357/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2123059/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (295031/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (11830357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2455357/10000000)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (3080357/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (892857/5000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (1919643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4330357/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (4955357/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (529803/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (4520751/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1763781/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (364907/5000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1754811/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6205357/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (909873/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (37/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (3/2000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (60727/100000)≤theta P Finset.univ 10 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q412 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false false
  push_cast at q412
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (16511/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (186051/1250000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (3922513/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2446021/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2871767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3362069/10000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (565733/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (1934267/5000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (6621767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (6309267/5000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (5996767/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (6803317/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (5371767/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1750759/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (294003/2000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1726817/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (285981/2000000)))
      (mul_le_mul_of_nonneg_left q412 (by norm_num : (0 : ℝ) ≤ (377631/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (5059267/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (9/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/20000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (17821199/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (161/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (47/2000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (39/1000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 10≤(64273/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (186051/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (16511/78125)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1/2)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5371767/5000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (5684267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7428317/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (6309267/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (6621767/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3362069/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (253233/5000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (2246767/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (2871767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3922513/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (2446021/10000000)))
      (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (285981/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (377631/10000000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1750759/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (294003/2000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1726817/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (3496767/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (9/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (17821199/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/8000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (39/1000000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (47/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (161/2000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (8473/12500)≤theta P Finset.univ 11 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (361277/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (1766129/10000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (751203/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (529803/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4520751/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (4955357/10000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4330357/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (892857/5000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (1919643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (3080357/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2455357/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (11830357/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (11205357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1998059/2000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (295031/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (9955357/10000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1763781/10000000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (364907/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1754811/10000000)))
      (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (340909/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (9330357/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (909873/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 11≤(70663/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q389 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q389
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (10231/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (16481/100000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1/2)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (3354039/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1521089/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (8854167/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (4913949/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (10104167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (10729167/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (11116071/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (47619/2000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1979167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (2604167/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (3229167/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3854167/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q389 (by norm_num : (0 : ℝ) ≤ (452381/5000000)))
      (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (549851/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (564693/10000000)))
      (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (134071/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (3981/50000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (4479167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (174279/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (61/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (23/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (27/1000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (2969/4000)≤theta P Finset.univ 12 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  push_cast at q25
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (117191/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (963819/5000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (538423/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (616489/5000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (3097783/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4520751/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (3496767/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (149323/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (1554803/2500000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (2871767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3362069/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (565733/5000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (1934267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (6621767/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (6309267/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (5996767/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (2162069/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (390679/2500000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (2292803/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (5684267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (51/2000000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (1/15625000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 12≤(19413/25000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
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
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q205 : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
  push_cast at q205
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q396 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q396
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (208169/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (364419/2500000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (202811/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (122359/1250000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7377107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (8002107/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7498779/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (141041/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (9252107/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (5311889/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10502107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (11127107/10000000)))
      (mul_le_mul_of_nonneg_left q205 (by norm_num : (0 : ℝ) ≤ (1752107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (2377107/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3002107/10000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (35091/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (15/64)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (168419/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q396 (by norm_num : (0 : ℝ) ≤ (94849/1000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (51919/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (3627107/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (13453317/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/80000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (63/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (21/500000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (81231/100000)≤theta P Finset.univ 13 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1427407/2500000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (261443/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (1769069/10000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (220361/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (493849/1250000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4520751/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7846543/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1289343/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (6596543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (820593/2500000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (2689171/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (661051/2500000)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (2702339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (4721543/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (4096543/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (13471543/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (12846543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (625873/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (1335981/5000000)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (136443/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (340909/2000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (12221543/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (71/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/1000000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 13≤(41909/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2018229/5000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (677083/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1302083/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1/2)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (509511/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1274393/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (3370797/5000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2385663/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (648817/2500000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (3995797/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (76899/200000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1192911/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (4620797/5000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (9660167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (103213/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (10100773/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (390821/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (558297/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (870797/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (245797/5000000)))
      (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (15/64)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (104167/10000000)))
      (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (1183297/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (56458329/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (23/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (61/1000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (27/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (13/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (29/400000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (19/200000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (87743/100000)≤theta P Finset.univ 14 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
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
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3482143/5000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (764639/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (334311/5000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (352987/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5031277/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (99327/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5513393/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5200893/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (5133929/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4575893/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4263393/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (758929/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3638393/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3325893/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (306477/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (405063/312500)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (285339/1250000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (3488859/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (3617113/10000000)))
      (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (340909/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (7700893/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (51/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (7/500000000)))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 14≤(18149/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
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
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q317 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q317
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4947077/10000000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (677083/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (78461/2000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (454889/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (6673387/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7298387/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7923387/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (148317/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (9173387/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (9798387/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (270753/625000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (6091339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (11048387/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (2029453/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (763061/5000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (203593/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (669643/10000000)))
      (mul_le_mul_of_nonneg_left q317 (by norm_num : (0 : ℝ) ≤ (1048387/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (15/64)))
      (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (104167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (2923387/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (74670709/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (21/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (81/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (43/1000000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : (94829/100000)≤theta P Finset.univ 15 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at q23
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q83 : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at q83
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q393 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q393
  have q394 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q394
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q410 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false false
  push_cast at q410
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have hi17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5073899/10000000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (2389393/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (47809/400000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (35573/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (5877149/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (2866349/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4059249/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3746749/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2225641/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (3121749/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (2809249/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (663141/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (229201/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (59379/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (4071603/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1871749/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (1559249/5000000)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q393 (by norm_num : (0 : ℝ) ≤ (4496099/10000000)))
      (mul_le_mul_of_nonneg_left q394 (by norm_num : (0 : ℝ) ≤ (14987/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (1139393/5000000)))
      (mul_le_mul_of_nonneg_left q410 (by norm_num : (0 : ℝ) ≤ (340909/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (6246749/5000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (7/125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (13/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi23 (by norm_num : (0 : ℝ) ≤ (3/200000000)))))))))
  have th := t15 P
  linarith only [prices,th]

private theorem bound31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) : theta P Finset.univ 15≤(97749/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-1154817/2500000) := by
    have original := P.original_all_budget domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q31 : P.Y 0+(((16/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 0 false
  push_cast at q31
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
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
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q391 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q391
  have q404 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+((1 : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((202081/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 5 0 ear0 false true
  push_cast at q404
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have lo17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1008211/2500000)))
      (mul_le_mul_of_nonneg_left q31 (by norm_num : (0 : ℝ) ≤ (736291/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (272049/10000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (544621/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (71049/1000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3252377/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (518567/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (491451/1000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (553951/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1213931/2500000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (1308787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2536793/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (68637/400000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (741451/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (803951/1000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (4099293/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (928951/1000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (991451/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1053951/1000000)))
      (mul_le_mul_of_nonneg_left q391 (by norm_num : (0 : ℝ) ≤ (727819/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q404 (by norm_num : (0 : ℝ) ≤ (111291/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (116451/1000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (25765509/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (29/200000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (21/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (87/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (31/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo23 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t15 P
  linarith only [prices,th]

theorem bounds
    {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] none) :
    (49/4000)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(487/10000) ∧
    (119/3125)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(1191/12500) ∧
    (9223/100000)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(15777/100000) ∧
    (967/6250)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(2649/12500) ∧
    (2013/10000)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(951/4000) ∧
    (27251/100000)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(30171/100000) ∧
    (6851/20000)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(37257/100000) ∧
    (20591/50000)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(43769/100000) ∧
    (11837/25000)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(2031/4000) ∧
    (54337/100000)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(1788/3125) ∧
    (60727/100000)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(64273/100000) ∧
    (8473/12500)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(70663/100000) ∧
    (2969/4000)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(19413/25000) ∧
    (81231/100000)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(41909/50000) ∧
    (87743/100000)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(18149/20000) ∧
    (94829/100000)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(97749/100000) :=
  ⟨bound0 P domain, bound1 P domain, bound2 P domain, bound3 P domain, bound4 P domain, bound5 P domain, bound6 P domain, bound7 P domain, bound8 P domain, bound9 P domain, bound10 P domain, bound11 P domain, bound12 P domain, bound13 P domain, bound14 P domain, bound15 P domain, bound16 P domain, bound17 P domain, bound18 P domain, bound19 P domain, bound20 P domain, bound21 P domain, bound22 P domain, bound23 P domain, bound24 P domain, bound25 P domain, bound26 P domain, bound27 P domain, bound28 P domain, bound29 P domain, bound30 P domain, bound31 P domain⟩

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002
