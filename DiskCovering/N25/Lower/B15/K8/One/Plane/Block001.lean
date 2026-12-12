module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B16.Plane.Actual

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/8)))) ([((-693/100000),(4983/100000)), ((1119/50000),(7553/100000)), ((9197/100000),(11713/100000)), ((15537/100000),(17797/100000)), ((2121/10000),(24269/100000)), ((28161/100000),(1937/6250)), ((34639/100000),(19009/50000)), ((41551/100000),(44387/100000)), ((47949/100000),(1603/3125)), ((54939/100000),(28817/50000)), ((61367/100000),(64527/100000)), ((171/250),(14169/20000)), ((74849/100000),(77739/100000)), ((20467/25000),(41971/50000)), ((8827/10000),(90843/100000)), ((47779/50000),(97951/100000))]) = true := by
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
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (-693/100000)≤theta P Finset.univ 0 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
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
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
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
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q434 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q434
  push_cast at q434
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (6621643/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (696851/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (5250959/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4371629/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (5411779/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (10059143/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5476571/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (989393/2500000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8809143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (8184143/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (208143/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (6934143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (6309143/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (5684143/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (59143/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2042439/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (298963/1250000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (180147/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (16147/250000)))
      (mul_le_mul_of_nonneg_left q434 (by norm_num : (0 : ℝ) ≤ (5136569/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (3809143/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 0≤(4983/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3805147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (3694853/10000000)))
      (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (367647/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5055147/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (103729/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7555147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (111493/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (665661/1250000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (334893/2000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1415107/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1305147/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (81/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (41/1000000000))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (1119/50000)≤theta P Finset.univ 1 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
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
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (137/160)))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (7/8)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1/8)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (11/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (2663043/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (10586957/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (9428571/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3196429/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6/5)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (91/80)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1455357/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3919643/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (81/80)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (2357143/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (71/80)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (33/40)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (940341/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (965909/2500000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1/80))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (5/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (7/10)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/250000000))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 1≤(7553/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q435 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false true
  rw [sameArc] at q435
  push_cast at q435
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4637167/10000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (554797/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (767901/2500000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (1080401/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4934349/10000000)))
      (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (2451/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (464373/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1549151/2500000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1705401/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1861651/2500000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (503193/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2174151/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (2330401/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (4808831/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5137773/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (219673/2500000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (7543927/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (429797/2000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (9047619/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q435 (by norm_num : (0 : ℝ) ≤ (297619/10000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (2799151/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/31250000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (23/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (13/250000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (9197/100000)≤theta P Finset.univ 2 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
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
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q435 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 false true
  rw [sameArc] at q435
  push_cast at q435
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (9808239/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3215909/2000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (12346439/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4019269/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (956941/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (553073/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3778927/2500000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (3622677/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2096109/2000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3385163/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (3310177/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (573461/1250000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (401401/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (5342769/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1305169/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (2841427/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (2685177/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (539773/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (455581/5000000)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (3938533/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q435 (by norm_num : (0 : ℝ) ≤ (77479/10000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (2528927/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (11/100000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (19/250000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (111/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (11/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (97/1000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 2≤(11713/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q61 : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at q61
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
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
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
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q434 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q434
  push_cast at q434
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (833333/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (4451/31250)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (614371/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (1830357/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (4330357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4955357/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5580357/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5/32)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6830357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7455357/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8080357/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (82007/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (2087539/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (64441/125000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (9955357/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (3498377/10000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (7081981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (5/64)))
      (mul_le_mul_of_nonneg_left q434 (by norm_num : (0 : ℝ) ≤ (260417/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (11205357/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/6250000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (19/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (15537/100000)≤theta P Finset.univ 3 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7178563/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (578649/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4555891/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (10086613/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (2803501/2000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2678501/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (11508179/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (629663/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2428501/2000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (2221481/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7074543/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2292327/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1723197/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2053501/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1928501/2000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2651451/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3183027/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1553501/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (143/40000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (1178501/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (1553501/2000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (123/2000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (67/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (19/500000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (11/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 3≤(17797/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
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
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q427 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true false
  push_cast at q427
  have q441 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q441
  push_cast at q441
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (15/32)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (93149/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (201923/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (1887019/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (137363/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1065419/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2512019/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2824519/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1631181/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (3449519/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (3762019/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1083821/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4387019/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1394231/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (538243/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1311189/5000000)))
      (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (300481/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q427 (by norm_num : (0 : ℝ) ≤ (1772837/10000000)))
      (mul_le_mul_of_nonneg_left q441 (by norm_num : (0 : ℝ) ≤ (939/62500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5012019/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/6250000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (13/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (51/2000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (71/1000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (2121/10000)≤theta P Finset.univ 4 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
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
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5465909/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (2001263/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (12471591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (8724061/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (312253/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (11221591/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (727211/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7687747/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1453187/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (9346591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8721591/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (8096591/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1414367/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (6846591/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (56177/156250)))
      (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (484533/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2626263/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (215041/1250000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5596591/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (567391/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (17/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (39/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/80000000))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 4≤(24269/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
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
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q434 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q434
  push_cast at q434
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (21/32)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (820833/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (209003/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2119643/5000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (291/400))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (5/8))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (11/16)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3/4))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (982143/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2455357/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1919643/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (611413/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (4388587/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (17/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (409/800)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (491/800)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (59/640))))
      (add_le_add (mul_le_mul_of_nonneg_left q434 (by norm_num : (0 : ℝ) ≤ (30599/1250000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (19/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (28161/100000)≤theta P Finset.univ 5 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4253417/10000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (1653749/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1071127/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (309279/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2766171/2500000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (2609921/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2453671/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2297421/2500000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3999467/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1984921/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (3061967/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4763/40000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (6071127/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (309279/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1516171/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (751097/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (829371/5000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (882187/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2278749/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (80371/625000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (1203671/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (23/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (47/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (23/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (101/1000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 5≤(1937/6250) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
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
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3084239/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (99077/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (558241/1250000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (566267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4791697/5000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1990489/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (2302989/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4836957/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (197011/5000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (2927989/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3240489/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3552989/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (588121/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (165773/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1525621/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4490489/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (90301/200000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (318183/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (52801/200000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (5/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5115489/5000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (34639/100000)≤theta P Finset.univ 6 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q61 : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at q61
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q245 : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at q245
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5973999/10000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (339113/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (1085651/10000000)))
      (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (431243/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (306243/2000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (969567/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (3313317/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1588477/2000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4685883/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (3000817/2500000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (2127167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (92511/100000)))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2688317/2500000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (61261/200000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (2375817/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2219567/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1211763/2500000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (681243/2000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (743013/2500000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (1907067/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (21/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (29/500000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 6≤(19009/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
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
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3554133/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (3195043/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (2785877/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2498859/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7460383/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2772883/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (585383/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3397883/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3710383/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4022883/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (1527909/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (4647883/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4989949/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (4930817/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (67571/125000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (2570043/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1801471/10000000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (3701403/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (576403/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5585383/5000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (41551/100000)≤theta P Finset.univ 7 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q61 : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
  push_cast at q61
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4166661/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (2206437/10000000)))
      (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (1581437/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (956437/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (2691/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (881837/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (741561/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (9968083/10000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (890039/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (5116561/5000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (4804061/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (4491561/5000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (758581/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (3866561/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (571081/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (21833/156250)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (730337/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (2831437/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (355337/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (2929061/5000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (3/125000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (39/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (11/1000000000))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 7≤(44387/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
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
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2905951/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (12373/25000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (2030299/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (103681/100000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (6187201/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (166583/156250)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (233809/1000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1812201/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (2124701/5000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (824761/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (375299/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (2749701/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (3062201/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (3374701/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (78691/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1745237/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (4300203/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1156/3125))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1381303/10000000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (3472967/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (347967/5000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (4312201/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (41/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (21/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (7/50000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (47949/100000)≤theta P Finset.univ 8 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (636361/1000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (562221/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (101591/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (667611/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (605111/1000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (5227221/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (19889/1000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (480111/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (1417611/1000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (2211921/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2351713/5000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (3657467/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (9268643/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1230111/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1167611/1000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (111167/125000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2157751/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (2651671/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (141083/5000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (320173/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (1714171/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (980111/1000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/12500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (19/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (29/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/500000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 8≤(1603/3125) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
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
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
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
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1254709/2000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1108733/2500000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (11369863/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5739093/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (516677/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (5298541/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (3660661/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (13244863/10000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (3869863/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (4494863/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (5119863/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (2380137/10000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (1682363/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (6369863/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1168053/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (4658757/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1108733/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1828689/10000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (678121/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (3978311/10000000)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (1706621/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (8244863/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (11/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (51/1000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/62500000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (54939/100000)≤theta P Finset.univ 9 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q243 : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  push_cast at q243
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q428 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q428
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (575673/1250000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (858937/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1311839/5000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (4823721/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (2136353/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1589701/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (411601/2000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (1511353/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1198853/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5886353/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (5336473/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (11869/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (5261353/5000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (4948853/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (4232729/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2519989/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (4540091/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q243 (by norm_num : (0 : ℝ) ≤ (358491/10000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (821523/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (324729/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q428 (by norm_num : (0 : ℝ) ≤ (67259/10000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (4011353/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (7/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/200000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 9≤(28817/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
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
  have q103 : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at q103
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5066353/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1703767/5000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2328767/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (523191/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (8893687/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (6236599/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4328469/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2797517/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1472297/1250000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (36693/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (610017/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (766267/2500000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (922517/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (639983/2500000)))
      (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (1755137/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1235017/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1703767/5000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (459021/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1239493/10000000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (727169/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (1021689/10000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (1547517/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (101/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/125000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (61367/100000)≤theta P Finset.univ 10 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q243 : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  push_cast at q243
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (891523/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (79023/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (774323/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (1554803/2500000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (3184267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2871767/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3362069/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (565733/5000000)))
      (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (1934267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (6621767/5000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (6309267/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (5996767/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (6803317/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2751437/5000000)))
      (mul_le_mul_of_nonneg_left q243 (by norm_num : (0 : ℝ) ≤ (262213/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1261919/5000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (2716823/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (1813937/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5059267/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (9/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (21/400000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (47/2000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (43/500000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 10≤(64527/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1560589/2500000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1938601/5000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (155333/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1009907/1000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (4566653/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (6157417/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1134907/1000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (707/25000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1169127/1000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2736509/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7126053/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1322407/1000000)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (384907/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (447407/1000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (177593/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3323141/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (572407/1000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3721869/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1313601/5000000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (3740623/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (615623/5000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (697407/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (119/2000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (59/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/500000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (171/250)≤theta P Finset.univ 11 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q426 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q426
  have q428 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true false
  push_cast at q428
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2262931/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3935499/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (907591/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (2231703/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2731681/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2419181/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (2106681/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (387931/2500000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (1018319/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (1481681/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1169181/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (44509/1250000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1135729/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (5544181/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (5231681/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (5277863/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1872831/5000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (814837/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (376193/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q426 (by norm_num : (0 : ℝ) ≤ (316349/10000000)))
      (mul_le_mul_of_nonneg_left q428 (by norm_num : (0 : ℝ) ≤ (7697/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (4606681/5000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (9/250000000))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 11≤(14169/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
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
  have q133 : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at q133
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (5737747/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3004697/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4254697/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (71388/78125)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1763283/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2709533/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (649229/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (496137/2000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (426599/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (363677/312500)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1049953/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (881567/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (180479/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (439083/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (64651/156250)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3007967/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1754697/10000000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (327/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (977151/5000000)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (753131/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (12088/78125)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (336729/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (13/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (51/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (21/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/15625000)))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (74849/100000)≤theta P Finset.univ 12 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q273 : (P.Y 7+P.X 0)+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 0 marked false rfl
  rw [sameArc] at q273
  push_cast at q273
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q418 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true true
  push_cast at q418
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q425 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q425
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2715517/5000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (37521/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (895439/2000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1801203/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (3809267/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (774323/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1554803/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3184267/5000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (2871767/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (2559267/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3362069/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (565733/5000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (1934267/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (6621767/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (6309267/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (6516129/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (2738703/5000000)))
      (mul_le_mul_of_nonneg_left q273 (by norm_num : (0 : ℝ) ≤ (1/16))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (128259/2000000)))
      (mul_le_mul_of_nonneg_left q418 (by norm_num : (0 : ℝ) ≤ (297589/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (3437293/10000000)))
      (mul_le_mul_of_nonneg_left q425 (by norm_num : (0 : ℝ) ≤ (33119/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (5684267/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (9/100000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 12≤(77739/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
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
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q420 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q420
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3584559/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (3187191/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8874383/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1009139/1250000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (5047/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (669807/625000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1417739/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2450847/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1573989/1250000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (288523/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (12928389/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1730239/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (139591/312500)))
      (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (636489/1250000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (94493/250000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1937191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (592529/10000000)))
      (mul_le_mul_of_nonneg_left q420 (by norm_num : (0 : ℝ) ≤ (1044619/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (437397/5000000)))
      (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (2517779/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (792739/1250000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/62500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/250000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (20467/25000)≤theta P Finset.univ 13 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q273 : (P.Y 7+P.X 0)+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 0 marked false rfl
  rw [sameArc] at q273
  push_cast at q273
  have q418 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true true
  push_cast at q418
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q425 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q425
  have q426 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((4 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((511531/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 2 0 ear0 true false
  push_cast at q426
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (2260231/5000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (441069/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3711531/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (6830357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6205357/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3/32))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4955357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4330357/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (892857/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (1919643/10000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (3080357/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (2455357/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (11830357/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2809413/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (5586531/10000000)))
      (mul_le_mul_of_nonneg_left q273 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q418 (by norm_num : (0 : ℝ) ≤ (603533/10000000)))
      (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (3119301/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q425 (by norm_num : (0 : ℝ) ≤ (19377/10000000)))
      (mul_le_mul_of_nonneg_left q426 (by norm_num : (0 : ℝ) ≤ (323/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (10580357/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/200000000))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 13≤(41971/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q149 : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at q149
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (17/32)))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (161021/500000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (151479/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1447519/2000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (1572519/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (11409/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8476187/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1822519/2000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3538313/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2660969/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (394281/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7208347/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (2197519/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (9214831/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (599441/2500000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (447519/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (447519/2000000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (72519/2000000)))
      (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (5/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (697519/2000000)))
      (mul_le_mul_of_nonneg_left lo7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/125000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (39/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (11/200000000))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (8827/10000)≤theta P Finset.univ 14 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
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
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q273 : (P.Y 7+P.X 0)+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 0 marked false rfl
  rw [sameArc] at q273
  push_cast at q273
  have q418 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true true
  push_cast at q418
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3287899/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1319149/2000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (53191/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (591177/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1181993/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (5006649/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4694149/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (612177/1250000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3865881/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4069149/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (370441/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3444149/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (3131649/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (319149/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (2506649/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (7167553/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1444149/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q273 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q418 (by norm_num : (0 : ℝ) ≤ (119681/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (5053191/10000000)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (6881649/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (7/200000000))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 14≤(90843/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q349 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((11/5) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((430547/1000000) : ℚ) : ℝ) := by
    exact P.short_price 22 0 ear0 true false true rfl
  push_cast at q349
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (17/32)))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (200249/625000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (23797/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7235577/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7860577/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8485577/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (9110577/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (66759/250000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10360577/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1884929/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7215719/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (11610577/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (383403/400000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1325251/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (276573/1250000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (22993/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q349 (by norm_num : (0 : ℝ) ≤ (360577/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (3485577/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (19/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (13/2000000000))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : (47779/50000)≤theta P Finset.univ 15 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q421 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q421
  have q425 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2)+((3 : ℚ) : ℝ)/2*(P.Y 7+P.X 2) ≤ (((443269/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 1 0 ear0 true false
  push_cast at q425
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (8255461/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3432949/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2807949/2500000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (1527411/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (11588487/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2637721/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (970007/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (5932949/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4658027/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (6582871/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5307949/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4995449/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2032767/2500000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (123483/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4370449/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (988211/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (7127687/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (3745449/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (467233/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q421 (by norm_num : (0 : ℝ) ≤ (709193/1250000)))
      (mul_le_mul_of_nonneg_left q425 (by norm_num : (0 : ℝ) ≤ (115291/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (8432949/5000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  have th := t15 P
  linarith only [prices,th]

private theorem bound31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) : theta P Finset.univ 15≤(97951/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q47 : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at q47
  have q63 : P.Y 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 false
  push_cast at q63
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
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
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
  have q423 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 true true
  push_cast at q423
  have q437 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((5/2) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((429767/1000000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 6 0 ear0 false true
  rw [sameArc] at q437
  push_cast at q437
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (189967/400000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (30027/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (596939/5000000)))
      (mul_le_mul_of_nonneg_left q47 (by norm_num : (0 : ℝ) ≤ (90899/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q63 (by norm_num : (0 : ℝ) ≤ (506077/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (327131/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (520849/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (5118923/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (220213/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6368923/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6993923/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7618923/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (235741/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (8868923/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (9493923/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (144891/312500))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (548241/1000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (10743923/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q423 (by norm_num : (0 : ℝ) ≤ (1711153/10000000)))
      (mul_le_mul_of_nonneg_left q437 (by norm_num : (0 : ℝ) ≤ (78547/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (1368923/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (33/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (67/1000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

theorem bounds
    {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0] (some 0)) :
    (-693/100000)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(4983/100000) ∧
    (1119/50000)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(7553/100000) ∧
    (9197/100000)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(11713/100000) ∧
    (15537/100000)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(17797/100000) ∧
    (2121/10000)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(24269/100000) ∧
    (28161/100000)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(1937/6250) ∧
    (34639/100000)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(19009/50000) ∧
    (41551/100000)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(44387/100000) ∧
    (47949/100000)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(1603/3125) ∧
    (54939/100000)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(28817/50000) ∧
    (61367/100000)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(64527/100000) ∧
    (171/250)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(14169/20000) ∧
    (74849/100000)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(77739/100000) ∧
    (20467/25000)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(41971/50000) ∧
    (8827/10000)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(90843/100000) ∧
    (47779/50000)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(97951/100000) :=
  ⟨bound0 P domain, bound1 P domain, bound2 P domain, bound3 P domain, bound4 P domain, bound5 P domain, bound6 P domain, bound7 P domain, bound8 P domain, bound9 P domain, bound10 P domain, bound11 P domain, bound12 P domain, bound13 P domain, bound14 P domain, bound15 P domain, bound16 P domain, bound17 P domain, bound18 P domain, bound19 P domain, bound20 P domain, bound21 P domain, bound22 P domain, bound23 P domain, bound24 P domain, bound25 P domain, bound26 P domain, bound27 P domain, bound28 P domain, bound29 P domain, bound30 P domain, bound31 P domain⟩

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001
