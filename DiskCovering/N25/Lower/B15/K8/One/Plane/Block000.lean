module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B16.Plane.Actual

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/8)))) ([((-693/100000),(693/100000)), ((1177/50000),(2109/50000)), ((1943/20000),(459/4000)), ((16287/100000),(17687/100000)), ((4469/20000),(24197/100000)), ((29207/100000),(7739/25000)), ((17799/50000),(2373/6250)), ((8481/20000),(44347/100000)), ((977/2000),(1023/2000)), ((55653/100000),(11519/20000)), ((3877/6250),(32201/50000)), ((17261/25000),(70793/100000)), ((75803/100000),(15531/20000)), ((82313/100000),(83713/100000)), ((3541/4000),(18057/20000)), ((47891/50000),(48823/50000))]) = true := by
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
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (-693/100000)≤theta P Finset.univ 0 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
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
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (611463/625000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (4371629/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2843757/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5476571/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (989393/2500000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8809143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (8184143/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (208143/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (6934143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (6309143/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (684143/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (5059143/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2042439/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (298963/1250000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (180147/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (16147/250000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (5136569/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (3809143/10000000)))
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
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 0≤(693/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (6621643/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (2042439/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (59143/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (5684143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (6309143/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (6934143/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (7559143/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7142857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (520643/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4851571/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (989393/2500000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (9434143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (10059143/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (4371629/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5411779/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5250959/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (696851/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (298963/1250000)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (180147/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (5136569/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (16147/250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (13184143/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (1177/50000)≤theta P Finset.univ 1 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10728791/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (7/8)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1013927/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (16388841/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (8011767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7699267/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1899999/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (5273539/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2116069/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (2479099/2500000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6761767/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (6449267/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5306407/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (20759/125000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (8738019/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (507747/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (9688663/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (9063663/10000000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (259693/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (8888841/10000000)))
      (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (1334871/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (4886767/5000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/16000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 1≤(2109/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q598 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((11/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 6 ear6 false false
  rw [sameArc] at q598
  push_cast at q598
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (11267961/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (5151163/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (2441549/2500000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (5852219/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (12993/100000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (6814369/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7126869/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4593557/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (514259/500000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4930707/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (5642323/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (8064369/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8376869/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (16967193/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1497627/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1530909/5000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4838663/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (82309/2000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (5/64))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (335081/5000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (5513427/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q598 (by norm_num : (0 : ℝ) ≤ (45643/125000)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (9939369/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (1943/20000)≤theta P Finset.univ 2 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2343823/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (846963/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (18003797/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4395809/2500000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4239559/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (2798471/2500000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (642419/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2963013/5000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (978221/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (3770809/2500000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (33169/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (14425067/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (3458309/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (9357477/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (417757/400000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (6468909/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (26172/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (204439/10000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (9878797/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (1358061/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (5/64))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (2833309/2500000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (31/1000000000))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 2≤(459/4000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1503519/2000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (640219/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (4448057/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (3867427/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (1441019/2000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (1566019/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (656119/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (1816019/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1941019/2000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4580619/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (229979/400000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (81143/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (10549379/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (11014647/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (512579/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1615261/2000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1740261/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (70681/1250000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (5/64))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (181447/2500000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (4188341/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (2816019/2000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (13/200000000)))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (16287/100000)≤theta P Finset.univ 3 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (835721/1250000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (338459/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (25959/5000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (1197963/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (828569/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (11441159/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (12473297/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (11848297/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4158079/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (10598297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (9973297/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (9348297/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (102011/250000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (85343/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (119293/2000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1300531/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1144281/2500000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (2668981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (1627397/10000000)))
      (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (2271173/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (6223297/10000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (7/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/6250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/400000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (83/1000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 3≤(17687/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q569 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q569
  push_cast at q569
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]
  have lo8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1364657/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (2912403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (634133/625000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (96391/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (749509/5000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (152043/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (2088441/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (321633/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (721391/1250000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (121729/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (7843/12500)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (877641/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (477883/625000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7599317/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1378811/2500000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1836069/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1360551/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (264349/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1985551/10000000)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (167953/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q569 (by norm_num : (0 : ℝ) ≤ (514449/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (18813/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (1346391/1250000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (4469/20000)≤theta P Finset.univ 4 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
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
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4342891/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (547729/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (5838577/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (1972123/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8087621/5000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (2826087/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1419807/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7462621/5000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (289401/400000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6837621/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6525121/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (6212621/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1431477/2000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (109623/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (4463577/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (54901/312500))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1040873/5000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (141479/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (11/640)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (1217333/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (4650121/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (69/2000000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (63/500000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 4≤(24197/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q569 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q569
  push_cast at q569
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2926409/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (878153/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (8596759/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (4568981/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (5008759/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (5633759/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (533949/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (572481/1000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6883759/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (793047/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (104933/156250))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8133759/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7905231/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (8530231/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (8554983/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (75031/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (3564779/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1553863/2500000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (4189779/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (853529/10000000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (52373/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q569 (by norm_num : (0 : ℝ) ≤ (60619/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (11258759/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/200000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (29207/100000)≤theta P Finset.univ 5 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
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
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3179453/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (3419977/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (2221519/5000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (3296123/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (480679/1250000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (343103/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1574429/1250000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (1535003/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (10435429/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1418179/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1827607/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1261929/1250000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (295951/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (297831/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (2114979/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (1033241/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (824031/5000000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (326197/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (255151/5000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (4403827/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (108913/156250)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/62500000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 5≤(7739/25000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1806173/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (398059/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (2126423/2500000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1421293/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (491439/400000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (629649/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (41387/625000)))
      (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (1/2))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (785899/1250000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (108003/156250))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (942149/1250000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2213547/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1867549/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (785899/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (108003/156250)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (942149/1250000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (866493/2500000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (234811/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (2126217/10000000)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (1/4)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (306993/1250000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (3717/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (1410899/1250000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (11/200000000))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (17799/50000)≤theta P Finset.univ 6 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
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
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (11607143/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (718263/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2724229/2500000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (4226867/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (11919643/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (11294643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (20669643/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (2826087/2000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (184819/312500)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (19419643/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (469177/400000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (18169643/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (17544643/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (112419/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (6614989/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (202381/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (411093/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (2169643/5000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (894041/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (242323/5000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (2318723/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (15044643/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (7/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (7/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/12500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (33/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (7/100000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 6≤(2373/6250) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3790761/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (8514841/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (6639841/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2716971/2500000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (2021957/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7697011/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3009511/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (822011/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3634511/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3947011/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (508783/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (2224379/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (3322011/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3634511/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3947011/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (3754181/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4764841/10000000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1879181/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (1/4)))
      (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (5822011/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (7/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (8481/20000)≤theta P Finset.univ 7 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q569 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q569
  push_cast at q569
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1693497/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (8863/15625)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1755997/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (1630997/2000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (7702399/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (3883527/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2694769/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (889457/2000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (8258527/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7946027/5000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (3607011/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (83901/1000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7362827/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7279227/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (7008527/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (185733/625000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (73603/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (969359/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (746533/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q569 (by norm_num : (0 : ℝ) ≤ (862069/10000000)))
      (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (430449/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (7009581/10000000)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (5758527/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 7≤(44347/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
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
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q576 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q576
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3798973/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1191407/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1371639/2500000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (920289/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (330641/250000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (10450827/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1699907/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2503079/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (392049/2000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (31879/62500))))
      (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (143141/250000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (45602/78125)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (32099/625000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (174391/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (6735203/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3642723/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3955223/5000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (4865297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (3670149/10000000)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (566407/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (1622271/2500000)))
      (mul_le_mul_of_nonneg_left q576 (by norm_num : (0 : ℝ) ≤ (373787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (63129/62500)))
      (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/500000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (977/2000)≤theta P Finset.univ 8 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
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
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10875209/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (6960749/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (10481651/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (8601439/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (10800667/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (104853/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (98603/100000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3925667/10000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (5309633/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (8855319/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4877491/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (179853/100000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (173603/100000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1790101/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (14945199/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (6535133/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1764231/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4145903/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (309633/10000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (1036997/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (532019/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (8950167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (142353/100000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (123/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 8≤(1023/2000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q69 : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at q69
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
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
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10875209/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1764231/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (6535133/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1790101/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (14945199/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (173603/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (8855319/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4564991/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (186103/100000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (92353/100000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4550667/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (5309633/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (104853/100000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (10800667/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (8601439/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (10481651/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (6960749/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4145903/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (309633/10000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (8950167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (532019/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (1036997/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (136103/100000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (123/2000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (55653/100000)≤theta P Finset.univ 9 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q569 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 2)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.X 2) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false false
  rw [sameArc] at q569
  push_cast at q569
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3798973/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (4865297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3955223/5000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (3642723/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (6735203/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (174391/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (13927/1250000)))
      (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (779903/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (143141/250000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (31879/62500))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1482951/2000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (1412177/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10450827/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1699907/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (330641/250000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (920289/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (1371639/2500000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1191407/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (3670149/10000000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (566407/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q569 (by norm_num : (0 : ℝ) ≤ (373787/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (1622271/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (268141/250000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 9≤(11519/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q576 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q576
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1693497/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (969359/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (185733/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (73603/312500)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (7008527/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7362827/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7279227/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7633527/5000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (3607011/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (146401/1000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (8258527/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2694769/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (889457/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3883527/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (7702399/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1630997/2000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1755997/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (8863/15625)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (746533/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (7009581/10000000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (430449/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q576 (by norm_num : (0 : ℝ) ≤ (862069/10000000)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (5446027/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (3877/6250)≤theta P Finset.univ 10 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3790761/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3754181/10000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3947011/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (3634511/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (34301/156250)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (2224379/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4259511/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3947011/5000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3634511/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (822011/5000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3009511/5000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7697011/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (2716971/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2021957/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (6639841/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (8514841/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (5/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4764841/10000000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1/4))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (1879181/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (6134511/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 10≤(32201/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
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
  have q227 : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at q227
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (11607143/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (411093/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (6614989/10000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (202381/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (112419/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (17544643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (18169643/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (469177/400000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (19419643/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (2826087/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (184819/312500)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (20669643/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (11294643/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (11919643/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4226867/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (2724229/2500000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (718263/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (2169643/5000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (2318723/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (242323/5000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (894041/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (14419643/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (7/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (7/50000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (33/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (7/100000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (17261/25000)≤theta P Finset.univ 11 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1806173/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (866493/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (942149/1250000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (108003/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (785899/1250000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2213547/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (1867549/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (942149/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (108003/156250)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (160899/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (353887/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (629649/1250000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (491439/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1421293/2000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (2126423/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (398059/1250000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (234811/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (1/4)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (2126217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (3717/500000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (306993/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (93064/78125)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (11/200000000))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 11≤(70793/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (3179453/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1033241/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (297831/2500000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (2114979/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (295951/312500)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1261929/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (1827607/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1418179/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (1535003/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (10435429/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1574429/1250000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (6211503/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (31897/400000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (480679/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3296123/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (2221519/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3419977/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (824031/5000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (4914129/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (35523/2500000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (255151/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (793179/1250000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/62500000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (37/1000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (75803/100000)≤theta P Finset.univ 12 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q576 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q576
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2926409/5000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3564779/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (9155231/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (7929983/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (75031/1250000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (7905231/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (8133759/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (7508759/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (168047/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (104933/156250)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (533949/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (572481/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (5633759/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (5008759/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (4568981/5000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (8596759/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (878153/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1553863/2500000)))
      (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (853529/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (4189779/10000000)))
      (mul_le_mul_of_nonneg_left q576 (by norm_num : (0 : ℝ) ≤ (60619/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (52373/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (11883759/10000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/12500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 12≤(15531/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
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
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4342891/5000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (54901/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (4463577/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (109623/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (5900121/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1556477/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6525121/5000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6837621/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7150121/5000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (314401/400000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (2826087/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1419807/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (8087621/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (1972123/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (5838577/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (547729/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1040873/5000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (1217333/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (11/640)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (141479/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (4337621/5000000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo14 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (69/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (11/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (63/500000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (82313/100000)≤theta P Finset.univ 13 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q576 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 5+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.Y 5+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 true true
  push_cast at q576
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have lo6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have lo10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have lo11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1364657/2500000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (1360551/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1836069/2500000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1378811/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (7599317/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (477883/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (746729/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (7843/12500))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (199879/312500)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (721391/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (321633/625000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1965853/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (589423/10000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (749509/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (96391/1250000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (634133/625000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (2912403/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (264349/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (167953/2500000)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (1985551/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (18813/125000)))
      (mul_le_mul_of_nonneg_left q576 (by norm_num : (0 : ℝ) ≤ (514449/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (356129/312500)))
      (mul_le_mul_of_nonneg_left lo4 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo11 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/100000000))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 13≤(83713/100000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q181 : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at q181
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (835721/1250000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1144281/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2302829/5000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (119293/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (802037/2000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8723297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (29409/62500)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (9973297/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (10598297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (11223297/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4783079/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (516069/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (11441159/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (13098297/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (1197963/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (25959/5000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (338459/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (1627397/10000000)))
      (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (10059/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (4296379/10000000)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (5598297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (23/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/500000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (3541/4000)≤theta P Finset.univ 14 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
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
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1503519/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1615261/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (512579/1250000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (11014647/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (81143/2000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (10549379/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4580619/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (229979/400000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1941019/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (968619/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (1691019/2000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1566019/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (1441019/2000000)))
      (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3867427/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (4448057/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (640219/1250000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (1740261/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (70681/1250000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (4188341/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (181447/2500000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (5/64)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (2941019/2000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (3/25000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/16000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (13/200000000)))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 14≤(18057/20000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have lo3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have lo12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2343823/2000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (6468909/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (26172/78125)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (417757/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (9357477/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (3458309/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (33169/10000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (14425067/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (2650513/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (978221/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3927059/2500000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (2798471/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (642419/1250000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4239559/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4395809/2500000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (18003797/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (846963/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (15/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (204439/10000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (5/64)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (1358061/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (9878797/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (2677059/2500000)))
      (mul_le_mul_of_nonneg_left lo0 (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo3 (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left lo12 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (31/1000000000))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : (47891/50000)≤theta P Finset.univ 15 := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q259 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc] at q259
  push_cast at q259
  have q347 : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at q347
  have q548 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 true true
  push_cast at q548
  have q549 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 7+P.arc 1)+(((11/5) : ℚ) : ℝ)/2*(P.Y 7+P.Y 1) ≤ (((209363/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 4 0 ear0 true true
  push_cast at q549
  have q590 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 7)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.Y 7) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false true
  push_cast at q590
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (11267961/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1497627/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (1530909/5000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (16967193/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (8376869/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5243207/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (5642323/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7751869/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4593557/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (514259/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (7126869/5000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (6814369/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5852219/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (12993/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2441549/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (5151163/5000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (4838663/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q347 (by norm_num : (0 : ℝ) ≤ (82309/2000000)))
      (mul_le_mul_of_nonneg_left q548 (by norm_num : (0 : ℝ) ≤ (5513427/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q549 (by norm_num : (0 : ℝ) ≤ (45643/125000)))
      (mul_le_mul_of_nonneg_left q590 (by norm_num : (0 : ℝ) ≤ (335081/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (5/64)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (10251869/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo15 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))))))
  have th := t15 P
  linarith only [prices,th]

private theorem bound31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) : theta P Finset.univ 15≤(48823/50000) := by
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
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
  have q475 : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc] at q475
  push_cast at q475
  have q562 : (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((17/10) : ℚ) : ℝ)/2*(P.arc 0+P.arc 1)+(((8/5) : ℚ) : ℝ)/2*(P.X 0+P.Y 1) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 0 ear0 false true
  rw [sameArc] at q562
  push_cast at q562
  have q597 : (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((17/10) : ℚ) : ℝ)/2*(P.arc 6+P.arc 0)+(((8/5) : ℚ) : ℝ)/2*(P.X 6+P.X 0) ≤ (((193643/500000) : ℚ) : ℝ) := by
    exact B16.LensEnvelope.ear_price P 3 6 ear6 false false
  rw [sameArc] at q597
  push_cast at q597
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (10728791/10000000)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (9063663/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2295229/2500000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (507747/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (4622883/5000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (6136767/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (5306407/5000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (57143/250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (1803569/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (2479099/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (7074267/5000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7386767/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (2024999/2000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (5273539/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8011767/5000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (16388841/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1013927/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (7/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q475 (by norm_num : (0 : ℝ) ≤ (259693/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q562 (by norm_num : (0 : ℝ) ≤ (1334871/10000000)))
      (mul_le_mul_of_nonneg_left q597 (by norm_num : (0 : ℝ) ≤ (8888841/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (4574267/5000000)))
      (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (11/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (17/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/16000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/40000000)))))))))
  have th := t15 P
  linarith only [prices,th]

theorem bounds
    {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [0, 6] (some 0)) :
    (-693/100000)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(693/100000) ∧
    (1177/50000)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(2109/50000) ∧
    (1943/20000)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(459/4000) ∧
    (16287/100000)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(17687/100000) ∧
    (4469/20000)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(24197/100000) ∧
    (29207/100000)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(7739/25000) ∧
    (17799/50000)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(2373/6250) ∧
    (8481/20000)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(44347/100000) ∧
    (977/2000)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(1023/2000) ∧
    (55653/100000)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(11519/20000) ∧
    (3877/6250)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(32201/50000) ∧
    (17261/25000)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(70793/100000) ∧
    (75803/100000)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(15531/20000) ∧
    (82313/100000)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(83713/100000) ∧
    (3541/4000)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(18057/20000) ∧
    (47891/50000)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(48823/50000) :=
  ⟨bound0 P domain, bound1 P domain, bound2 P domain, bound3 P domain, bound4 P domain, bound5 P domain, bound6 P domain, bound7 P domain, bound8 P domain, bound9 P domain, bound10 P domain, bound11 P domain, bound12 P domain, bound13 P domain, bound14 P domain, bound15 P domain, bound16 P domain, bound17 P domain, bound18 P domain, bound19 P domain, bound20 P domain, bound21 P domain, bound22 P domain, bound23 P domain, bound24 P domain, bound25 P domain, bound26 P domain, bound27 P domain, bound28 P domain, bound29 P domain, bound30 P domain, bound31 P domain⟩

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000
