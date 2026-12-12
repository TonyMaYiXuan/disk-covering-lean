module

public import DiskCovering.N25.Lower.B16.LensEnvelope.Catalog
public import DiskCovering.N25.Lower.B16.Plane.Actual

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block003

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/8)))) ([((-4983/100000),(4983/100000)), ((1649/100000),(1537/20000)), ((491/6250),(12153/100000)), ((14857/100000),(18493/100000)), ((10513/50000),(25601/100000)), ((28027/100000),(31929/100000)), ((34259/100000),(19517/50000)), ((41301/100000),(22681/50000)), ((23791/50000),(26209/50000)), ((27319/50000),(58699/100000)), ((30483/50000),(65741/100000)), ((68071/100000),(71973/100000)), ((74399/100000),(39487/50000)), ((81507/100000),(85143/100000)), ((87847/100000),(5759/6250)), ((18463/20000),(98351/100000))]) = true := by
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
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (-4983/100000)≤theta P Finset.univ 0 := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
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
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (209893/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (1540107/2000000)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (665661/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (8805147/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8180147/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (48993/1000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (103729/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5055147/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3694853/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (3805147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (2555147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1305147/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (1305147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (81/2000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (41/1000000000))))))))
  have th := t0 P
  linarith only [prices,th]

private theorem bound1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 0≤(4983/100000) := by
  classical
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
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
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3069853/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4430147/10000000))))))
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
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))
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
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (1649/100000)≤theta P Finset.univ 1 := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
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
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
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
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q205 : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
  push_cast at q205
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (567/1600)))
      (add_le_add (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (7/8)))))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (13/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (2934783/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (11/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (548913/2000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (701087/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1/2))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (767857/5000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (1419643/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (133/400)))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (17/400)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (5/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (7/40)))
      (mul_le_mul_of_nonneg_left q205 (by norm_num : (0 : ℝ) ≤ (3/40))))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (978261/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (271739/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/2000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/2000000000))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 1≤(1537/20000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3069853/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4430147/10000000))))))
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
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (879011/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (7245989/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (7/8))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (81/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (47/1000000000))))))))
  have th := t1 P
  linarith only [prices,th]

private theorem bound4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (491/6250)≤theta P Finset.univ 2 := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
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
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q235 : P.X 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 true
  push_cast at q235
  have q249 : P.Y 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 false
  push_cast at q249
  have q251 : P.Y 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 false
  push_cast at q251
  have q267 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((3/2) : ℚ) : ℝ)*P.arc 0 ≤ (((288863/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 37 0 marked true rfl
  rw [sameArc] at q267
  push_cast at q267
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4451087/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (5455163/5000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (5142663/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (5095109/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (4517663/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4205163/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (720109/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (3580163/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (3267663/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1267469/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (2642663/5000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2330163/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (3622283/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (413043/10000000)))
      (mul_le_mul_of_nonneg_left q235 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q249 (by norm_num : (0 : ℝ) ≤ (532609/10000000)))
      (mul_le_mul_of_nonneg_left q251 (by norm_num : (0 : ℝ) ≤ (92391/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q267 (by norm_num : (0 : ℝ) ≤ (767663/5000000)))
      (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (1392663/5000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (11/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 2≤(12153/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q3 : P.X 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 true
  rw [sameArc] at q3
  push_cast at q3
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (3180147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3069853/10000000)))
      (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (367647/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4430147/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5055147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (103729/1000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (6930147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (48993/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (8180147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (665661/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (337149/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (8706551/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (81/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (19/500000000))))))))
  have th := t2 P
  linarith only [prices,th]

private theorem bound6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (14857/100000)≤theta P Finset.univ 3 := by
  classical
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
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q235 : P.X 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 true
  push_cast at q235
  have q251 : P.Y 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 false
  push_cast at q251
  have q267 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((3/2) : ℚ) : ℝ)*P.arc 0 ≤ (((288863/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 37 0 marked true rfl
  rw [sameArc] at q267
  push_cast at q267
  have q269 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((11/5) : ℚ) : ℝ)*P.arc 0 ≤ (((339843/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 38 0 marked true rfl
  rw [sameArc] at q269
  push_cast at q269
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (362069/1000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (18319/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (2415333/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (893319/1000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (830819/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (768319/1000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (623243/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (622189/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (664449/2000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (580819/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (2584667/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (1299261/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (455819/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (393319/1000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (330819/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q235 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q251 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q267 (by norm_num : (0 : ℝ) ≤ (626539/10000000)))
      (mul_le_mul_of_nonneg_left q269 (by norm_num : (0 : ℝ) ≤ (3633/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (205819/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (91/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/20000000)))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 3≤(18493/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q19 : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc] at q19
  push_cast at q19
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
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (84893/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (290107/2000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (11305147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (2555147/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3069853/10000000)))
      (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4430147/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (5055147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (103729/1000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (48993/1000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (8180147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (9430147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (81/2000000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (41/1000000000))))))))
  have th := t3 P
  linarith only [prices,th]

private theorem bound8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (10513/50000)≤theta P Finset.univ 4 := by
  classical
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
  have q233 : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at q233
  have q249 : P.Y 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 false
  push_cast at q249
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (2377107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (1752107/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (11127107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (10502107/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (5311889/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (9252107/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7498779/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (141041/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (8002107/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7377107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (433561/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (1263709/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1769161/10000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (871589/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5502107/10000000)))
      (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (3/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q249 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (3002107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (505313/10000000)))
      (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (119687/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (4252107/10000000)))
      (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi11 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (3/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (63/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (7/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 4≤(25601/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q51 : P.Y 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 false
  push_cast at q51
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4366319/10000000)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (567419/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q51 (by norm_num : (0 : ℝ) ≤ (965909/2000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (3571917/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (129919/500000)))
      (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (161169/500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (192419/500000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (182581/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (821759/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (7673/312500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (1213211/2500000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (286169/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (317419/500000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (6763393/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (209987/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (843209/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (852707/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (411169/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (442419/500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (473669/500000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi7 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (11/250000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (29/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (79/2000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t4 P
  linarith only [prices,th]

private theorem bound10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (28027/100000)≤theta P Finset.univ 5 := by
  classical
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
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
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
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1946629/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (2082163/10000000)))
      (mul_le_mul_of_nonneg_left q61 (by norm_num : (0 : ℝ) ≤ (1457163/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (832163/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (464687/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (913423/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (9582163/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (8957163/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (8332163/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (1570973/5000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (7082163/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (4408891/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (128017/625000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (4086577/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (872793/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5207163/10000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (1865169/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q233 (by norm_num : (0 : ℝ) ≤ (9831/10000000)))
      (mul_le_mul_of_nonneg_left q249 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (2707163/10000000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (3957163/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (23/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (83/2000000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (97/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (17/400000000))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 5≤(31929/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q51 : P.Y 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 false
  push_cast at q51
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q71 : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at q71
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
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
  have q183 : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at q183
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (10055147/10000000)))
      (mul_le_mul_of_nonneg_left q51 (by norm_num : (0 : ℝ) ≤ (481283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (637429/625000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (11305147/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3805147/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3694853/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (41229/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5680147/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (5475543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (519901/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (8180147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (39/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (17/500000000))))))))
  have th := t5 P
  linarith only [prices,th]

private theorem bound12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (34259/100000)≤theta P Finset.univ 6 := by
  classical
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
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
  have q247 : P.Y 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 false
  push_cast at q247
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (3627107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (1719101/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (641503/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q77 (by norm_num : (0 : ℝ) ≤ (2377107/10000000)))
      (mul_le_mul_of_nonneg_left q93 (by norm_num : (0 : ℝ) ≤ (1752107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (11127107/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (10502107/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (9877107/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (4686889/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (8627107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (7498779/10000000)))
      (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (15729/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (433561/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1388709/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (6752107/10000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (3/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2242777/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (200933/1000000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (5502107/10000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (63/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 6≤(19517/50000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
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
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q123 : P.Y 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 false
  push_cast at q123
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (10104167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (10729167/10000000)))
      (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (11354167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q83 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7206439/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (2604167/10000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (3229167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3854167/10000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3645833/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (833333/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (111607/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (610119/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (5729167/10000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (6354167/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (6741071/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (47619/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (330899/625000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2309783/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (8229167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi13 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

private theorem bound14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (41301/100000)≤theta P Finset.univ 7 := by
  classical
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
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
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (3645833/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (833333/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (3854167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (3229167/10000000)))
      (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (2604167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (1741071/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (47619/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (11354167/10000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (10729167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (10104167/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (4913949/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (8854167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (8229167/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (6702899/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (225317/2500000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (3/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (5104167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (20123/2500000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (136127/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (6354167/10000000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (7/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (23/2000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (33/2000000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (31/1000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 7≤(22681/50000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q5 : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  rw [sameArc] at q5
  push_cast at q5
  have q21 : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc] at q21
  push_cast at q21
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q67 : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at q67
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
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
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
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q5 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (665661/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q67 (by norm_num : (0 : ℝ) ≤ (481283/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (1196733/1250000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (10680147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (3180147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3069853/10000000)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (4430147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (41229/1000000)))
      (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (5680147/10000000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (388587/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (1090553/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (39/1000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))))
  have th := t7 P
  linarith only [prices,th]

private theorem bound16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (23791/50000)≤theta P Finset.univ 8 := by
  classical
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q91 : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
  push_cast at q91
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (147/320)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (267857/5000000)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2232143/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (9/40)))
      (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (3/20))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q91 (by norm_num : (0 : ℝ) ≤ (5/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q109 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q125 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (9/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (17/16)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (5434783/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (1548913/2000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (201087/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (13/16)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (3/16))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q247 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (11/16)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/2000000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 8≤(26209/50000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q7 : P.X 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 true
  rw [sameArc] at q7
  push_cast at q7
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
  push_cast at q23
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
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
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
  have q101 : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at q101
  have q117 : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at q117
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q141 : P.X 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 true
  push_cast at q141
  have q157 : P.Y 4+(((11/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 4 false
  push_cast at q157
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
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (147/320)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (13/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (1548913/2000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (201087/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (15/16)))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (5434783/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (17/16)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (9/8))))
      (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q141 (by norm_num : (0 : ℝ) ≤ (1/8)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q157 (by norm_num : (0 : ℝ) ≤ (1/4)))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (9/40)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (7/80)))))
      (add_le_add (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (3/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (267857/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (2232143/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (9/16)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (5/8)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/2000000000)))
      (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t8 P
  linarith only [prices,th]

private theorem bound18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (27319/50000)≤theta P Finset.univ 9 := by
  classical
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
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q73 : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
  push_cast at q73
  have q75 : P.X 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 true
  push_cast at q75
  have q89 : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at q89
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
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (5680147/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (41229/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (3694853/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (3805147/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (2555147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))
      (mul_le_mul_of_nonneg_left q179 (by norm_num : (0 : ℝ) ≤ (481283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (1196733/1250000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (9430147/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (36721/78125)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (388587/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (1090553/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (7555147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (39/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/20000000))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 9≤(58699/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q7 : P.X 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 true
  rw [sameArc] at q7
  push_cast at q7
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
  push_cast at q23
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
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
  have q135 : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at q135
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q151 : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at q151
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
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (6702899/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (225317/2500000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (8229167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4288949/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (9479167/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (10104167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (10729167/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (11116071/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (47619/2000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (1979167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (2604167/10000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (3229167/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (3020833/10000000)))
      (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (833333/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (4479167/10000000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (5104167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (20123/2500000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (136127/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (5729167/10000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (33/2000000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (23/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (31/1000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

private theorem bound20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (30483/50000)≤theta P Finset.univ 10 := by
  classical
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
  have q107 : P.X 3+(((3/2) : ℚ) : ℝ)/2*P.arc 3 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 3 true
  push_cast at q107
  have q121 : P.Y 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 false
  push_cast at q121
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q155 : P.Y 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 false
  push_cast at q155
  have q163 : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at q163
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
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (7/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (6979167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (6116071/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (47619/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (5729167/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (111607/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (610119/1250000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (3645833/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q107 (by norm_num : (0 : ℝ) ≤ (833333/10000000)))
      (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3854167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (3229167/10000000)))
      (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (2604167/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q163 (by norm_num : (0 : ℝ) ≤ (4772727/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (7206439/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (11354167/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (10729167/10000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (10104167/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (330899/625000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2309783/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (8854167/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi5 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi10 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (7/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (23/1000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 10≤(65741/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q7 : P.X 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 true
  rw [sameArc] at q7
  push_cast at q7
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
  push_cast at q23
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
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
  have q173 : P.X 5+(((11/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 5 true
  push_cast at q173
  have q189 : P.Y 5+(((11/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 5 false
  push_cast at q189
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (6752107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (433561/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1388709/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8002107/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7498779/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (141041/1250000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (4686889/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (9877107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (10502107/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (11127107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q173 (by norm_num : (0 : ℝ) ≤ (1752107/10000000)))
      (mul_le_mul_of_nonneg_left q189 (by norm_num : (0 : ℝ) ≤ (2377107/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3002107/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (1719101/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (954003/5000000)))
      (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (2242777/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (200933/1000000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (4877107/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi6 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (29/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (7/2000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (63/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/200000000))))))))
  have th := t10 P
  linarith only [prices,th]

private theorem bound22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (68071/100000)≤theta P Finset.univ 11 := by
  classical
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
  have q211 : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  push_cast at q211
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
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
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (5680147/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (41229/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (4430147/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (3069853/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q123 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q155 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (1930147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (10680147/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q211 (by norm_num : (0 : ℝ) ≤ (481283/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (1196733/1250000)))
      (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (5475543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (519901/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (39/1000000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (17/500000000))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 11≤(71973/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q7 : P.X 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 true
  rw [sameArc] at q7
  push_cast at q7
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
  push_cast at q23
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  rw [sameArc] at q25
  push_cast at q25
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q169 : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at q169
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q205 : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
  push_cast at q205
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1946629/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (1240169/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (634831/10000000)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (3461577/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (872793/5000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (5832163/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (4408891/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (128017/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7082163/10000000)))
      (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (1570973/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (8332163/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (8957163/10000000)))
      (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (9582163/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (464687/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (913423/10000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (832163/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q205 (by norm_num : (0 : ℝ) ≤ (1457163/10000000)))
      (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (2082163/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (2707163/10000000)))
      (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (3332163/10000000)))
      (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (97/2000000000)))
      (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (83/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (23/500000000)))
      (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (17/400000000))))))))
  have th := t11 P
  linarith only [prices,th]

private theorem bound24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (74399/100000)≤theta P Finset.univ 12 := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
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
  have q105 : P.X 3+((1 : ℚ) : ℝ)/2*P.arc 3 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 3 true
  push_cast at q105
  have q119 : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at q119
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q187 : P.Y 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 false
  push_cast at q187
  have q195 : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 true
  push_cast at q195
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have lo16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have lo17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have lo20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4366319/10000000)))
      (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (843209/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (1477707/10000000)))
      (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (379919/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (6763393/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (209987/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (317419/500000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (108817/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1213211/2500000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (254919/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (182581/500000)))
      (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (821759/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (192419/500000)))
      (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (161169/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (129919/500000)))
      (mul_le_mul_of_nonneg_left q195 (by norm_num : (0 : ℝ) ≤ (965909/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (3571917/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (567419/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (442419/500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (504919/500000)))
      (mul_le_mul_of_nonneg_left hi2 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi12 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo16 (by norm_num : (0 : ℝ) ≤ (79/2000000000)))
      (mul_le_mul_of_nonneg_left lo17 (by norm_num : (0 : ℝ) ≤ (29/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left lo20 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (11/250000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 12≤(39487/50000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q9 : P.X 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 true
  rw [sameArc] at q9
  push_cast at q9
  have q25 : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
  rw [sameArc] at q25
  push_cast at q25
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q55 : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at q55
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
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
  have q205 : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
  push_cast at q205
  have q221 : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at q221
  have q265 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((1 : ℚ) : ℝ)*P.arc 0 ≤ (((254989/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 36 0 marked true rfl
  rw [sameArc] at q265
  push_cast at q265
  have q277 : (P.Y 7+P.X 0)+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((29499/250000) : ℚ) : ℝ) := by
    exact P.dual_price 26 0 marked false rfl
  rw [sameArc] at q277
  push_cast at q277
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have lo22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (908427/2000000)))
      (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (5502107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (1769161/10000000)))
      (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (871589/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q69 (by norm_num : (0 : ℝ) ≤ (433561/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1263709/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (7377107/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (8002107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q117 (by norm_num : (0 : ℝ) ≤ (7498779/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (141041/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (4686889/10000000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (9877107/10000000)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (10502107/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (11127107/10000000)))
      (mul_le_mul_of_nonneg_left q205 (by norm_num : (0 : ℝ) ≤ (1752107/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q221 (by norm_num : (0 : ℝ) ≤ (2377107/10000000)))
      (mul_le_mul_of_nonneg_left q265 (by norm_num : (0 : ℝ) ≤ (3002107/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q277 (by norm_num : (0 : ℝ) ≤ (505313/10000000)))
      (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (119687/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (3627107/10000000)))
      (mul_le_mul_of_nonneg_left hi3 (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi8 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (29/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (7/2000000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (63/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left lo22 (by norm_num : (0 : ℝ) ≤ (1/1000000000)))))))))
  have th := t12 P
  linarith only [prices,th]

private theorem bound26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (81507/100000)≤theta P Finset.univ 13 := by
  classical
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
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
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
  have q137 : P.X 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 true
  push_cast at q137
  have q139 : P.X 4+(((3/2) : ℚ) : ℝ)/2*P.arc 4 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 4 true
  push_cast at q139
  have q153 : P.Y 4+((1 : ℚ) : ℝ)/2*P.arc 4 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 4 false
  push_cast at q153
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (8180147/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (48993/1000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (6930147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (5680147/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (41229/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (3694853/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q139 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q153 (by norm_num : (0 : ℝ) ≤ (3805147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (mul_le_mul_of_nonneg_left q187 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (84893/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (290107/2000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (8805147/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (10055147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (81/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (41/1000000000))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 13≤(85143/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q11 : P.X 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 true
  rw [sameArc] at q11
  push_cast at q11
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  rw [sameArc] at q27
  push_cast at q27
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
  have q199 : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at q199
  have q201 : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at q201
  have q217 : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at q217
  have q267 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((3/2) : ℚ) : ℝ)*P.arc 0 ≤ (((288863/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 37 0 marked true rfl
  rw [sameArc] at q267
  push_cast at q267
  have q269 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((11/5) : ℚ) : ℝ)*P.arc 0 ≤ (((339843/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 38 0 marked true rfl
  rw [sameArc] at q269
  push_cast at q269
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have hi1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have hi4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have hi9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have hi14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have hi15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have lo21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (362069/1000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (330819/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (393319/1000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (1959667/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (1299261/5000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (518319/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q101 (by norm_num : (0 : ℝ) ≤ (622189/2000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (539449/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (643319/1000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (705819/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q149 (by norm_num : (0 : ℝ) ≤ (779493/2500000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4565217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (830819/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (893319/1000000)))
      (mul_le_mul_of_nonneg_left q199 (by norm_num : (0 : ℝ) ≤ (7142857/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q201 (by norm_num : (0 : ℝ) ≤ (2415333/10000000)))
      (mul_le_mul_of_nonneg_left q217 (by norm_num : (0 : ℝ) ≤ (18319/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q267 (by norm_num : (0 : ℝ) ≤ (626539/10000000)))
      (mul_le_mul_of_nonneg_left q269 (by norm_num : (0 : ℝ) ≤ (3633/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (143319/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi0 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left hi1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi4 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi9 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi15 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (19/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (7/400000000)))
      (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (91/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left lo21 (by norm_num : (0 : ℝ) ≤ (1/400000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/20000000)))))))))
  have th := t13 P
  linarith only [prices,th]

private theorem bound28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (87847/100000)≤theta P Finset.univ 14 := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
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
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (9430147/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (36721/78125)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8180147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (48993/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6305147/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (103729/1000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4642857/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5055147/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3694853/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (3805147/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q227 (by norm_num : (0 : ℝ) ≤ (3/16)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q243 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q259 (by norm_num : (0 : ℝ) ≤ (337149/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (8706551/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (81/2000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (19/500000000))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 14≤(5759/6250) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q9 : P.X 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 true
  rw [sameArc] at q9
  push_cast at q9
  have q11 : P.X 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 true
  rw [sameArc] at q11
  push_cast at q11
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  rw [sameArc] at q27
  push_cast at q27
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q57 : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at q57
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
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
  have q197 : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at q197
  have q213 : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at q213
  have q267 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((3/2) : ℚ) : ℝ)*P.arc 0 ≤ (((288863/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 37 0 marked true rfl
  rw [sameArc] at q267
  push_cast at q267
  have q279 : (P.Y 7+P.X 0)+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((133521/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 27 0 marked false rfl
  rw [sameArc] at q279
  push_cast at q279
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4451087/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q9 (by norm_num : (0 : ℝ) ≤ (532609/10000000)))
      (mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ (92391/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (3/16)))
      (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (2017663/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q57 (by norm_num : (0 : ℝ) ≤ (4247283/10000000)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (413043/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (642469/10000000)))
      (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (2955163/5000000)))
      (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (3267663/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (3580163/5000000)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (7065217/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (720109/10000000)))
      (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (4205163/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (4470109/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (4830163/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (5142663/5000000)))
      (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (5455163/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q267 (by norm_num : (0 : ℝ) ≤ (767663/5000000)))
      (mul_le_mul_of_nonneg_left q279 (by norm_num : (0 : ℝ) ≤ (1/16))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (1080163/5000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (11/2000000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (1/40000000))))))))
  have th := t14 P
  linarith only [prices,th]

private theorem bound30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : (18463/20000)≤theta P Finset.univ 15 := by
  classical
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
  have q37 : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at q37
  have q53 : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at q53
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
  have q171 : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
  push_cast at q171
  have q185 : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
  push_cast at q185
  have q203 : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at q203
  have q219 : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at q219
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
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  have hi16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have hi17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have hi18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have hi19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (4301471/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q19 (by norm_num : (0 : ℝ) ≤ (879011/10000000)))
      (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (7245989/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q37 (by norm_num : (0 : ℝ) ≤ (9430147/10000000)))
      (mul_le_mul_of_nonneg_left q53 (by norm_num : (0 : ℝ) ≤ (36721/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left q55 (by norm_num : (0 : ℝ) ≤ (4104859/10000000)))
      (mul_le_mul_of_nonneg_left q71 (by norm_num : (0 : ℝ) ≤ (8180147/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (7065217/10000000)))
      (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (48993/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (6930147/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (6305147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (103729/1000000)))
      (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (4642857/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5055147/10000000)))
      (mul_le_mul_of_nonneg_left q169 (by norm_num : (0 : ℝ) ≤ (3694853/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q171 (by norm_num : (0 : ℝ) ≤ (367647/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q185 (by norm_num : (0 : ℝ) ≤ (3805147/10000000)))
      (mul_le_mul_of_nonneg_left q203 (by norm_num : (0 : ℝ) ≤ (3180147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q219 (by norm_num : (0 : ℝ) ≤ (2555147/10000000)))
      (mul_le_mul_of_nonneg_left q245 (by norm_num : (0 : ℝ) ≤ (1/16))))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (1930147/10000000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (7/8))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (11305147/10000000)))
      (mul_le_mul_of_nonneg_left hi16 (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi17 (by norm_num : (0 : ℝ) ≤ (81/2000000000)))
      (mul_le_mul_of_nonneg_left hi18 (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi19 (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi21 (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (47/1000000000))))))))
  have th := t15 P
  linarith only [prices,th]

private theorem bound31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) : theta P Finset.univ 15≤(98351/100000) := by
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.original_double_budget 0 domain.2
    rw [hB] at original
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q7 : P.X 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 true
  rw [sameArc] at q7
  push_cast at q7
  have q23 : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc] at q23
  push_cast at q23
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q45 : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at q45
  have q59 : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at q59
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
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have lo18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have lo19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have hi20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have hi22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (567/1600)))
      (add_le_add (mul_le_mul_of_nonneg_left q7 (by norm_num : (0 : ℝ) ≤ (1/16)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (1/8)))))
      (add_le_add (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (9/80)))
      (add_le_add (mul_le_mul_of_nonneg_left q45 (by norm_num : (0 : ℝ) ≤ (3/40)))
      (mul_le_mul_of_nonneg_left q59 (by norm_num : (0 : ℝ) ≤ (1/4))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q73 (by norm_num : (0 : ℝ) ≤ (27/100)))
      (add_le_add (mul_le_mul_of_nonneg_left q75 (by norm_num : (0 : ℝ) ≤ (17/400)))
      (mul_le_mul_of_nonneg_left q89 (by norm_num : (0 : ℝ) ≤ (3/8)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q103 (by norm_num : (0 : ℝ) ≤ (767857/5000000)))
      (mul_le_mul_of_nonneg_left q105 (by norm_num : (0 : ℝ) ≤ (1419643/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (1/2)))
      (mul_le_mul_of_nonneg_left q133 (by norm_num : (0 : ℝ) ≤ (548913/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (576087/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q151 (by norm_num : (0 : ℝ) ≤ (5/8)))
      (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (11/16)))))
      (add_le_add (mul_le_mul_of_nonneg_left q181 (by norm_num : (0 : ℝ) ≤ (2934783/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q183 (by norm_num : (0 : ℝ) ≤ (4565217/10000000)))
      (mul_le_mul_of_nonneg_left q197 (by norm_num : (0 : ℝ) ≤ (13/16))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q213 (by norm_num : (0 : ℝ) ≤ (7/8)))
      (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (978261/10000000)))
      (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (8396739/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left lo18 (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left lo19 (by norm_num : (0 : ℝ) ≤ (1/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left hi20 (by norm_num : (0 : ℝ) ≤ (9/2000000000)))
      (mul_le_mul_of_nonneg_left hi22 (by norm_num : (0 : ℝ) ≤ (3/2000000000))))))))
  have th := t15 P
  linarith only [prices,th]

theorem bounds
    {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (domain : P.Profile [] (some 0)) :
    (-4983/100000)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(4983/100000) ∧
    (1649/100000)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(1537/20000) ∧
    (491/6250)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(12153/100000) ∧
    (14857/100000)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(18493/100000) ∧
    (10513/50000)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(25601/100000) ∧
    (28027/100000)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(31929/100000) ∧
    (34259/100000)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(19517/50000) ∧
    (41301/100000)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(22681/50000) ∧
    (23791/50000)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(26209/50000) ∧
    (27319/50000)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(58699/100000) ∧
    (30483/50000)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(65741/100000) ∧
    (68071/100000)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(71973/100000) ∧
    (74399/100000)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(39487/50000) ∧
    (81507/100000)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(85143/100000) ∧
    (87847/100000)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(5759/6250) ∧
    (18463/20000)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(98351/100000) :=
  ⟨bound0 P domain, bound1 P domain, bound2 P domain, bound3 P domain, bound4 P domain, bound5 P domain, bound6 P domain, bound7 P domain, bound8 P domain, bound9 P domain, bound10 P domain, bound11 P domain, bound12 P domain, bound13 P domain, bound14 P domain, bound15 P domain, bound16 P domain, bound17 P domain, bound18 P domain, bound19 P domain, bound20 P domain, bound21 P domain, bound22 P domain, bound23 P domain, bound24 P domain, bound25 P domain, bound26 P domain, bound27 P domain, bound28 P domain, bound29 P domain, bound30 P domain, bound31 P domain⟩

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block003
