module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B15.K8.One.Plane.Block002

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block006
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-15153266887123/1500000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B16.Plane B16.Plane.Short DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨(1/24), (48296291/50000000), (1617619/6250000), (49/4000), (487/10000), (98296743/100000000), (9990237/10000000)⟩,
  ⟨(5/24), (1617619/6250000), (48296291/50000000), (2013/10000), (951/4000), (9990237/10000000), (98296743/100000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (27251/100000), (30171/100000), (12409561/12500000), (99800959/100000000)⟩,
  ⟨(17/48), (-30438071/50000000), (39667667/50000000), (6851/20000), (37257/100000), (99733743/100000000), (99332211/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (20591/50000), (43769/100000), (19990727/20000000), (99128833/100000000)⟩,
  ⟨(23/48), (-49572243/50000000), (13052619/100000000), (11837/25000), (2031/4000), (99936173/100000000), (49195811/50000000)⟩,
  ⟨(1/2), (-99999999/100000000), 0, (11837/25000), (2031/4000), (9861493/10000000), (12485183/12500000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (54337/100000), (1788/3125), (99278499/100000000), (49907929/50000000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (60727/100000), (64273/100000), (99380133/100000000), (99380133/100000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (8473/12500), (70663/100000), (49907929/50000000), (99278499/100000000)⟩,
  ⟨(3/4), 0, (-99999999/100000000), (2969/4000), (19413/25000), (12485183/12500000), (9861493/10000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (2969/4000), (19413/25000), (49195811/50000000), (99936173/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (81231/100000), (41909/50000), (99128833/100000000), (19990727/20000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (87743/100000), (18149/20000), (99332211/100000000), (99733743/100000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (94829/100000), (97749/100000), (99800959/100000000), (12409561/12500000)⟩
]

def valid (d : Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

private theorem face_mem_0 : {0,1,2}∈B16.Roles.faces 20 := by decide +kernel
private def f0 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{0,1,2},by rw [key]; exact face_mem_0⟩
private theorem face_mem_1 : {0,2,8}∈B16.Roles.faces 20 := by decide +kernel
private def f1 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{0,2,8},by rw [key]; exact face_mem_1⟩
private theorem face_mem_2 : {0,7,8}∈B16.Roles.faces 20 := by decide +kernel
private def f2 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{0,7,8},by rw [key]; exact face_mem_2⟩
private theorem face_mem_3 : {2,3,8}∈B16.Roles.faces 20 := by decide +kernel
private def f3 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{2,3,8},by rw [key]; exact face_mem_3⟩
private theorem face_mem_4 : {3,4,8}∈B16.Roles.faces 20 := by decide +kernel
private def f4 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{3,4,8},by rw [key]; exact face_mem_4⟩
private theorem face_mem_5 : {4,5,8}∈B16.Roles.faces 20 := by decide +kernel
private def f5 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{4,5,8},by rw [key]; exact face_mem_5⟩
private theorem face_mem_6 : {5,6,8}∈B16.Roles.faces 20 := by decide +kernel
private def f6 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{5,6,8},by rw [key]; exact face_mem_6⟩
private theorem face_mem_7 : {6,7,8}∈B16.Roles.faces 20 := by decide +kernel
private def f7 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈B16.Roles.faces P.row} := ⟨{6,7,8},by rw [key]; exact face_mem_7⟩

private theorem domain_of {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) : P.Profile [0] none := by
  refine ⟨?_,hm⟩
  intro i hi
  change B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [B16.Roles.ear, B16.Roles.faces]; decide +kernel)

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-348963/5000000)*P.X 0 + (-348963/5000000)*P.Y 1 + (-348963/5000000)*P.X 2 + (-348963/5000000)*P.Y 2 + (-348963/5000000)*P.X 3 + (-348963/5000000)*P.Y 3 + (-348963/5000000)*P.X 4 + (-348963/5000000)*P.Y 4 + (-348963/5000000)*P.X 5 + (-348963/5000000)*P.Y 5 + (-348963/5000000)*P.X 6 + (-348963/5000000)*P.Y 6 + (-348963/5000000)*P.X 7 + (-348963/5000000)*P.Y 7 + (-6381037/40000000)*P.arc 0 + (-6381037/40000000)*P.arc 1 + (-977163/5000000)*P.arc 2 + (-977163/5000000)*P.arc 3 + (-977163/5000000)*P.arc 4 + (-977163/5000000)*P.arc 5 + (-977163/5000000)*P.arc 6 + (-977163/5000000)*P.arc 7 + (4473147520401/200000000000000)*(place P t (node P 0)).1 + (-1852838363031/200000000000000)*(place P t (node P 0)).2 + (-1852838363031/200000000000000)*(place P t (node P 4)).1 + (4473147520401/200000000000000)*(place P t (node P 4)).2 + (-4065743565349/1000000000000000)*(place P t (node P 6)).1 + (9815573290579/1000000000000000)*(place P t (node P 6)).2 + (-11408072782819/1000000000000000)*(place P t (node P 8)).1 + (-881750171149/1000000000000000)*(place P t (node P 8)).2 + (-96091809273/50000000000000)*(place P t (node P 10)).1 + (-231986149983/50000000000000)*(place P t (node P 10)).2 + (-188011439489/125000000000000)*(place P t (C.center (P.site 8))).1 + (-4949339282159/250000000000000)*(place P t (C.center (P.site 8))).2 + (5737851/500000000000000)*(place P t (face P (f1 P key)).witness).1 + (5737851/500000000000000)*(place P t (face P (f1 P key)).witness).2 + (2613891/125000000000000)*(place P t (face P (f4 P key)).witness).1 + (-11649053/500000000000000)*(place P t (face P (f4 P key)).witness).2 + (289908293793/50000000000000)*(place P t (face P (f5 P key)).witness).1 + (120086152221/50000000000000)*(place P t (face P (f5 P key)).witness).2) ≤ (-946394464087/25000000000000) := by
  have domain := domain_of P key hm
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
  have q27 : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 0 false
  push_cast at q27
  have q41 : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at q41
  have q43 : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at q43
  have q414 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z6 := place P t (node P 6)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z21 := place P t (face P (f4 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  have rod628 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q628 := unit_projection z18 z0 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod628
  dsimp only [dot,vsub] at q628
  have rod694 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q694 := unit_projection z18 z4 ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(-92387953/100000000))≤1) rod694
  dsimp only [dot,vsub] at q694
  have rod709 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q709 := unit_projection z18 z16 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod709
  dsimp only [dot,vsub] at q709
  have rod1078 : sqDist z21 z6≤1 := by
    have ht := face_rod P t (f4 P key) 3 (by simp [f4])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q1078 := unit_projection z21 z6 ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(-92387953/100000000))≤1) rod1078
  dsimp only [dot,vsub] at q1078
  have rod1090 : sqDist z21 z8≤1 := by
    have ht := face_rod P t (f4 P key) 4 (by simp [f4])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1090 := unit_projection z21 z8 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1090
  dsimp only [dot,vsub] at q1090
  have rod1155 : sqDist z21 z16≤1 := face_rod P t (f4 P key) 8 (by simp [f4])
  have q1155 := unit_projection z21 z16 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod1155
  dsimp only [dot,vsub] at q1155
  have rod1227 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1227 := unit_projection z22 z8 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1227
  dsimp only [dot,vsub] at q1227
  have rod1240 : sqDist z22 z10≤1 := by
    have ht := face_rod P t (f5 P key) 5 (by simp [f5])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1240 := unit_projection z22 z10 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1240
  dsimp only [dot,vsub] at q1240
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (977163/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q25 (by norm_num : (0 : ℝ) ≤ (657511/10000000)))
      (mul_le_mul_of_nonneg_left q27 (by norm_num : (0 : ℝ) ≤ (8083/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (657511/10000000)))
      (mul_le_mul_of_nonneg_left q43 (by norm_num : (0 : ℝ) ≤ (8083/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q414 (by norm_num : (0 : ℝ) ≤ (348963/5000000)))
      (mul_le_mul_of_nonneg_left q628 (by norm_num : (0 : ℝ) ≤ (48417/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q694 (by norm_num : (0 : ℝ) ≤ (48417/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q709 (by norm_num : (0 : ℝ) ≤ (46321/2500000)))
      (mul_le_mul_of_nonneg_left q1078 (by norm_num : (0 : ℝ) ≤ (106243/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1090 (by norm_num : (0 : ℝ) ≤ (81523/10000000)))
      (mul_le_mul_of_nonneg_left q1155 (by norm_num : (0 : ℝ) ≤ (33479/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1227 (by norm_num : (0 : ℝ) ≤ (1119/250000)))
      (mul_le_mul_of_nonneg_left q1240 (by norm_num : (0 : ℝ) ≤ (2511/500000)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((3163774116919/250000000000000)*(place P t (node P 4)).1 + (-2427649228747/250000000000000)*(place P t (node P 4)).2 + (-1300964171719/250000000000000)*(place P t (node P 5)).1 + (4855310449147/250000000000000)*(place P t (node P 5)).2 + (306736355099/250000000000000)*(place P t (node P 6)).1 + (-1529005721731/250000000000000)*(place P t (node P 6)).2 + (-5888281921331/500000000000000)*(place P t (node P 7)).1 + (3399589680081/500000000000000)*(place P t (node P 7)).2 + (3941343441663/500000000000000)*(place P t (node P 8)).1 + (578270264611/500000000000000)*(place P t (node P 8)).2 + (-239215412093/50000000000000)*(place P t (node P 9)).1 + (-577517094203/50000000000000)*(place P t (node P 9)).2 + (-231986149983/50000000000000)*(place P t (node P 10)).1 + (-96091809273/50000000000000)*(place P t (node P 10)).2 + (-1308442195599/1000000000000000)*(place P t (node P 12)).1 + (-12438198458769/1000000000000000)*(place P t (node P 12)).2 + (5121142555959/500000000000000)*(place P t (node P 14)).1 + (-1517809279473/500000000000000)*(place P t (node P 14)).2 + (75202930729/50000000000000)*(place P t (C.center (P.site 8))).1 + (2474665528413/125000000000000)*(place P t (C.center (P.site 8))).2 + (-5798175542327/1000000000000000)*(place P t (face P (f5 P key)).witness).1 + (-2401682938337/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (40106083/1000000000000000)*(place P t (face P (f6 P key)).witness).1 + (-9666467/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (-8618999/200000000000000)*(place P t (face P (f7 P key)).witness).1 + (863227/40000000000000)*(place P t (face P (f7 P key)).witness).2) ≤ (1163541/10000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z16 := place P t (C.center (P.site 8))
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have rod1306 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1306 := unit_projection z22 z16 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod1306
  dsimp only [dot,vsub] at q1306
  have rod1330 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1330 := unit_projection z23 z10 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1330
  dsimp only [dot,vsub] at q1330
  have rod1391 : sqDist z23 z12≤1 := by
    have ht := face_rod P t (f6 P key) 6 (by simp [f6])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1391 := unit_projection z23 z12 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod1391
  dsimp only [dot,vsub] at q1391
  have rod1456 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1456 := unit_projection z23 z16 ((-38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(-92387953/100000000))≤1) rod1456
  dsimp only [dot,vsub] at q1456
  have rod1480 : sqDist z24 z12≤1 := by
    have ht := face_rod P t (f7 P key) 6 (by simp [f7])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1480 := unit_projection z24 z12 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1480
  dsimp only [dot,vsub] at q1480
  have rod1540 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1540 := unit_projection z24 z14 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod1540
  dsimp only [dot,vsub] at q1540
  have rod1541 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1541 := unit_projection z24 z14 ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) rod1541
  dsimp only [dot,vsub] at q1541
  have rod1607 : sqDist z24 z16≤1 := face_rod P t (f7 P key) 8 (by simp [f7])
  have q1607 := unit_projection z24 z16 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1607
  dsimp only [dot,vsub] at q1607
  have rod1850 : sqDist z4 z5≤1 := node_rod P t 4
  have q1850 := unit_projection z4 z5 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod1850
  dsimp only [dot,vsub] at q1850
  have rod1862 : sqDist z5 z6≤1 := node_rod P t 5
  have q1862 := unit_projection z5 z6 ((30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(39667667/50000000))≤1) rod1862
  dsimp only [dot,vsub] at q1862
  have rod1906 : sqDist z6 z7≤1 := node_rod P t 6
  have q1906 := unit_projection z6 z7 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1906
  dsimp only [dot,vsub] at q1906
  have rod1965 : sqDist z7 z8≤1 := node_rod P t 7
  have q1965 := unit_projection z7 z8 ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) rod1965
  dsimp only [dot,vsub] at q1965
  have rod1966 : sqDist z7 z8≤1 := node_rod P t 7
  have q1966 := unit_projection z7 z8 ((-38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(92387953/100000000))≤1) rod1966
  dsimp only [dot,vsub] at q1966
  have rod2008 : sqDist z8 z9≤1 := node_rod P t 8
  have q2008 := unit_projection z8 z9 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod2008
  dsimp only [dot,vsub] at q2008
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1306 (by norm_num : (0 : ℝ) ≤ (62759/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1330 (by norm_num : (0 : ℝ) ≤ (2511/500000)))
      (mul_le_mul_of_nonneg_left q1391 (by norm_num : (0 : ℝ) ≤ (1119/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1456 (by norm_num : (0 : ℝ) ≤ (62759/10000000)))
      (mul_le_mul_of_nonneg_left q1480 (by norm_num : (0 : ℝ) ≤ (92673/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1540 (by norm_num : (0 : ℝ) ≤ (431/200000)))
      (mul_le_mul_of_nonneg_left q1541 (by norm_num : (0 : ℝ) ≤ (5339/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1607 (by norm_num : (0 : ℝ) ≤ (33479/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1850 (by norm_num : (0 : ℝ) ≤ (79757/5000000)))
      (mul_le_mul_of_nonneg_left q1862 (by norm_num : (0 : ℝ) ≤ (153/12500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1906 (by norm_num : (0 : ℝ) ≤ (23483/2500000)))
      (mul_le_mul_of_nonneg_left q1965 (by norm_num : (0 : ℝ) ≤ (5339/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1966 (by norm_num : (0 : ℝ) ≤ (2319/1000000)))
      (mul_le_mul_of_nonneg_left q2008 (by norm_num : (0 : ℝ) ≤ (6251/500000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((87241/1250000)*P.X 0 + (87241/1250000)*P.Y 1 + (2181/31250)*P.X 2 + (2181/31250)*P.Y 7 + (12463/78125)*P.arc 0 + (12463/78125)*P.arc 1 + (142039/2500000)*P.arc 2 + (6543/250000)*P.arc 7 + (-11182837022859/500000000000000)*(place P t (node P 0)).1 + (2316044703779/250000000000000)*(place P t (node P 0)).2 + (-42386470657/12500000000000)*(place P t (node P 4)).1 + (-1265507713073/100000000000000)*(place P t (node P 4)).2 + (-482501721483/50000000000000)*(place P t (node P 9)).1 + (5571449888571/1000000000000000)*(place P t (node P 9)).2 + (4078584541089/1000000000000000)*(place P t (node P 10)).1 + (4078584541089/1000000000000000)*(place P t (node P 10)).2 + (-5978891995489/1000000000000000)*(place P t (node P 11)).1 + (-90214641697/6250000000000)*(place P t (node P 11)).2 + (1583252350561/1000000000000000)*(place P t (node P 12)).1 + (8912811889729/1000000000000000)*(place P t (node P 12)).2 + (6799159563273/1000000000000000)*(place P t (node P 13)).1 + (-2355312634623/200000000000000)*(place P t (node P 13)).2 + (-3271357455687/500000000000000)*(place P t (node P 14)).1 + (98409872223/500000000000000)*(place P t (node P 14)).2 + (4855310449147/250000000000000)*(place P t (node P 15)).1 + (-1300964171719/250000000000000)*(place P t (node P 15)).2 + (-10443171/200000000000000)*radiusAt P 0 + (-10443171/200000000000000)*radiusAt P 4 + (-76609/10000000)*radiusAt P 5) ≤ (2998806058083/50000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002.bounds P domain
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have rod2067 : sqDist z9 z10≤1 := node_rod P t 9
  have q2067 := unit_projection z9 z10 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod2067
  dsimp only [dot,vsub] at q2067
  have rod2111 : sqDist z10 z11≤1 := node_rod P t 10
  have q2111 := unit_projection z10 z11 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod2111
  dsimp only [dot,vsub] at q2111
  have rod2170 : sqDist z11 z12≤1 := node_rod P t 11
  have q2170 := unit_projection z11 z12 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod2170
  dsimp only [dot,vsub] at q2170
  have rod2212 : sqDist z12 z13≤1 := node_rod P t 12
  have q2212 := unit_projection z12 z13 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod2212
  dsimp only [dot,vsub] at q2212
  have rod2272 : sqDist z13 z14≤1 := node_rod P t 13
  have q2272 := unit_projection z13 z14 ((-38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(-92387953/100000000))≤1) rod2272
  dsimp only [dot,vsub] at q2272
  have rod2316 : sqDist z14 z15≤1 := node_rod P t 14
  have q2316 := unit_projection z14 z15 ((-39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(-30438071/50000000))≤1) rod2316
  dsimp only [dot,vsub] at q2316
  have rod2376 : sqDist z15 z0≤1 := node_rod P t 15
  have q2376 := unit_projection z15 z0 ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(-39667667/50000000))≤1) rod2376
  dsimp only [dot,vsub] at q2376
  have q2403 : (367569/1000000)+16*P.arc 0+7*P.X 0≤radiusAt P 0 := by
    have original := shell_plane P 0 false _ (B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 0+((7 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at original
    push_cast at original
    linarith only [original]
  have q2435 : (-260857/1000000)+9*P.arc 7+24*P.Y 7≤radiusAt P 0 := by
    have original := shell_plane P 0 true _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+((24 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at original
    push_cast at original
    linarith only [original]
  have q2457 := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (0:Fin 16)) (radiusAt_bounds P 0).1 (show (0:ℝ)≤radiusAt P 0 from (radiusAt_bounds P 0).1)
    (box_of_inUnitDisk P t _ (node_mem P 0))
    (show (((49/4000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((487/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨a0,a1⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((98296743/100000000) : ℚ) by dsimp [data]; norm_num] at q2457
  change -(((48296291/50000000) : ℚ) : ℝ)*z0.1-(((1617619/6250000) : ℚ) : ℝ)*z0.2+(((98296743/100000000) : ℚ) : ℝ)*radiusAt P 0+0*((((98296743/100000000) : ℚ) : ℝ)+((((9990237/10000000) : ℚ) : ℝ)-(((98296743/100000000) : ℚ) : ℝ))/((((487/10000) : ℚ) : ℝ)-(((49/4000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((49/4000) : ℚ) : ℝ))-(((98296743/100000000) : ℚ) : ℝ))≤32/10^8 at q2457
  push_cast at q2457
  norm_num at q2457
  have q2640 : (-260857/1000000)+9*P.arc 2+24*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2680 : (367569/1000000)+16*P.arc 1+7*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2706 := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show (0:ℝ)≤radiusAt P 4 from (radiusAt_bounds P 4).1)
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((2013/10000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((951/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((98296743/100000000) : ℚ) by dsimp [data]; norm_num] at q2706
  change -(((1617619/6250000) : ℚ) : ℝ)*z4.1-(((48296291/50000000) : ℚ) : ℝ)*z4.2+(((98296743/100000000) : ℚ) : ℝ)*radiusAt P 4+0*((((9990237/10000000) : ℚ) : ℝ)+((((98296743/100000000) : ℚ) : ℝ)-(((9990237/10000000) : ℚ) : ℝ))/((((951/4000) : ℚ) : ℝ)-(((2013/10000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((2013/10000) : ℚ) : ℝ))-(((98296743/100000000) : ℚ) : ℝ))≤32/10^8 at q2706
  push_cast at q2706
  norm_num at q2706
  have q2719 : (1122089/1000000)+4*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2067 (by norm_num : (0 : ℝ) ≤ (111429/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2111 (by norm_num : (0 : ℝ) ≤ (111429/10000000)))
      (mul_le_mul_of_nonneg_left q2170 (by norm_num : (0 : ℝ) ≤ (6251/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2212 (by norm_num : (0 : ℝ) ≤ (107883/10000000)))
      (mul_le_mul_of_nonneg_left q2272 (by norm_num : (0 : ℝ) ≤ (41391/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2316 (by norm_num : (0 : ℝ) ≤ (153/12500)))
      (mul_le_mul_of_nonneg_left q2376 (by norm_num : (0 : ℝ) ≤ (79757/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2403 (by norm_num : (0 : ℝ) ≤ (12463/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2435 (by norm_num : (0 : ℝ) ≤ (727/250000)))
      (mul_le_mul_of_nonneg_left q2457 (by norm_num : (0 : ℝ) ≤ (26203/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2640 (by norm_num : (0 : ℝ) ≤ (727/250000)))
      (mul_le_mul_of_nonneg_left q2680 (by norm_num : (0 : ℝ) ≤ (12463/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2706 (by norm_num : (0 : ℝ) ≤ (26203/2000000)))
      (mul_le_mul_of_nonneg_left q2719 (by norm_num : (0 : ℝ) ≤ (76609/10000000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((2181/31250)*P.Y 2 + (87243/1250000)*P.X 3 + (2181/31250)*P.Y 3 + (2181/31250)*P.X 4 + (173271/1250000)*P.arc 2 + (1954327/10000000)*P.arc 3 + (1675149/10000000)*P.arc 4 + (325243328997/62500000000000)*(place P t (node P 5)).1 + (-9710597157333/500000000000000)*(place P t (node P 5)).2 + (177423515859/62500000000000)*(place P t (node P 6)).1 + (-231222830943/62500000000000)*(place P t (node P 6)).2 + (36801749373/3125000000000)*(place P t (node P 7)).1 + (-424949991501/62500000000000)*(place P t (node P 7)).2 + (3525387138351/1000000000000000)*(place P t (node P 8)).1 + (-54964578609/200000000000000)*(place P t (node P 8)).2 + (14434416612861/1000000000000000)*(place P t (node P 9)).1 + (5978931105291/1000000000000000)*(place P t (node P 9)).2 + (957603563343/125000000000000)*radiusAt P 5 + (-5042081/125000000000000)*radiusAt P 6 + (2201667/62500000000000)*radiusAt P 7 + (61499/3125000000000)*radiusAt P 8 + (74848263/1000000000000000)*radiusAt P 9) ≤ (-345041411801/5000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002.bounds P domain
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  have q2720 : (920939/1000000)+9*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2735 := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (5:Fin 16)) (radiusAt_bounds P 5).1 (show (0:ℝ)≤radiusAt P 5 from (radiusAt_bounds P 5).1)
    (box_of_inUnitDisk P t _ (node_mem P 5))
    (show (((27251/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((30171/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a10,a11⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((12409561/12500000) : ℚ) by dsimp [data]; norm_num] at q2735
  change -(((-1617619/6250000) : ℚ) : ℝ)*z5.1-(((48296291/50000000) : ℚ) : ℝ)*z5.2+(((12409561/12500000) : ℚ) : ℝ)*radiusAt P 5+0*((((12409561/12500000) : ℚ) : ℝ)+((((99800959/100000000) : ℚ) : ℝ)-(((12409561/12500000) : ℚ) : ℝ))/((((30171/100000) : ℚ) : ℝ)-(((27251/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27251/100000) : ℚ) : ℝ))-(((12409561/12500000) : ℚ) : ℝ))≤32/10^8 at q2735
  push_cast at q2735
  norm_num at q2735
  have q2768 : (18837/500000)+16*P.arc 3+14*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((14 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2770 : (-815121/500000)+16*P.arc 3+40*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2806 : (-815121/500000)+16*P.arc 2+40*P.Y 2≤radiusAt P 6 := by
    have original := shell_plane P 3 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.Y 2≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2830 := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((6851/20000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((37257/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((99332211/100000000) : ℚ) by dsimp [data]; norm_num] at q2830
  change -(((-30438071/50000000) : ℚ) : ℝ)*z6.1-(((39667667/50000000) : ℚ) : ℝ)*z6.2+(((99332211/100000000) : ℚ) : ℝ)*radiusAt P 6+0*((((99733743/100000000) : ℚ) : ℝ)+((((99332211/100000000) : ℚ) : ℝ)-(((99733743/100000000) : ℚ) : ℝ))/((((37257/100000) : ℚ) : ℝ)-(((6851/20000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((6851/20000) : ℚ) : ℝ))-(((99332211/100000000) : ℚ) : ℝ))≤32/10^8 at q2830
  push_cast at q2830
  norm_num at q2830
  have q2844 : (920939/1000000)+9*P.arc 3+1≤radiusAt P 7 := by
    have h := witness_plane P 3 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at h
    push_cast at h
    linarith only [h]
  have q2858 := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (7:Fin 16)) (radiusAt_bounds P 7).1 (show (0:ℝ)≤radiusAt P 7 from (radiusAt_bounds P 7).1)
    (box_of_inUnitDisk P t _ (node_mem P 7))
    (show (((20591/50000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((43769/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a14,a15⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((99128833/100000000) : ℚ) by dsimp [data]; norm_num] at q2858
  change -(((-4330127/5000000) : ℚ) : ℝ)*z7.1-(((49999999/100000000) : ℚ) : ℝ)*z7.2+(((99128833/100000000) : ℚ) : ℝ)*radiusAt P 7+0*((((19990727/20000000) : ℚ) : ℝ)+((((99128833/100000000) : ℚ) : ℝ)-(((19990727/20000000) : ℚ) : ℝ))/((((43769/100000) : ℚ) : ℝ)-(((20591/50000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((20591/50000) : ℚ) : ℝ))-(((99128833/100000000) : ℚ) : ℝ))≤32/10^8 at q2858
  push_cast at q2858
  norm_num at q2858
  have q2893 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2929 : (-815121/500000)+16*P.arc 3+40*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2952 := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((11837/25000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((2031/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((49195811/50000000) : ℚ) by dsimp [data]; norm_num] at q2952
  change -(((-49572243/50000000) : ℚ) : ℝ)*z8.1-(((13052619/100000000) : ℚ) : ℝ)*z8.2+(((49195811/50000000) : ℚ) : ℝ)*radiusAt P 8+0*((((99936173/100000000) : ℚ) : ℝ)+((((49195811/50000000) : ℚ) : ℝ)-(((99936173/100000000) : ℚ) : ℝ))/((((2031/4000) : ℚ) : ℝ)-(((11837/25000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((11837/25000) : ℚ) : ℝ))-(((49195811/50000000) : ℚ) : ℝ))≤32/10^8 at q2952
  push_cast at q2952
  norm_num at q2952
  have q2953 := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((11837/25000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((2031/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((9861493/10000000) : ℚ) by dsimp [data]; norm_num] at q2953
  change -(((-99999999/100000000) : ℚ) : ℝ)*z8.1-((0 : ℚ) : ℝ)*z8.2+(((9861493/10000000) : ℚ) : ℝ)*radiusAt P 8+0*((((9861493/10000000) : ℚ) : ℝ)+((((12485183/12500000) : ℚ) : ℝ)-(((9861493/10000000) : ℚ) : ℝ))/((((2031/4000) : ℚ) : ℝ)-(((11837/25000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((11837/25000) : ℚ) : ℝ))-(((9861493/10000000) : ℚ) : ℝ))≤32/10^8 at q2953
  push_cast at q2953
  norm_num at q2953
  have q2966 : (920939/1000000)+9*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q2981 := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show (0:ℝ)≤radiusAt P 9 from (radiusAt_bounds P 9).1)
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((54337/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((1788/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((99278499/100000000) : ℚ) by dsimp [data]; norm_num] at q2981
  change -(((-92387953/100000000) : ℚ) : ℝ)*z9.1-(((-38268343/100000000) : ℚ) : ℝ)*z9.2+(((99278499/100000000) : ℚ) : ℝ)*radiusAt P 9+0*((((99278499/100000000) : ℚ) : ℝ)+((((49907929/50000000) : ℚ) : ℝ)-(((99278499/100000000) : ℚ) : ℝ))/((((1788/3125) : ℚ) : ℝ)-(((54337/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54337/100000) : ℚ) : ℝ))-(((99278499/100000000) : ℚ) : ℝ))≤32/10^8 at q2981
  push_cast at q2981
  norm_num at q2981
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2720 (by norm_num : (0 : ℝ) ≤ (123/10000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2735 (by norm_num : (0 : ℝ) ≤ (201063/10000000)))
      (mul_le_mul_of_nonneg_left q2768 (by norm_num : (0 : ℝ) ≤ (2197/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2770 (by norm_num : (0 : ℝ) ≤ (11297/10000000)))
      (mul_le_mul_of_nonneg_left q2806 (by norm_num : (0 : ℝ) ≤ (2181/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2830 (by norm_num : (0 : ℝ) ≤ (5829/1250000)))
      (mul_le_mul_of_nonneg_left q2844 (by norm_num : (0 : ℝ) ≤ (134799/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2858 (by norm_num : (0 : ℝ) ≤ (8499/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2893 (by norm_num : (0 : ℝ) ≤ (2181/1250000)))
      (mul_le_mul_of_nonneg_left q2929 (by norm_num : (0 : ℝ) ≤ (2181/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2952 (by norm_num : (0 : ℝ) ≤ (4211/2000000)))
      (mul_le_mul_of_nonneg_left q2953 (by norm_num : (0 : ℝ) ≤ (14379/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2966 (by norm_num : (0 : ℝ) ≤ (155109/10000000)))
      (mul_le_mul_of_nonneg_left q2981 (by norm_num : (0 : ℝ) ≤ (156237/10000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((2181/31250)*P.Y 4 + (2181/31250)*P.X 5 + (2181/31250)*P.Y 5 + (2181/31250)*P.X 6 + (87243/1250000)*P.Y 6 + (2181/31250)*P.X 7 + (2181/78125)*P.arc 4 + (1954317/10000000)*P.arc 5 + (1954327/10000000)*P.arc 6 + (2181/78125)*P.arc 7 + (620733686823/250000000000000)*(place P t (node P 10)).1 + (620733686823/250000000000000)*(place P t (node P 10)).2 + (5978931105291/1000000000000000)*(place P t (node P 11)).1 + (14434416612861/1000000000000000)*(place P t (node P 11)).2 + (-54964578609/200000000000000)*(place P t (node P 12)).1 + (3525387138351/1000000000000000)*(place P t (node P 12)).2 + (-424949991501/62500000000000)*(place P t (node P 13)).1 + (36801749373/3125000000000)*(place P t (node P 13)).2 + (16995081/500000000000000)*radiusAt P 10 + (74848263/1000000000000000)*radiusAt P 11 + (61499/3125000000000)*radiusAt P 12 + (2201667/62500000000000)*radiusAt P 13 + (-46321/10000000)*radiusAt P 14) ≤ (-4961480872449/125000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002.bounds P domain
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  have q3016 : (-815121/500000)+16*P.arc 5+40*P.X 5≤radiusAt P 10 := by
    have original := shell_plane P 5 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.X 5≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3052 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3076 := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((60727/100000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((64273/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((99380133/100000000) : ℚ) by dsimp [data]; norm_num] at q3076
  change -(((-35355339/50000000) : ℚ) : ℝ)*z10.1-(((-35355339/50000000) : ℚ) : ℝ)*z10.2+(((99380133/100000000) : ℚ) : ℝ)*radiusAt P 10+0*((((99380133/100000000) : ℚ) : ℝ)+((((99380133/100000000) : ℚ) : ℝ)-(((99380133/100000000) : ℚ) : ℝ))/((((64273/100000) : ℚ) : ℝ)-(((60727/100000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((60727/100000) : ℚ) : ℝ))-(((99380133/100000000) : ℚ) : ℝ))≤32/10^8 at q3076
  push_cast at q3076
  norm_num at q3076
  have q3090 : (920939/1000000)+9*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3105 := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show (0:ℝ)≤radiusAt P 11 from (radiusAt_bounds P 11).1)
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99278499/100000000) : ℚ) by dsimp [data]; norm_num] at q3105
  change -(((-38268343/100000000) : ℚ) : ℝ)*z11.1-(((-92387953/100000000) : ℚ) : ℝ)*z11.2+(((99278499/100000000) : ℚ) : ℝ)*radiusAt P 11+0*((((49907929/50000000) : ℚ) : ℝ)+((((99278499/100000000) : ℚ) : ℝ)-(((49907929/50000000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((99278499/100000000) : ℚ) : ℝ))≤32/10^8 at q3105
  push_cast at q3105
  norm_num at q3105
  have q3140 : (-815121/500000)+16*P.arc 6+40*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3176 : (-815121/500000)+16*P.arc 5+40*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3199 := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((2969/4000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((19413/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((9861493/10000000) : ℚ) by dsimp [data]; norm_num] at q3199
  change -((0 : ℚ) : ℝ)*z12.1-(((-99999999/100000000) : ℚ) : ℝ)*z12.2+(((9861493/10000000) : ℚ) : ℝ)*radiusAt P 12+0*((((12485183/12500000) : ℚ) : ℝ)+((((9861493/10000000) : ℚ) : ℝ)-(((12485183/12500000) : ℚ) : ℝ))/((((19413/25000) : ℚ) : ℝ)-(((2969/4000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((2969/4000) : ℚ) : ℝ))-(((9861493/10000000) : ℚ) : ℝ))≤32/10^8 at q3199
  push_cast at q3199
  norm_num at q3199
  have q3200 := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((2969/4000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((19413/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((49195811/50000000) : ℚ) by dsimp [data]; norm_num] at q3200
  change -(((13052619/100000000) : ℚ) : ℝ)*z12.1-(((-49572243/50000000) : ℚ) : ℝ)*z12.2+(((49195811/50000000) : ℚ) : ℝ)*radiusAt P 12+0*((((49195811/50000000) : ℚ) : ℝ)+((((99936173/100000000) : ℚ) : ℝ)-(((49195811/50000000) : ℚ) : ℝ))/((((19413/25000) : ℚ) : ℝ)-(((2969/4000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((2969/4000) : ℚ) : ℝ))-(((49195811/50000000) : ℚ) : ℝ))≤32/10^8 at q3200
  push_cast at q3200
  norm_num at q3200
  have q3213 : (920939/1000000)+9*P.arc 6+1≤radiusAt P 13 := by
    have h := witness_plane P 6 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at h
    push_cast at h
    linarith only [h]
  have q3231 := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show (0:ℝ)≤radiusAt P 13 from (radiusAt_bounds P 13).1)
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((81231/100000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41909/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((99128833/100000000) : ℚ) by dsimp [data]; norm_num] at q3231
  change -(((49999999/100000000) : ℚ) : ℝ)*z13.1-(((-4330127/5000000) : ℚ) : ℝ)*z13.2+(((99128833/100000000) : ℚ) : ℝ)*radiusAt P 13+0*((((99128833/100000000) : ℚ) : ℝ)+((((19990727/20000000) : ℚ) : ℝ)-(((99128833/100000000) : ℚ) : ℝ))/((((41909/50000) : ℚ) : ℝ)-(((81231/100000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((81231/100000) : ℚ) : ℝ))-(((99128833/100000000) : ℚ) : ℝ))≤32/10^8 at q3231
  push_cast at q3231
  norm_num at q3231
  have q3262 : (-815121/500000)+16*P.arc 7+40*P.X 7≤radiusAt P 14 := by
    have original := shell_plane P 7 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 7+((40 : ℚ) : ℝ)*P.X 7≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3296 : (18837/500000)+16*P.arc 6+14*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((14 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3298 : (-815121/500000)+16*P.arc 6+40*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3016 (by norm_num : (0 : ℝ) ≤ (2181/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3052 (by norm_num : (0 : ℝ) ≤ (2181/1250000)))
      (mul_le_mul_of_nonneg_left q3076 (by norm_num : (0 : ℝ) ≤ (17557/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3090 (by norm_num : (0 : ℝ) ≤ (155109/10000000)))
      (mul_le_mul_of_nonneg_left q3105 (by norm_num : (0 : ℝ) ≤ (156237/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3140 (by norm_num : (0 : ℝ) ≤ (2181/1250000)))
      (mul_le_mul_of_nonneg_left q3176 (by norm_num : (0 : ℝ) ≤ (2181/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3199 (by norm_num : (0 : ℝ) ≤ (14379/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3200 (by norm_num : (0 : ℝ) ≤ (4211/2000000)))
      (mul_le_mul_of_nonneg_left q3213 (by norm_num : (0 : ℝ) ≤ (134799/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3231 (by norm_num : (0 : ℝ) ≤ (8499/625000)))
      (mul_le_mul_of_nonneg_left q3262 (by norm_num : (0 : ℝ) ≤ (2181/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3296 (by norm_num : (0 : ℝ) ≤ (2197/1250000)))
      (mul_le_mul_of_nonneg_left q3298 (by norm_num : (0 : ℝ) ≤ (11297/10000000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-1/5000000)*P.X 0 + (-1/5000000)*P.Y 1 + (3/5000000)*P.X 2 + (3/5000000)*P.Y 2 + (-9/5000000)*P.X 3 + (3/5000000)*P.Y 3 + (3/5000000)*P.X 4 + (3/5000000)*P.Y 4 + (3/5000000)*P.X 5 + (3/5000000)*P.Y 5 + (353359/2500000)*P.arc 7 + (-231222830943/62500000000000)*(place P t (node P 14)).1 + (177423515859/62500000000000)*(place P t (node P 14)).2 + (-9710597157333/500000000000000)*(place P t (node P 15)).1 + (325243328997/62500000000000)*(place P t (node P 15)).2 + (579007457919/125000000000000)*radiusAt P 14 + (-8936657/125000000000000)*radiusAt P 15) ≤ (-5982618009079/150000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block002.bounds P domain
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have q3329 := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (gauge (14:Fin 16)) (radiusAt_bounds P 14).1 (show (0:ℝ)≤radiusAt P 14 from (radiusAt_bounds P 14).1)
    (box_of_inUnitDisk P t _ (node_mem P 14))
    (show (((87743/100000) : ℚ) : ℝ)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(((18149/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a28,a29⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((99332211/100000000) : ℚ) by dsimp [data]; norm_num] at q3329
  change -(((39667667/50000000) : ℚ) : ℝ)*z14.1-(((-30438071/50000000) : ℚ) : ℝ)*z14.2+(((99332211/100000000) : ℚ) : ℝ)*radiusAt P 14+0*((((99332211/100000000) : ℚ) : ℝ)+((((99733743/100000000) : ℚ) : ℝ)-(((99332211/100000000) : ℚ) : ℝ))/((((18149/20000) : ℚ) : ℝ)-(((87743/100000) : ℚ) : ℝ))*(theta P Finset.univ 14-(((87743/100000) : ℚ) : ℝ))-(((99332211/100000000) : ℚ) : ℝ))≤32/10^8 at q3329
  push_cast at q3329
  norm_num at q3329
  have q3335 : (1122089/1000000)+4*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3336 : (920939/1000000)+9*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3361 := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show (0:ℝ)≤radiusAt P 15 from (radiusAt_bounds P 15).1)
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((12409561/12500000) : ℚ) by dsimp [data]; norm_num] at q3361
  change -(((48296291/50000000) : ℚ) : ℝ)*z15.1-(((-1617619/6250000) : ℚ) : ℝ)*z15.2+(((12409561/12500000) : ℚ) : ℝ)*radiusAt P 15+0*((((99800959/100000000) : ℚ) : ℝ)+((((12409561/12500000) : ℚ) : ℝ)-(((99800959/100000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((12409561/12500000) : ℚ) : ℝ))≤32/10^8 at q3361
  push_cast at q3361
  norm_num at q3361
  have neg0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]
  have neg3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have pos4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have pos5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have neg6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have pos7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have pos9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have pos10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have pos11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3329 (by norm_num : (0 : ℝ) ≤ (5829/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3335 (by norm_num : (0 : ℝ) ≤ (76609/10000000)))
      (mul_le_mul_of_nonneg_left q3336 (by norm_num : (0 : ℝ) ≤ (123/10000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3361 (by norm_num : (0 : ℝ) ≤ (201063/10000000)))
      (mul_le_mul_of_nonneg_left neg0 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg3 (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left pos4 (by norm_num : (0 : ℝ) ≤ (3/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos5 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg6 (by norm_num : (0 : ℝ) ≤ (9/5000000)))
      (mul_le_mul_of_nonneg_left pos7 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left pos9 (by norm_num : (0 : ℝ) ≤ (3/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos10 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left pos11 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((3/5000000)*P.X 6 + (-9/5000000)*P.Y 6 + (3/5000000)*P.X 7 + (3/5000000)*P.Y 7 + (-19/40000000)*P.arc 0 + (-19/40000000)*P.arc 1 + (1/5000000)*P.arc 2 + (-1/10000000)*P.arc 3 + (9/10000000)*P.arc 4 + (9/10000000)*P.arc 5 + (-1/10000000)*P.arc 6 + (1/5000000)*P.arc 7 + (-63556287/1000000000000000)*(place P t (node P 0)).1 + (13000039/1000000000000000)*(place P t (node P 0)).2) ≤ (17037807/20000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  have pos12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have neg13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have pos14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have pos15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have neg16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]
  have neg17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have pos18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have neg19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]
  have pos20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have pos21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have neg22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have pos23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have neg24 : -z0.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).1).1]
  have pos25 : z0.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).2).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos12 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg13 (by norm_num : (0 : ℝ) ≤ (9/5000000)))
      (mul_le_mul_of_nonneg_left pos14 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos15 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left neg16 (by norm_num : (0 : ℝ) ≤ (19/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg17 (by norm_num : (0 : ℝ) ≤ (19/40000000)))
      (mul_le_mul_of_nonneg_left pos18 (by norm_num : (0 : ℝ) ≤ (1/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg19 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos20 (by norm_num : (0 : ℝ) ≤ (9/10000000)))
      (mul_le_mul_of_nonneg_left pos21 (by norm_num : (0 : ℝ) ≤ (9/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg22 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left pos23 (by norm_num : (0 : ℝ) ≤ (1/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg24 (by norm_num : (0 : ℝ) ≤ (63556287/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos25 (by norm_num : (0 : ℝ) ≤ (13000039/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((13000039/1000000000000000)*(place P t (node P 4)).1 + (-63556287/1000000000000000)*(place P t (node P 4)).2 + (-9144269/250000000000000)*(place P t (node P 5)).1 + (-23740961/500000000000000)*(place P t (node P 5)).2 + (21891209/1000000000000000)*(place P t (node P 6)).1 + (14891433/1000000000000000)*(place P t (node P 6)).2 + (2021651/500000000000000)*(place P t (node P 7)).1 + (10251927/500000000000000)*(place P t (node P 7)).2 + (-619429/500000000000000)*(place P t (node P 8)).1 + (8133743/250000000000000)*(place P t (node P 8)).2 + (-73941341/1000000000000000)*(place P t (node P 9)).1 + (-19554901/500000000000000)*(place P t (node P 9)).2 + (39896739/1000000000000000)*(place P t (node P 10)).1 + (39896739/1000000000000000)*(place P t (node P 10)).2) ≤ (448563573/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  have pos32 : z4.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).1).2]
  have neg33 : -z4.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).2).1]
  have neg34 : -z5.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).1).1]
  have neg35 : -z5.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).2).1]
  have pos36 : z6.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).1).2]
  have pos37 : z6.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).2).2]
  have pos38 : z7.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).1).2]
  have pos39 : z7.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).2).2]
  have neg40 : -z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).1]
  have pos41 : z8.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).2).2]
  have neg42 : -z9.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).1).1]
  have neg43 : -z9.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).2).1]
  have pos44 : z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).2]
  have pos45 : z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos32 (by norm_num : (0 : ℝ) ≤ (13000039/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg33 (by norm_num : (0 : ℝ) ≤ (63556287/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg34 (by norm_num : (0 : ℝ) ≤ (9144269/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg35 (by norm_num : (0 : ℝ) ≤ (23740961/500000000000000)))
      (mul_le_mul_of_nonneg_left pos36 (by norm_num : (0 : ℝ) ≤ (21891209/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos37 (by norm_num : (0 : ℝ) ≤ (14891433/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos38 (by norm_num : (0 : ℝ) ≤ (2021651/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos39 (by norm_num : (0 : ℝ) ≤ (10251927/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg40 (by norm_num : (0 : ℝ) ≤ (619429/500000000000000)))
      (mul_le_mul_of_nonneg_left pos41 (by norm_num : (0 : ℝ) ≤ (8133743/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg42 (by norm_num : (0 : ℝ) ≤ (73941341/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg43 (by norm_num : (0 : ℝ) ≤ (19554901/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos44 (by norm_num : (0 : ℝ) ≤ (39896739/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos45 (by norm_num : (0 : ℝ) ≤ (39896739/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-19554901/500000000000000)*(place P t (node P 11)).1 + (-73941341/1000000000000000)*(place P t (node P 11)).2 + (12738083/1000000000000000)*(place P t (node P 12)).1 + (-569311/1000000000000000)*(place P t (node P 12)).2 + (40300743/1000000000000000)*(place P t (node P 13)).1 + (674751/200000000000000)*(place P t (node P 13)).2 + (-306591/62500000000000)*(place P t (node P 14)).1 + (5640189/250000000000000)*(place P t (node P 14)).2 + (-23740961/500000000000000)*(place P t (node P 15)).1 + (-9144269/250000000000000)*(place P t (node P 15)).2 + (8225333/250000000000000)*(place P t (C.center (P.site 8))).1 + (8225333/250000000000000)*(place P t (C.center (P.site 8))).2 + (-5737851/500000000000000)*(place P t (face P (f1 P key)).witness).1 + (-5737851/500000000000000)*(place P t (face P (f1 P key)).witness).2) ≤ (370312313/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  have neg46 : -z11.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).1).1]
  have neg47 : -z11.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).2).1]
  have pos48 : z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).2]
  have neg49 : -z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).1]
  have pos50 : z13.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).1).2]
  have pos51 : z13.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).2).2]
  have neg52 : -z14.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).1).1]
  have pos53 : z14.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).2).2]
  have neg54 : -z15.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).1).1]
  have neg55 : -z15.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).2).1]
  have pos56 : z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).2]
  have pos57 : z16.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).2).2]
  have neg60 : -z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).1]
  have neg61 : -z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg46 (by norm_num : (0 : ℝ) ≤ (19554901/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg47 (by norm_num : (0 : ℝ) ≤ (73941341/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos48 (by norm_num : (0 : ℝ) ≤ (12738083/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg49 (by norm_num : (0 : ℝ) ≤ (569311/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos50 (by norm_num : (0 : ℝ) ≤ (40300743/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos51 (by norm_num : (0 : ℝ) ≤ (674751/200000000000000)))
      (mul_le_mul_of_nonneg_left neg52 (by norm_num : (0 : ℝ) ≤ (306591/62500000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos53 (by norm_num : (0 : ℝ) ≤ (5640189/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg54 (by norm_num : (0 : ℝ) ≤ (23740961/500000000000000)))
      (mul_le_mul_of_nonneg_left neg55 (by norm_num : (0 : ℝ) ≤ (9144269/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos56 (by norm_num : (0 : ℝ) ≤ (8225333/250000000000000)))
      (mul_le_mul_of_nonneg_left pos57 (by norm_num : (0 : ℝ) ≤ (8225333/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg60 (by norm_num : (0 : ℝ) ≤ (5737851/500000000000000)))
      (mul_le_mul_of_nonneg_left neg61 (by norm_num : (0 : ℝ) ≤ (5737851/500000000000000)))))))
  linarith only [chunk_sum]

private theorem part9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-2613891/125000000000000)*(place P t (face P (f4 P key)).witness).1 + (11649053/500000000000000)*(place P t (face P (f4 P key)).witness).2 + (9666467/1000000000000000)*(place P t (face P (f5 P key)).witness).1 + (-40106083/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (-40106083/1000000000000000)*(place P t (face P (f6 P key)).witness).1 + (9666467/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (8618999/200000000000000)*(place P t (face P (f7 P key)).witness).1 + (-863227/40000000000000)*(place P t (face P (f7 P key)).witness).2 + (10443171/200000000000000)*radiusAt P 0 + (10443171/200000000000000)*radiusAt P 4 + (8936657/125000000000000)*radiusAt P 5 + (5042081/125000000000000)*radiusAt P 6 + (-2201667/62500000000000)*radiusAt P 7 + (-61499/3125000000000)*radiusAt P 8) ≤ (212345809/100000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z21 := place P t (face P (f4 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have neg66 : -z21.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).1).1]
  have pos67 : z21.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).2).2]
  have pos68 : z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).2]
  have neg69 : -z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).1]
  have neg70 : -z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).1]
  have pos71 : z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).2]
  have pos72 : z24.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).1).2]
  have neg73 : -z24.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).2).1]
  have pos74 : radiusAt P 0≤5 := by linarith only [(radiusAt_bounds P 0).2]
  have pos78 : radiusAt P 4≤5 := by linarith only [(radiusAt_bounds P 4).2]
  have pos79 : radiusAt P 5≤5 := by linarith only [(radiusAt_bounds P 5).2]
  have pos80 : radiusAt P 6≤5 := by linarith only [(radiusAt_bounds P 6).2]
  have neg81 : -radiusAt P 7≤0 := by linarith only [(radiusAt_bounds P 7).1]
  have neg82 : -radiusAt P 8≤0 := by linarith only [(radiusAt_bounds P 8).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg66 (by norm_num : (0 : ℝ) ≤ (2613891/125000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos67 (by norm_num : (0 : ℝ) ≤ (11649053/500000000000000)))
      (mul_le_mul_of_nonneg_left pos68 (by norm_num : (0 : ℝ) ≤ (9666467/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg69 (by norm_num : (0 : ℝ) ≤ (40106083/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg70 (by norm_num : (0 : ℝ) ≤ (40106083/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos71 (by norm_num : (0 : ℝ) ≤ (9666467/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos72 (by norm_num : (0 : ℝ) ≤ (8618999/200000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg73 (by norm_num : (0 : ℝ) ≤ (863227/40000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos74 (by norm_num : (0 : ℝ) ≤ (10443171/200000000000000)))
      (mul_le_mul_of_nonneg_left pos78 (by norm_num : (0 : ℝ) ≤ (10443171/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos79 (by norm_num : (0 : ℝ) ≤ (8936657/125000000000000)))
      (mul_le_mul_of_nonneg_left pos80 (by norm_num : (0 : ℝ) ≤ (5042081/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg81 (by norm_num : (0 : ℝ) ≤ (2201667/62500000000000)))
      (mul_le_mul_of_nonneg_left neg82 (by norm_num : (0 : ℝ) ≤ (61499/3125000000000)))))))
  linarith only [chunk_sum]

private theorem part10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-74848263/1000000000000000)*radiusAt P 9 + (-16995081/500000000000000)*radiusAt P 10 + (-74848263/1000000000000000)*radiusAt P 11 + (-61499/3125000000000)*radiusAt P 12 + (-2201667/62500000000000)*radiusAt P 13 + (5042081/125000000000000)*radiusAt P 14 + (8936657/125000000000000)*radiusAt P 15) ≤ (6989369/12500000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg83 : -radiusAt P 9≤0 := by linarith only [(radiusAt_bounds P 9).1]
  have neg84 : -radiusAt P 10≤0 := by linarith only [(radiusAt_bounds P 10).1]
  have neg85 : -radiusAt P 11≤0 := by linarith only [(radiusAt_bounds P 11).1]
  have neg86 : -radiusAt P 12≤0 := by linarith only [(radiusAt_bounds P 12).1]
  have neg87 : -radiusAt P 13≤0 := by linarith only [(radiusAt_bounds P 13).1]
  have pos88 : radiusAt P 14≤5 := by linarith only [(radiusAt_bounds P 14).2]
  have pos89 : radiusAt P 15≤5 := by linarith only [(radiusAt_bounds P 15).2]
  have chunk_sum := (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg83 (by norm_num : (0 : ℝ) ≤ (74848263/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg84 (by norm_num : (0 : ℝ) ≤ (16995081/500000000000000)))
      (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (74848263/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg86 (by norm_num : (0 : ℝ) ≤ (61499/3125000000000)))
      (mul_le_mul_of_nonneg_left neg87 (by norm_num : (0 : ℝ) ≤ (2201667/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos88 (by norm_num : (0 : ℝ) ≤ (5042081/125000000000000)))
      (mul_le_mul_of_nonneg_left pos89 (by norm_num : (0 : ℝ) ≤ (8936657/125000000000000))))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats=∅) : False := by
  obtain ⟨t,gauge⟩ := common_gauge P Finset.univ
  have h_part0 := part0 P key hm t gauge
  have h_part1 := part1 P key hm t gauge
  have h_part2 := part2 P key hm t gauge
  have h_part3 := part3 P key hm t gauge
  have h_part4 := part4 P key hm t gauge
  have h_part5 := part5 P key hm t gauge
  have h_part6 := part6 P key hm t gauge
  have h_part7 := part7 P key hm t gauge
  have h_part8 := part8 P key hm t gauge
  have h_part9 := part9 P key hm t gauge
  have h_part10 := part10 P key hm t gauge
  have total := (add_le_add (add_le_add (add_le_add h_part0
      h_part1)
      (add_le_add h_part2
      (add_le_add h_part3
      h_part4)))
      (add_le_add (add_le_add h_part5
      (add_le_add h_part6
      h_part7))
      (add_le_add h_part8
      (add_le_add h_part9
      h_part10))))
  linarith only [total]

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block006
