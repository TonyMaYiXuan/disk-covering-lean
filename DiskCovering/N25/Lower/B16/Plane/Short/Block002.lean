module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B16.Plane.Short.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B16.Plane.Short.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Short.Block002
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-6541319823379/7500000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨0, (99999999/100000000), 0, (-2523/100000), (2523/100000), (24686531/25000000), (24686531/25000000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (10033/50000), (25299/100000), (12300027/12500000), (98881789/100000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (13641/50000), (6347/20000), (12412461/12500000), (49350379/50000000)⟩,
  ⟨(3/8), (-35355339/50000000), (35355339/50000000), (33791/100000), (19561/50000), (97296807/100000000), (99481133/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (4099/10000), (2273/5000), (9850011/10000000), (155349/156250)⟩,
  ⟨(1/2), (-99999999/100000000), 0, (47263/100000), (52737/100000), (98524943/100000000), (98524943/100000000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (2727/5000), (5901/10000), (155349/156250), (9850011/10000000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (30439/50000), (66209/100000), (99481133/100000000), (97296807/100000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (13653/20000), (36359/50000), (49350379/50000000), (12412461/12500000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (74701/100000), (39967/50000), (98881789/100000000), (12300027/12500000)⟩
]

def valid (d : Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

private theorem face_mem_0 : {0,1,2}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f0 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,1,2},by rw [key]; exact face_mem_0⟩
private theorem face_mem_1 : {0,2,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f1 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,2,8},by rw [key]; exact face_mem_1⟩
private theorem face_mem_2 : {0,6,7}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f2 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,6,7},by rw [key]; exact face_mem_2⟩
private theorem face_mem_3 : {0,6,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f3 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,6,8},by rw [key]; exact face_mem_3⟩
private theorem face_mem_4 : {2,3,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f4 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{2,3,8},by rw [key]; exact face_mem_4⟩
private theorem face_mem_5 : {3,4,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f5 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{3,4,8},by rw [key]; exact face_mem_5⟩
private theorem face_mem_6 : {4,5,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f6 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{4,5,8},by rw [key]; exact face_mem_6⟩
private theorem face_mem_7 : {5,6,8}∈DiskCovering.N25.Lower.B16.Roles.faces 17 := by decide +kernel
private def f7 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{5,6,8},by rw [key]; exact face_mem_7⟩

private theorem domain_of {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) : P.Profile [0, 6] none := by
  refine ⟨?_,hm⟩
  intro i hi
  change DiskCovering.N25.Lower.B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-777171/10000000)*P.X 0 + (-1/10000000)*P.Y 0 + (-777171/10000000)*P.Y 1 + (-777171/10000000)*P.X 2 + (-777171/10000000)*P.X 3 + (-777171/10000000)*P.Y 3 + (-777171/10000000)*P.X 4 + (-777171/10000000)*P.Y 4 + (-777171/10000000)*P.Y 5 + (-777171/10000000)*P.X 6 + (-1/10000000)*P.X 7 + (-777171/10000000)*P.Y 7 + (-99921969/1000000000)*P.arc 0 + (-37594457/400000000)*P.arc 1 + (-102923609/1000000000)*P.arc 2 + (-596221/5000000)*P.arc 3 + (-596221/5000000)*P.arc 4 + (-102923609/1000000000)*P.arc 5 + (-37594457/400000000)*P.arc 6 + (-99921969/1000000000)*P.arc 7 + (2810855516517/250000000000000)*(place P t (node P 0)).1 + (-2810855516517/250000000000000)*(place P t (node P 0)).2 + (-6680160155953/1000000000000000)*(place P t (node P 4)).1 + (7903341357737/500000000000000)*(place P t (node P 4)).2 + (-1140810723513/250000000000000)*(place P t (C.center (P.site 8))).1 + (-1140810723513/250000000000000)*(place P t (C.center (P.site 8))).2 + (-19016063/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (-8877677/500000000000000)*(place P t (face P (f1 P key)).witness).2) ≤ (-2279671427867/50000000000000) := by
  have domain := domain_of P key hm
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
  have q39 : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at q39
  have q85 : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at q85
  have q165 : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at q165
  have q215 : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at q215
  have q229 : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at q229
  have q231 : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at q231
  have q570 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  have rod781 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q781 := unit_projection z18 z0 ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) rod781
  dsimp only [dot,vsub] at q781
  have rod850 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q850 := unit_projection z18 z4 ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(-92387953/100000000))≤1) rod850
  dsimp only [dot,vsub] at q850
  have rod851 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q851 := unit_projection z18 z4 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod851
  dsimp only [dot,vsub] at q851
  have rod865 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q865 := unit_projection z18 z16 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod865
  dsimp only [dot,vsub] at q865
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (596221/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q21 (by norm_num : (0 : ℝ) ≤ (129039/2500000)))
      (mul_le_mul_of_nonneg_left q23 (by norm_num : (0 : ℝ) ≤ (130507/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q39 (by norm_num : (0 : ℝ) ≤ (777171/10000000)))
      (mul_le_mul_of_nonneg_left q85 (by norm_num : (0 : ℝ) ≤ (777171/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q165 (by norm_num : (0 : ℝ) ≤ (777171/10000000)))
      (mul_le_mul_of_nonneg_left q215 (by norm_num : (0 : ℝ) ≤ (777171/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q229 (by norm_num : (0 : ℝ) ≤ (129039/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q231 (by norm_num : (0 : ℝ) ≤ (130507/5000000)))
      (mul_le_mul_of_nonneg_left q570 (by norm_num : (0 : ℝ) ≤ (777171/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q781 (by norm_num : (0 : ℝ) ≤ (79503/5000000)))
      (mul_le_mul_of_nonneg_left q850 (by norm_num : (0 : ℝ) ≤ (81139/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q851 (by norm_num : (0 : ℝ) ≤ (9401/10000000)))
      (mul_le_mul_of_nonneg_left q865 (by norm_num : (0 : ℝ) ≤ (32267/5000000)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((2810855516517/250000000000000)*(place P t (node P 0)).1 + (2810855516517/250000000000000)*(place P t (node P 0)).2 + (39786670001/5000000000000)*(place P t (node P 4)).1 + (-30529385213/5000000000000)*(place P t (node P 4)).2 + (-1594429920147/500000000000000)*(place P t (node P 5)).1 + (1190090378801/100000000000000)*(place P t (node P 5)).2 + (-705995581817/500000000000000)*(place P t (node P 6)).1 + (705999980279/500000000000000)*(place P t (node P 6)).2 + (-57239948813/12500000000000)*(place P t (node P 7)).1 + (-660949986781/250000000000000)*(place P t (node P 7)).2 + (-167025988771/25000000000000)*(place P t (node P 8)).1 + (-38209778399/31250000000000)*(place P t (node P 10)).1 + (-1140806689711/250000000000000)*(place P t (node P 10)).2 + (-6680160155953/1000000000000000)*(place P t (node P 12)).1 + (-7903341357737/500000000000000)*(place P t (node P 12)).2 + (1140819795327/250000000000000)*(place P t (C.center (P.site 8))).1 + (1140810723513/250000000000000)*(place P t (C.center (P.site 8))).2 + (-19016063/1000000000000000)*(place P t (face P (f3 P key)).witness).1 + (8877677/500000000000000)*(place P t (face P (f3 P key)).witness).2 + (-7088373/250000000000000)*(place P t (face P (f5 P key)).witness).1 + (23149891/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (-7088373/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (-23149891/1000000000000000)*(place P t (face P (f6 P key)).witness).2) ≤ (45029/500000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z16 := place P t (C.center (P.site 8))
  let z20 := place P t (face P (f3 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  have rod1081 : sqDist z20 z0≤1 := by
    have ht := face_rod P t (f3 P key) 0 (by simp [f3])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q1081 := unit_projection z20 z0 ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) rod1081
  dsimp only [dot,vsub] at q1081
  have rod1107 : sqDist z20 z12≤1 := by
    have ht := face_rod P t (f3 P key) 6 (by simp [f3])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1107 := unit_projection z20 z12 ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) rod1107
  dsimp only [dot,vsub] at q1107
  have rod1108 : sqDist z20 z12≤1 := by
    have ht := face_rod P t (f3 P key) 6 (by simp [f3])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1108 := unit_projection z20 z12 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1108
  dsimp only [dot,vsub] at q1108
  have rod1189 : sqDist z20 z16≤1 := face_rod P t (f3 P key) 8 (by simp [f3])
  have q1189 := unit_projection z20 z16 ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) rod1189
  dsimp only [dot,vsub] at q1189
  have rod1377 : sqDist z22 z6≤1 := by
    have ht := face_rod P t (f5 P key) 3 (by simp [f5])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q1377 := unit_projection z22 z6 ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) rod1377
  dsimp only [dot,vsub] at q1377
  have rod1391 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1391 := unit_projection z22 z8 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod1391
  dsimp only [dot,vsub] at q1391
  have rod1455 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1455 := unit_projection z22 z16 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod1455
  dsimp only [dot,vsub] at q1455
  have rod1527 : sqDist z23 z8≤1 := by
    have ht := face_rod P t (f6 P key) 4 (by simp [f6])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1527 := unit_projection z23 z8 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1527
  dsimp only [dot,vsub] at q1527
  have rod1541 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1541 := unit_projection z23 z10 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod1541
  dsimp only [dot,vsub] at q1541
  have rod1607 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1607 := unit_projection z23 z16 ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) rod1607
  dsimp only [dot,vsub] at q1607
  have rod2006 : sqDist z4 z5≤1 := node_rod P t 4
  have q2006 := unit_projection z4 z5 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod2006
  dsimp only [dot,vsub] at q2006
  have rod2017 : sqDist z5 z6≤1 := node_rod P t 5
  have q2017 := unit_projection z5 z6 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod2017
  dsimp only [dot,vsub] at q2017
  have rod2018 : sqDist z5 z6≤1 := node_rod P t 5
  have q2018 := unit_projection z5 z6 ((30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(39667667/50000000))≤1) rod2018
  dsimp only [dot,vsub] at q2018
  have rod2063 : sqDist z6 z7≤1 := node_rod P t 6
  have q2063 := unit_projection z6 z7 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod2063
  dsimp only [dot,vsub] at q2063
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1081 (by norm_num : (0 : ℝ) ≤ (79503/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1107 (by norm_num : (0 : ℝ) ≤ (9401/10000000)))
      (mul_le_mul_of_nonneg_left q1108 (by norm_num : (0 : ℝ) ≤ (81139/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1189 (by norm_num : (0 : ℝ) ≤ (32267/5000000)))
      (mul_le_mul_of_nonneg_left q1377 (by norm_num : (0 : ℝ) ≤ (23621/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1391 (by norm_num : (0 : ℝ) ≤ (38573/10000000)))
      (mul_le_mul_of_nonneg_left q1455 (by norm_num : (0 : ℝ) ≤ (13173/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1527 (by norm_num : (0 : ℝ) ≤ (38573/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1541 (by norm_num : (0 : ℝ) ≤ (23621/5000000)))
      (mul_le_mul_of_nonneg_left q1607 (by norm_num : (0 : ℝ) ≤ (13173/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2006 (by norm_num : (0 : ℝ) ≤ (1003/100000)))
      (mul_le_mul_of_nonneg_left q2017 (by norm_num : (0 : ℝ) ≤ (19559/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2018 (by norm_num : (0 : ℝ) ≤ (13903/2500000)))
      (mul_le_mul_of_nonneg_left q2063 (by norm_num : (0 : ℝ) ≤ (13219/2500000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((48573/625000)*P.X 0 + (48573/625000)*P.Y 1 + (97147/1250000)*P.X 2 + (48573/625000)*P.Y 7 + (62451/625000)*P.arc 0 + (58741/625000)*P.arc 1 + (337851/10000000)*P.arc 2 + (62451/625000)*P.arc 7 + (-5621699943783/250000000000000)*(place P t (node P 0)).1 + (-255426701211/200000000000000)*(place P t (node P 4)).1 + (-970079223267/100000000000000)*(place P t (node P 4)).2 + (-21383305561/15625000000000)*(place P t (node P 7)).1 + (638428670729/125000000000000)*(place P t (node P 7)).2 + (21383305561/7812500000000)*(place P t (node P 8)).1 + (-371732966309/62500000000000)*(place P t (node P 9)).1 + (-615907354677/250000000000000)*(place P t (node P 9)).2 + (-94639127433/500000000000000)*(place P t (node P 10)).1 + (1575613399143/500000000000000)*(place P t (node P 10)).2 + (-1594429920147/500000000000000)*(place P t (node P 11)).1 + (-1190090378801/100000000000000)*(place P t (node P 11)).2 + (39786670001/5000000000000)*(place P t (node P 12)).1 + (30529385213/5000000000000)*(place P t (node P 12)).2 + (2713227/62500000000000)*radiusAt P 0 + (-771637/25000000000000)*radiusAt P 4) ≤ (4140499566979/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block000.bounds P domain
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  have rod2121 : sqDist z7 z8≤1 := node_rod P t 7
  have q2121 := unit_projection z7 z8 ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) rod2121
  dsimp only [dot,vsub] at q2121
  have rod2165 : sqDist z8 z9≤1 := node_rod P t 8
  have q2165 := unit_projection z8 z9 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod2165
  dsimp only [dot,vsub] at q2165
  have rod2223 : sqDist z9 z10≤1 := node_rod P t 9
  have q2223 := unit_projection z9 z10 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod2223
  dsimp only [dot,vsub] at q2223
  have rod2268 : sqDist z10 z11≤1 := node_rod P t 10
  have q2268 := unit_projection z10 z11 ((-30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((-30438071/50000000),(39667667/50000000))≤1) rod2268
  dsimp only [dot,vsub] at q2268
  have rod2269 : sqDist z10 z11≤1 := node_rod P t 10
  have q2269 := unit_projection z10 z11 ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) rod2269
  dsimp only [dot,vsub] at q2269
  have rod2328 : sqDist z11 z12≤1 := node_rod P t 11
  have q2328 := unit_projection z11 z12 ((-39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(-30438071/50000000))≤1) rod2328
  dsimp only [dot,vsub] at q2328
  have q2553 : (373763/500000)+9*P.arc 0+7*P.X 0≤radiusAt P 0 := by
    have original := shell_plane P 0 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨3,by decide⟩) (by decide)
    change (((373763/500000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 0+((7 : ℚ) : ℝ)*P.X 0≤radiusAt P 0 at original
    push_cast at original
    linarith only [original]
  have q2589 : (373763/500000)+9*P.arc 7+7*P.Y 7≤radiusAt P 0 := by
    have original := shell_plane P 0 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨3,by decide⟩) (by decide)
    change (((373763/500000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+((7 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at original
    push_cast at original
    linarith only [original]
  have q2611 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (0:Fin 16)) (radiusAt_bounds P 0).1 (show (0:ℝ)≤radiusAt P 0 from (radiusAt_bounds P 0).1)
    (box_of_inUnitDisk P t _ (node_mem P 0))
    (show (((-2523/100000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((2523/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a0,a1⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((24686531/25000000) : ℚ) by dsimp [data]; norm_num] at q2611
  change -(((99999999/100000000) : ℚ) : ℝ)*z0.1-((0 : ℚ) : ℝ)*z0.2+(((24686531/25000000) : ℚ) : ℝ)*radiusAt P 0+0*((((24686531/25000000) : ℚ) : ℝ)+((((24686531/25000000) : ℚ) : ℝ)-(((24686531/25000000) : ℚ) : ℝ))/((((2523/100000) : ℚ) : ℝ)-(((-2523/100000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((-2523/100000) : ℚ) : ℝ))-(((24686531/25000000) : ℚ) : ℝ))≤32/10^8 at q2611
  push_cast at q2611
  norm_num at q2611
  have q2794 : (380813/1000000)+9*P.arc 2+14*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨4,by decide⟩) (by decide)
    change (((380813/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((14 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2795 : (-260857/1000000)+9*P.arc 2+24*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2835 : (367569/1000000)+16*P.arc 1+7*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2836 : (18837/500000)+16*P.arc 1+14*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((14 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2861 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show (0:ℝ)≤radiusAt P 4 from (radiusAt_bounds P 4).1)
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((10033/50000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((25299/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((12300027/12500000) : ℚ) by dsimp [data]; norm_num] at q2861
  change -(((13052619/100000000) : ℚ) : ℝ)*z4.1-(((49572243/50000000) : ℚ) : ℝ)*z4.2+(((12300027/12500000) : ℚ) : ℝ)*radiusAt P 4+0*((((12300027/12500000) : ℚ) : ℝ)+((((98881789/100000000) : ℚ) : ℝ)-(((12300027/12500000) : ℚ) : ℝ))/((((25299/100000) : ℚ) : ℝ)-(((10033/50000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((10033/50000) : ℚ) : ℝ))-(((12300027/12500000) : ℚ) : ℝ))≤32/10^8 at q2861
  push_cast at q2861
  norm_num at q2861
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2121 (by norm_num : (0 : ℝ) ≤ (13219/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2165 (by norm_num : (0 : ℝ) ≤ (13219/2500000)))
      (mul_le_mul_of_nonneg_left q2223 (by norm_num : (0 : ℝ) ≤ (13219/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2268 (by norm_num : (0 : ℝ) ≤ (13903/2500000)))
      (mul_le_mul_of_nonneg_left q2269 (by norm_num : (0 : ℝ) ≤ (19559/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2328 (by norm_num : (0 : ℝ) ≤ (1003/100000)))
      (mul_le_mul_of_nonneg_left q2553 (by norm_num : (0 : ℝ) ≤ (6939/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2589 (by norm_num : (0 : ℝ) ≤ (6939/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2611 (by norm_num : (0 : ℝ) ≤ (56217/2500000)))
      (mul_le_mul_of_nonneg_left q2794 (by norm_num : (0 : ℝ) ≤ (1547/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2795 (by norm_num : (0 : ℝ) ≤ (25163/10000000)))
      (mul_le_mul_of_nonneg_left q2835 (by norm_num : (0 : ℝ) ≤ (3229/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2836 (by norm_num : (0 : ℝ) ≤ (52283/10000000)))
      (mul_le_mul_of_nonneg_left q2861 (by norm_num : (0 : ℝ) ≤ (19569/2000000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((19429/250000)*P.X 3 + (19429/250000)*P.Y 3 + (19429/250000)*P.X 4 + (19429/250000)*P.Y 4 + (691389/10000000)*P.arc 2 + (298109/2500000)*P.arc 3 + (298109/2500000)*P.arc 4 + (199301984133/62500000000000)*(place P t (node P 5)).1 + (-5950441125237/500000000000000)*(place P t (node P 5)).2 + (706010764491/500000000000000)*(place P t (node P 6)).1 + (-706010764491/500000000000000)*(place P t (node P 6)).2 + (5947659250281/1000000000000000)*(place P t (node P 7)).1 + (-2463601117311/1000000000000000)*(place P t (node P 7)).2 + (49299999507/12500000000000)*(place P t (node P 8)).1 + (5947659250281/1000000000000000)*(place P t (node P 9)).1 + (2463601117311/1000000000000000)*(place P t (node P 9)).2 + (706010764491/500000000000000)*(place P t (node P 10)).1 + (706010764491/500000000000000)*(place P t (node P 10)).2 + (12145453/500000000000000)*radiusAt P 5 + (19938983/1000000000000000)*radiusAt P 6 + (-5841853/100000000000000)*radiusAt P 7 + (296899/12500000000000)*radiusAt P 8 + (-5841853/100000000000000)*radiusAt P 9 + (19938983/1000000000000000)*radiusAt P 10) ≤ (-573028417843/15625000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block000.bounds P domain
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  have q2873 : (1122089/1000000)+4*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2874 : (920939/1000000)+9*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2888 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (5:Fin 16)) (radiusAt_bounds P 5).1 (show (0:ℝ)≤radiusAt P 5 from (radiusAt_bounds P 5).1)
    (box_of_inUnitDisk P t _ (node_mem P 5))
    (show (((13641/50000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((6347/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a10,a11⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((49350379/50000000) : ℚ) by dsimp [data]; norm_num] at q2888
  change -(((-1617619/6250000) : ℚ) : ℝ)*z5.1-(((48296291/50000000) : ℚ) : ℝ)*z5.2+(((49350379/50000000) : ℚ) : ℝ)*radiusAt P 5+0*((((12412461/12500000) : ℚ) : ℝ)+((((49350379/50000000) : ℚ) : ℝ)-(((12412461/12500000) : ℚ) : ℝ))/((((6347/20000) : ℚ) : ℝ)-(((13641/50000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((13641/50000) : ℚ) : ℝ))-(((49350379/50000000) : ℚ) : ℝ))≤32/10^8 at q2888
  push_cast at q2888
  norm_num at q2888
  have q2923 : (-815121/500000)+16*P.arc 3+40*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2983 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((33791/100000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((19561/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((97296807/100000000) : ℚ) by dsimp [data]; norm_num] at q2983
  change -(((-35355339/50000000) : ℚ) : ℝ)*z6.1-(((35355339/50000000) : ℚ) : ℝ)*z6.2+(((97296807/100000000) : ℚ) : ℝ)*radiusAt P 6+0*((((97296807/100000000) : ℚ) : ℝ)+((((99481133/100000000) : ℚ) : ℝ)-(((97296807/100000000) : ℚ) : ℝ))/((((19561/50000) : ℚ) : ℝ)-(((33791/100000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((33791/100000) : ℚ) : ℝ))-(((97296807/100000000) : ℚ) : ℝ))≤32/10^8 at q2983
  push_cast at q2983
  norm_num at q2983
  have q2996 : (920939/1000000)+9*P.arc 3+1≤radiusAt P 7 := by
    have h := witness_plane P 3 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at h
    push_cast at h
    linarith only [h]
  have q3011 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (7:Fin 16)) (radiusAt_bounds P 7).1 (show (0:ℝ)≤radiusAt P 7 from (radiusAt_bounds P 7).1)
    (box_of_inUnitDisk P t _ (node_mem P 7))
    (show (((4099/10000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((2273/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨a14,a15⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((9850011/10000000) : ℚ) by dsimp [data]; norm_num] at q3011
  change -(((-92387953/100000000) : ℚ) : ℝ)*z7.1-(((38268343/100000000) : ℚ) : ℝ)*z7.2+(((9850011/10000000) : ℚ) : ℝ)*radiusAt P 7+0*((((9850011/10000000) : ℚ) : ℝ)+((((155349/156250) : ℚ) : ℝ)-(((9850011/10000000) : ℚ) : ℝ))/((((2273/5000) : ℚ) : ℝ)-(((4099/10000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((4099/10000) : ℚ) : ℝ))-(((9850011/10000000) : ℚ) : ℝ))≤32/10^8 at q3011
  push_cast at q3011
  norm_num at q3011
  have q3045 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q3081 : (-815121/500000)+16*P.arc 3+40*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q3104 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((47263/100000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((52737/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((98524943/100000000) : ℚ) by dsimp [data]; norm_num] at q3104
  change -(((-99999999/100000000) : ℚ) : ℝ)*z8.1-((0 : ℚ) : ℝ)*z8.2+(((98524943/100000000) : ℚ) : ℝ)*radiusAt P 8+0*((((98524943/100000000) : ℚ) : ℝ)+((((98524943/100000000) : ℚ) : ℝ)-(((98524943/100000000) : ℚ) : ℝ))/((((52737/100000) : ℚ) : ℝ)-(((47263/100000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((47263/100000) : ℚ) : ℝ))-(((98524943/100000000) : ℚ) : ℝ))≤32/10^8 at q3104
  push_cast at q3104
  norm_num at q3104
  have q3117 : (920939/1000000)+9*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q3131 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show (0:ℝ)≤radiusAt P 9 from (radiusAt_bounds P 9).1)
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((2727/5000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((5901/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((9850011/10000000) : ℚ) by dsimp [data]; norm_num] at q3131
  change -(((-92387953/100000000) : ℚ) : ℝ)*z9.1-(((-38268343/100000000) : ℚ) : ℝ)*z9.2+(((9850011/10000000) : ℚ) : ℝ)*radiusAt P 9+0*((((155349/156250) : ℚ) : ℝ)+((((9850011/10000000) : ℚ) : ℝ)-(((155349/156250) : ℚ) : ℝ))/((((5901/10000) : ℚ) : ℝ)-(((2727/5000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((2727/5000) : ℚ) : ℝ))-(((9850011/10000000) : ℚ) : ℝ))≤32/10^8 at q3131
  push_cast at q3131
  norm_num at q3131
  have q3202 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3225 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((30439/50000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((66209/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((97296807/100000000) : ℚ) by dsimp [data]; norm_num] at q3225
  change -(((-35355339/50000000) : ℚ) : ℝ)*z10.1-(((-35355339/50000000) : ℚ) : ℝ)*z10.2+(((97296807/100000000) : ℚ) : ℝ)*radiusAt P 10+0*((((99481133/100000000) : ℚ) : ℝ)+((((97296807/100000000) : ℚ) : ℝ)-(((99481133/100000000) : ℚ) : ℝ))/((((66209/100000) : ℚ) : ℝ)-(((30439/50000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((30439/50000) : ℚ) : ℝ))-(((97296807/100000000) : ℚ) : ℝ))≤32/10^8 at q3225
  push_cast at q3225
  norm_num at q3225
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2873 (by norm_num : (0 : ℝ) ≤ (80613/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2874 (by norm_num : (0 : ℝ) ≤ (40993/10000000)))
      (mul_le_mul_of_nonneg_left q2888 (by norm_num : (0 : ℝ) ≤ (123207/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2923 (by norm_num : (0 : ℝ) ≤ (19429/10000000)))
      (mul_le_mul_of_nonneg_left q2983 (by norm_num : (0 : ℝ) ≤ (19969/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2996 (by norm_num : (0 : ℝ) ≤ (15853/2500000)))
      (mul_le_mul_of_nonneg_left q3011 (by norm_num : (0 : ℝ) ≤ (64377/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3045 (by norm_num : (0 : ℝ) ≤ (19429/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3081 (by norm_num : (0 : ℝ) ≤ (19429/10000000)))
      (mul_le_mul_of_nonneg_left q3104 (by norm_num : (0 : ℝ) ≤ (493/125000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3117 (by norm_num : (0 : ℝ) ≤ (15853/2500000)))
      (mul_le_mul_of_nonneg_left q3131 (by norm_num : (0 : ℝ) ≤ (64377/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3202 (by norm_num : (0 : ℝ) ≤ (19429/10000000)))
      (mul_le_mul_of_nonneg_left q3225 (by norm_num : (0 : ℝ) ≤ (19969/10000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((3/10000000)*P.X 0 + (1/10000000)*P.Y 0 + (3/10000000)*P.Y 1 + (-1/2000000)*P.X 2 + (11/10000000)*P.X 3 + (11/10000000)*P.Y 3 + (97147/1250000)*P.Y 5 + (48573/625000)*P.X 6 + (25731/250000)*P.arc 5 + (58741/625000)*P.arc 6 + (199301984133/62500000000000)*(place P t (node P 11)).1 + (5950441125237/500000000000000)*(place P t (node P 11)).2 + (-255426701211/200000000000000)*(place P t (node P 12)).1 + (970079223267/100000000000000)*(place P t (node P 12)).2 + (12145453/500000000000000)*radiusAt P 11 + (-771637/25000000000000)*radiusAt P 12) ≤ (-18922693219127/750000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block000.bounds P domain
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  have q3238 : (1122089/1000000)+4*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3239 : (920939/1000000)+9*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3254 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show (0:ℝ)≤radiusAt P 11 from (radiusAt_bounds P 11).1)
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((13653/20000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((36359/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((49350379/50000000) : ℚ) by dsimp [data]; norm_num] at q3254
  change -(((-1617619/6250000) : ℚ) : ℝ)*z11.1-(((-48296291/50000000) : ℚ) : ℝ)*z11.2+(((49350379/50000000) : ℚ) : ℝ)*radiusAt P 11+0*((((49350379/50000000) : ℚ) : ℝ)+((((12412461/12500000) : ℚ) : ℝ)-(((49350379/50000000) : ℚ) : ℝ))/((((36359/50000) : ℚ) : ℝ)-(((13653/20000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((13653/20000) : ℚ) : ℝ))-(((49350379/50000000) : ℚ) : ℝ))≤32/10^8 at q3254
  push_cast at q3254
  norm_num at q3254
  have q3285 : (367569/1000000)+16*P.arc 6+7*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((7 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3286 : (18837/500000)+16*P.arc 6+14*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((14 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3316 : (380813/1000000)+9*P.arc 5+14*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨4,by decide⟩) (by decide)
    change (((380813/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+((14 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3317 : (-260857/1000000)+9*P.arc 5+24*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+((24 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3347 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((74701/100000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((39967/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((12300027/12500000) : ℚ) by dsimp [data]; norm_num] at q3347
  change -(((13052619/100000000) : ℚ) : ℝ)*z12.1-(((-49572243/50000000) : ℚ) : ℝ)*z12.2+(((12300027/12500000) : ℚ) : ℝ)*radiusAt P 12+0*((((98881789/100000000) : ℚ) : ℝ)+((((12300027/12500000) : ℚ) : ℝ)-(((98881789/100000000) : ℚ) : ℝ))/((((39967/50000) : ℚ) : ℝ)-(((74701/100000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((74701/100000) : ℚ) : ℝ))-(((12300027/12500000) : ℚ) : ℝ))≤32/10^8 at q3347
  push_cast at q3347
  norm_num at q3347
  have pos0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have pos1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have pos3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have neg4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have pos6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have pos7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3238 (by norm_num : (0 : ℝ) ≤ (80613/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3239 (by norm_num : (0 : ℝ) ≤ (40993/10000000)))
      (mul_le_mul_of_nonneg_left q3254 (by norm_num : (0 : ℝ) ≤ (123207/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3285 (by norm_num : (0 : ℝ) ≤ (3229/5000000)))
      (mul_le_mul_of_nonneg_left q3286 (by norm_num : (0 : ℝ) ≤ (52283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3316 (by norm_num : (0 : ℝ) ≤ (1547/1250000)))
      (mul_le_mul_of_nonneg_left q3317 (by norm_num : (0 : ℝ) ≤ (25163/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3347 (by norm_num : (0 : ℝ) ≤ (19569/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos0 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left pos1 (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos3 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left neg4 (by norm_num : (0 : ℝ) ≤ (1/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos6 (by norm_num : (0 : ℝ) ≤ (11/10000000)))
      (mul_le_mul_of_nonneg_left pos7 (by norm_num : (0 : ℝ) ≤ (11/10000000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((11/10000000)*P.X 4 + (11/10000000)*P.Y 4 + (-1/2000000)*P.Y 5 + (3/10000000)*P.X 6 + (1/10000000)*P.X 7 + (3/10000000)*P.Y 7 + (369/1000000000)*P.arc 0 + (217/400000000)*P.arc 1 + (-391/1000000000)*P.arc 2 + (3/5000000)*P.arc 3 + (3/5000000)*P.arc 4 + (-391/1000000000)*P.arc 5 + (217/400000000)*P.arc 6 + (369/1000000000)*P.arc 7) ≤ (3867780661/7500000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have pos9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have neg11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have pos12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have pos14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]
  have pos15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]
  have pos16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have pos17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have neg18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have pos19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have pos20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have neg21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have pos22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have pos23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (11/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos9 (by norm_num : (0 : ℝ) ≤ (11/10000000)))
      (mul_le_mul_of_nonneg_left neg11 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos12 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left pos14 (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos15 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left pos16 (by norm_num : (0 : ℝ) ≤ (369/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos17 (by norm_num : (0 : ℝ) ≤ (217/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg18 (by norm_num : (0 : ℝ) ≤ (391/1000000000)))
      (mul_le_mul_of_nonneg_left pos19 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos20 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left neg21 (by norm_num : (0 : ℝ) ≤ (391/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos22 (by norm_num : (0 : ℝ) ≤ (217/400000000)))
      (mul_le_mul_of_nonneg_left pos23 (by norm_num : (0 : ℝ) ≤ (369/1000000000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-11089251/250000000000000)*(place P t (node P 0)).1 + (-2521137/62500000000000)*(place P t (node P 4)).1 + (-3360051/250000000000000)*(place P t (node P 4)).2 + (14047083/500000000000000)*(place P t (node P 5)).1 + (-84131/3906250000000)*(place P t (node P 5)).2 + (-7591337/250000000000000)*(place P t (node P 6)).1 + (2696053/125000000000000)*(place P t (node P 6)).2 + (68210663/1000000000000000)*(place P t (node P 7)).1 + (-28301397/1000000000000000)*(place P t (node P 7)).2 + (-2940191/125000000000000)*(place P t (node P 8)).1 + (68210663/1000000000000000)*(place P t (node P 9)).1 + (28301397/1000000000000000)*(place P t (node P 9)).2 + (-7591337/250000000000000)*(place P t (node P 10)).1 + (-2696053/125000000000000)*(place P t (node P 10)).2) ≤ (234090147/100000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  have neg24 : -z0.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).1).1]
  have neg32 : -z4.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).1).1]
  have neg33 : -z4.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).2).1]
  have pos34 : z5.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).1).2]
  have neg35 : -z5.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).2).1]
  have neg36 : -z6.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).1).1]
  have pos37 : z6.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).2).2]
  have pos38 : z7.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).1).2]
  have neg39 : -z7.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).2).1]
  have neg40 : -z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).1]
  have pos42 : z9.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).1).2]
  have pos43 : z9.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).2).2]
  have neg44 : -z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).1]
  have neg45 : -z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg24 (by norm_num : (0 : ℝ) ≤ (11089251/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg32 (by norm_num : (0 : ℝ) ≤ (2521137/62500000000000)))
      (mul_le_mul_of_nonneg_left neg33 (by norm_num : (0 : ℝ) ≤ (3360051/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos34 (by norm_num : (0 : ℝ) ≤ (14047083/500000000000000)))
      (mul_le_mul_of_nonneg_left neg35 (by norm_num : (0 : ℝ) ≤ (84131/3906250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg36 (by norm_num : (0 : ℝ) ≤ (7591337/250000000000000)))
      (mul_le_mul_of_nonneg_left pos37 (by norm_num : (0 : ℝ) ≤ (2696053/125000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos38 (by norm_num : (0 : ℝ) ≤ (68210663/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg39 (by norm_num : (0 : ℝ) ≤ (28301397/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg40 (by norm_num : (0 : ℝ) ≤ (2940191/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos42 (by norm_num : (0 : ℝ) ≤ (68210663/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos43 (by norm_num : (0 : ℝ) ≤ (28301397/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg44 (by norm_num : (0 : ℝ) ≤ (7591337/250000000000000)))
      (mul_le_mul_of_nonneg_left neg45 (by norm_num : (0 : ℝ) ≤ (2696053/125000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((14047083/500000000000000)*(place P t (node P 11)).1 + (84131/3906250000000)*(place P t (node P 11)).2 + (-2521137/62500000000000)*(place P t (node P 12)).1 + (3360051/250000000000000)*(place P t (node P 12)).2 + (-4535907/125000000000000)*(place P t (C.center (P.site 8))).1 + (19016063/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (8877677/500000000000000)*(place P t (face P (f1 P key)).witness).2 + (19016063/1000000000000000)*(place P t (face P (f3 P key)).witness).1 + (-8877677/500000000000000)*(place P t (face P (f3 P key)).witness).2 + (7088373/250000000000000)*(place P t (face P (f5 P key)).witness).1 + (-23149891/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (7088373/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (23149891/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (-2713227/62500000000000)*radiusAt P 0) ≤ (158123477/100000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z20 := place P t (face P (f3 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  have pos46 : z11.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).1).2]
  have pos47 : z11.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).2).2]
  have neg48 : -z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).1]
  have pos49 : z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).2]
  have neg56 : -z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).1]
  have pos60 : z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).2]
  have pos61 : z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).2]
  have pos64 : z20.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).1).2]
  have neg65 : -z20.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).2).1]
  have pos68 : z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).2]
  have neg69 : -z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).1]
  have pos70 : z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).2]
  have pos71 : z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).2]
  have neg74 : -radiusAt P 0≤0 := by linarith only [(radiusAt_bounds P 0).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos46 (by norm_num : (0 : ℝ) ≤ (14047083/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos47 (by norm_num : (0 : ℝ) ≤ (84131/3906250000000)))
      (mul_le_mul_of_nonneg_left neg48 (by norm_num : (0 : ℝ) ≤ (2521137/62500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos49 (by norm_num : (0 : ℝ) ≤ (3360051/250000000000000)))
      (mul_le_mul_of_nonneg_left neg56 (by norm_num : (0 : ℝ) ≤ (4535907/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos60 (by norm_num : (0 : ℝ) ≤ (19016063/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos61 (by norm_num : (0 : ℝ) ≤ (8877677/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos64 (by norm_num : (0 : ℝ) ≤ (19016063/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg65 (by norm_num : (0 : ℝ) ≤ (8877677/500000000000000)))
      (mul_le_mul_of_nonneg_left pos68 (by norm_num : (0 : ℝ) ≤ (7088373/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg69 (by norm_num : (0 : ℝ) ≤ (23149891/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos70 (by norm_num : (0 : ℝ) ≤ (7088373/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos71 (by norm_num : (0 : ℝ) ≤ (23149891/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg74 (by norm_num : (0 : ℝ) ≤ (2713227/62500000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((771637/25000000000000)*radiusAt P 4 + (-12145453/500000000000000)*radiusAt P 5 + (-19938983/1000000000000000)*radiusAt P 6 + (5841853/100000000000000)*radiusAt P 7 + (-296899/12500000000000)*radiusAt P 8 + (5841853/100000000000000)*radiusAt P 9 + (-19938983/1000000000000000)*radiusAt P 10 + (-12145453/500000000000000)*radiusAt P 11 + (771637/25000000000000)*radiusAt P 12) ≤ (8928401/10000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have pos78 : radiusAt P 4≤5 := by linarith only [(radiusAt_bounds P 4).2]
  have neg79 : -radiusAt P 5≤0 := by linarith only [(radiusAt_bounds P 5).1]
  have neg80 : -radiusAt P 6≤0 := by linarith only [(radiusAt_bounds P 6).1]
  have pos81 : radiusAt P 7≤5 := by linarith only [(radiusAt_bounds P 7).2]
  have neg82 : -radiusAt P 8≤0 := by linarith only [(radiusAt_bounds P 8).1]
  have pos83 : radiusAt P 9≤5 := by linarith only [(radiusAt_bounds P 9).2]
  have neg84 : -radiusAt P 10≤0 := by linarith only [(radiusAt_bounds P 10).1]
  have neg85 : -radiusAt P 11≤0 := by linarith only [(radiusAt_bounds P 11).1]
  have pos86 : radiusAt P 12≤5 := by linarith only [(radiusAt_bounds P 12).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos78 (by norm_num : (0 : ℝ) ≤ (771637/25000000000000)))
      (mul_le_mul_of_nonneg_left neg79 (by norm_num : (0 : ℝ) ≤ (12145453/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg80 (by norm_num : (0 : ℝ) ≤ (19938983/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos81 (by norm_num : (0 : ℝ) ≤ (5841853/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg82 (by norm_num : (0 : ℝ) ≤ (296899/12500000000000)))
      (mul_le_mul_of_nonneg_left pos83 (by norm_num : (0 : ℝ) ≤ (5841853/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg84 (by norm_num : (0 : ℝ) ≤ (19938983/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (12145453/500000000000000)))
      (mul_le_mul_of_nonneg_left pos86 (by norm_num : (0 : ℝ) ≤ (771637/25000000000000)))))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (hm : P.repeats=∅) : False := by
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
  have total := (add_le_add (add_le_add (add_le_add h_part0
      h_part1)
      (add_le_add h_part2
      h_part3))
      (add_le_add (add_le_add h_part4
      h_part5)
      (add_le_add h_part6
      (add_le_add h_part7
      h_part8))))
  linarith only [total]

end DiskCovering.N25.Lower.B16.Plane.Short.Block002
