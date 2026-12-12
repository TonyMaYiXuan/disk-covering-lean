module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B15.K8.One.Plane.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block004
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-15707456247239/1250000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B16.Plane B16.Plane.Short DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (1177/50000), (2109/50000), (99985539/100000000), (99101871/100000000)⟩,
  ⟨(5/48), (39667667/50000000), (30438071/50000000), (1943/20000), (459/4000), (6243927/6250000), (24944747/25000000)⟩,
  ⟨(7/48), (30438071/50000000), (39667667/50000000), (16287/100000), (17687/100000), (4971381/5000000), (9810459/10000000)⟩,
  ⟨(1/6), (49999999/100000000), (4330127/5000000), (16287/100000), (17687/100000), (99971547/100000000), (99794569/100000000)⟩,
  ⟨(1/4), 0, (99999999/100000000), (4469/20000), (24197/100000), (49305901/50000000), (49936373/50000000)⟩,
  ⟨(5/16), (-38268343/100000000), (92387953/100000000), (29207/100000), (7739/25000), (19835449/20000000), (49991469/50000000)⟩,
  ⟨(3/8), (-35355339/50000000), (35355339/50000000), (17799/50000), (2373/6250), (99286763/100000000), (99956769/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (8481/20000), (44347/100000), (159429/160000), (19985931/20000000)⟩,
  ⟨(1/2), (-99999999/100000000), 0, (977/2000), (1023/2000), (49869531/50000000), (49869531/50000000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (55653/100000), (11519/20000), (19985931/20000000), (159429/160000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (3877/6250), (32201/50000), (99956769/100000000), (99286763/100000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (17261/25000), (70793/100000), (49991469/50000000), (19835449/20000000)⟩,
  ⟨(3/4), 0, (-99999999/100000000), (75803/100000), (15531/20000), (49936373/50000000), (49305901/50000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (82313/100000), (83713/100000), (99794569/100000000), (99971547/100000000)⟩,
  ⟨(41/48), (30438071/50000000), (-39667667/50000000), (82313/100000), (83713/100000), (9810459/10000000), (4971381/5000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (3541/4000), (18057/20000), (24944747/25000000), (6243927/6250000)⟩,
  ⟨(47/48), (49572243/50000000), (-13052619/100000000), (47891/50000), (48823/50000), (99101871/100000000), (99985539/100000000)⟩
]

def valid (d : Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

private theorem face_mem_0 : {0,1,2}∈B16.Roles.faces 17 := by decide +kernel
private def f0 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{0,1,2},by rw [key]; exact face_mem_0⟩
private theorem face_mem_1 : {0,2,8}∈B16.Roles.faces 17 := by decide +kernel
private def f1 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{0,2,8},by rw [key]; exact face_mem_1⟩
private theorem face_mem_2 : {0,6,7}∈B16.Roles.faces 17 := by decide +kernel
private def f2 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{0,6,7},by rw [key]; exact face_mem_2⟩
private theorem face_mem_3 : {0,6,8}∈B16.Roles.faces 17 := by decide +kernel
private def f3 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{0,6,8},by rw [key]; exact face_mem_3⟩
private theorem face_mem_4 : {2,3,8}∈B16.Roles.faces 17 := by decide +kernel
private def f4 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{2,3,8},by rw [key]; exact face_mem_4⟩
private theorem face_mem_5 : {3,4,8}∈B16.Roles.faces 17 := by decide +kernel
private def f5 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{3,4,8},by rw [key]; exact face_mem_5⟩
private theorem face_mem_6 : {4,5,8}∈B16.Roles.faces 17 := by decide +kernel
private def f6 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{4,5,8},by rw [key]; exact face_mem_6⟩
private theorem face_mem_7 : {5,6,8}∈B16.Roles.faces 17 := by decide +kernel
private def f7 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=17) : {a // a∈B16.Roles.faces P.row} := ⟨{5,6,8},by rw [key]; exact face_mem_7⟩

private theorem domain_of {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) : P.Profile [0, 6] (some 0) := by
  refine ⟨?_,hm⟩
  intro i hi
  change B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [B16.Roles.ear, B16.Roles.faces]; decide +kernel)

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-4633/312500)*P.X 1 + (-4633/312500)*P.Y 1 + (-4633/312500)*P.X 2 + (-4633/312500)*P.Y 2 + (-4633/312500)*P.X 3 + (-4633/312500)*P.Y 3 + (-4633/312500)*P.X 4 + (-4633/312500)*P.Y 4 + (-4633/312500)*P.X 5 + (-4633/312500)*P.Y 5 + (-4633/312500)*P.X 6 + (-4633/312500)*P.Y 6 + (-48321/250000)*P.arc 1 + (-48321/250000)*P.arc 2 + (-48321/250000)*P.arc 3 + (-48321/250000)*P.arc 4 + (-48321/250000)*P.arc 5 + (-48321/250000)*P.arc 6 + (-5845539/31250000)*P.arc 7 + (4241968928559/125000000000000)*(place P t (node P 0)).1 + (-9939551532419/1000000000000000)*(place P t (node P 4)).1 + (23996200196549/1000000000000000)*(place P t (node P 4)).2 + (-271284283527/100000000000000)*(place P t (node P 6)).1 + (654938198817/100000000000000)*(place P t (node P 6)).2 + (-580325839553/62500000000000)*(place P t (node P 8)).1 + (-1579585811149/1000000000000000)*(place P t (node P 8)).2 + (-64329084583/31250000000000)*(place P t (node P 10)).1 + (-155304148993/31250000000000)*(place P t (node P 10)).2 + (-9939551532419/1000000000000000)*(place P t (node P 12)).1 + (-23996200196549/1000000000000000)*(place P t (node P 12)).2 + (-117438538467/20000000000000)*(place P t (C.center (P.site 8))).1 + (-339019250637/100000000000000)*(place P t (C.center (P.site 8))).2 + (-36342007/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (-36642503/1000000000000000)*(place P t (face P (f1 P key)).witness).2 + (-36342007/1000000000000000)*(place P t (face P (f3 P key)).witness).1 + (36642503/1000000000000000)*(place P t (face P (f3 P key)).witness).2 + (118191/50000000000000)*(place P t (face P (f5 P key)).witness).1 + (-39544983/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (1467983963671/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (847542160527/250000000000000)*(place P t (face P (f6 P key)).witness).2) ≤ (1282577653/19531250000) := by
  have domain := domain_of P key hm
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q602 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z6 := place P t (node P 6)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z20 := place P t (face P (f3 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  have rod813 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q813 := unit_projection z18 z0 ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) rod813
  dsimp only [dot,vsub] at q813
  have rod882 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q882 := unit_projection z18 z4 ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(-92387953/100000000))≤1) rod882
  dsimp only [dot,vsub] at q882
  have rod897 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q897 := unit_projection z18 z16 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod897
  dsimp only [dot,vsub] at q897
  have rod1113 : sqDist z20 z0≤1 := by
    have ht := face_rod P t (f3 P key) 0 (by simp [f3])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q1113 := unit_projection z20 z0 ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) rod1113
  dsimp only [dot,vsub] at q1113
  have rod1140 : sqDist z20 z12≤1 := by
    have ht := face_rod P t (f3 P key) 6 (by simp [f3])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1140 := unit_projection z20 z12 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1140
  dsimp only [dot,vsub] at q1140
  have rod1221 : sqDist z20 z16≤1 := face_rod P t (f3 P key) 8 (by simp [f3])
  have q1221 := unit_projection z20 z16 ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) rod1221
  dsimp only [dot,vsub] at q1221
  have rod1410 : sqDist z22 z6≤1 := by
    have ht := face_rod P t (f5 P key) 3 (by simp [f5])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q1410 := unit_projection z22 z6 ((38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(-92387953/100000000))≤1) rod1410
  dsimp only [dot,vsub] at q1410
  have rod1423 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1423 := unit_projection z22 z8 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod1423
  dsimp only [dot,vsub] at q1423
  have rod1488 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1488 := unit_projection z22 z16 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod1488
  dsimp only [dot,vsub] at q1488
  have rod1560 : sqDist z23 z8≤1 := by
    have ht := face_rod P t (f6 P key) 4 (by simp [f6])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1560 := unit_projection z23 z8 ((92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(-38268343/100000000))≤1) rod1560
  dsimp only [dot,vsub] at q1560
  have rod1572 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1572 := unit_projection z23 z10 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1572
  dsimp only [dot,vsub] at q1572
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (48321/250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (4633/312500)))
      (mul_le_mul_of_nonneg_left q602 (by norm_num : (0 : ℝ) ≤ (4633/312500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q813 (by norm_num : (0 : ℝ) ≤ (119981/5000000)))
      (mul_le_mul_of_nonneg_left q882 (by norm_num : (0 : ℝ) ≤ (259733/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q897 (by norm_num : (0 : ℝ) ≤ (19879/2000000)))
      (mul_le_mul_of_nonneg_left q1113 (by norm_num : (0 : ℝ) ≤ (119981/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1140 (by norm_num : (0 : ℝ) ≤ (259733/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1221 (by norm_num : (0 : ℝ) ≤ (19879/2000000)))
      (mul_le_mul_of_nonneg_left q1410 (by norm_num : (0 : ℝ) ≤ (7089/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1423 (by norm_num : (0 : ℝ) ≤ (63183/10000000)))
      (mul_le_mul_of_nonneg_left q1488 (by norm_num : (0 : ℝ) ≤ (8859/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1560 (by norm_num : (0 : ℝ) ≤ (10319/2500000)))
      (mul_le_mul_of_nonneg_left q1572 (by norm_num : (0 : ℝ) ≤ (1681/312500)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-106049140357/6250000000000)*(place P t (node P 0)).1 + (-1224549975509/125000000000000)*(place P t (node P 0)).2 + (5256415593991/250000000000000)*(place P t (node P 1)).1 + (346010508479/125000000000000)*(place P t (node P 1)).2 + (294670374989/1000000000000000)*(place P t (node P 2)).1 + (4523504741/20000000000000)*(place P t (node P 2)).2 + (9056547384527/1000000000000000)*(place P t (node P 3)).1 + (3635960086089/250000000000000)*(place P t (node P 3)).2 + (124244334011/12500000000000)*(place P t (node P 4)).1 + (-530549989389/25000000000000)*(place P t (node P 4)).2 + (-1348369234237/125000000000000)*(place P t (node P 5)).1 + (13020955127869/500000000000000)*(place P t (node P 5)).2 + (436982989889/200000000000000)*(place P t (node P 6)).1 + (-3010703117521/500000000000000)*(place P t (node P 6)).2 + (-18690421957873/1000000000000000)*(place P t (node P 7)).1 + (774188160791/100000000000000)*(place P t (node P 7)).2 + (8542066826439/1000000000000000)*(place P t (node P 8)).1 + (1579556832441/1000000000000000)*(place P t (node P 8)).2 + (-919634068671/200000000000000)*(place P t (node P 9)).1 + (-15861642730653/1000000000000000)*(place P t (node P 9)).2 + (73399982777/12500000000000)*(place P t (C.center (P.site 8))).1 + (847549983049/250000000000000)*(place P t (C.center (P.site 8))).2 + (-73399982777/12500000000000)*(place P t (face P (f6 P key)).witness).1 + (-847549983049/250000000000000)*(place P t (face P (f6 P key)).witness).2) ≤ (1502987/10000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z16 := place P t (C.center (P.site 8))
  let z23 := place P t (face P (f6 P key)).witness
  have rod1639 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1639 := unit_projection z23 z16 ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) rod1639
  dsimp only [dot,vsub] at q1639
  have rod1831 : sqDist z0 z1≤1 := node_rod P t 0
  have q1831 := unit_projection z0 z1 ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) rod1831
  dsimp only [dot,vsub] at q1831
  have rod1891 : sqDist z1 z2≤1 := node_rod P t 1
  have q1891 := unit_projection z1 z2 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1891
  dsimp only [dot,vsub] at q1891
  have rod1939 : sqDist z2 z3≤1 := node_rod P t 2
  have q1939 := unit_projection z2 z3 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1939
  dsimp only [dot,vsub] at q1939
  have rod1940 : sqDist z2 z3≤1 := node_rod P t 2
  have q1940 := unit_projection z2 z3 ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(-39667667/50000000))≤1) rod1940
  dsimp only [dot,vsub] at q1940
  have rod1951 : sqDist z3 z4≤1 := node_rod P t 3
  have q1951 := unit_projection z3 z4 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod1951
  dsimp only [dot,vsub] at q1951
  have rod2039 : sqDist z4 z5≤1 := node_rod P t 4
  have q2039 := unit_projection z4 z5 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod2039
  dsimp only [dot,vsub] at q2039
  have rod2049 : sqDist z5 z6≤1 := node_rod P t 5
  have q2049 := unit_projection z5 z6 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod2049
  dsimp only [dot,vsub] at q2049
  have rod2094 : sqDist z6 z7≤1 := node_rod P t 6
  have q2094 := unit_projection z6 z7 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod2094
  dsimp only [dot,vsub] at q2094
  have rod2095 : sqDist z6 z7≤1 := node_rod P t 6
  have q2095 := unit_projection z6 z7 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod2095
  dsimp only [dot,vsub] at q2095
  have rod2153 : sqDist z7 z8≤1 := node_rod P t 7
  have q2153 := unit_projection z7 z8 ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) rod2153
  dsimp only [dot,vsub] at q2153
  have rod2154 : sqDist z7 z8≤1 := node_rod P t 7
  have q2154 := unit_projection z7 z8 ((-38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(92387953/100000000))≤1) rod2154
  dsimp only [dot,vsub] at q2154
  have rod2196 : sqDist z8 z9≤1 := node_rod P t 8
  have q2196 := unit_projection z8 z9 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod2196
  dsimp only [dot,vsub] at q2196
  have rod2197 : sqDist z8 z9≤1 := node_rod P t 8
  have q2197 := unit_projection z8 z9 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod2197
  dsimp only [dot,vsub] at q2197
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1639 (by norm_num : (0 : ℝ) ≤ (16951/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1831 (by norm_num : (0 : ℝ) ≤ (24491/1250000)))
      (mul_le_mul_of_nonneg_left q1891 (by norm_num : (0 : ℝ) ≤ (20289/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1939 (by norm_num : (0 : ℝ) ≤ (52697/10000000)))
      (mul_le_mul_of_nonneg_left q1940 (by norm_num : (0 : ℝ) ≤ (5643/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1951 (by norm_num : (0 : ℝ) ≤ (77417/5000000)))
      (mul_le_mul_of_nonneg_left q2039 (by norm_num : (0 : ℝ) ≤ (134803/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2049 (by norm_num : (0 : ℝ) ≤ (11103/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2094 (by norm_num : (0 : ℝ) ≤ (130953/10000000)))
      (mul_le_mul_of_nonneg_left q2095 (by norm_num : (0 : ℝ) ≤ (30577/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2153 (by norm_num : (0 : ℝ) ≤ (17447/1250000)))
      (mul_le_mul_of_nonneg_left q2154 (by norm_num : (0 : ℝ) ≤ (433/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2196 (by norm_num : (0 : ℝ) ≤ (25757/10000000)))
      (mul_le_mul_of_nonneg_left q2197 (by norm_num : (0 : ℝ) ≤ (17447/1250000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1853/125000)*P.X 1 + (1593967/10000000)*P.arc 1 + (105083/1250000)*P.arc 7 + (-106049140357/6250000000000)*(place P t (node P 0)).1 + (1224549975509/125000000000000)*(place P t (node P 0)).2 + (-10512835145253/500000000000000)*(place P t (node P 1)).1 + (-2768081963949/1000000000000000)*(place P t (node P 1)).2 + (-29473076581/100000000000000)*(place P t (node P 2)).1 + (-22615486753/100000000000000)*(place P t (node P 2)).2 + (-7046136346029/500000000000000)*(place P t (node P 9)).1 + (8119809258933/1000000000000000)*(place P t (node P 9)).2 + (765331083357/500000000000000)*(place P t (node P 10)).1 + (4441801266411/1000000000000000)*(place P t (node P 10)).2 + (-1348369234237/125000000000000)*(place P t (node P 11)).1 + (-13020955127869/500000000000000)*(place P t (node P 11)).2 + (124244334011/12500000000000)*(place P t (node P 12)).1 + (530549989389/25000000000000)*(place P t (node P 12)).2 + (9056547384527/1000000000000000)*(place P t (node P 13)).1 + (-3635960086089/250000000000000)*(place P t (node P 13)).2 + (294670374989/1000000000000000)*(place P t (node P 14)).1 + (-4523504741/20000000000000)*(place P t (node P 14)).2 + (5256415593991/250000000000000)*(place P t (node P 15)).1 + (-346010508479/125000000000000)*(place P t (node P 15)).2 + (32884841/1000000000000000)*radiusAt P 1 + (3947021/50000000000000)*radiusAt P 2 + (-170519/10000000)*radiusAt P 3) ≤ (8880729794713/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000.bounds P domain
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have rod2255 : sqDist z9 z10≤1 := node_rod P t 9
  have q2255 := unit_projection z9 z10 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod2255
  dsimp only [dot,vsub] at q2255
  have rod2256 : sqDist z9 z10≤1 := node_rod P t 9
  have q2256 := unit_projection z9 z10 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod2256
  dsimp only [dot,vsub] at q2256
  have rod2301 : sqDist z10 z11≤1 := node_rod P t 10
  have q2301 := unit_projection z10 z11 ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) rod2301
  dsimp only [dot,vsub] at q2301
  have rod2359 : sqDist z11 z12≤1 := node_rod P t 11
  have q2359 := unit_projection z11 z12 ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) rod2359
  dsimp only [dot,vsub] at q2359
  have rod2399 : sqDist z12 z13≤1 := node_rod P t 12
  have q2399 := unit_projection z12 z13 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod2399
  dsimp only [dot,vsub] at q2399
  have rod2458 : sqDist z13 z14≤1 := node_rod P t 13
  have q2458 := unit_projection z13 z14 ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((-30438071/50000000),(-39667667/50000000))≤1) rod2458
  dsimp only [dot,vsub] at q2458
  have rod2459 : sqDist z13 z14≤1 := node_rod P t 13
  have q2459 := unit_projection z13 z14 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod2459
  dsimp only [dot,vsub] at q2459
  have rod2507 : sqDist z14 z15≤1 := node_rod P t 14
  have q2507 := unit_projection z14 z15 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod2507
  dsimp only [dot,vsub] at q2507
  have rod2567 : sqDist z15 z0≤1 := node_rod P t 15
  have q2567 := unit_projection z15 z0 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod2567
  dsimp only [dot,vsub] at q2567
  have q2667 : (1122089/1000000)+4*P.arc 0+1≤radiusAt P 1 := by
    have h := witness_plane P 0 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 0+1≤radiusAt P 1 at h
    push_cast at h
    linarith only [h]
  rw [sameArc] at q2667
  have q2673 := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (1:Fin 16)) (radiusAt_bounds P 1).1 (show (0:ℝ)≤radiusAt P 1 from (radiusAt_bounds P 1).1)
    (box_of_inUnitDisk P t _ (node_mem P 1))
    (show (((1177/50000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((2109/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a2,a3⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((99101871/100000000) : ℚ) by dsimp [data]; norm_num] at q2673
  change -(((49572243/50000000) : ℚ) : ℝ)*z1.1-(((13052619/100000000) : ℚ) : ℝ)*z1.2+(((99101871/100000000) : ℚ) : ℝ)*radiusAt P 1+0*((((99985539/100000000) : ℚ) : ℝ)+((((99101871/100000000) : ℚ) : ℝ)-(((99985539/100000000) : ℚ) : ℝ))/((((2109/50000) : ℚ) : ℝ)-(((1177/50000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1177/50000) : ℚ) : ℝ))-(((99101871/100000000) : ℚ) : ℝ))≤32/10^8 at q2673
  push_cast at q2673
  norm_num at q2673
  have q2718 : (-815121/500000)+16*P.arc 1+40*P.X 1≤radiusAt P 2 := by
    have original := shell_plane P 1 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((40 : ℚ) : ℝ)*P.X 1≤radiusAt P 2 at original
    push_cast at original
    linarith only [original]
  have q2772 := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (2:Fin 16)) (radiusAt_bounds P 2).1 (show (0:ℝ)≤radiusAt P 2 from (radiusAt_bounds P 2).1)
    (box_of_inUnitDisk P t _ (node_mem P 2))
    (show (((1943/20000) : ℚ) : ℝ)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(((459/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨a4,a5⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((24944747/25000000) : ℚ) by dsimp [data]; norm_num] at q2772
  change -(((39667667/50000000) : ℚ) : ℝ)*z2.1-(((30438071/50000000) : ℚ) : ℝ)*z2.2+(((24944747/25000000) : ℚ) : ℝ)*radiusAt P 2+0*((((6243927/6250000) : ℚ) : ℝ)+((((24944747/25000000) : ℚ) : ℝ)-(((6243927/6250000) : ℚ) : ℝ))/((((459/4000) : ℚ) : ℝ)-(((1943/20000) : ℚ) : ℝ))*(theta P Finset.univ 2-(((1943/20000) : ℚ) : ℝ))-(((24944747/25000000) : ℚ) : ℝ))≤32/10^8 at q2772
  push_cast at q2772
  norm_num at q2772
  have q2792 : (920939/1000000)+9*P.arc 1+1≤radiusAt P 3 := by
    have h := witness_plane P 1 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at h
    push_cast at h
    linarith only [h]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2255 (by norm_num : (0 : ℝ) ≤ (32313/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2256 (by norm_num : (0 : ℝ) ≤ (543/5000000)))
      (mul_le_mul_of_nonneg_left q2301 (by norm_num : (0 : ℝ) ≤ (11103/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2359 (by norm_num : (0 : ℝ) ≤ (134803/5000000)))
      (mul_le_mul_of_nonneg_left q2399 (by norm_num : (0 : ℝ) ≤ (77417/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2458 (by norm_num : (0 : ℝ) ≤ (5643/2000000)))
      (mul_le_mul_of_nonneg_left q2459 (by norm_num : (0 : ℝ) ≤ (52697/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2507 (by norm_num : (0 : ℝ) ≤ (20289/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2567 (by norm_num : (0 : ℝ) ≤ (24491/1250000)))
      (mul_le_mul_of_nonneg_left q2667 (by norm_num : (0 : ℝ) ≤ (105083/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2673 (by norm_num : (0 : ℝ) ≤ (212071/10000000)))
      (mul_le_mul_of_nonneg_left q2718 (by norm_num : (0 : ℝ) ≤ (1853/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2772 (by norm_num : (0 : ℝ) ≤ (743/2000000)))
      (mul_le_mul_of_nonneg_left q2792 (by norm_num : (0 : ℝ) ≤ (170519/10000000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((148253/10000000)*P.Y 1 + (18531/1250000)*P.X 2 + (1853/125000)*P.Y 2 + (1853/125000)*P.X 3 + (1853/125000)*P.X 4 + (21179/625000)*P.arc 1 + (60401/312500)*P.arc 2 + (936767/5000000)*P.arc 3 + (1853/312500)*P.arc 4 + (-9056533350641/1000000000000000)*(place P t (node P 3)).1 + (-3635976622139/250000000000000)*(place P t (node P 3)).2 + (-1387099986129/500000000000000)*(place P t (node P 4)).2 + (2696731862867/250000000000000)*(place P t (node P 5)).1 + (-6510486659957/250000000000000)*(place P t (node P 5)).2 + (131981480487/250000000000000)*(place P t (node P 6)).1 + (-131981480487/250000000000000)*(place P t (node P 6)).2 + (292038319433/15625000000000)*(place P t (node P 7)).1 + (-120966232223/15625000000000)*(place P t (node P 7)).2 + (17051885539703/1000000000000000)*radiusAt P 3 + (22152771/250000000000000)*radiusAt P 4 + (-744419/50000000000000)*radiusAt P 5 + (37486279/500000000000000)*radiusAt P 6 + (69/25000000000)*radiusAt P 7 + (-1853/5000000)*radiusAt P 8) ≤ (-23509255102683/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000.bounds P domain
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  have q2803 := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (3:Fin 16)) (radiusAt_bounds P 3).1 (show (0:ℝ)≤radiusAt P 3 from (radiusAt_bounds P 3).1)
    (box_of_inUnitDisk P t _ (node_mem P 3))
    (show (((16287/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17687/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a6,a7⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((9810459/10000000) : ℚ) by dsimp [data]; norm_num] at q2803
  change -(((30438071/50000000) : ℚ) : ℝ)*z3.1-(((39667667/50000000) : ℚ) : ℝ)*z3.2+(((9810459/10000000) : ℚ) : ℝ)*radiusAt P 3+0*((((4971381/5000000) : ℚ) : ℝ)+((((9810459/10000000) : ℚ) : ℝ)-(((4971381/5000000) : ℚ) : ℝ))/((((17687/100000) : ℚ) : ℝ)-(((16287/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((16287/100000) : ℚ) : ℝ))-(((9810459/10000000) : ℚ) : ℝ))≤32/10^8 at q2803
  push_cast at q2803
  norm_num at q2803
  have q2804 := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (3:Fin 16)) (radiusAt_bounds P 3).1 (show (0:ℝ)≤radiusAt P 3 from (radiusAt_bounds P 3).1)
    (box_of_inUnitDisk P t _ (node_mem P 3))
    (show (((16287/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17687/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a6,a7⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((99794569/100000000) : ℚ) by dsimp [data]; norm_num] at q2804
  change -(((49999999/100000000) : ℚ) : ℝ)*z3.1-(((4330127/5000000) : ℚ) : ℝ)*z3.2+(((99794569/100000000) : ℚ) : ℝ)*radiusAt P 3+0*((((99971547/100000000) : ℚ) : ℝ)+((((99794569/100000000) : ℚ) : ℝ)-(((99971547/100000000) : ℚ) : ℝ))/((((17687/100000) : ℚ) : ℝ)-(((16287/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((16287/100000) : ℚ) : ℝ))-(((99794569/100000000) : ℚ) : ℝ))≤32/10^8 at q2804
  push_cast at q2804
  norm_num at q2804
  have q2835 : (-260857/1000000)+9*P.arc 2+24*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2875 : (367569/1000000)+16*P.arc 1+7*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2903 := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show (0:ℝ)≤radiusAt P 4 from (radiusAt_bounds P 4).1)
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((4469/20000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((24197/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((49305901/50000000) : ℚ) by dsimp [data]; norm_num] at q2903
  change -((0 : ℚ) : ℝ)*z4.1-(((99999999/100000000) : ℚ) : ℝ)*z4.2+(((49305901/50000000) : ℚ) : ℝ)*radiusAt P 4+0*((((49305901/50000000) : ℚ) : ℝ)+((((49936373/50000000) : ℚ) : ℝ)-(((49305901/50000000) : ℚ) : ℝ))/((((24197/100000) : ℚ) : ℝ)-(((4469/20000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((4469/20000) : ℚ) : ℝ))-(((49305901/50000000) : ℚ) : ℝ))≤32/10^8 at q2903
  push_cast at q2903
  norm_num at q2903
  have q2915 : (1122089/1000000)+4*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2916 : (920939/1000000)+9*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2932 := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (5:Fin 16)) (radiusAt_bounds P 5).1 (show (0:ℝ)≤radiusAt P 5 from (radiusAt_bounds P 5).1)
    (box_of_inUnitDisk P t _ (node_mem P 5))
    (show (((29207/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7739/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨a10,a11⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((19835449/20000000) : ℚ) by dsimp [data]; norm_num] at q2932
  change -(((-38268343/100000000) : ℚ) : ℝ)*z5.1-(((92387953/100000000) : ℚ) : ℝ)*z5.2+(((19835449/20000000) : ℚ) : ℝ)*radiusAt P 5+0*((((19835449/20000000) : ℚ) : ℝ)+((((49991469/50000000) : ℚ) : ℝ)-(((19835449/20000000) : ℚ) : ℝ))/((((7739/25000) : ℚ) : ℝ)-(((29207/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((29207/100000) : ℚ) : ℝ))-(((19835449/20000000) : ℚ) : ℝ))≤32/10^8 at q2932
  push_cast at q2932
  norm_num at q2932
  have q2967 : (-815121/500000)+16*P.arc 3+40*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q3003 : (-815121/500000)+16*P.arc 2+40*P.Y 2≤radiusAt P 6 := by
    have original := shell_plane P 3 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.Y 2≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q3027 := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((17799/50000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((2373/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((99286763/100000000) : ℚ) by dsimp [data]; norm_num] at q3027
  change -(((-35355339/50000000) : ℚ) : ℝ)*z6.1-(((35355339/50000000) : ℚ) : ℝ)*z6.2+(((99286763/100000000) : ℚ) : ℝ)*radiusAt P 6+0*((((99286763/100000000) : ℚ) : ℝ)+((((99956769/100000000) : ℚ) : ℝ)-(((99286763/100000000) : ℚ) : ℝ))/((((2373/6250) : ℚ) : ℝ)-(((17799/50000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((17799/50000) : ℚ) : ℝ))-(((99286763/100000000) : ℚ) : ℝ))≤32/10^8 at q3027
  push_cast at q3027
  norm_num at q3027
  have q3041 : (920939/1000000)+9*P.arc 3+1≤radiusAt P 7 := by
    have h := witness_plane P 3 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at h
    push_cast at h
    linarith only [h]
  have q3056 := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (7:Fin 16)) (radiusAt_bounds P 7).1 (show (0:ℝ)≤radiusAt P 7 from (radiusAt_bounds P 7).1)
    (box_of_inUnitDisk P t _ (node_mem P 7))
    (show (((8481/20000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((44347/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a14,a15⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((159429/160000) : ℚ) by dsimp [data]; norm_num] at q3056
  change -(((-92387953/100000000) : ℚ) : ℝ)*z7.1-(((38268343/100000000) : ℚ) : ℝ)*z7.2+(((159429/160000) : ℚ) : ℝ)*radiusAt P 7+0*((((159429/160000) : ℚ) : ℝ)+((((19985931/20000000) : ℚ) : ℝ)-(((159429/160000) : ℚ) : ℝ))/((((44347/100000) : ℚ) : ℝ)-(((8481/20000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((8481/20000) : ℚ) : ℝ))-(((159429/160000) : ℚ) : ℝ))≤32/10^8 at q3056
  push_cast at q3056
  norm_num at q3056
  have q3091 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2803 (by norm_num : (0 : ℝ) ≤ (10941/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2804 (by norm_num : (0 : ℝ) ≤ (127847/10000000)))
      (mul_le_mul_of_nonneg_left q2835 (by norm_num : (0 : ℝ) ≤ (6177/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2875 (by norm_num : (0 : ℝ) ≤ (21179/10000000)))
      (mul_le_mul_of_nonneg_left q2903 (by norm_num : (0 : ℝ) ≤ (13871/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2915 (by norm_num : (0 : ℝ) ≤ (69807/5000000)))
      (mul_le_mul_of_nonneg_left q2916 (by norm_num : (0 : ℝ) ≤ (139943/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2932 (by norm_num : (0 : ℝ) ≤ (70469/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2967 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))
      (mul_le_mul_of_nonneg_left q3003 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3027 (by norm_num : (0 : ℝ) ≤ (3733/5000000)))
      (mul_le_mul_of_nonneg_left q3041 (by norm_num : (0 : ℝ) ≤ (100791/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3056 (by norm_num : (0 : ℝ) ≤ (3161/156250)))
      (mul_le_mul_of_nonneg_left q3091 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1853/125000)*P.Y 3 + (1853/125000)*P.Y 4 + (1853/125000)*P.X 5 + (18531/1250000)*P.Y 5 + (148253/10000000)*P.X 6 + (1853/312500)*P.arc 3 + (936767/5000000)*P.arc 4 + (60401/312500)*P.arc 5 + (374707/2000000)*P.arc 6 + (92899999071/125000000000000)*(place P t (node P 8)).1 + (292038319433/15625000000000)*(place P t (node P 9)).1 + (120966232223/15625000000000)*(place P t (node P 9)).2 + (131981480487/250000000000000)*(place P t (node P 10)).1 + (131981480487/250000000000000)*(place P t (node P 10)).2 + (2696731862867/250000000000000)*(place P t (node P 11)).1 + (6510486659957/250000000000000)*(place P t (node P 11)).2 + (1387099986129/500000000000000)*(place P t (node P 12)).2 + (23166294299/62500000000000)*radiusAt P 8 + (69/25000000000)*radiusAt P 9 + (37486279/500000000000000)*radiusAt P 10 + (-744419/50000000000000)*radiusAt P 11 + (22152771/250000000000000)*radiusAt P 12 + (-170519/10000000)*radiusAt P 13) ≤ (-792454283741/6250000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000.bounds P domain
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  have q3127 : (-815121/500000)+16*P.arc 3+40*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q3151 := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((977/2000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((1023/2000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((49869531/50000000) : ℚ) by dsimp [data]; norm_num] at q3151
  change -(((-99999999/100000000) : ℚ) : ℝ)*z8.1-((0 : ℚ) : ℝ)*z8.2+(((49869531/50000000) : ℚ) : ℝ)*radiusAt P 8+0*((((49869531/50000000) : ℚ) : ℝ)+((((49869531/50000000) : ℚ) : ℝ)-(((49869531/50000000) : ℚ) : ℝ))/((((1023/2000) : ℚ) : ℝ)-(((977/2000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((977/2000) : ℚ) : ℝ))-(((49869531/50000000) : ℚ) : ℝ))≤32/10^8 at q3151
  push_cast at q3151
  norm_num at q3151
  have q3165 : (920939/1000000)+9*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q3180 := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show (0:ℝ)≤radiusAt P 9 from (radiusAt_bounds P 9).1)
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((55653/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((11519/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((159429/160000) : ℚ) by dsimp [data]; norm_num] at q3180
  change -(((-92387953/100000000) : ℚ) : ℝ)*z9.1-(((-38268343/100000000) : ℚ) : ℝ)*z9.2+(((159429/160000) : ℚ) : ℝ)*radiusAt P 9+0*((((19985931/20000000) : ℚ) : ℝ)+((((159429/160000) : ℚ) : ℝ)-(((19985931/20000000) : ℚ) : ℝ))/((((11519/20000) : ℚ) : ℝ)-(((55653/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55653/100000) : ℚ) : ℝ))-(((159429/160000) : ℚ) : ℝ))≤32/10^8 at q3180
  push_cast at q3180
  norm_num at q3180
  have q3215 : (-815121/500000)+16*P.arc 5+40*P.X 5≤radiusAt P 10 := by
    have original := shell_plane P 5 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.X 5≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3251 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3275 := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((3877/6250) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((32201/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((99286763/100000000) : ℚ) by dsimp [data]; norm_num] at q3275
  change -(((-35355339/50000000) : ℚ) : ℝ)*z10.1-(((-35355339/50000000) : ℚ) : ℝ)*z10.2+(((99286763/100000000) : ℚ) : ℝ)*radiusAt P 10+0*((((99956769/100000000) : ℚ) : ℝ)+((((99286763/100000000) : ℚ) : ℝ)-(((99956769/100000000) : ℚ) : ℝ))/((((32201/50000) : ℚ) : ℝ)-(((3877/6250) : ℚ) : ℝ))*(theta P Finset.univ 10-(((3877/6250) : ℚ) : ℝ))-(((99286763/100000000) : ℚ) : ℝ))≤32/10^8 at q3275
  push_cast at q3275
  norm_num at q3275
  have q3288 : (1122089/1000000)+4*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3289 : (920939/1000000)+9*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3304 := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show (0:ℝ)≤radiusAt P 11 from (radiusAt_bounds P 11).1)
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((17261/25000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70793/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((19835449/20000000) : ℚ) by dsimp [data]; norm_num] at q3304
  change -(((-38268343/100000000) : ℚ) : ℝ)*z11.1-(((-92387953/100000000) : ℚ) : ℝ)*z11.2+(((19835449/20000000) : ℚ) : ℝ)*radiusAt P 11+0*((((49991469/50000000) : ℚ) : ℝ)+((((19835449/20000000) : ℚ) : ℝ)-(((49991469/50000000) : ℚ) : ℝ))/((((70793/100000) : ℚ) : ℝ)-(((17261/25000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((17261/25000) : ℚ) : ℝ))-(((19835449/20000000) : ℚ) : ℝ))≤32/10^8 at q3304
  push_cast at q3304
  norm_num at q3304
  have q3337 : (367569/1000000)+16*P.arc 6+7*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((7 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3369 : (-260857/1000000)+9*P.arc 5+24*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+((24 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3400 := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((75803/100000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((15531/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((49305901/50000000) : ℚ) by dsimp [data]; norm_num] at q3400
  change -((0 : ℚ) : ℝ)*z12.1-(((-99999999/100000000) : ℚ) : ℝ)*z12.2+(((49305901/50000000) : ℚ) : ℝ)*radiusAt P 12+0*((((49936373/50000000) : ℚ) : ℝ)+((((49305901/50000000) : ℚ) : ℝ)-(((49936373/50000000) : ℚ) : ℝ))/((((15531/20000) : ℚ) : ℝ)-(((75803/100000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((75803/100000) : ℚ) : ℝ))-(((49305901/50000000) : ℚ) : ℝ))≤32/10^8 at q3400
  push_cast at q3400
  norm_num at q3400
  have q3414 : (920939/1000000)+9*P.arc 6+1≤radiusAt P 13 := by
    have h := witness_plane P 6 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at h
    push_cast at h
    linarith only [h]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3127 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3151 (by norm_num : (0 : ℝ) ≤ (929/1250000)))
      (mul_le_mul_of_nonneg_left q3165 (by norm_num : (0 : ℝ) ≤ (100791/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3180 (by norm_num : (0 : ℝ) ≤ (3161/156250)))
      (mul_le_mul_of_nonneg_left q3215 (by norm_num : (0 : ℝ) ≤ (1853/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3251 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))
      (mul_le_mul_of_nonneg_left q3275 (by norm_num : (0 : ℝ) ≤ (3733/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3288 (by norm_num : (0 : ℝ) ≤ (69807/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3289 (by norm_num : (0 : ℝ) ≤ (139943/10000000)))
      (mul_le_mul_of_nonneg_left q3304 (by norm_num : (0 : ℝ) ≤ (70469/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3337 (by norm_num : (0 : ℝ) ≤ (21179/10000000)))
      (mul_le_mul_of_nonneg_left q3369 (by norm_num : (0 : ℝ) ≤ (6177/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3400 (by norm_num : (0 : ℝ) ≤ (13871/5000000)))
      (mul_le_mul_of_nonneg_left q3414 (by norm_num : (0 : ℝ) ≤ (170519/10000000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1/625000)*P.X 1 + (3/10000000)*P.Y 1 + (1/1250000)*P.X 2 + (1/625000)*P.Y 2 + (1/625000)*P.X 3 + (1/625000)*P.Y 3 + (1/625000)*P.X 4 + (1853/125000)*P.Y 6 + (1853/312500)*P.arc 6 + (64369/625000)*P.arc 7 + (-9056533350641/1000000000000000)*(place P t (node P 13)).1 + (3635976622139/250000000000000)*(place P t (node P 13)).2 + (-29473076581/100000000000000)*(place P t (node P 14)).1 + (22615486753/100000000000000)*(place P t (node P 14)).2 + (-10512835145253/500000000000000)*(place P t (node P 15)).1 + (2768081963949/1000000000000000)*(place P t (node P 15)).2 + (17051885539703/1000000000000000)*radiusAt P 13 + (3947021/50000000000000)*radiusAt P 14 + (32884841/1000000000000000)*radiusAt P 15) ≤ (-16212316778311/375000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block000.bounds P domain
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have q3433 := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show (0:ℝ)≤radiusAt P 13 from (radiusAt_bounds P 13).1)
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((82313/100000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((83713/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((99794569/100000000) : ℚ) by dsimp [data]; norm_num] at q3433
  change -(((49999999/100000000) : ℚ) : ℝ)*z13.1-(((-4330127/5000000) : ℚ) : ℝ)*z13.2+(((99794569/100000000) : ℚ) : ℝ)*radiusAt P 13+0*((((99794569/100000000) : ℚ) : ℝ)+((((99971547/100000000) : ℚ) : ℝ)-(((99794569/100000000) : ℚ) : ℝ))/((((83713/100000) : ℚ) : ℝ)-(((82313/100000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((82313/100000) : ℚ) : ℝ))-(((99794569/100000000) : ℚ) : ℝ))≤32/10^8 at q3433
  push_cast at q3433
  norm_num at q3433
  have q3434 := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show (0:ℝ)≤radiusAt P 13 from (radiusAt_bounds P 13).1)
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((82313/100000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((83713/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((9810459/10000000) : ℚ) by dsimp [data]; norm_num] at q3434
  change -(((30438071/50000000) : ℚ) : ℝ)*z13.1-(((-39667667/50000000) : ℚ) : ℝ)*z13.2+(((9810459/10000000) : ℚ) : ℝ)*radiusAt P 13+0*((((9810459/10000000) : ℚ) : ℝ)+((((4971381/5000000) : ℚ) : ℝ)-(((9810459/10000000) : ℚ) : ℝ))/((((83713/100000) : ℚ) : ℝ)-(((82313/100000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((82313/100000) : ℚ) : ℝ))-(((9810459/10000000) : ℚ) : ℝ))≤32/10^8 at q3434
  push_cast at q3434
  norm_num at q3434
  have q3500 : (-815121/500000)+16*P.arc 6+40*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3531 := B16.Plane.Short.Sector.sound _ (row_checked ⟨15,by decide⟩)
    (gauge (14:Fin 16)) (radiusAt_bounds P 14).1 (show (0:ℝ)≤radiusAt P 14 from (radiusAt_bounds P 14).1)
    (box_of_inUnitDisk P t _ (node_mem P 14))
    (show (((3541/4000) : ℚ) : ℝ)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(((18057/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a28,a29⟩)
  rw [show min (data.get ⟨15,by decide⟩).first (data.get ⟨15,by decide⟩).last = ((24944747/25000000) : ℚ) by dsimp [data]; norm_num] at q3531
  change -(((39667667/50000000) : ℚ) : ℝ)*z14.1-(((-30438071/50000000) : ℚ) : ℝ)*z14.2+(((24944747/25000000) : ℚ) : ℝ)*radiusAt P 14+0*((((24944747/25000000) : ℚ) : ℝ)+((((6243927/6250000) : ℚ) : ℝ)-(((24944747/25000000) : ℚ) : ℝ))/((((18057/20000) : ℚ) : ℝ)-(((3541/4000) : ℚ) : ℝ))*(theta P Finset.univ 14-(((3541/4000) : ℚ) : ℝ))-(((24944747/25000000) : ℚ) : ℝ))≤32/10^8 at q3531
  push_cast at q3531
  norm_num at q3531
  have q3537 : (1122089/1000000)+4*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3538 : (920939/1000000)+9*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3564 := B16.Plane.Short.Sector.sound _ (row_checked ⟨16,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show (0:ℝ)≤radiusAt P 15 from (radiusAt_bounds P 15).1)
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((47891/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((48823/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨16,by decide⟩).first (data.get ⟨16,by decide⟩).last = ((99101871/100000000) : ℚ) by dsimp [data]; norm_num] at q3564
  change -(((49572243/50000000) : ℚ) : ℝ)*z15.1-(((-13052619/100000000) : ℚ) : ℝ)*z15.2+(((99101871/100000000) : ℚ) : ℝ)*radiusAt P 15+0*((((99101871/100000000) : ℚ) : ℝ)+((((99985539/100000000) : ℚ) : ℝ)-(((99101871/100000000) : ℚ) : ℝ))/((((48823/50000) : ℚ) : ℝ)-(((47891/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47891/50000) : ℚ) : ℝ))-(((99101871/100000000) : ℚ) : ℝ))≤32/10^8 at q3564
  push_cast at q3564
  norm_num at q3564
  have pos2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have pos3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have pos4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]
  have pos5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have pos6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have pos7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3433 (by norm_num : (0 : ℝ) ≤ (127847/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3434 (by norm_num : (0 : ℝ) ≤ (10941/2500000)))
      (mul_le_mul_of_nonneg_left q3500 (by norm_num : (0 : ℝ) ≤ (1853/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3531 (by norm_num : (0 : ℝ) ≤ (743/2000000)))
      (mul_le_mul_of_nonneg_left q3537 (by norm_num : (0 : ℝ) ≤ (86159/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3538 (by norm_num : (0 : ℝ) ≤ (4731/1250000)))
      (mul_le_mul_of_nonneg_left q3564 (by norm_num : (0 : ℝ) ≤ (212071/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos2 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos3 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left pos4 (by norm_num : (0 : ℝ) ≤ (1/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos5 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left pos6 (by norm_num : (0 : ℝ) ≤ (1/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos7 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (1/625000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1/625000)*P.Y 4 + (1/625000)*P.X 5 + (1/1250000)*P.Y 5 + (3/10000000)*P.X 6 + (1/625000)*P.Y 6 + (9/10000000)*P.arc 1 + (1/1250000)*P.arc 2 + (1/1000000)*P.arc 3 + (1/1000000)*P.arc 4 + (1/1250000)*P.arc 5 + (9/10000000)*P.arc 6 + (7/15625000)*P.arc 7 + (-3314279/125000000000000)*(place P t (node P 0)).1 + (3957271/500000000000000)*(place P t (node P 1)).1) ≤ (8349991961/7500000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  have pos9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have pos10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have pos11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have pos12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have pos13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]
  have pos16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have pos17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]
  have pos18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have pos19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have pos20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have pos21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]
  have pos22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have neg23 : -z0.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).1).1]
  have pos25 : z1.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).1).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos9 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos10 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left pos11 (by norm_num : (0 : ℝ) ≤ (1/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos12 (by norm_num : (0 : ℝ) ≤ (3/10000000)))
      (mul_le_mul_of_nonneg_left pos13 (by norm_num : (0 : ℝ) ≤ (1/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos16 (by norm_num : (0 : ℝ) ≤ (9/10000000)))
      (mul_le_mul_of_nonneg_left pos17 (by norm_num : (0 : ℝ) ≤ (1/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos18 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos19 (by norm_num : (0 : ℝ) ≤ (1/1000000)))
      (mul_le_mul_of_nonneg_left pos20 (by norm_num : (0 : ℝ) ≤ (1/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos21 (by norm_num : (0 : ℝ) ≤ (9/10000000)))
      (mul_le_mul_of_nonneg_left pos22 (by norm_num : (0 : ℝ) ≤ (7/15625000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg23 (by norm_num : (0 : ℝ) ≤ (3314279/125000000000000)))
      (mul_le_mul_of_nonneg_left pos25 (by norm_num : (0 : ℝ) ≤ (3957271/500000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-2103883/1000000000000000)*(place P t (node P 1)).2 + (60390821/1000000000000000)*(place P t (node P 2)).1 + (-254619/12500000000000)*(place P t (node P 2)).2 + (-7016943/500000000000000)*(place P t (node P 3)).1 + (330721/5000000000000)*(place P t (node P 3)).2 + (4811539/1000000000000000)*(place P t (node P 4)).1 + (-648731/1000000000000000)*(place P t (node P 4)).2 + (6605607/250000000000000)*(place P t (node P 5)).1 + (3638409/100000000000000)*(place P t (node P 5)).2 + (1963877/1000000000000000)*(place P t (node P 6)).1 + (-2491559/50000000000000)*(place P t (node P 6)).2 + (-30485839/1000000000000000)*(place P t (node P 7)).1 + (-21372819/500000000000000)*(place P t (node P 7)).2 + (-53386159/1000000000000000)*(place P t (node P 8)).1) ≤ (409721791/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  have neg26 : -z1.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).2).1]
  have pos27 : z2.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 2)).1).2]
  have neg28 : -z2.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 2)).2).1]
  have neg29 : -z3.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 3)).1).1]
  have pos30 : z3.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 3)).2).2]
  have pos31 : z4.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).1).2]
  have neg32 : -z4.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).2).1]
  have pos33 : z5.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).1).2]
  have pos34 : z5.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).2).2]
  have pos35 : z6.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).1).2]
  have neg36 : -z6.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).2).1]
  have neg37 : -z7.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).1).1]
  have neg38 : -z7.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).2).1]
  have neg39 : -z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg26 (by norm_num : (0 : ℝ) ≤ (2103883/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos27 (by norm_num : (0 : ℝ) ≤ (60390821/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg28 (by norm_num : (0 : ℝ) ≤ (254619/12500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg29 (by norm_num : (0 : ℝ) ≤ (7016943/500000000000000)))
      (mul_le_mul_of_nonneg_left pos30 (by norm_num : (0 : ℝ) ≤ (330721/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos31 (by norm_num : (0 : ℝ) ≤ (4811539/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg32 (by norm_num : (0 : ℝ) ≤ (648731/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos33 (by norm_num : (0 : ℝ) ≤ (6605607/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos34 (by norm_num : (0 : ℝ) ≤ (3638409/100000000000000)))
      (mul_le_mul_of_nonneg_left pos35 (by norm_num : (0 : ℝ) ≤ (1963877/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg36 (by norm_num : (0 : ℝ) ≤ (2491559/50000000000000)))
      (mul_le_mul_of_nonneg_left neg37 (by norm_num : (0 : ℝ) ≤ (30485839/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg38 (by norm_num : (0 : ℝ) ≤ (21372819/500000000000000)))
      (mul_le_mul_of_nonneg_left neg39 (by norm_num : (0 : ℝ) ≤ (53386159/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((7244677/250000000000000)*(place P t (node P 8)).2 + (-9408299/1000000000000000)*(place P t (node P 9)).1 + (-673819/125000000000000)*(place P t (node P 9)).2 + (-28691003/500000000000000)*(place P t (node P 10)).1 + (5579417/1000000000000000)*(place P t (node P 10)).2 + (6605607/250000000000000)*(place P t (node P 11)).1 + (-3638409/100000000000000)*(place P t (node P 11)).2 + (4811539/1000000000000000)*(place P t (node P 12)).1 + (648731/1000000000000000)*(place P t (node P 12)).2 + (-7016943/500000000000000)*(place P t (node P 13)).1 + (-330721/5000000000000)*(place P t (node P 13)).2 + (60390821/1000000000000000)*(place P t (node P 14)).1 + (254619/12500000000000)*(place P t (node P 14)).2 + (3957271/500000000000000)*(place P t (node P 15)).1) ≤ (343858739/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have pos40 : z8.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).2).2]
  have neg41 : -z9.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).1).1]
  have neg42 : -z9.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).2).1]
  have neg43 : -z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).1]
  have pos44 : z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).2]
  have pos45 : z11.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).1).2]
  have neg46 : -z11.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).2).1]
  have pos47 : z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).2]
  have pos48 : z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).2]
  have neg49 : -z13.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).1).1]
  have neg50 : -z13.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).2).1]
  have pos51 : z14.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).1).2]
  have pos52 : z14.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).2).2]
  have pos53 : z15.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).1).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos40 (by norm_num : (0 : ℝ) ≤ (7244677/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg41 (by norm_num : (0 : ℝ) ≤ (9408299/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg42 (by norm_num : (0 : ℝ) ≤ (673819/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg43 (by norm_num : (0 : ℝ) ≤ (28691003/500000000000000)))
      (mul_le_mul_of_nonneg_left pos44 (by norm_num : (0 : ℝ) ≤ (5579417/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos45 (by norm_num : (0 : ℝ) ≤ (6605607/250000000000000)))
      (mul_le_mul_of_nonneg_left neg46 (by norm_num : (0 : ℝ) ≤ (3638409/100000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos47 (by norm_num : (0 : ℝ) ≤ (4811539/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos48 (by norm_num : (0 : ℝ) ≤ (648731/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg49 (by norm_num : (0 : ℝ) ≤ (7016943/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg50 (by norm_num : (0 : ℝ) ≤ (330721/5000000000000)))
      (mul_le_mul_of_nonneg_left pos51 (by norm_num : (0 : ℝ) ≤ (60390821/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos52 (by norm_num : (0 : ℝ) ≤ (254619/12500000000000)))
      (mul_le_mul_of_nonneg_left pos53 (by norm_num : (0 : ℝ) ≤ (3957271/500000000000000)))))))
  linarith only [chunk_sum]

private theorem part9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((2103883/1000000000000000)*(place P t (node P 15)).2 + (-7169881/100000000000000)*(place P t (C.center (P.site 8))).1 + (-3712913/500000000000000)*(place P t (C.center (P.site 8))).2 + (36342007/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (36642503/1000000000000000)*(place P t (face P (f1 P key)).witness).2 + (36342007/1000000000000000)*(place P t (face P (f3 P key)).witness).1 + (-36642503/1000000000000000)*(place P t (face P (f3 P key)).witness).2 + (-118191/50000000000000)*(place P t (face P (f5 P key)).witness).1 + (39544983/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (15691869/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (3911261/125000000000000)*(place P t (face P (f6 P key)).witness).2 + (-32884841/1000000000000000)*radiusAt P 1 + (-3947021/50000000000000)*radiusAt P 2 + (14460297/1000000000000000)*radiusAt P 3) ≤ (377624203/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z20 := place P t (face P (f3 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  have pos54 : z15.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).2).2]
  have neg55 : -z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).1]
  have neg56 : -z16.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).2).1]
  have pos59 : z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).2]
  have pos60 : z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).2]
  have pos63 : z20.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).1).2]
  have neg64 : -z20.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).2).1]
  have neg67 : -z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).1]
  have pos68 : z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).2]
  have pos69 : z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).2]
  have pos70 : z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).2]
  have neg74 : -radiusAt P 1≤0 := by linarith only [(radiusAt_bounds P 1).1]
  have neg75 : -radiusAt P 2≤0 := by linarith only [(radiusAt_bounds P 2).1]
  have pos76 : radiusAt P 3≤5 := by linarith only [(radiusAt_bounds P 3).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos54 (by norm_num : (0 : ℝ) ≤ (2103883/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg55 (by norm_num : (0 : ℝ) ≤ (7169881/100000000000000)))
      (mul_le_mul_of_nonneg_left neg56 (by norm_num : (0 : ℝ) ≤ (3712913/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos59 (by norm_num : (0 : ℝ) ≤ (36342007/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos60 (by norm_num : (0 : ℝ) ≤ (36642503/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos63 (by norm_num : (0 : ℝ) ≤ (36342007/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg64 (by norm_num : (0 : ℝ) ≤ (36642503/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg67 (by norm_num : (0 : ℝ) ≤ (118191/50000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos68 (by norm_num : (0 : ℝ) ≤ (39544983/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos69 (by norm_num : (0 : ℝ) ≤ (15691869/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos70 (by norm_num : (0 : ℝ) ≤ (3911261/125000000000000)))
      (mul_le_mul_of_nonneg_left neg74 (by norm_num : (0 : ℝ) ≤ (32884841/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg75 (by norm_num : (0 : ℝ) ≤ (3947021/50000000000000)))
      (mul_le_mul_of_nonneg_left pos76 (by norm_num : (0 : ℝ) ≤ (14460297/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-22152771/250000000000000)*radiusAt P 4 + (744419/50000000000000)*radiusAt P 5 + (-37486279/500000000000000)*radiusAt P 6 + (-69/25000000000)*radiusAt P 7 + (-3794299/62500000000000)*radiusAt P 8 + (-69/25000000000)*radiusAt P 9 + (-37486279/500000000000000)*radiusAt P 10 + (744419/50000000000000)*radiusAt P 11 + (-22152771/250000000000000)*radiusAt P 12 + (14460297/1000000000000000)*radiusAt P 13 + (-3947021/50000000000000)*radiusAt P 14 + (-32884841/1000000000000000)*radiusAt P 15) ≤ (44237057/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg77 : -radiusAt P 4≤0 := by linarith only [(radiusAt_bounds P 4).1]
  have pos78 : radiusAt P 5≤5 := by linarith only [(radiusAt_bounds P 5).2]
  have neg79 : -radiusAt P 6≤0 := by linarith only [(radiusAt_bounds P 6).1]
  have neg80 : -radiusAt P 7≤0 := by linarith only [(radiusAt_bounds P 7).1]
  have neg81 : -radiusAt P 8≤0 := by linarith only [(radiusAt_bounds P 8).1]
  have neg82 : -radiusAt P 9≤0 := by linarith only [(radiusAt_bounds P 9).1]
  have neg83 : -radiusAt P 10≤0 := by linarith only [(radiusAt_bounds P 10).1]
  have pos84 : radiusAt P 11≤5 := by linarith only [(radiusAt_bounds P 11).2]
  have neg85 : -radiusAt P 12≤0 := by linarith only [(radiusAt_bounds P 12).1]
  have pos86 : radiusAt P 13≤5 := by linarith only [(radiusAt_bounds P 13).2]
  have neg87 : -radiusAt P 14≤0 := by linarith only [(radiusAt_bounds P 14).1]
  have neg88 : -radiusAt P 15≤0 := by linarith only [(radiusAt_bounds P 15).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg77 (by norm_num : (0 : ℝ) ≤ (22152771/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos78 (by norm_num : (0 : ℝ) ≤ (744419/50000000000000)))
      (mul_le_mul_of_nonneg_left neg79 (by norm_num : (0 : ℝ) ≤ (37486279/500000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left neg80 (by norm_num : (0 : ℝ) ≤ (69/25000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg81 (by norm_num : (0 : ℝ) ≤ (3794299/62500000000000)))
      (mul_le_mul_of_nonneg_left neg82 (by norm_num : (0 : ℝ) ≤ (69/25000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg83 (by norm_num : (0 : ℝ) ≤ (37486279/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos84 (by norm_num : (0 : ℝ) ≤ (744419/50000000000000)))
      (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (22152771/250000000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left pos86 (by norm_num : (0 : ℝ) ≤ (14460297/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg87 (by norm_num : (0 : ℝ) ≤ (3947021/50000000000000)))
      (mul_le_mul_of_nonneg_left neg88 (by norm_num : (0 : ℝ) ≤ (32884841/1000000000000000)))))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=17) (hm : P.repeats={0}) : False := by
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

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block004
