module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B15.K8.One.Plane.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block005
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-22017536440103/2500000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B16.Plane B16.Plane.Short DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨(5/48), (39667667/50000000), (30438071/50000000), (15537/100000), (17797/100000), (47434647/50000000), (2235987/2500000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (2121/10000), (24269/100000), (24856401/25000000), (3985569/4000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (28161/100000), (1937/6250), (9980043/10000000), (99343041/100000000)⟩,
  ⟨(17/48), (-30438071/50000000), (39667667/50000000), (34639/100000), (19009/50000), (99880647/100000000), (98667231/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (41551/100000), (44387/100000), (3095219/3125000), (19983983/20000000)⟩,
  ⟨(1/2), (-99999999/100000000), 0, (47949/100000), (1603/3125), (49585399/50000000), (622929/625000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (54939/100000), (28817/50000), (99660929/100000000), (49811071/50000000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (61367/100000), (64527/100000), (24936679/25000000), (19838013/20000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (171/250), (14169/20000), (4998791/5000000), (99134891/100000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (74849/100000), (77739/100000), (99016187/100000000), (99915153/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (20467/25000), (41971/50000), (49788229/50000000), (624543/625000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (8827/10000), (90843/100000), (49829861/50000000), (99686949/100000000)⟩,
  ⟨(47/48), (49572243/50000000), (-13052619/100000000), (47779/50000), (97951/100000), (19780771/20000000), (99999767/100000000)⟩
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
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) : P.Profile [0] (some 0) := by
  refine ⟨?_,hm⟩
  intro i hi
  change B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [B16.Roles.ear, B16.Roles.faces]; decide +kernel)

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-16861/625000)*P.Y 1 + (-16861/625000)*P.X 2 + (-16861/625000)*P.Y 2 + (-16861/625000)*P.X 3 + (-16861/625000)*P.Y 3 + (-16861/625000)*P.X 4 + (-16861/625000)*P.Y 4 + (-16861/625000)*P.X 5 + (-16861/625000)*P.Y 5 + (-16861/625000)*P.X 6 + (-16861/625000)*P.Y 6 + (-1917791/10000000)*P.arc 1 + (-2052679/10000000)*P.arc 2 + (-2052679/10000000)*P.arc 3 + (-2052679/10000000)*P.arc 4 + (-2052679/10000000)*P.arc 5 + (-2052679/10000000)*P.arc 6 + (-48484327/250000000)*P.arc 7 + (4839177700331/250000000000000)*(place P t (node P 0)).1 + (-3713231595503/250000000000000)*(place P t (node P 0)).2 + (-11295833477/1562500000000)*(place P t (node P 4)).1 + (337253000053/12500000000000)*(place P t (node P 4)).2 + (-76592642031/31250000000000)*(place P t (node P 6)).1 + (2286781082559/250000000000000)*(place P t (node P 6)).2 + (-11434867269439/1000000000000000)*(place P t (node P 8)).1 + (-565056498113/500000000000000)*(place P t (node P 8)).2 + (-1257265948297/200000000000000)*(place P t (node P 10)).1 + (-1242058337887/200000000000000)*(place P t (node P 10)).2 + (3561692751879/1000000000000000)*(place P t (C.center (P.site 8))).1 + (-1973886844481/125000000000000)*(place P t (C.center (P.site 8))).2 + (-562149/500000000000000)*(place P t (face P (f1 P key)).witness).1 + (31314759/500000000000000)*(place P t (face P (f1 P key)).witness).2 + (-19449169/1000000000000000)*(place P t (face P (f4 P key)).witness).1 + (-229887/20000000000000)*(place P t (face P (f4 P key)).witness).2 + (-2683573/200000000000000)*(place P t (face P (f5 P key)).witness).1 + (19504901/500000000000000)*(place P t (face P (f5 P key)).witness).2 + (179325016773/40000000000000)*(place P t (face P (f6 P key)).witness).1 + (74278853763/40000000000000)*(place P t (face P (f6 P key)).witness).2) ≤ (33621911163/1562500000000) := by
  have domain := domain_of P key hm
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
  have q261 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q446 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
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
  let z23 := place P t (face P (f6 P key)).witness
  have rod658 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q658 := unit_projection z18 z0 ((-39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(30438071/50000000))≤1) rod658
  dsimp only [dot,vsub] at q658
  have rod725 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q725 := unit_projection z18 z4 ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) rod725
  dsimp only [dot,vsub] at q725
  have rod741 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q741 := unit_projection z18 z16 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod741
  dsimp only [dot,vsub] at q741
  have rod1109 : sqDist z21 z6≤1 := by
    have ht := face_rod P t (f4 P key) 3 (by simp [f4])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q1109 := unit_projection z21 z6 ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) rod1109
  dsimp only [dot,vsub] at q1109
  have rod1122 : sqDist z21 z8≤1 := by
    have ht := face_rod P t (f4 P key) 4 (by simp [f4])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1122 := unit_projection z21 z8 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1122
  dsimp only [dot,vsub] at q1122
  have rod1187 : sqDist z21 z16≤1 := face_rod P t (f4 P key) 8 (by simp [f4])
  have q1187 := unit_projection z21 z16 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod1187
  dsimp only [dot,vsub] at q1187
  have rod1259 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1259 := unit_projection z22 z8 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1259
  dsimp only [dot,vsub] at q1259
  have rod1272 : sqDist z22 z10≤1 := by
    have ht := face_rod P t (f5 P key) 5 (by simp [f5])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1272 := unit_projection z22 z10 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1272
  dsimp only [dot,vsub] at q1272
  have rod1338 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1338 := unit_projection z22 z16 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod1338
  dsimp only [dot,vsub] at q1338
  have rod1362 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1362 := unit_projection z23 z10 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1362
  dsimp only [dot,vsub] at q1362
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (2052679/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q41 (by norm_num : (0 : ℝ) ≤ (16861/625000)))
      (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (16861/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q446 (by norm_num : (0 : ℝ) ≤ (16861/625000)))
      (mul_le_mul_of_nonneg_left q658 (by norm_num : (0 : ℝ) ≤ (121993/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q725 (by norm_num : (0 : ℝ) ≤ (6983/250000)))
      (mul_le_mul_of_nonneg_left q741 (by norm_num : (0 : ℝ) ≤ (171507/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1109 (by norm_num : (0 : ℝ) ≤ (47349/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1122 (by norm_num : (0 : ℝ) ≤ (84403/10000000)))
      (mul_le_mul_of_nonneg_left q1187 (by norm_num : (0 : ℝ) ≤ (118343/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1259 (by norm_num : (0 : ℝ) ≤ (41997/10000000)))
      (mul_le_mul_of_nonneg_left q1272 (by norm_num : (0 : ℝ) ≤ (589/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1338 (by norm_num : (0 : ℝ) ≤ (11777/2000000)))
      (mul_le_mul_of_nonneg_left q1362 (by norm_num : (0 : ℝ) ≤ (1941/400000)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1603010091137/125000000000000)*(place P t (node P 3)).1 + (1230032887181/125000000000000)*(place P t (node P 3)).2 + (788283754397/100000000000000)*(place P t (node P 4)).1 + (-2752043279669/125000000000000)*(place P t (node P 4)).2 + (-3555768285663/500000000000000)*(place P t (node P 5)).1 + (6635123309889/250000000000000)*(place P t (node P 5)).2 + (1618789234441/1000000000000000)*(place P t (node P 6)).1 + (-8062494179441/1000000000000000)*(place P t (node P 6)).2 + (-19012961513877/1000000000000000)*(place P t (node P 7)).1 + (7875363710257/1000000000000000)*(place P t (node P 7)).2 + (40239444909/4000000000000)*(place P t (node P 8)).1 + (565053133909/500000000000000)*(place P t (node P 8)).2 + (-3130535324777/500000000000000)*(place P t (node P 9)).1 + (-7653692949143/500000000000000)*(place P t (node P 9)).2 + (-1048481899351/1000000000000000)*(place P t (node P 12)).1 + (-11497555827371/1000000000000000)*(place P t (node P 12)).2 + (4546661131031/500000000000000)*(place P t (node P 14)).1 + (-152284270279/62500000000000)*(place P t (node P 14)).2 + (-356171929449/100000000000000)*(place P t (C.center (P.site 8))).1 + (15791026881253/1000000000000000)*(place P t (C.center (P.site 8))).2 + (-4483130544613/1000000000000000)*(place P t (face P (f6 P key)).witness).1 + (-1856938002873/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (1184549/125000000000000)*(place P t (face P (f7 P key)).witness).1 + (3054691/200000000000000)*(place P t (face P (f7 P key)).witness).2) ≤ (738253/5000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z16 := place P t (C.center (P.site 8))
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have rod1423 : sqDist z23 z12≤1 := by
    have ht := face_rod P t (f6 P key) 6 (by simp [f6])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1423 := unit_projection z23 z12 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod1423
  dsimp only [dot,vsub] at q1423
  have rod1488 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1488 := unit_projection z23 z16 ((-38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(-92387953/100000000))≤1) rod1488
  dsimp only [dot,vsub] at q1488
  have rod1512 : sqDist z24 z12≤1 := by
    have ht := face_rod P t (f7 P key) 6 (by simp [f7])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1512 := unit_projection z24 z12 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod1512
  dsimp only [dot,vsub] at q1512
  have rod1573 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1573 := unit_projection z24 z14 ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) rod1573
  dsimp only [dot,vsub] at q1573
  have rod1639 : sqDist z24 z16≤1 := face_rod P t (f7 P key) 8 (by simp [f7])
  have q1639 := unit_projection z24 z16 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1639
  dsimp only [dot,vsub] at q1639
  have rod1796 : sqDist z3 z4≤1 := node_rod P t 3
  have q1796 := unit_projection z3 z4 ((39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(30438071/50000000))≤1) rod1796
  dsimp only [dot,vsub] at q1796
  have rod1882 : sqDist z4 z5≤1 := node_rod P t 4
  have q1882 := unit_projection z4 z5 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod1882
  dsimp only [dot,vsub] at q1882
  have rod1883 : sqDist z4 z5≤1 := node_rod P t 4
  have q1883 := unit_projection z4 z5 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1883
  dsimp only [dot,vsub] at q1883
  have rod1893 : sqDist z5 z6≤1 := node_rod P t 5
  have q1893 := unit_projection z5 z6 ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) rod1893
  dsimp only [dot,vsub] at q1893
  have rod1894 : sqDist z5 z6≤1 := node_rod P t 5
  have q1894 := unit_projection z5 z6 ((30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(39667667/50000000))≤1) rod1894
  dsimp only [dot,vsub] at q1894
  have rod1938 : sqDist z6 z7≤1 := node_rod P t 6
  have q1938 := unit_projection z6 z7 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod1938
  dsimp only [dot,vsub] at q1938
  have rod1997 : sqDist z7 z8≤1 := node_rod P t 7
  have q1997 := unit_projection z7 z8 ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) rod1997
  dsimp only [dot,vsub] at q1997
  have rod2040 : sqDist z8 z9≤1 := node_rod P t 8
  have q2040 := unit_projection z8 z9 ((38268343/100000000),(92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((38268343/100000000),(92387953/100000000))≤1) rod2040
  dsimp only [dot,vsub] at q2040
  have rod2041 : sqDist z8 z9≤1 := node_rod P t 8
  have q2041 := unit_projection z8 z9 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod2041
  dsimp only [dot,vsub] at q2041
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1423 (by norm_num : (0 : ℝ) ≤ (173/40000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1488 (by norm_num : (0 : ℝ) ≤ (60641/10000000)))
      (mul_le_mul_of_nonneg_left q1512 (by norm_num : (0 : ℝ) ≤ (83907/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1573 (by norm_num : (0 : ℝ) ≤ (94141/10000000)))
      (mul_le_mul_of_nonneg_left q1639 (by norm_num : (0 : ℝ) ≤ (117647/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1796 (by norm_num : (0 : ℝ) ≤ (40411/2500000)))
      (mul_le_mul_of_nonneg_left q1882 (by norm_num : (0 : ℝ) ≤ (14659/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1883 (by norm_num : (0 : ℝ) ≤ (112837/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1893 (by norm_num : (0 : ℝ) ≤ (156401/10000000)))
      (mul_le_mul_of_nonneg_left q1894 (by norm_num : (0 : ℝ) ≤ (41661/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1938 (by norm_num : (0 : ℝ) ≤ (164677/10000000)))
      (mul_le_mul_of_nonneg_left q1997 (by norm_num : (0 : ℝ) ≤ (73387/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2040 (by norm_num : (0 : ℝ) ≤ (79903/5000000)))
      (mul_le_mul_of_nonneg_left q2041 (by norm_num : (0 : ℝ) ≤ (703/1250000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((269773/10000000)*P.Y 1 + (33723/1250000)*P.X 2 + (1917781/10000000)*P.arc 1 + (101169/10000000)*P.arc 2 + (-4839177700331/250000000000000)*(place P t (node P 0)).1 + (3713231595503/250000000000000)*(place P t (node P 0)).2 + (-1603010091137/125000000000000)*(place P t (node P 3)).1 + (-1230032887181/125000000000000)*(place P t (node P 3)).2 + (-163379632023/250000000000000)*(place P t (node P 4)).1 + (-620495765631/125000000000000)*(place P t (node P 4)).2 + (-316659755519/25000000000000)*(place P t (node P 9)).1 + (7467430318631/1000000000000000)*(place P t (node P 9)).2 + (5324740367593/1000000000000000)*(place P t (node P 10)).1 + (5248680437189/1000000000000000)*(place P t (node P 10)).2 + (-7878526299959/1000000000000000)*(place P t (node P 11)).1 + (-9510257059163/500000000000000)*(place P t (node P 11)).2 + (619489732059/500000000000000)*(place P t (node P 12)).1 + (5025326837541/500000000000000)*(place P t (node P 12)).2 + (9044236026921/1000000000000000)*(place P t (node P 13)).1 + (-15665127741153/1000000000000000)*(place P t (node P 13)).2 + (-7559363090427/1000000000000000)*(place P t (node P 14)).1 + (1259483249559/1000000000000000)*(place P t (node P 14)).2 + (15926517276919/500000000000000)*(place P t (node P 15)).1 + (-2096766101497/500000000000000)*(place P t (node P 15)).2 + (345657/6250000000000)*radiusAt P 3 + (2571317/62500000000000)*radiusAt P 4) ≤ (21301767638671/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001.bounds P domain
  let z0 := place P t (node P 0)
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have rod2098 : sqDist z9 z10≤1 := node_rod P t 9
  have q2098 := unit_projection z9 z10 ((-39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(30438071/50000000))≤1) rod2098
  dsimp only [dot,vsub] at q2098
  have rod2099 : sqDist z9 z10≤1 := node_rod P t 9
  have q2099 := unit_projection z9 z10 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod2099
  dsimp only [dot,vsub] at q2099
  have rod2143 : sqDist z10 z11≤1 := node_rod P t 10
  have q2143 := unit_projection z10 z11 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod2143
  dsimp only [dot,vsub] at q2143
  have rod2202 : sqDist z11 z12≤1 := node_rod P t 11
  have q2202 := unit_projection z11 z12 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod2202
  dsimp only [dot,vsub] at q2202
  have rod2245 : sqDist z12 z13≤1 := node_rod P t 12
  have q2245 := unit_projection z12 z13 ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) rod2245
  dsimp only [dot,vsub] at q2245
  have rod2304 : sqDist z13 z14≤1 := node_rod P t 13
  have q2304 := unit_projection z13 z14 ((-38268343/100000000),(-92387953/100000000)) (by norm_num [sqNorm] : sqNorm ((-38268343/100000000),(-92387953/100000000))≤1) rod2304
  dsimp only [dot,vsub] at q2304
  have rod2348 : sqDist z14 z15≤1 := node_rod P t 14
  have q2348 := unit_projection z14 z15 ((-39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(-30438071/50000000))≤1) rod2348
  dsimp only [dot,vsub] at q2348
  have rod2349 : sqDist z14 z15≤1 := node_rod P t 14
  have q2349 := unit_projection z14 z15 ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) rod2349
  dsimp only [dot,vsub] at q2349
  have rod2410 : sqDist z15 z0≤1 := node_rod P t 15
  have q2410 := unit_projection z15 z0 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod2410
  dsimp only [dot,vsub] at q2410
  have q2633 : (920939/1000000)+9*P.arc 1+1≤radiusAt P 3 := by
    have h := witness_plane P 1 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at h
    push_cast at h
    linarith only [h]
  have q2642 := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (3:Fin 16)) (radiusAt_bounds P 3).1 (show (0:ℝ)≤radiusAt P 3 from (radiusAt_bounds P 3).1)
    (box_of_inUnitDisk P t _ (node_mem P 3))
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a6,a7⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((2235987/2500000) : ℚ) by dsimp [data]; norm_num] at q2642
  change -(((39667667/50000000) : ℚ) : ℝ)*z3.1-(((30438071/50000000) : ℚ) : ℝ)*z3.2+(((2235987/2500000) : ℚ) : ℝ)*radiusAt P 3+0*((((47434647/50000000) : ℚ) : ℝ)+((((2235987/2500000) : ℚ) : ℝ)-(((47434647/50000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((2235987/2500000) : ℚ) : ℝ))≤32/10^8 at q2642
  push_cast at q2642
  norm_num at q2642
  have q2676 : (-260857/1000000)+9*P.arc 2+24*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2716 : (367569/1000000)+16*P.arc 1+7*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (B16.Plane.Short.Radial.row_checked ⟨6,by decide⟩) (by decide)
    change (((367569/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2743 := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show (0:ℝ)≤radiusAt P 4 from (radiusAt_bounds P 4).1)
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((2121/10000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((24269/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((24856401/25000000) : ℚ) by dsimp [data]; norm_num] at q2743
  change -(((13052619/100000000) : ℚ) : ℝ)*z4.1-(((49572243/50000000) : ℚ) : ℝ)*z4.2+(((24856401/25000000) : ℚ) : ℝ)*radiusAt P 4+0*((((24856401/25000000) : ℚ) : ℝ)+((((3985569/4000000) : ℚ) : ℝ)-(((24856401/25000000) : ℚ) : ℝ))/((((24269/100000) : ℚ) : ℝ)-(((2121/10000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((2121/10000) : ℚ) : ℝ))-(((24856401/25000000) : ℚ) : ℝ))≤32/10^8 at q2743
  push_cast at q2743
  norm_num at q2743
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2098 (by norm_num : (0 : ℝ) ≤ (41/40000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2099 (by norm_num : (0 : ℝ) ≤ (136869/10000000)))
      (mul_le_mul_of_nonneg_left q2143 (by norm_num : (0 : ℝ) ≤ (146833/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2202 (by norm_num : (0 : ℝ) ≤ (82371/5000000)))
      (mul_le_mul_of_nonneg_left q2245 (by norm_num : (0 : ℝ) ≤ (18093/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2304 (by norm_num : (0 : ℝ) ≤ (129009/10000000)))
      (mul_le_mul_of_nonneg_left q2348 (by norm_num : (0 : ℝ) ≤ (99513/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2349 (by norm_num : (0 : ℝ) ≤ (32537/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2410 (by norm_num : (0 : ℝ) ≤ (121993/5000000)))
      (mul_le_mul_of_nonneg_left q2633 (by norm_num : (0 : ℝ) ≤ (144573/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2642 (by norm_num : (0 : ℝ) ≤ (40411/2500000)))
      (mul_le_mul_of_nonneg_left q2676 (by norm_num : (0 : ℝ) ≤ (11241/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2716 (by norm_num : (0 : ℝ) ≤ (38539/10000000)))
      (mul_le_mul_of_nonneg_left q2743 (by norm_num : (0 : ℝ) ≤ (12517/2500000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((843/31250)*P.Y 2 + (843/31250)*P.X 3 + (134889/5000000)*P.Y 3 + (843/31250)*P.X 4 + (1951511/10000000)*P.arc 2 + (2052673/10000000)*P.arc 3 + (1944759/10000000)*P.arc 4 + (27779371087/3906250000000)*(place P t (node P 5)).1 + (-829392205343/31250000000000)*(place P t (node P 5)).2 + (416118868641/500000000000000)*(place P t (node P 6)).1 + (-542296675557/500000000000000)*(place P t (node P 6)).2 + (3802595757527/200000000000000)*(place P t (node P 7)).1 + (-1575086729537/200000000000000)*(place P t (node P 7)).2 + (1099999989/800000000000)*(place P t (node P 8)).1 + (18927427543157/1000000000000000)*(place P t (node P 9)).1 + (7839997162067/1000000000000000)*(place P t (node P 9)).2 + (-706907/62500000000000)*radiusAt P 5 + (79715001/1000000000000000)*radiusAt P 6 + (493821/6250000000000)*radiusAt P 7 + (-611/400000000000)*radiusAt P 8 + (-5695301/500000000000000)*radiusAt P 9) ≤ (-32219329631501/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001.bounds P domain
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  have q2756 : (1122089/1000000)+4*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2757 : (920939/1000000)+9*P.arc 2+1≤radiusAt P 5 := by
    have h := witness_plane P 2 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at h
    push_cast at h
    linarith only [h]
  have q2772 := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (5:Fin 16)) (radiusAt_bounds P 5).1 (show (0:ℝ)≤radiusAt P 5 from (radiusAt_bounds P 5).1)
    (box_of_inUnitDisk P t _ (node_mem P 5))
    (show (((28161/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((1937/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨a10,a11⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((99343041/100000000) : ℚ) by dsimp [data]; norm_num] at q2772
  change -(((-1617619/6250000) : ℚ) : ℝ)*z5.1-(((48296291/50000000) : ℚ) : ℝ)*z5.2+(((99343041/100000000) : ℚ) : ℝ)*radiusAt P 5+0*((((9980043/10000000) : ℚ) : ℝ)+((((99343041/100000000) : ℚ) : ℝ)-(((9980043/10000000) : ℚ) : ℝ))/((((1937/6250) : ℚ) : ℝ)-(((28161/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28161/100000) : ℚ) : ℝ))-(((99343041/100000000) : ℚ) : ℝ))≤32/10^8 at q2772
  push_cast at q2772
  norm_num at q2772
  have q2807 : (-815121/500000)+16*P.arc 3+40*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2843 : (-815121/500000)+16*P.arc 2+40*P.Y 2≤radiusAt P 6 := by
    have original := shell_plane P 3 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.Y 2≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2866 := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((34639/100000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((19009/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((98667231/100000000) : ℚ) by dsimp [data]; norm_num] at q2866
  change -(((-30438071/50000000) : ℚ) : ℝ)*z6.1-(((39667667/50000000) : ℚ) : ℝ)*z6.2+(((98667231/100000000) : ℚ) : ℝ)*radiusAt P 6+0*((((99880647/100000000) : ℚ) : ℝ)+((((98667231/100000000) : ℚ) : ℝ)-(((99880647/100000000) : ℚ) : ℝ))/((((19009/50000) : ℚ) : ℝ)-(((34639/100000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((34639/100000) : ℚ) : ℝ))-(((98667231/100000000) : ℚ) : ℝ))≤32/10^8 at q2866
  push_cast at q2866
  norm_num at q2866
  have q2880 : (920939/1000000)+9*P.arc 3+1≤radiusAt P 7 := by
    have h := witness_plane P 3 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at h
    push_cast at h
    linarith only [h]
  have q2895 := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (7:Fin 16)) (radiusAt_bounds P 7).1 (show (0:ℝ)≤radiusAt P 7 from (radiusAt_bounds P 7).1)
    (box_of_inUnitDisk P t _ (node_mem P 7))
    (show (((41551/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((44387/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a14,a15⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((3095219/3125000) : ℚ) by dsimp [data]; norm_num] at q2895
  change -(((-92387953/100000000) : ℚ) : ℝ)*z7.1-(((38268343/100000000) : ℚ) : ℝ)*z7.2+(((3095219/3125000) : ℚ) : ℝ)*radiusAt P 7+0*((((3095219/3125000) : ℚ) : ℝ)+((((19983983/20000000) : ℚ) : ℝ)-(((3095219/3125000) : ℚ) : ℝ))/((((44387/100000) : ℚ) : ℝ)-(((41551/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41551/100000) : ℚ) : ℝ))-(((3095219/3125000) : ℚ) : ℝ))≤32/10^8 at q2895
  push_cast at q2895
  norm_num at q2895
  have q2929 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2963 : (18837/500000)+16*P.arc 3+14*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((14 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2965 : (-815121/500000)+16*P.arc 3+40*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2989 := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((47949/100000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((1603/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((49585399/50000000) : ℚ) by dsimp [data]; norm_num] at q2989
  change -(((-99999999/100000000) : ℚ) : ℝ)*z8.1-((0 : ℚ) : ℝ)*z8.2+(((49585399/50000000) : ℚ) : ℝ)*radiusAt P 8+0*((((49585399/50000000) : ℚ) : ℝ)+((((622929/625000) : ℚ) : ℝ)-(((49585399/50000000) : ℚ) : ℝ))/((((1603/3125) : ℚ) : ℝ)-(((47949/100000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((47949/100000) : ℚ) : ℝ))-(((49585399/50000000) : ℚ) : ℝ))≤32/10^8 at q2989
  push_cast at q2989
  norm_num at q2989
  have q3003 : (920939/1000000)+9*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q3018 := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show (0:ℝ)≤radiusAt P 9 from (radiusAt_bounds P 9).1)
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((54939/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28817/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((49811071/50000000) : ℚ) by dsimp [data]; norm_num] at q3018
  change -(((-92387953/100000000) : ℚ) : ℝ)*z9.1-(((-38268343/100000000) : ℚ) : ℝ)*z9.2+(((49811071/50000000) : ℚ) : ℝ)*radiusAt P 9+0*((((99660929/100000000) : ℚ) : ℝ)+((((49811071/50000000) : ℚ) : ℝ)-(((99660929/100000000) : ℚ) : ℝ))/((((28817/50000) : ℚ) : ℝ)-(((54939/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54939/100000) : ℚ) : ℝ))-(((49811071/50000000) : ℚ) : ℝ))≤32/10^8 at q3018
  push_cast at q3018
  norm_num at q3018
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2756 (by norm_num : (0 : ℝ) ≤ (30653/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2757 (by norm_num : (0 : ℝ) ≤ (150351/10000000)))
      (mul_le_mul_of_nonneg_left q2772 (by norm_num : (0 : ℝ) ≤ (17173/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2807 (by norm_num : (0 : ℝ) ≤ (843/1250000)))
      (mul_le_mul_of_nonneg_left q2843 (by norm_num : (0 : ℝ) ≤ (843/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2866 (by norm_num : (0 : ℝ) ≤ (13671/10000000)))
      (mul_le_mul_of_nonneg_left q2880 (by norm_num : (0 : ℝ) ≤ (203833/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2895 (by norm_num : (0 : ℝ) ≤ (41159/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2929 (by norm_num : (0 : ℝ) ≤ (843/1250000)))
      (mul_le_mul_of_nonneg_left q2963 (by norm_num : (0 : ℝ) ≤ (227/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2965 (by norm_num : (0 : ℝ) ≤ (1333/2000000)))
      (mul_le_mul_of_nonneg_left q2989 (by norm_num : (0 : ℝ) ≤ (11/8000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3003 (by norm_num : (0 : ℝ) ≤ (40819/2000000)))
      (mul_le_mul_of_nonneg_left q3018 (by norm_num : (0 : ℝ) ≤ (204869/10000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((843/31250)*P.Y 4 + (843/31250)*P.X 5 + (843/31250)*P.Y 5 + (134893/5000000)*P.X 6 + (13489/500000)*P.Y 6 + (843/78125)*P.arc 4 + (2052663/10000000)*P.arc 5 + (2052687/10000000)*P.arc 6 + (23011/312500)*P.arc 7 + (480797255061/500000000000000)*(place P t (node P 10)).1 + (480797255061/500000000000000)*(place P t (node P 10)).2 + (1969633345867/250000000000000)*(place P t (node P 11)).1 + (4755115552957/250000000000000)*(place P t (node P 11)).2 + (-95244960843/500000000000000)*(place P t (node P 12)).1 + (361728657171/250000000000000)*(place P t (node P 12)).2 + (-1808849963823/200000000000000)*(place P t (node P 13)).1 + (156651004479/10000000000000)*(place P t (node P 13)).2 + (-95876751139/62500000000000)*(place P t (node P 14)).1 + (73568817607/62500000000000)*(place P t (node P 14)).2 + (17138787/200000000000000)*radiusAt P 10 + (-1295121/250000000000000)*radiusAt P 11 + (21116539/500000000000000)*radiusAt P 12 + (-1239467/100000000000000)*radiusAt P 13 + (1274037/62500000000000)*radiusAt P 14 + (-23011/1250000)*radiusAt P 15) ≤ (-2715874406383/25000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001.bounds P domain
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  have q3053 : (-815121/500000)+16*P.arc 5+40*P.X 5≤radiusAt P 10 := by
    have original := shell_plane P 5 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.X 5≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3089 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3113 := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((61367/100000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((64527/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((19838013/20000000) : ℚ) by dsimp [data]; norm_num] at q3113
  change -(((-35355339/50000000) : ℚ) : ℝ)*z10.1-(((-35355339/50000000) : ℚ) : ℝ)*z10.2+(((19838013/20000000) : ℚ) : ℝ)*radiusAt P 10+0*((((24936679/25000000) : ℚ) : ℝ)+((((19838013/20000000) : ℚ) : ℝ)-(((24936679/25000000) : ℚ) : ℝ))/((((64527/100000) : ℚ) : ℝ)-(((61367/100000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((61367/100000) : ℚ) : ℝ))-(((19838013/20000000) : ℚ) : ℝ))≤32/10^8 at q3113
  push_cast at q3113
  norm_num at q3113
  have q3127 : (920939/1000000)+9*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3141 := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show (0:ℝ)≤radiusAt P 11 from (radiusAt_bounds P 11).1)
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((171/250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((14169/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((99134891/100000000) : ℚ) by dsimp [data]; norm_num] at q3141
  change -(((-38268343/100000000) : ℚ) : ℝ)*z11.1-(((-92387953/100000000) : ℚ) : ℝ)*z11.2+(((99134891/100000000) : ℚ) : ℝ)*radiusAt P 11+0*((((4998791/5000000) : ℚ) : ℝ)+((((99134891/100000000) : ℚ) : ℝ)-(((4998791/5000000) : ℚ) : ℝ))/((((14169/20000) : ℚ) : ℝ)-(((171/250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((171/250) : ℚ) : ℝ))-(((99134891/100000000) : ℚ) : ℝ))≤32/10^8 at q3141
  push_cast at q3141
  norm_num at q3141
  have q3174 : (18837/500000)+16*P.arc 6+14*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((14 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3176 : (-815121/500000)+16*P.arc 6+40*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3212 : (-815121/500000)+16*P.arc 5+40*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3236 := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((74849/100000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((77739/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99016187/100000000) : ℚ) by dsimp [data]; norm_num] at q3236
  change -(((13052619/100000000) : ℚ) : ℝ)*z12.1-(((-49572243/50000000) : ℚ) : ℝ)*z12.2+(((99016187/100000000) : ℚ) : ℝ)*radiusAt P 12+0*((((99016187/100000000) : ℚ) : ℝ)+((((99915153/100000000) : ℚ) : ℝ)-(((99016187/100000000) : ℚ) : ℝ))/((((77739/100000) : ℚ) : ℝ)-(((74849/100000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((74849/100000) : ℚ) : ℝ))-(((99016187/100000000) : ℚ) : ℝ))≤32/10^8 at q3236
  push_cast at q3236
  norm_num at q3236
  have q3249 : (920939/1000000)+9*P.arc 6+1≤radiusAt P 13 := by
    have h := witness_plane P 6 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at h
    push_cast at h
    linarith only [h]
  have q3268 := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show (0:ℝ)≤radiusAt P 13 from (radiusAt_bounds P 13).1)
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((20467/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41971/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((49788229/50000000) : ℚ) by dsimp [data]; norm_num] at q3268
  change -(((49999999/100000000) : ℚ) : ℝ)*z13.1-(((-4330127/5000000) : ℚ) : ℝ)*z13.2+(((49788229/50000000) : ℚ) : ℝ)*radiusAt P 13+0*((((49788229/50000000) : ℚ) : ℝ)+((((624543/625000) : ℚ) : ℝ)-(((49788229/50000000) : ℚ) : ℝ))/((((41971/50000) : ℚ) : ℝ)-(((20467/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20467/25000) : ℚ) : ℝ))-(((49788229/50000000) : ℚ) : ℝ))≤32/10^8 at q3268
  push_cast at q3268
  norm_num at q3268
  have q3333 : (18837/500000)+16*P.arc 6+14*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((14 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3366 := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (gauge (14:Fin 16)) (radiusAt_bounds P 14).1 (show (0:ℝ)≤radiusAt P 14 from (radiusAt_bounds P 14).1)
    (box_of_inUnitDisk P t _ (node_mem P 14))
    (show (((8827/10000) : ℚ) : ℝ)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(((90843/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a28,a29⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((49829861/50000000) : ℚ) by dsimp [data]; norm_num] at q3366
  change -(((39667667/50000000) : ℚ) : ℝ)*z14.1-(((-30438071/50000000) : ℚ) : ℝ)*z14.2+(((49829861/50000000) : ℚ) : ℝ)*radiusAt P 14+0*((((49829861/50000000) : ℚ) : ℝ)+((((99686949/100000000) : ℚ) : ℝ)-(((49829861/50000000) : ℚ) : ℝ))/((((90843/100000) : ℚ) : ℝ)-(((8827/10000) : ℚ) : ℝ))*(theta P Finset.univ 14-(((8827/10000) : ℚ) : ℝ))-(((49829861/50000000) : ℚ) : ℝ))≤32/10^8 at q3366
  push_cast at q3366
  norm_num at q3366
  have q3372 : (1122089/1000000)+4*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3053 (by norm_num : (0 : ℝ) ≤ (843/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3089 (by norm_num : (0 : ℝ) ≤ (843/1250000)))
      (mul_le_mul_of_nonneg_left q3113 (by norm_num : (0 : ℝ) ≤ (13599/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3127 (by norm_num : (0 : ℝ) ≤ (40819/2000000)))
      (mul_le_mul_of_nonneg_left q3141 (by norm_num : (0 : ℝ) ≤ (51469/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3174 (by norm_num : (0 : ℝ) ≤ (1479/10000000)))
      (mul_le_mul_of_nonneg_left q3176 (by norm_num : (0 : ℝ) ≤ (6227/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3212 (by norm_num : (0 : ℝ) ≤ (843/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3236 (by norm_num : (0 : ℝ) ≤ (7297/5000000)))
      (mul_le_mul_of_nonneg_left q3249 (by norm_num : (0 : ℝ) ≤ (180119/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3268 (by norm_num : (0 : ℝ) ≤ (36177/2000000)))
      (mul_le_mul_of_nonneg_left q3333 (by norm_num : (0 : ℝ) ≤ (1927/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3366 (by norm_num : (0 : ℝ) ≤ (2417/1250000)))
      (mul_le_mul_of_nonneg_left q3372 (by norm_num : (0 : ℝ) ≤ (23011/1250000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((3/10000000)*P.Y 1 + (-1/1250000)*P.X 2 + (1/625000)*P.Y 2 + (1/625000)*P.X 3 + (-1/5000000)*P.Y 3 + (1/625000)*P.X 4 + (1/625000)*P.Y 4 + (1/625000)*P.X 5 + (1/625000)*P.Y 5 + (-1/1000000)*P.X 6 + (-1/2500000)*P.Y 6 + (1/1000000)*P.arc 1 + (1203021/10000000)*P.arc 7 + (-15926520658797/500000000000000)*(place P t (node P 15)).1 + (4193532379701/1000000000000000)*(place P t (node P 15)).2 + (3681766326109/200000000000000)*radiusAt P 15) ≤ (-6418971842643/250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block001.bounds P domain
  let z15 := place P t (node P 15)
  have q3373 : (920939/1000000)+9*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3398 := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show (0:ℝ)≤radiusAt P 15 from (radiusAt_bounds P 15).1)
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((19780771/20000000) : ℚ) by dsimp [data]; norm_num] at q3398
  change -(((49572243/50000000) : ℚ) : ℝ)*z15.1-(((-13052619/100000000) : ℚ) : ℝ)*z15.2+(((19780771/20000000) : ℚ) : ℝ)*radiusAt P 15+0*((((19780771/20000000) : ℚ) : ℝ)+((((99999767/100000000) : ℚ) : ℝ)-(((19780771/20000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((19780771/20000000) : ℚ) : ℝ))≤32/10^8 at q3398
  push_cast at q3398
  norm_num at q3398
  have pos3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have neg4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have pos5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]
  have pos6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have neg7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have pos9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have pos10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]
  have pos11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have neg12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have neg13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have pos16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3373 (by norm_num : (0 : ℝ) ≤ (133669/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3398 (by norm_num : (0 : ℝ) ≤ (321279/10000000)))
      (mul_le_mul_of_nonneg_left pos3 (by norm_num : (0 : ℝ) ≤ (3/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg4 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left pos5 (by norm_num : (0 : ℝ) ≤ (1/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos6 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left neg7 (by norm_num : (0 : ℝ) ≤ (1/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos9 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left pos10 (by norm_num : (0 : ℝ) ≤ (1/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos11 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left neg12 (by norm_num : (0 : ℝ) ≤ (1/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg13 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left pos16 (by norm_num : (0 : ℝ) ≤ (1/1000000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-1/10000000)*P.arc 2 + (3/5000000)*P.arc 3 + (1/625000)*P.arc 4 + (1/625000)*P.arc 5 + (-1/1250000)*P.arc 6 + (1/125000000)*P.arc 7 + (7204701/500000000000000)*(place P t (node P 4)).1 + (904477/12500000000000)*(place P t (node P 4)).2 + (8786527/500000000000000)*(place P t (node P 5)).1 + (2866571/50000000000000)*(place P t (node P 5)).2 + (-62426731/1000000000000000)*(place P t (node P 6)).1 + (-36799681/1000000000000000)*(place P t (node P 6)).2 + (-8636879/500000000000000)*(place P t (node P 7)).1 + (17484357/250000000000000)*(place P t (node P 7)).2) ≤ (5083149977/2500000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z4 := place P t (node P 4)
  let z5 := place P t (node P 5)
  let z6 := place P t (node P 6)
  let z7 := place P t (node P 7)
  have neg17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have pos18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have pos19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have pos20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have neg21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have pos22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have pos31 : z4.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).1).2]
  have pos32 : z4.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).2).2]
  have pos33 : z5.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).1).2]
  have pos34 : z5.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 5)).2).2]
  have neg35 : -z6.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).1).1]
  have neg36 : -z6.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).2).1]
  have neg37 : -z7.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).1).1]
  have pos38 : z7.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 7)).2).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg17 (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos18 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left pos19 (by norm_num : (0 : ℝ) ≤ (1/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos20 (by norm_num : (0 : ℝ) ≤ (1/625000)))
      (mul_le_mul_of_nonneg_left neg21 (by norm_num : (0 : ℝ) ≤ (1/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos22 (by norm_num : (0 : ℝ) ≤ (1/125000000)))
      (mul_le_mul_of_nonneg_left pos31 (by norm_num : (0 : ℝ) ≤ (7204701/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos32 (by norm_num : (0 : ℝ) ≤ (904477/12500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos33 (by norm_num : (0 : ℝ) ≤ (8786527/500000000000000)))
      (mul_le_mul_of_nonneg_left pos34 (by norm_num : (0 : ℝ) ≤ (2866571/50000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg35 (by norm_num : (0 : ℝ) ≤ (62426731/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg36 (by norm_num : (0 : ℝ) ≤ (36799681/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg37 (by norm_num : (0 : ℝ) ≤ (8636879/500000000000000)))
      (mul_le_mul_of_nonneg_left pos38 (by norm_num : (0 : ℝ) ≤ (17484357/250000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((6055939/1000000000000000)*(place P t (node P 8)).1 + (841051/125000000000000)*(place P t (node P 8)).2 + (33327157/1000000000000000)*(place P t (node P 9)).1 + (-10395603/250000000000000)*(place P t (node P 9)).2 + (-513623/100000000000000)*(place P t (node P 10)).1 + (4185531/250000000000000)*(place P t (node P 10)).2 + (-7083509/1000000000000000)*(place P t (node P 11)).1 + (25953249/500000000000000)*(place P t (node P 11)).2 + (-7643081/1000000000000000)*(place P t (node P 12)).1 + (-2495279/200000000000000)*(place P t (node P 12)).2 + (6896097/500000000000000)*(place P t (node P 13)).1 + (27293253/1000000000000000)*(place P t (node P 13)).2 + (68846589/1000000000000000)*(place P t (node P 14)).1 + (-36006807/1000000000000000)*(place P t (node P 14)).2) ≤ (83655149/50000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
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
  have pos39 : z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).2]
  have pos40 : z8.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).2).2]
  have pos41 : z9.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).1).2]
  have neg42 : -z9.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 9)).2).1]
  have neg43 : -z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).1]
  have pos44 : z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).2]
  have neg45 : -z11.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).1).1]
  have pos46 : z11.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).2).2]
  have neg47 : -z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).1]
  have neg48 : -z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).1]
  have pos49 : z13.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).1).2]
  have pos50 : z13.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).2).2]
  have pos51 : z14.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).1).2]
  have neg52 : -z14.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).2).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos39 (by norm_num : (0 : ℝ) ≤ (6055939/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos40 (by norm_num : (0 : ℝ) ≤ (841051/125000000000000)))
      (mul_le_mul_of_nonneg_left pos41 (by norm_num : (0 : ℝ) ≤ (33327157/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg42 (by norm_num : (0 : ℝ) ≤ (10395603/250000000000000)))
      (mul_le_mul_of_nonneg_left neg43 (by norm_num : (0 : ℝ) ≤ (513623/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos44 (by norm_num : (0 : ℝ) ≤ (4185531/250000000000000)))
      (mul_le_mul_of_nonneg_left neg45 (by norm_num : (0 : ℝ) ≤ (7083509/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos46 (by norm_num : (0 : ℝ) ≤ (25953249/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg47 (by norm_num : (0 : ℝ) ≤ (7643081/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg48 (by norm_num : (0 : ℝ) ≤ (2495279/200000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos49 (by norm_num : (0 : ℝ) ≤ (6896097/500000000000000)))
      (mul_le_mul_of_nonneg_left pos50 (by norm_num : (0 : ℝ) ≤ (27293253/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos51 (by norm_num : (0 : ℝ) ≤ (68846589/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg52 (by norm_num : (0 : ℝ) ≤ (36006807/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((1690939/250000000000000)*(place P t (node P 15)).1 + (-176707/1000000000000000)*(place P t (node P 15)).2 + (26542611/1000000000000000)*(place P t (C.center (P.site 8))).1 + (13574919/200000000000000)*(place P t (C.center (P.site 8))).2 + (562149/500000000000000)*(place P t (face P (f1 P key)).witness).1 + (-31314759/500000000000000)*(place P t (face P (f1 P key)).witness).2 + (19449169/1000000000000000)*(place P t (face P (f4 P key)).witness).1 + (229887/20000000000000)*(place P t (face P (f4 P key)).witness).2 + (2683573/200000000000000)*(place P t (face P (f5 P key)).witness).1 + (-19504901/500000000000000)*(place P t (face P (f5 P key)).witness).2 + (640661/125000000000000)*(place P t (face P (f6 P key)).witness).1 + (-16670601/500000000000000)*(place P t (face P (f6 P key)).witness).2 + (-1184549/125000000000000)*(place P t (face P (f7 P key)).witness).1 + (-3054691/200000000000000)*(place P t (face P (f7 P key)).witness).2) ≤ (4870297/3125000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z21 := place P t (face P (f4 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have pos53 : z15.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).1).2]
  have neg54 : -z15.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).2).1]
  have pos55 : z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).2]
  have pos56 : z16.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).2).2]
  have pos59 : z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).2]
  have neg60 : -z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).1]
  have pos65 : z21.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).1).2]
  have pos66 : z21.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).2).2]
  have pos67 : z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).2]
  have neg68 : -z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).1]
  have pos69 : z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).2]
  have neg70 : -z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).1]
  have neg71 : -z24.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).1).1]
  have neg72 : -z24.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).2).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos53 (by norm_num : (0 : ℝ) ≤ (1690939/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg54 (by norm_num : (0 : ℝ) ≤ (176707/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos55 (by norm_num : (0 : ℝ) ≤ (26542611/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos56 (by norm_num : (0 : ℝ) ≤ (13574919/200000000000000)))
      (mul_le_mul_of_nonneg_left pos59 (by norm_num : (0 : ℝ) ≤ (562149/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg60 (by norm_num : (0 : ℝ) ≤ (31314759/500000000000000)))
      (mul_le_mul_of_nonneg_left pos65 (by norm_num : (0 : ℝ) ≤ (19449169/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos66 (by norm_num : (0 : ℝ) ≤ (229887/20000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos67 (by norm_num : (0 : ℝ) ≤ (2683573/200000000000000)))
      (mul_le_mul_of_nonneg_left neg68 (by norm_num : (0 : ℝ) ≤ (19504901/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos69 (by norm_num : (0 : ℝ) ≤ (640661/125000000000000)))
      (mul_le_mul_of_nonneg_left neg70 (by norm_num : (0 : ℝ) ≤ (16670601/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg71 (by norm_num : (0 : ℝ) ≤ (1184549/125000000000000)))
      (mul_le_mul_of_nonneg_left neg72 (by norm_num : (0 : ℝ) ≤ (3054691/200000000000000)))))))
  linarith only [chunk_sum]

private theorem part9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-345657/6250000000000)*radiusAt P 3 + (-2571317/62500000000000)*radiusAt P 4 + (706907/62500000000000)*radiusAt P 5 + (-79715001/1000000000000000)*radiusAt P 6 + (-493821/6250000000000)*radiusAt P 7 + (611/400000000000)*radiusAt P 8 + (5695301/500000000000000)*radiusAt P 9 + (-17138787/200000000000000)*radiusAt P 10 + (1295121/250000000000000)*radiusAt P 11 + (-21116539/500000000000000)*radiusAt P 12 + (1239467/100000000000000)*radiusAt P 13 + (-1274037/62500000000000)*radiusAt P 14 + (-6326109/200000000000000)*radiusAt P 15) ≤ (5225471/25000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg76 : -radiusAt P 3≤0 := by linarith only [(radiusAt_bounds P 3).1]
  have neg77 : -radiusAt P 4≤0 := by linarith only [(radiusAt_bounds P 4).1]
  have pos78 : radiusAt P 5≤5 := by linarith only [(radiusAt_bounds P 5).2]
  have neg79 : -radiusAt P 6≤0 := by linarith only [(radiusAt_bounds P 6).1]
  have neg80 : -radiusAt P 7≤0 := by linarith only [(radiusAt_bounds P 7).1]
  have pos81 : radiusAt P 8≤5 := by linarith only [(radiusAt_bounds P 8).2]
  have pos82 : radiusAt P 9≤5 := by linarith only [(radiusAt_bounds P 9).2]
  have neg83 : -radiusAt P 10≤0 := by linarith only [(radiusAt_bounds P 10).1]
  have pos84 : radiusAt P 11≤5 := by linarith only [(radiusAt_bounds P 11).2]
  have neg85 : -radiusAt P 12≤0 := by linarith only [(radiusAt_bounds P 12).1]
  have pos86 : radiusAt P 13≤5 := by linarith only [(radiusAt_bounds P 13).2]
  have neg87 : -radiusAt P 14≤0 := by linarith only [(radiusAt_bounds P 14).1]
  have neg88 : -radiusAt P 15≤0 := by linarith only [(radiusAt_bounds P 15).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg76 (by norm_num : (0 : ℝ) ≤ (345657/6250000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg77 (by norm_num : (0 : ℝ) ≤ (2571317/62500000000000)))
      (mul_le_mul_of_nonneg_left pos78 (by norm_num : (0 : ℝ) ≤ (706907/62500000000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left neg79 (by norm_num : (0 : ℝ) ≤ (79715001/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg80 (by norm_num : (0 : ℝ) ≤ (493821/6250000000000)))
      (mul_le_mul_of_nonneg_left pos81 (by norm_num : (0 : ℝ) ≤ (611/400000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos82 (by norm_num : (0 : ℝ) ≤ (5695301/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg83 (by norm_num : (0 : ℝ) ≤ (17138787/200000000000000)))
      (mul_le_mul_of_nonneg_left pos84 (by norm_num : (0 : ℝ) ≤ (1295121/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (21116539/500000000000000)))
      (mul_le_mul_of_nonneg_left pos86 (by norm_num : (0 : ℝ) ≤ (1239467/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg87 (by norm_num : (0 : ℝ) ≤ (1274037/62500000000000)))
      (mul_le_mul_of_nonneg_left neg88 (by norm_num : (0 : ℝ) ≤ (6326109/200000000000000)))))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=20) (hm : P.repeats={0}) : False := by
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
  have total := (add_le_add (add_le_add (add_le_add h_part0
      h_part1)
      (add_le_add h_part2
      (add_le_add h_part3
      h_part4)))
      (add_le_add (add_le_add h_part5
      h_part6)
      (add_le_add h_part7
      (add_le_add h_part8
      h_part9))))
  linarith only [total]

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block005
