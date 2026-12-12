module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B16.Plane.Short.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B16.Plane.Short.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Short.Block003
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-1088696056090123365749232883645888408780369432109/465031880749132571535869462020214175000000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (1639/25000), (2779/25000), (99377103/100000000), (24618859/25000000)⟩,
  ⟨(5/48), (39667667/50000000), (30438071/50000000), (1639/25000), (2779/25000), (48536159/50000000), (99903477/100000000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (9843/50000), (24591/100000), (31514553/100000000), (58817489/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (9843/50000), (24591/100000), (117859/625000), (11939551/25000000)⟩,
  ⟨(3/8), (-35355339/50000000), (35355339/50000000), (24147/100000), (27153/100000), (66821179/100000000), (15920209/20000000)⟩,
  ⟨(13/48), (-13052619/100000000), (49572243/50000000), (4763/12500), (41781/100000), (9621061/12500000), (60304649/100000000)⟩,
  ⟨(11/24), (-48296291/50000000), (1617619/6250000), (45151/100000), (48251/100000), (6244257/6250000), (49424219/50000000)⟩,
  ⟨(3/8), (-35355339/50000000), (35355339/50000000), (1047/2000), (27483/50000), (59538383/100000000), (4558929/10000000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (1047/2000), (27483/50000), (69516039/100000000), (1136331/2000000)⟩,
  ⟨(29/48), (-39667667/50000000), (-30438071/50000000), (2947/5000), (62341/100000), (49784943/50000000), (19853987/20000000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (16547/25000), (34563/50000), (48663597/50000000), (3658327/4000000)⟩,
  ⟨(31/48), (-30438071/50000000), (-39667667/50000000), (16547/25000), (34563/50000), (49746077/50000000), (9595423/10000000)⟩,
  ⟨(3/4), 0, (-99999999/100000000), (72853/100000), (38213/50000), (49545739/50000000), (24899719/25000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (10017/12500), (41587/50000), (4908309/5000000), (92766429/100000000)⟩,
  ⟨(19/24), (1617619/6250000), (-48296291/50000000), (10017/12500), (41587/50000), (49907293/50000000), (96846847/100000000)⟩,
  ⟨(15/16), (92387953/100000000), (-38268343/100000000), (589/625), (97399/100000), (99952609/100000000), (97383177/100000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (589/625), (97399/100000), (3109353/3125000), (2487913/2500000)⟩
]

def valid (d : Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

private theorem face_mem_0 : {0,1,2}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f0 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,1,2},by rw [key]; exact face_mem_0⟩
private theorem face_mem_1 : {0,2,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f1 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,2,8},by rw [key]; exact face_mem_1⟩
private theorem face_mem_2 : {0,7,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f2 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{0,7,8},by rw [key]; exact face_mem_2⟩
private theorem face_mem_3 : {2,3,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f3 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{2,3,8},by rw [key]; exact face_mem_3⟩
private theorem face_mem_4 : {3,4,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f4 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{3,4,8},by rw [key]; exact face_mem_4⟩
private theorem face_mem_5 : {4,5,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f5 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{4,5,8},by rw [key]; exact face_mem_5⟩
private theorem face_mem_6 : {5,6,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f6 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{5,6,8},by rw [key]; exact face_mem_6⟩
private theorem face_mem_7 : {6,7,8}∈DiskCovering.N25.Lower.B16.Roles.faces 20 := by decide +kernel
private def f7 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=20) : {a // a∈DiskCovering.N25.Lower.B16.Roles.faces P.row} := ⟨{6,7,8},by rw [key]; exact face_mem_7⟩

private theorem domain_of {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) : P.Profile [0] (some 3) := by
  refine ⟨?_,hm⟩
  intro i hi
  change DiskCovering.N25.Lower.B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((567871/2500000)*P.X 2 + (162337/625000)*P.Y 2 + (162337/625000)*P.X 3 + (567871/2500000)*P.Y 3 + (-1615549/10000000)*P.arc 0 + (-1615549/10000000)*P.arc 1 + (-14908603/250000000)*P.arc 2 + (-1615549/10000000)*P.arc 4 + (-1615549/10000000)*P.arc 5 + (-1615549/10000000)*P.arc 6 + (-1615549/10000000)*P.arc 7 + (28741615014441/1000000000000000)*(place P t (node P 0)).1 + (-11905166702271/1000000000000000)*(place P t (node P 0)).2 + (-10715814342171/500000000000000)*(place P t (node P 4)).1 + (10715814342171/500000000000000)*(place P t (node P 4)).2 + (-3053259996657/500000000000000)*(place P t (node P 8)).1 + (2342848762941/500000000000000)*(place P t (node P 8)).2 + (-5798612557451/1000000000000000)*(place P t (node P 10)).1 + (-6253008066911/1000000000000000)*(place P t (node P 10)).2 + (-956049980879/500000000000000)*(place P t (node P 12)).1 + (-88780593881/12500000000000)*(place P t (node P 12)).2 + (650734833861/100000000000000)*(place P t (node P 14)).1 + (-171341729613/200000000000000)*(place P t (node P 14)).2 + (3501011827637/1000000000000000)*(place P t (C.center (P.site 8))).1 + (-1515977604469/250000000000000)*(place P t (C.center (P.site 8))).2 + (-40074881/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (9117863/200000000000000)*(place P t (face P (f1 P key)).witness).2 + (-38183629/1000000000000000)*(place P t (face P (f5 P key)).witness).1 + (-17039/488281250000)*(place P t (face P (f5 P key)).witness).2 + (-2332911/62500000000000)*(place P t (face P (f6 P key)).witness).1 + (44871291/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (-3500998398737/1000000000000000)*(place P t (face P (f7 P key)).witness).1 + (1212771914129/200000000000000)*(place P t (face P (f7 P key)).witness).2) ≤ (3049209098429/25000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have q0 : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 3 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  have q261 : (P.X 2+P.Y 2+(P.X 3+P.Y 3))+(((21/50) : ℚ) : ℝ)*P.arc 3 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 3 marked true rfl
  rw [sameArc] at q261
  push_cast at q261
  have q275 : (P.Y 2+P.X 3)+(((1/5) : ℚ) : ℝ)*P.arc 3 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 3 marked false rfl
  rw [sameArc] at q275
  push_cast at q275
  let z0 := place P t (node P 0)
  let z4 := place P t (node P 4)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have rod660 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q660 := unit_projection z18 z0 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod660
  dsimp only [dot,vsub] at q660
  have rod729 : sqDist z18 z4≤1 := by
    have ht := face_rod P t (f1 P key) 2 (by simp [f1])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q729 := unit_projection z18 z4 ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) rod729
  dsimp only [dot,vsub] at q729
  have rod742 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q742 := unit_projection z18 z16 ((30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(39667667/50000000))≤1) rod742
  dsimp only [dot,vsub] at q742
  have rod1258 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1258 := unit_projection z22 z8 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod1258
  dsimp only [dot,vsub] at q1258
  have rod1271 : sqDist z22 z10≤1 := by
    have ht := face_rod P t (f5 P key) 5 (by simp [f5])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1271 := unit_projection z22 z10 ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) rod1271
  dsimp only [dot,vsub] at q1271
  have rod1336 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1336 := unit_projection z22 z16 ((-49572243/50000000),(-13052619/100000000)) (by norm_num [sqNorm] : sqNorm ((-49572243/50000000),(-13052619/100000000))≤1) rod1336
  dsimp only [dot,vsub] at q1336
  have rod1360 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1360 := unit_projection z23 z10 ((49572243/50000000),(13052619/100000000)) (by norm_num [sqNorm] : sqNorm ((49572243/50000000),(13052619/100000000))≤1) rod1360
  dsimp only [dot,vsub] at q1360
  have rod1423 : sqDist z23 z12≤1 := by
    have ht := face_rod P t (f6 P key) 6 (by simp [f6])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1423 := unit_projection z23 z12 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod1423
  dsimp only [dot,vsub] at q1423
  have rod1487 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1487 := unit_projection z23 z16 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod1487
  dsimp only [dot,vsub] at q1487
  have rod1511 : sqDist z24 z12≤1 := by
    have ht := face_rod P t (f7 P key) 6 (by simp [f7])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1511 := unit_projection z24 z12 ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) rod1511
  dsimp only [dot,vsub] at q1511
  have rod1574 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1574 := unit_projection z24 z14 ((-49572243/50000000),(13052619/100000000)) (by norm_num [sqNorm] : sqNorm ((-49572243/50000000),(13052619/100000000))≤1) rod1574
  dsimp only [dot,vsub] at q1574
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1615549/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q261 (by norm_num : (0 : ℝ) ≤ (567871/2500000)))
      (mul_le_mul_of_nonneg_left q275 (by norm_num : (0 : ℝ) ≤ (81477/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q660 (by norm_num : (0 : ℝ) ≤ (311097/10000000)))
      (mul_le_mul_of_nonneg_left q729 (by norm_num : (0 : ℝ) ≤ (303089/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q742 (by norm_num : (0 : ℝ) ≤ (120079/10000000)))
      (mul_le_mul_of_nonneg_left q1258 (by norm_num : (0 : ℝ) ≤ (76971/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1271 (by norm_num : (0 : ℝ) ≤ (68603/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1336 (by norm_num : (0 : ℝ) ≤ (9619/1000000)))
      (mul_le_mul_of_nonneg_left q1360 (by norm_num : (0 : ℝ) ≤ (23889/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1423 (by norm_num : (0 : ℝ) ≤ (4377/2000000)))
      (mul_le_mul_of_nonneg_left q1487 (by norm_num : (0 : ℝ) ≤ (5097/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1511 (by norm_num : (0 : ℝ) ≤ (60127/10000000)))
      (mul_le_mul_of_nonneg_left q1574 (by norm_num : (0 : ℝ) ≤ (13127/2000000)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-2104549957909/250000000000000)*(place P t (node P 0)).1 + (-182259375557/12500000000000)*(place P t (node P 0)).2 + (3879917638601/250000000000000)*(place P t (node P 1)).1 + (4813129916181/500000000000000)*(place P t (node P 1)).2 + (-443841920173/62500000000000)*(place P t (node P 3)).1 + (2477245106099/500000000000000)*(place P t (node P 3)).2 + (-208071799479/500000000000000)*(place P t (node P 7)).1 + (790231125663/250000000000000)*(place P t (node P 7)).2 + (208071799479/500000000000000)*(place P t (node P 8)).1 + (-790231125663/250000000000000)*(place P t (node P 8)).2 + (-3503306982757/500000000000000)*(place P t (node P 9)).1 + (3470504998573/500000000000000)*(place P t (node P 9)).2 + (1356864078509/1000000000000000)*(place P t (node P 10)).1 + (1422322005077/500000000000000)*(place P t (node P 10)).2 + (-9468495349677/1000000000000000)*(place P t (node P 11)).1 + (-11776008720753/1000000000000000)*(place P t (node P 11)).2 + (956099850741/500000000000000)*(place P t (node P 12)).1 + (3728963564253/1000000000000000)*(place P t (node P 12)).2 + (314654573639/100000000000000)*(place P t (node P 13)).1 + (-95810869367/5000000000000)*(place P t (node P 13)).2 + (-813421957561/125000000000000)*(place P t (node P 14)).1 + (428344781651/500000000000000)*(place P t (node P 14)).2 + (8283437729649/500000000000000)*(place P t (node P 15)).1 + (8283437729649/500000000000000)*(place P t (node P 15)).2 + (-175049996499/50000000000000)*(place P t (C.center (P.site 8))).1 + (15159774627/2500000000000)*(place P t (C.center (P.site 8))).2 + (175049996499/50000000000000)*(place P t (face P (f7 P key)).witness).1 + (-15159774627/2500000000000)*(place P t (face P (f7 P key)).witness).2) ≤ (6883/50000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z3 := place P t (node P 3)
  let z7 := place P t (node P 7)
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z24 := place P t (face P (f7 P key)).witness
  have rod1639 : sqDist z24 z16≤1 := face_rod P t (f7 P key) 8 (by simp [f7])
  have q1639 := unit_projection z24 z16 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1639
  dsimp only [dot,vsub] at q1639
  have rod1679 : sqDist z0 z1≤1 := node_rod P t 0
  have q1679 := unit_projection z0 z1 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod1679
  dsimp only [dot,vsub] at q1679
  have rod1738 : sqDist z1 z2≤1 := node_rod P t 1
  have q1738 := unit_projection z1 z2 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod1738
  dsimp only [dot,vsub] at q1738
  have rod1739 : sqDist z1 z2≤1 := node_rod P t 1
  have q1739 := unit_projection z1 z2 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1739
  dsimp only [dot,vsub] at q1739
  have rod1786 : sqDist z2 z3≤1 := node_rod P t 2
  have q1786 := unit_projection z2 z3 ((39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((39667667/50000000),(-30438071/50000000))≤1) rod1786
  dsimp only [dot,vsub] at q1786
  have rod1787 : sqDist z2 z3≤1 := node_rod P t 2
  have q1787 := unit_projection z2 z3 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1787
  dsimp only [dot,vsub] at q1787
  have rod1996 : sqDist z7 z8≤1 := node_rod P t 7
  have q1996 := unit_projection z7 z8 ((-13052619/100000000),(49572243/50000000)) (by norm_num [sqNorm] : sqNorm ((-13052619/100000000),(49572243/50000000))≤1) rod1996
  dsimp only [dot,vsub] at q1996
  have rod2097 : sqDist z9 z10≤1 := node_rod P t 9
  have q2097 := unit_projection z9 z10 ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) rod2097
  dsimp only [dot,vsub] at q2097
  have rod2098 : sqDist z9 z10≤1 := node_rod P t 9
  have q2098 := unit_projection z9 z10 ((-39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm] : sqNorm ((-39667667/50000000),(30438071/50000000))≤1) rod2098
  dsimp only [dot,vsub] at q2098
  have rod2143 : sqDist z10 z11≤1 := node_rod P t 10
  have q2143 := unit_projection z10 z11 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod2143
  dsimp only [dot,vsub] at q2143
  have rod2200 : sqDist z11 z12≤1 := node_rod P t 11
  have q2200 := unit_projection z11 z12 ((-49572243/50000000),(-13052619/100000000)) (by norm_num [sqNorm] : sqNorm ((-49572243/50000000),(-13052619/100000000))≤1) rod2200
  dsimp only [dot,vsub] at q2200
  have rod2246 : sqDist z12 z13≤1 := node_rod P t 12
  have q2246 := unit_projection z12 z13 ((-49572243/50000000),(13052619/100000000)) (by norm_num [sqNorm] : sqNorm ((-49572243/50000000),(13052619/100000000))≤1) rod2246
  dsimp only [dot,vsub] at q2246
  have rod2303 : sqDist z13 z14≤1 := node_rod P t 13
  have q2303 := unit_projection z13 z14 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod2303
  dsimp only [dot,vsub] at q2303
  have rod2349 : sqDist z14 z15≤1 := node_rod P t 14
  have q2349 := unit_projection z14 z15 ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) rod2349
  dsimp only [dot,vsub] at q2349
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1639 (by norm_num : (0 : ℝ) ≤ (3501/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1679 (by norm_num : (0 : ℝ) ≤ (42091/2500000)))
      (mul_le_mul_of_nonneg_left q1738 (by norm_num : (0 : ℝ) ≤ (14173/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1739 (by norm_num : (0 : ℝ) ≤ (15033/5000000)))
      (mul_le_mul_of_nonneg_left q1786 (by norm_num : (0 : ℝ) ≤ (14173/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1787 (by norm_num : (0 : ℝ) ≤ (15033/5000000)))
      (mul_le_mul_of_nonneg_left q1996 (by norm_num : (0 : ℝ) ≤ (15941/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2097 (by norm_num : (0 : ℝ) ≤ (95101/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2098 (by norm_num : (0 : ℝ) ≤ (1777/5000000)))
      (mul_le_mul_of_nonneg_left q2143 (by norm_num : (0 : ℝ) ≤ (22599/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2200 (by norm_num : (0 : ℝ) ≤ (152487/10000000)))
      (mul_le_mul_of_nonneg_left q2246 (by norm_num : (0 : ℝ) ≤ (333/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2303 (by norm_num : (0 : ℝ) ≤ (20119/1000000)))
      (mul_le_mul_of_nonneg_left q2349 (by norm_num : (0 : ℝ) ≤ (234291/10000000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((446188410070934344109989234503229/31281555721062364998458400000000000)*P.X 0 + (3123319218710234218980841841465563/109485445023718277494604400000000000)*P.Y 0 + (3123319102639002948910536108151243/72990296682478851663069600000000000)*P.X 1 + (3123377921451134595768351278444611/54742722511859138747302200000000000)*P.Y 1 + (-34122142018978858849169826799226393/218970890047436554989208800000000000)*P.X 2 + (-3813521583766230422943121047498379/21897089004743655498920880000000000)*P.Y 2 + (-3890210774129529313406809537051243/24330098894159617221023200000000000)*P.X 3 + (-446188410070934344109989234503229/3910194465132795624807300000000000)*P.Y 3 + (-2840808884468481977995847139442603/31281555721062364998458400000000000)*P.X 4 + (-446188410070934344109989234503229/5213592620177060833076400000000000)*P.Y 4 + (-446188410070934344109989234503229/6256311144212472999691680000000000)*P.X 5 + (-446188410070934344109989234503229/7820388930265591249614600000000000)*P.Y 5 + (-446188410070934344109989234503229/10427185240354121666152800000000000)*P.X 6 + (-446188410070934344109989234503229/15640777860531182499229200000000000)*P.Y 6 + (-446188410070934344109989234503229/31281555721062364998458400000000000)*P.X 7 + (323109/2000000)*P.arc 0 + (807777/5000000)*P.arc 1 + (118413/2000000)*P.arc 2 + (33867/10000000)*P.arc 4 + (-1270211140901/62500000000000)*(place P t (node P 0)).1 + (1655371411577/62500000000000)*(place P t (node P 0)).2 + (-7759865019431/500000000000000)*(place P t (node P 1)).1 + (-1925248088651/200000000000000)*(place P t (node P 1)).2 + (443841920173/62500000000000)*(place P t (node P 3)).1 + (-2477245106099/500000000000000)*(place P t (node P 3)).2 + (10715814342171/500000000000000)*(place P t (node P 4)).1 + (-10715814342171/500000000000000)*(place P t (node P 4)).2 + (208071799479/500000000000000)*(place P t (node P 7)).1 + (-790231125663/250000000000000)*(place P t (node P 7)).2 + (1270211140901/62500000000000)*(place P t (node P 15)).1 + (-1655371411577/62500000000000)*(place P t (node P 15)).2 + (4193791/100000000000000)*radiusAt P 1 + (-2292571/250000000000000)*radiusAt P 3 + (-35678069/1000000000000000)*radiusAt P 4 + (-33590291/500000000000000)*radiusAt P 7 + (-3763/10000000)*radiusAt P 8) ≤ (-9911386187152051960008646272873017671/114047338566373205723546250000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block001.bounds P domain
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z3 := place P t (node P 3)
  let z4 := place P t (node P 4)
  let z7 := place P t (node P 7)
  let z15 := place P t (node P 15)
  have rod2408 : sqDist z15 z0≤1 := node_rod P t 15
  have q2408 := unit_projection z15 z0 ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm] : sqNorm ((30438071/50000000),(-39667667/50000000))≤1) rod2408
  dsimp only [dot,vsub] at q2408
  have q2511 : (920939/1000000)+9*P.arc 0+1≤radiusAt P 1 := by
    have h := witness_plane P 0 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 0+1≤radiusAt P 1 at h
    push_cast at h
    linarith only [h]
  have q2519 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (1:Fin 16)) (radiusAt_bounds P 1).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 1 from (by have lower := radius_min P 1; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 1))
    (show (((1639/25000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((2779/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨a2,a3⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((24618859/25000000) : ℚ) by dsimp [data]; norm_num] at q2519
  change -(((4330127/5000000) : ℚ) : ℝ)*z1.1-(((49999999/100000000) : ℚ) : ℝ)*z1.2+(((24618859/25000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((99377103/100000000) : ℚ) : ℝ)+((((24618859/25000000) : ℚ) : ℝ)-(((99377103/100000000) : ℚ) : ℝ))/((((2779/25000) : ℚ) : ℝ)-(((1639/25000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1639/25000) : ℚ) : ℝ))-(((24618859/25000000) : ℚ) : ℝ))≤32/10^8 at q2519
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t1 P] at q2519
  push_cast at q2519
  norm_num at q2519
  have q2520 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (1:Fin 16)) (radiusAt_bounds P 1).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 1 from (by have lower := radius_min P 1; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 1))
    (show (((1639/25000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((2779/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨a2,a3⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((48536159/50000000) : ℚ) by dsimp [data]; norm_num] at q2520
  change -(((39667667/50000000) : ℚ) : ℝ)*z1.1-(((30438071/50000000) : ℚ) : ℝ)*z1.2+(((48536159/50000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((48536159/50000000) : ℚ) : ℝ)+((((99903477/100000000) : ℚ) : ℝ)-(((48536159/50000000) : ℚ) : ℝ))/((((2779/25000) : ℚ) : ℝ)-(((1639/25000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1639/25000) : ℚ) : ℝ))-(((48536159/50000000) : ℚ) : ℝ))≤32/10^8 at q2520
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t1 P] at q2520
  push_cast at q2520
  norm_num at q2520
  have q2632 : (920939/1000000)+9*P.arc 1+1≤radiusAt P 3 := by
    have h := witness_plane P 1 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at h
    push_cast at h
    linarith only [h]
  have q2655 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (3:Fin 16)) (radiusAt_bounds P 3).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 3 from (by have lower := radius_min P 3; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 3))
    (show (((9843/50000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((24591/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a6,a7⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((31514553/100000000) : ℚ) by dsimp [data]; norm_num] at q2655
  change -(((-39667667/50000000) : ℚ) : ℝ)*z3.1-(((30438071/50000000) : ℚ) : ℝ)*z3.2+(((31514553/100000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((31514553/100000000) : ℚ) : ℝ)+((((58817489/100000000) : ℚ) : ℝ)-(((31514553/100000000) : ℚ) : ℝ))/((((24591/100000) : ℚ) : ℝ)-(((9843/50000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((9843/50000) : ℚ) : ℝ))-(((31514553/100000000) : ℚ) : ℝ))≤32/10^8 at q2655
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t3 P] at q2655
  push_cast at q2655
  norm_num at q2655
  have q2656 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (3:Fin 16)) (radiusAt_bounds P 3).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 3 from (by have lower := radius_min P 3; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 3))
    (show (((9843/50000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((24591/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a6,a7⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((117859/625000) : ℚ) by dsimp [data]; norm_num] at q2656
  change -(((-4330127/5000000) : ℚ) : ℝ)*z3.1-(((49999999/100000000) : ℚ) : ℝ)*z3.2+(((117859/625000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((117859/625000) : ℚ) : ℝ)+((((11939551/25000000) : ℚ) : ℝ)-(((117859/625000) : ℚ) : ℝ))/((((24591/100000) : ℚ) : ℝ)-(((9843/50000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((9843/50000) : ℚ) : ℝ))-(((117859/625000) : ℚ) : ℝ))≤32/10^8 at q2656
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t3 P] at q2656
  push_cast at q2656
  norm_num at q2656
  have q2672 : (373763/500000)+9*P.arc 2+7*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨3,by decide⟩) (by decide)
    change (((373763/500000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((7 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2707 : (27609/31250)+9*P.arc 1+3*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨2,by decide⟩) (by decide)
    change (((27609/31250) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2708 : (373763/500000)+9*P.arc 1+7*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨3,by decide⟩) (by decide)
    change (((373763/500000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2746 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show ((28256106478567/23914631173811):ℝ)≤radiusAt P 4 from (by have lower := radius_min P 4; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((24147/100000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((27153/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((66821179/100000000) : ℚ) by dsimp [data]; norm_num] at q2746
  change -(((-35355339/50000000) : ℚ) : ℝ)*z4.1-(((35355339/50000000) : ℚ) : ℝ)*z4.2+(((66821179/100000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((66821179/100000000) : ℚ) : ℝ)+((((15920209/20000000) : ℚ) : ℝ)-(((66821179/100000000) : ℚ) : ℝ))/((((27153/100000) : ℚ) : ℝ)-(((24147/100000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((24147/100000) : ℚ) : ℝ))-(((66821179/100000000) : ℚ) : ℝ))≤32/10^8 at q2746
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t4 P] at q2746
  push_cast at q2746
  norm_num at q2746
  have q2874 : (920939/1000000)+9*P.arc 3+1≤radiusAt P 7 := by
    have h := witness_plane P 3 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at h
    push_cast at h
    linarith only [h]
  rw [sameArc] at q2874
  have q2882 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (7:Fin 16)) (radiusAt_bounds P 7).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 7 from (by have lower := radius_min P 7; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 7))
    (show (((4763/12500) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((41781/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a14,a15⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((60304649/100000000) : ℚ) by dsimp [data]; norm_num] at q2882
  change -(((-13052619/100000000) : ℚ) : ℝ)*z7.1-(((49572243/50000000) : ℚ) : ℝ)*z7.2+(((60304649/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((9621061/12500000) : ℚ) : ℝ)+((((60304649/100000000) : ℚ) : ℝ)-(((9621061/12500000) : ℚ) : ℝ))/((((41781/100000) : ℚ) : ℝ)-(((4763/12500) : ℚ) : ℝ))*(theta P Finset.univ 7-(((4763/12500) : ℚ) : ℝ))-(((60304649/100000000) : ℚ) : ℝ))≤32/10^8 at q2882
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t7 P] at q2882
  push_cast at q2882
  norm_num at q2882
  have q2916 : (-260857/1000000)+9*P.arc 4+24*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+((24 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2408 (by norm_num : (0 : ℝ) ≤ (41731/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2511 (by norm_num : (0 : ℝ) ≤ (35901/2000000)))
      (mul_le_mul_of_nonneg_left q2519 (by norm_num : (0 : ℝ) ≤ (138731/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2520 (by norm_num : (0 : ℝ) ≤ (44183/10000000)))
      (mul_le_mul_of_nonneg_left q2632 (by norm_num : (0 : ℝ) ≤ (1471/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2655 (by norm_num : (0 : ℝ) ≤ (14173/2500000)))
      (mul_le_mul_of_nonneg_left q2656 (by norm_num : (0 : ℝ) ≤ (15033/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2672 (by norm_num : (0 : ℝ) ≤ (23279/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2707 (by norm_num : (0 : ℝ) ≤ (4223/10000000)))
      (mul_le_mul_of_nonneg_left q2708 (by norm_num : (0 : ℝ) ≤ (151747/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2746 (by norm_num : (0 : ℝ) ≤ (303089/10000000)))
      (mul_le_mul_of_nonneg_left q2874 (by norm_num : (0 : ℝ) ≤ (19227/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2882 (by norm_num : (0 : ℝ) ≤ (15941/5000000)))
      (mul_le_mul_of_nonneg_left q2916 (by norm_num : (0 : ℝ) ≤ (3763/10000000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-5019972992487106482170209983645221/496886202149863902439952000000000000)*P.X 0 + (-5019972992487106482170209983645221/248443101074931951219976000000000000)*P.Y 0 + (-15059918977461319446510629950935663/496886202149863902439952000000000000)*P.X 1 + (-5019972992487106482170209983645221/124221550537465975609988000000000000)*P.Y 1 + (-5019972992487106482170209983645221/99377240429972780487990400000000000)*P.X 2 + (-15059918977461319446510629950935663/248443101074931951219976000000000000)*P.Y 2 + (-5019972992487106482170209983645221/70983743164266271777136000000000000)*P.X 3 + (-4953390241399024719243256415645221/62110775268732987804994000000000000)*P.Y 3 + (63731405563422276113221789650516947/496886202149863902439952000000000000)*P.X 4 + (31600069013340010382879317307518063/248443101074931951219976000000000000)*P.Y 4 + (1662282308994545352500409222450803/14196748632853254355427200000000000)*P.X 5 + (5019972992487106482170209983645221/124221550537465975609988000000000000)*P.Y 5 + (15059918977461319446510629950935663/496886202149863902439952000000000000)*P.X 6 + (5019972992487106482170209983645221/248443101074931951219976000000000000)*P.Y 6 + (5019972992487106482170209983645221/496886202149863902439952000000000000)*P.X 7 + (67/156250)*P.arc 2 + (158169/1000000)*P.arc 4 + (1349259/10000000)*P.arc 5 + (2845182799101/500000000000000)*(place P t (node P 8)).1 + (-95295552909/62500000000000)*(place P t (node P 8)).2 + (3503306982757/500000000000000)*(place P t (node P 9)).1 + (-3470504998573/500000000000000)*(place P t (node P 9)).2 + (555228334999/125000000000000)*(place P t (node P 10)).1 + (426041679787/125000000000000)*(place P t (node P 10)).2 + (2367110616851/250000000000000)*(place P t (node P 11)).1 + (2943988055639/250000000000000)*(place P t (node P 11)).2 + (188130165509/500000000000000)*radiusAt P 8 + (1308699/100000000000000)*radiusAt P 9 + (-3743961/50000000000000)*radiusAt P 10 + (-1471323/25000000000000)*radiusAt P 11) ≤ (-6505305509873031464786558070584860059/163449408601928915276300000000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block001.bounds P domain
  let z8 := place P t (node P 8)
  let z9 := place P t (node P 9)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  have q2923 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2959 : (-815121/500000)+16*P.arc 3+40*P.Y 3≤radiusAt P 8 := by
    have original := shell_plane P 4 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.Y 3≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  rw [sameArc] at q2959
  have q2982 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show ((28256106478567/23914631173811):ℝ)≤radiusAt P 8 from (by have lower := radius_min P 8; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((45151/100000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((48251/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((49424219/50000000) : ℚ) by dsimp [data]; norm_num] at q2982
  change -(((-48296291/50000000) : ℚ) : ℝ)*z8.1-(((1617619/6250000) : ℚ) : ℝ)*z8.2+(((49424219/50000000) : ℚ) : ℝ)*radiusAt P 8+(28256106478567/23914631173811)*((((6244257/6250000) : ℚ) : ℝ)+((((49424219/50000000) : ℚ) : ℝ)-(((6244257/6250000) : ℚ) : ℝ))/((((48251/100000) : ℚ) : ℝ)-(((45151/100000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((45151/100000) : ℚ) : ℝ))-(((49424219/50000000) : ℚ) : ℝ))≤32/10^8 at q2982
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t8 P] at q2982
  push_cast at q2982
  norm_num at q2982
  have q2995 : (1122089/1000000)+4*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q2996 : (920939/1000000)+9*P.arc 4+1≤radiusAt P 9 := by
    have h := witness_plane P 4 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at h
    push_cast at h
    linarith only [h]
  have q3003 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 9 from (by have lower := radius_min P 9; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((1047/2000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((27483/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((4558929/10000000) : ℚ) by dsimp [data]; norm_num] at q3003
  change -(((-35355339/50000000) : ℚ) : ℝ)*z9.1-(((35355339/50000000) : ℚ) : ℝ)*z9.2+(((4558929/10000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((59538383/100000000) : ℚ) : ℝ)+((((4558929/10000000) : ℚ) : ℝ)-(((59538383/100000000) : ℚ) : ℝ))/((((27483/50000) : ℚ) : ℝ)-(((1047/2000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((1047/2000) : ℚ) : ℝ))-(((4558929/10000000) : ℚ) : ℝ))≤32/10^8 at q3003
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t9 P] at q3003
  push_cast at q3003
  norm_num at q3003
  have q3004 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (9:Fin 16)) (radiusAt_bounds P 9).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 9 from (by have lower := radius_min P 9; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 9))
    (show (((1047/2000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((27483/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a18,a19⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((1136331/2000000) : ℚ) by dsimp [data]; norm_num] at q3004
  change -(((-39667667/50000000) : ℚ) : ℝ)*z9.1-(((30438071/50000000) : ℚ) : ℝ)*z9.2+(((1136331/2000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((69516039/100000000) : ℚ) : ℝ)+((((1136331/2000000) : ℚ) : ℝ)-(((69516039/100000000) : ℚ) : ℝ))/((((27483/50000) : ℚ) : ℝ)-(((1047/2000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((1047/2000) : ℚ) : ℝ))-(((1136331/2000000) : ℚ) : ℝ))≤32/10^8 at q3004
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t9 P] at q3004
  push_cast at q3004
  norm_num at q3004
  have q3046 : (-815121/500000)+16*P.arc 5+40*P.X 5≤radiusAt P 10 := by
    have original := shell_plane P 5 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.X 5≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3082 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q3106 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show ((28256106478567/23914631173811):ℝ)≤radiusAt P 10 from (by have lower := radius_min P 10; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((2947/5000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((62341/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((19853987/20000000) : ℚ) by dsimp [data]; norm_num] at q3106
  change -(((-39667667/50000000) : ℚ) : ℝ)*z10.1-(((-30438071/50000000) : ℚ) : ℝ)*z10.2+(((19853987/20000000) : ℚ) : ℝ)*radiusAt P 10+(28256106478567/23914631173811)*((((49784943/50000000) : ℚ) : ℝ)+((((19853987/20000000) : ℚ) : ℝ)-(((49784943/50000000) : ℚ) : ℝ))/((((62341/100000) : ℚ) : ℝ)-(((2947/5000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((2947/5000) : ℚ) : ℝ))-(((19853987/20000000) : ℚ) : ℝ))≤32/10^8 at q3106
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t10 P] at q3106
  push_cast at q3106
  norm_num at q3106
  have q3119 : (1122089/1000000)+4*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3120 : (920939/1000000)+9*P.arc 5+1≤radiusAt P 11 := by
    have h := witness_plane P 5 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at h
    push_cast at h
    linarith only [h]
  have q3132 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 11 from (by have lower := radius_min P 11; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((16547/25000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((34563/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((3658327/4000000) : ℚ) by dsimp [data]; norm_num] at q3132
  change -(((-35355339/50000000) : ℚ) : ℝ)*z11.1-(((-35355339/50000000) : ℚ) : ℝ)*z11.2+(((3658327/4000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((48663597/50000000) : ℚ) : ℝ)+((((3658327/4000000) : ℚ) : ℝ)-(((48663597/50000000) : ℚ) : ℝ))/((((34563/50000) : ℚ) : ℝ)-(((16547/25000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((16547/25000) : ℚ) : ℝ))-(((3658327/4000000) : ℚ) : ℝ))≤32/10^8 at q3132
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t11 P] at q3132
  push_cast at q3132
  norm_num at q3132
  have q3133 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (gauge (11:Fin 16)) (radiusAt_bounds P 11).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 11 from (by have lower := radius_min P 11; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 11))
    (show (((16547/25000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((34563/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a22,a23⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((9595423/10000000) : ℚ) by dsimp [data]; norm_num] at q3133
  change -(((-30438071/50000000) : ℚ) : ℝ)*z11.1-(((-39667667/50000000) : ℚ) : ℝ)*z11.2+(((9595423/10000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((49746077/50000000) : ℚ) : ℝ)+((((9595423/10000000) : ℚ) : ℝ)-(((49746077/50000000) : ℚ) : ℝ))/((((34563/50000) : ℚ) : ℝ)-(((16547/25000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((16547/25000) : ℚ) : ℝ))-(((9595423/10000000) : ℚ) : ℝ))≤32/10^8 at q3133
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t11 P] at q3133
  push_cast at q3133
  norm_num at q3133
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2923 (by norm_num : (0 : ℝ) ≤ (27101/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2959 (by norm_num : (0 : ℝ) ≤ (67/2500000)))
      (mul_le_mul_of_nonneg_left q2982 (by norm_num : (0 : ℝ) ≤ (58911/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2995 (by norm_num : (0 : ℝ) ≤ (5589/2000000)))
      (mul_le_mul_of_nonneg_left q2996 (by norm_num : (0 : ℝ) ≤ (1743/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3003 (by norm_num : (0 : ℝ) ≤ (95101/10000000)))
      (mul_le_mul_of_nonneg_left q3004 (by norm_num : (0 : ℝ) ≤ (1777/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3046 (by norm_num : (0 : ℝ) ≤ (27717/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3082 (by norm_num : (0 : ℝ) ≤ (27863/10000000)))
      (mul_le_mul_of_nonneg_left q3106 (by norm_num : (0 : ℝ) ≤ (13997/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3119 (by norm_num : (0 : ℝ) ≤ (78021/10000000)))
      (mul_le_mul_of_nonneg_left q3120 (by norm_num : (0 : ℝ) ≤ (65967/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3132 (by norm_num : (0 : ℝ) ≤ (6571/2500000)))
      (mul_le_mul_of_nonneg_left q3133 (by norm_num : (0 : ℝ) ≤ (62503/5000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-11425693529848023091862731997803361487869/2746056999653489502615370366512000000000000)*P.X 0 + (-11425697896705421605327189763816037678269/1373028499826744751307685183256000000000000)*P.Y 0 + (-11425696441086288767505703841811812281469/915352333217829834205123455504000000000000)*P.X 1 + (-374436554666484510894628463801/22497619446039670721880000000000)*P.Y 1 + (-374436554666484510894628463801/17998095556831736577504000000000)*P.X 2 + (-374436554666484510894628463801/14998412964026447147920000000000)*P.Y 2 + (-374436554666484510894628463801/12855782540594097555360000000000)*P.X 3 + (-374436554666484510894628463801/11248809723019835360940000000000)*P.Y 3 + (-1123309663999453532683885391403/29996825928052894295840000000000)*P.X 4 + (-374436554666484510894628463801/8999047778415868288752000000000)*P.Y 4 + (-4118802101331329619840913101811/89990477784158682887520000000000)*P.X 5 + (124800619254099808871036656199/7499206482013223573960000000000)*P.Y 5 + (86411345938477357783646108519/6922344444935283299040000000000)*P.X 6 + (124811732220448325924576156307/14998412964026447147920000000000)*P.Y 6 + (374433838656205444652828474041/89990477784158682887520000000000)*P.X 7 + (16643/625000)*P.arc 5 + (323111/2000000)*P.arc 6 + (807773/5000000)*P.arc 7 + (674699993253/200000000000000)*(place P t (node P 12)).2 + (-629319526283/200000000000000)*(place P t (node P 13)).1 + (9581091140813/500000000000000)*(place P t (node P 13)).2 + (-9222545288739/250000000000000)*(place P t (node P 15)).1 + (123988391979/12500000000000)*(place P t (node P 15)).2 + (5101033/100000000000000)*radiusAt P 12 + (-38704297/1000000000000000)*radiusAt P 13 + (433087/12500000000000)*radiusAt P 15) ≤ (-23484662921621535482664485029114946386714914452353/173611902146342826706724599154213292000000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B16.Plane.Short.Block001.bounds P domain
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z15 := place P t (node P 15)
  have q3169 : (-815121/500000)+16*P.arc 6+40*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3205 : (-815121/500000)+16*P.arc 5+40*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3229 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show ((28256106478567/23914631173811):ℝ)≤radiusAt P 12 from (by have lower := radius_min P 12; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((72853/100000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((38213/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((49545739/50000000) : ℚ) by dsimp [data]; norm_num] at q3229
  change -((0 : ℚ) : ℝ)*z12.1-(((-99999999/100000000) : ℚ) : ℝ)*z12.2+(((49545739/50000000) : ℚ) : ℝ)*radiusAt P 12+(28256106478567/23914631173811)*((((49545739/50000000) : ℚ) : ℝ)+((((24899719/25000000) : ℚ) : ℝ)-(((49545739/50000000) : ℚ) : ℝ))/((((38213/50000) : ℚ) : ℝ)-(((72853/100000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((72853/100000) : ℚ) : ℝ))-(((49545739/50000000) : ℚ) : ℝ))≤32/10^8 at q3229
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t12 P] at q3229
  push_cast at q3229
  norm_num at q3229
  have q3241 : (1122089/1000000)+4*P.arc 6+1≤radiusAt P 13 := by
    have h := witness_plane P 6 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at h
    push_cast at h
    linarith only [h]
  have q3242 : (920939/1000000)+9*P.arc 6+1≤radiusAt P 13 := by
    have h := witness_plane P 6 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at h
    push_cast at h
    linarith only [h]
  have q3258 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 13 from (by have lower := radius_min P 13; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((10017/12500) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41587/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((92766429/100000000) : ℚ) by dsimp [data]; norm_num] at q3258
  change -(((13052619/100000000) : ℚ) : ℝ)*z13.1-(((-49572243/50000000) : ℚ) : ℝ)*z13.2+(((92766429/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((4908309/5000000) : ℚ) : ℝ)+((((92766429/100000000) : ℚ) : ℝ)-(((4908309/5000000) : ℚ) : ℝ))/((((41587/50000) : ℚ) : ℝ)-(((10017/12500) : ℚ) : ℝ))*(theta P Finset.univ 13-(((10017/12500) : ℚ) : ℝ))-(((92766429/100000000) : ℚ) : ℝ))≤32/10^8 at q3258
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t13 P] at q3258
  push_cast at q3258
  norm_num at q3258
  have q3259 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (gauge (13:Fin 16)) (radiusAt_bounds P 13).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 13 from (by have lower := radius_min P 13; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 13))
    (show (((10017/12500) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41587/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a26,a27⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((96846847/100000000) : ℚ) by dsimp [data]; norm_num] at q3259
  change -(((1617619/6250000) : ℚ) : ℝ)*z13.1-(((-48296291/50000000) : ℚ) : ℝ)*z13.2+(((96846847/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((49907293/50000000) : ℚ) : ℝ)+((((96846847/100000000) : ℚ) : ℝ)-(((49907293/50000000) : ℚ) : ℝ))/((((41587/50000) : ℚ) : ℝ)-(((10017/12500) : ℚ) : ℝ))*(theta P Finset.univ 13-(((10017/12500) : ℚ) : ℝ))-(((96846847/100000000) : ℚ) : ℝ))≤32/10^8 at q3259
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t13 P] at q3259
  push_cast at q3259
  norm_num at q3259
  have q3364 : (1122089/1000000)+4*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨0,by decide⟩)
    change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3365 : (920939/1000000)+9*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (DiskCovering.N25.Lower.B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3389 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨15,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 15 from (by have lower := radius_min P 15; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((589/625) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97399/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨15,by decide⟩).first (data.get ⟨15,by decide⟩).last = ((97383177/100000000) : ℚ) by dsimp [data]; norm_num] at q3389
  change -(((92387953/100000000) : ℚ) : ℝ)*z15.1-(((-38268343/100000000) : ℚ) : ℝ)*z15.2+(((97383177/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((99952609/100000000) : ℚ) : ℝ)+((((97383177/100000000) : ℚ) : ℝ)-(((99952609/100000000) : ℚ) : ℝ))/((((97399/100000) : ℚ) : ℝ)-(((589/625) : ℚ) : ℝ))*(theta P Finset.univ 15-(((589/625) : ℚ) : ℝ))-(((97383177/100000000) : ℚ) : ℝ))≤32/10^8 at q3389
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t15 P] at q3389
  push_cast at q3389
  norm_num at q3389
  have q3390 := DiskCovering.N25.Lower.B16.Plane.Short.Sector.sound _ (row_checked ⟨16,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show ((52170737652378/23914631173811):ℝ)≤radiusAt P 15 from (by have lower := radius_min P 15; norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at lower ⊢; exact lower))
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((589/625) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97399/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨16,by decide⟩).first (data.get ⟨16,by decide⟩).last = ((3109353/3125000) : ℚ) by dsimp [data]; norm_num] at q3390
  change -(((48296291/50000000) : ℚ) : ℝ)*z15.1-(((-1617619/6250000) : ℚ) : ℝ)*z15.2+(((3109353/3125000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((3109353/3125000) : ℚ) : ℝ)+((((2487913/2500000) : ℚ) : ℝ)-(((3109353/3125000) : ℚ) : ℝ))/((((97399/100000) : ℚ) : ℝ)-(((589/625) : ℚ) : ℝ))*(theta P Finset.univ 15-(((589/625) : ℚ) : ℝ))-(((3109353/3125000) : ℚ) : ℝ))≤32/10^8 at q3390
  rw [DiskCovering.N25.Lower.B16.Plane.Short.Block001.t15 P] at q3390
  push_cast at q3390
  norm_num at q3390
  have pos0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]
  have pos1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]
  have pos2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3169 (by norm_num : (0 : ℝ) ≤ (3357/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3205 (by norm_num : (0 : ℝ) ≤ (16643/10000000)))
      (mul_le_mul_of_nonneg_left q3229 (by norm_num : (0 : ℝ) ≤ (6747/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3241 (by norm_num : (0 : ℝ) ≤ (58849/10000000)))
      (mul_le_mul_of_nonneg_left q3242 (by norm_num : (0 : ℝ) ≤ (123511/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3258 (by norm_num : (0 : ℝ) ≤ (147109/10000000)))
      (mul_le_mul_of_nonneg_left q3259 (by norm_num : (0 : ℝ) ≤ (23693/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3364 (by norm_num : (0 : ℝ) ≤ (360997/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3365 (by norm_num : (0 : ℝ) ≤ (9531/5000000)))
      (mul_le_mul_of_nonneg_left q3389 (by norm_num : (0 : ℝ) ≤ (159/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3390 (by norm_num : (0 : ℝ) ≤ (189741/5000000)))
      (mul_le_mul_of_nonneg_left pos0 (by norm_num : (0 : ℝ) ≤ (1858532114638016791918589998636906586689/22401535760818429252480593439253328000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos1 (by norm_num : (0 : ℝ) ≤ (1822908559778253194716654863808870649089/11200767880409214626240296719626664000000000000)))
      (mul_le_mul_of_nonneg_left pos2 (by norm_num : (0 : ℝ) ≤ (1834783078064841060450633242084882628289/7467178586939476417493531146417776000000000000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-4182599977237642421663740411181890461791/5600383940204607313120148359813332000000000000)*P.Y 1 + (-246000916699693053655530793344451670963/896061430432737170099223737570133120000000000)*P.X 2 + (-4385898977508997699982899261412525393693/11200767880409214626240296719626664000000000000)*P.Y 2 + (-329203135256189457526057548770864009557/1066739798134210916784790163773968000000000000)*P.X 3 + (-4819177185181022581425990121313511604951/2800191970102303656560074179906666000000000000)*P.Y 3 + (157535830815851312010494467437023293119287/694447608585371306826898396616853168000000000000)*P.X 4 + (-83300315436131160107277502456094807444053/38580422699187294823716577589825176000000000000)*P.Y 4 + (-208913296930606912373112633532907768850079/138889521717074261365379679323370633600000000000)*P.X 5 + (210138079273522753876142745563090511376241/173611902146342826706724599154213292000000000000)*P.Y 5 + (-3972637193362174805821810974316616116681/5935449646028814588264088859973104000000000000)*P.X 6 + (-1520480784700733060831613821260878554689/11200767880409214626240296719626664000000000000)*P.Y 6 + (-1182429454763449329744637643884850522689/22401535760818429252480593439253328000000000000)*P.X 7 + (1/2500000)*P.arc 0 + (-1/2000000)*P.arc 1) ≤ (21202176599302281980400360408529734413742677/26041785321951424006008689873131993800000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]
  have neg4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have neg5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]
  have neg6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]
  have neg7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have neg9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]
  have neg10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have pos11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]
  have neg12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]
  have neg13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have neg14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]
  have pos16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]
  have neg17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg3 (by norm_num : (0 : ℝ) ≤ (4182599977237642421663740411181890461791/5600383940204607313120148359813332000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg4 (by norm_num : (0 : ℝ) ≤ (246000916699693053655530793344451670963/896061430432737170099223737570133120000000000)))
      (mul_le_mul_of_nonneg_left neg5 (by norm_num : (0 : ℝ) ≤ (4385898977508997699982899261412525393693/11200767880409214626240296719626664000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg6 (by norm_num : (0 : ℝ) ≤ (329203135256189457526057548770864009557/1066739798134210916784790163773968000000000000)))
      (mul_le_mul_of_nonneg_left neg7 (by norm_num : (0 : ℝ) ≤ (4819177185181022581425990121313511604951/2800191970102303656560074179906666000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (157535830815851312010494467437023293119287/694447608585371306826898396616853168000000000000)))
      (mul_le_mul_of_nonneg_left neg9 (by norm_num : (0 : ℝ) ≤ (83300315436131160107277502456094807444053/38580422699187294823716577589825176000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg10 (by norm_num : (0 : ℝ) ≤ (208913296930606912373112633532907768850079/138889521717074261365379679323370633600000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos11 (by norm_num : (0 : ℝ) ≤ (210138079273522753876142745563090511376241/173611902146342826706724599154213292000000000000)))
      (mul_le_mul_of_nonneg_left neg12 (by norm_num : (0 : ℝ) ≤ (3972637193362174805821810974316616116681/5935449646028814588264088859973104000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg13 (by norm_num : (0 : ℝ) ≤ (1520480784700733060831613821260878554689/11200767880409214626240296719626664000000000000)))
      (mul_le_mul_of_nonneg_left neg14 (by norm_num : (0 : ℝ) ≤ (1182429454763449329744637643884850522689/22401535760818429252480593439253328000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos16 (by norm_num : (0 : ℝ) ≤ (1/2500000)))
      (mul_le_mul_of_nonneg_left neg17 (by norm_num : (0 : ℝ) ≤ (1/2000000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-111/125000000)*P.arc 2 + (-1/1250000)*P.arc 4 + (1/5000000)*P.arc 5 + (-3/5000000)*P.arc 6 + (3/10000000)*P.arc 7 + (-36928389/1000000000000000)*(place P t (node P 0)).1 + (-25838401/1000000000000000)*(place P t (node P 0)).2 + (29742229/500000000000000)*(place P t (node P 1)).1 + (-19389107/1000000000000000)*(place P t (node P 1)).2 + (5398077/500000000000000)*(place P t (node P 8)).1 + (-22088343/500000000000000)*(place P t (node P 8)).2 + (-1564021/20000000000000)*(place P t (node P 10)).1 + (30618461/1000000000000000)*(place P t (node P 10)).2 + (52882273/1000000000000000)*(place P t (node P 11)).1) ≤ (366001739/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z11 := place P t (node P 11)
  have neg18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have neg19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]
  have pos20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]
  have neg21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have pos22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]
  have neg23 : -z0.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).1).1]
  have neg24 : -z0.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).2).1]
  have pos25 : z1.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).1).2]
  have neg26 : -z1.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).2).1]
  have pos39 : z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).2]
  have neg40 : -z8.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).2).1]
  have neg43 : -z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).1]
  have pos44 : z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).2]
  have pos45 : z11.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).1).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg18 (by norm_num : (0 : ℝ) ≤ (111/125000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg19 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left pos20 (by norm_num : (0 : ℝ) ≤ (1/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg21 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left pos22 (by norm_num : (0 : ℝ) ≤ (3/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg23 (by norm_num : (0 : ℝ) ≤ (36928389/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg24 (by norm_num : (0 : ℝ) ≤ (25838401/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos25 (by norm_num : (0 : ℝ) ≤ (29742229/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg26 (by norm_num : (0 : ℝ) ≤ (19389107/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos39 (by norm_num : (0 : ℝ) ≤ (5398077/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg40 (by norm_num : (0 : ℝ) ≤ (22088343/500000000000000)))
      (mul_le_mul_of_nonneg_left neg43 (by norm_num : (0 : ℝ) ≤ (1564021/20000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos44 (by norm_num : (0 : ℝ) ≤ (30618461/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos45 (by norm_num : (0 : ℝ) ≤ (52882273/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((56498197/1000000000000000)*(place P t (node P 11)).2 + (-24934931/250000000000000)*(place P t (node P 12)).1 + (-8010019/500000000000000)*(place P t (node P 12)).2 + (2075801/40000000000000)*(place P t (node P 13)).1 + (-4204113/500000000000000)*(place P t (node P 13)).2 + (13660939/500000000000000)*(place P t (node P 14)).1 + (19084763/1000000000000000)*(place P t (node P 14)).2 + (-36279379/500000000000000)*(place P t (node P 15)).1 + (-2116193/500000000000000)*(place P t (node P 15)).2 + (-11897657/1000000000000000)*(place P t (C.center (P.site 8))).1 + (141769/250000000000000)*(place P t (C.center (P.site 8))).2 + (40074881/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (-9117863/200000000000000)*(place P t (face P (f1 P key)).witness).2 + (38183629/1000000000000000)*(place P t (face P (f5 P key)).witness).1) ≤ (492071553/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z11 := place P t (node P 11)
  let z12 := place P t (node P 12)
  let z13 := place P t (node P 13)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  have pos46 : z11.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 11)).2).2]
  have neg47 : -z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).1]
  have neg48 : -z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).1]
  have pos49 : z13.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).1).2]
  have neg50 : -z13.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 13)).2).1]
  have pos51 : z14.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).1).2]
  have pos52 : z14.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).2).2]
  have neg53 : -z15.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).1).1]
  have neg54 : -z15.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).2).1]
  have neg55 : -z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).1]
  have pos56 : z16.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).2).2]
  have pos59 : z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).2]
  have neg60 : -z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).1]
  have pos67 : z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos46 (by norm_num : (0 : ℝ) ≤ (56498197/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg47 (by norm_num : (0 : ℝ) ≤ (24934931/250000000000000)))
      (mul_le_mul_of_nonneg_left neg48 (by norm_num : (0 : ℝ) ≤ (8010019/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos49 (by norm_num : (0 : ℝ) ≤ (2075801/40000000000000)))
      (mul_le_mul_of_nonneg_left neg50 (by norm_num : (0 : ℝ) ≤ (4204113/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos51 (by norm_num : (0 : ℝ) ≤ (13660939/500000000000000)))
      (mul_le_mul_of_nonneg_left pos52 (by norm_num : (0 : ℝ) ≤ (19084763/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg53 (by norm_num : (0 : ℝ) ≤ (36279379/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg54 (by norm_num : (0 : ℝ) ≤ (2116193/500000000000000)))
      (mul_le_mul_of_nonneg_left neg55 (by norm_num : (0 : ℝ) ≤ (11897657/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos56 (by norm_num : (0 : ℝ) ≤ (141769/250000000000000)))
      (mul_le_mul_of_nonneg_left pos59 (by norm_num : (0 : ℝ) ≤ (40074881/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg60 (by norm_num : (0 : ℝ) ≤ (9117863/200000000000000)))
      (mul_le_mul_of_nonneg_left pos67 (by norm_num : (0 : ℝ) ≤ (38183629/1000000000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((17039/488281250000)*(place P t (face P (f5 P key)).witness).2 + (2332911/62500000000000)*(place P t (face P (f6 P key)).witness).1 + (-44871291/1000000000000000)*(place P t (face P (f6 P key)).witness).2 + (-1531243/1000000000000000)*(place P t (face P (f7 P key)).witness).1 + (10056031/200000000000000)*(place P t (face P (f7 P key)).witness).2 + (-4193791/100000000000000)*radiusAt P 1 + (2292571/250000000000000)*radiusAt P 3 + (35678069/1000000000000000)*radiusAt P 4 + (33590291/500000000000000)*radiusAt P 7 + (19834491/500000000000000)*radiusAt P 8 + (-1308699/100000000000000)*radiusAt P 9 + (3743961/50000000000000)*radiusAt P 10 + (1471323/25000000000000)*radiusAt P 11 + (-5101033/100000000000000)*radiusAt P 12) ≤ (227167597/100000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have pos68 : z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).2]
  have pos69 : z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).2]
  have neg70 : -z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).1]
  have neg71 : -z24.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).1).1]
  have pos72 : z24.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).2).2]
  have neg74 : -radiusAt P 1≤0 := by linarith only [(radiusAt_bounds P 1).1]
  have pos76 : radiusAt P 3≤5 := by linarith only [(radiusAt_bounds P 3).2]
  have pos77 : radiusAt P 4≤5 := by linarith only [(radiusAt_bounds P 4).2]
  have pos80 : radiusAt P 7≤5 := by linarith only [(radiusAt_bounds P 7).2]
  have pos81 : radiusAt P 8≤5 := by linarith only [(radiusAt_bounds P 8).2]
  have neg82 : -radiusAt P 9≤0 := by linarith only [(radiusAt_bounds P 9).1]
  have pos83 : radiusAt P 10≤5 := by linarith only [(radiusAt_bounds P 10).2]
  have pos84 : radiusAt P 11≤5 := by linarith only [(radiusAt_bounds P 11).2]
  have neg85 : -radiusAt P 12≤0 := by linarith only [(radiusAt_bounds P 12).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos68 (by norm_num : (0 : ℝ) ≤ (17039/488281250000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos69 (by norm_num : (0 : ℝ) ≤ (2332911/62500000000000)))
      (mul_le_mul_of_nonneg_left neg70 (by norm_num : (0 : ℝ) ≤ (44871291/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg71 (by norm_num : (0 : ℝ) ≤ (1531243/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos72 (by norm_num : (0 : ℝ) ≤ (10056031/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg74 (by norm_num : (0 : ℝ) ≤ (4193791/100000000000000)))
      (mul_le_mul_of_nonneg_left pos76 (by norm_num : (0 : ℝ) ≤ (2292571/250000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos77 (by norm_num : (0 : ℝ) ≤ (35678069/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos80 (by norm_num : (0 : ℝ) ≤ (33590291/500000000000000)))
      (mul_le_mul_of_nonneg_left pos81 (by norm_num : (0 : ℝ) ≤ (19834491/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg82 (by norm_num : (0 : ℝ) ≤ (1308699/100000000000000)))
      (mul_le_mul_of_nonneg_left pos83 (by norm_num : (0 : ℝ) ≤ (3743961/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos84 (by norm_num : (0 : ℝ) ≤ (1471323/25000000000000)))
      (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (5101033/100000000000000)))))))
  linarith only [chunk_sum]

private theorem part9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((38704297/1000000000000000)*radiusAt P 13 + (-433087/12500000000000)*radiusAt P 15) ≤ (38704297/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 3=P.arc 2 := P.double_arc_eq 3 domain.2
  have marked : (3 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have pos86 : radiusAt P 13≤5 := by linarith only [(radiusAt_bounds P 13).2]
  have neg88 : -radiusAt P 15≤0 := by linarith only [(radiusAt_bounds P 15).1]
  have chunk_sum := (add_le_add (mul_le_mul_of_nonneg_left pos86 (by norm_num : (0 : ℝ) ≤ (38704297/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg88 (by norm_num : (0 : ℝ) ≤ (433087/12500000000000))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (hm : P.repeats={3}) : False := by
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

end DiskCovering.N25.Lower.B16.Plane.Short.Block003
