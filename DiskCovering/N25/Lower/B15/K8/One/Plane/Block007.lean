module

public import DiskCovering.N25.Lower.B16.Plane.Short.Radial
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Short.Radial
meta import DiskCovering.N25.Lower.B15.K8.One.Plane.Block003

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block007
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff vsub)

theorem actual_check : ((fun q : ℚ => decide (q<0))) ((-1042013699113/1000000000000000) : ℚ) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B16.Plane B16.Plane.Short DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List Sector := [
  ⟨(1/24), (48296291/50000000), (1617619/6250000), (1649/100000), (1537/20000), (6171963/6250000), (97566483/100000000)⟩,
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (491/6250), (12153/100000), (24988757/25000000), (777071/800000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (10513/50000), (25601/100000), (99295227/100000000), (98581031/100000000)⟩,
  ⟨(17/48), (-30438071/50000000), (39667667/50000000), (34259/100000), (19517/50000), (99735573/100000000), (24357051/25000000)⟩,
  ⟨(3/8), (-35355339/50000000), (35355339/50000000), (34259/100000), (19517/50000), (24483433/25000000), (19907173/20000000)⟩,
  ⟨(1/2), (-99999999/100000000), 0, (23791/50000), (26209/50000), (98848121/100000000), (98848121/100000000)⟩,
  ⟨(5/8), (-35355339/50000000), (-35355339/50000000), (30483/50000), (65741/100000), (19907173/20000000), (24483433/25000000)⟩,
  ⟨(31/48), (-30438071/50000000), (-39667667/50000000), (30483/50000), (65741/100000), (24357051/25000000), (99735573/100000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (74399/100000), (39487/50000), (98581031/100000000), (99295227/100000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (87847/100000), (5759/6250), (777071/800000), (24988757/25000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (18463/20000), (98351/100000), (97566483/100000000), (6171963/6250000)⟩
]

def valid (d : Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

private theorem face_mem_0 : {0,1,8}∈B16.Roles.faces 21 := by decide +kernel
private def f0 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{0,1,8},by rw [key]; exact face_mem_0⟩
private theorem face_mem_1 : {0,7,8}∈B16.Roles.faces 21 := by decide +kernel
private def f1 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{0,7,8},by rw [key]; exact face_mem_1⟩
private theorem face_mem_2 : {1,2,8}∈B16.Roles.faces 21 := by decide +kernel
private def f2 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{1,2,8},by rw [key]; exact face_mem_2⟩
private theorem face_mem_3 : {2,3,8}∈B16.Roles.faces 21 := by decide +kernel
private def f3 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{2,3,8},by rw [key]; exact face_mem_3⟩
private theorem face_mem_4 : {3,4,8}∈B16.Roles.faces 21 := by decide +kernel
private def f4 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{3,4,8},by rw [key]; exact face_mem_4⟩
private theorem face_mem_5 : {4,5,8}∈B16.Roles.faces 21 := by decide +kernel
private def f5 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{4,5,8},by rw [key]; exact face_mem_5⟩
private theorem face_mem_6 : {5,6,8}∈B16.Roles.faces 21 := by decide +kernel
private def f6 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{5,6,8},by rw [key]; exact face_mem_6⟩
private theorem face_mem_7 : {6,7,8}∈B16.Roles.faces 21 := by decide +kernel
private def f7 {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame) (key : P.row=21) : {a // a∈B16.Roles.faces P.row} := ⟨{6,7,8},by rw [key]; exact face_mem_7⟩

private theorem domain_of {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) : P.Profile [] (some 0) := by
  refine ⟨?_,hm⟩
  intro i hi
  change B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.not_mem_nil] at hi

private theorem part0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-53599/312500)*P.X 1 + (-53599/312500)*P.Y 1 + (-53599/312500)*P.X 2 + (-1021147/10000000)*P.Y 2 + (-53599/312500)*P.X 3 + (-1475331/10000000)*P.X 4 + (-53599/312500)*P.Y 4 + (-1021147/10000000)*P.X 5 + (-53599/312500)*P.Y 5 + (-53599/312500)*P.X 6 + (-53599/312500)*P.Y 6 + (-1365647/10000000)*P.arc 1 + (-45603607/400000000)*P.arc 2 + (-3430337/50000000)*P.arc 3 + (-25523997/200000000)*P.arc 4 + (-45603607/400000000)*P.arc 5 + (-1365647/10000000)*P.arc 6 + (-1253939/50000000)*P.arc 7 + (87676167397/100000000000000)*(place P t (node P 0)).1 + (34449999311/125000000000000)*(place P t (node P 2)).1 + (2983457503/6250000000000)*(place P t (node P 2)).2 + (34449999311/125000000000000)*(place P t (node P 14)).1 + (-2983457503/6250000000000)*(place P t (node P 14)).2 + (-44623381299/62500000000000)*(place P t (C.center (P.site 8))).1 + (-18483609669/62500000000000)*(place P t (C.center (P.site 8))).2 + (-6730689/1000000000000000)*(place P t (face P (f0 P key)).witness).1 + (-32158241/1000000000000000)*(place P t (face P (f0 P key)).witness).2 + (-713980831473/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (59153982589/200000000000000)*(place P t (face P (f1 P key)).witness).2) ≤ (-7578457516167/50000000000000) := by
  have domain := domain_of P key hm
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
  have q87 : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at q87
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
  have q167 : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at q167
  have q263 : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc] at q263
  push_cast at q263
  have q290 : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  let z0 := place P t (node P 0)
  let z2 := place P t (node P 2)
  let z14 := place P t (node P 14)
  let z16 := place P t (C.center (P.site 8))
  let z17 := place P t (face P (f0 P key)).witness
  let z18 := place P t (face P (f1 P key)).witness
  have rod360 : sqDist z17 z0≤1 := by
    have ht := face_rod P t (f0 P key) 0 (by simp [f0])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q360 := unit_projection z17 z0 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod360
  dsimp only [dot,vsub] at q360
  have rod419 : sqDist z17 z2≤1 := by
    have ht := face_rod P t (f0 P key) 1 (by simp [f0])
    rw [show P.site 1=P.shell 1 from P.site_shell 1] at ht
    exact ht
  have q419 := unit_projection z17 z2 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod419
  dsimp only [dot,vsub] at q419
  have rod438 : sqDist z17 z16≤1 := face_rod P t (f0 P key) 8 (by simp [f0])
  have q438 := unit_projection z17 z16 ((92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1) rod438
  dsimp only [dot,vsub] at q438
  have rod510 : sqDist z18 z0≤1 := by
    have ht := face_rod P t (f1 P key) 0 (by simp [f1])
    rw [show P.site 0=P.shell 0 from P.site_shell 0] at ht
    exact ht
  have q510 := unit_projection z18 z0 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod510
  dsimp only [dot,vsub] at q510
  have rod547 : sqDist z18 z14≤1 := by
    have ht := face_rod P t (f1 P key) 7 (by simp [f1])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q547 := unit_projection z18 z14 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod547
  dsimp only [dot,vsub] at q547
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q0 (by norm_num : (0 : ℝ) ≤ (1365647/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q87 (by norm_num : (0 : ℝ) ≤ (694021/10000000)))
      (mul_le_mul_of_nonneg_left q119 (by norm_num : (0 : ℝ) ≤ (63573/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q121 (by norm_num : (0 : ℝ) ≤ (349/5000)))
      (mul_le_mul_of_nonneg_left q135 (by norm_num : (0 : ℝ) ≤ (87061/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q137 (by norm_num : (0 : ℝ) ≤ (13143/2000000)))
      (mul_le_mul_of_nonneg_left q167 (by norm_num : (0 : ℝ) ≤ (694021/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q263 (by norm_num : (0 : ℝ) ≤ (53599/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left q290 (by norm_num : (0 : ℝ) ≤ (53599/312500)))
      (mul_le_mul_of_nonneg_left q360 (by norm_num : (0 : ℝ) ≤ (949/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q419 (by norm_num : (0 : ℝ) ≤ (689/1250000)))
      (mul_le_mul_of_nonneg_left q438 (by norm_num : (0 : ℝ) ≤ (483/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left q510 (by norm_num : (0 : ℝ) ≤ (949/2000000)))
      (mul_le_mul_of_nonneg_left q547 (by norm_num : (0 : ℝ) ≤ (689/1250000)))))))
  linarith only [chunk_sum]

private theorem part1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((2436975400097/500000000000000)*(place P t (node P 2)).1 + (781373221211/500000000000000)*(place P t (node P 2)).2 + (58660030659/50000000000000)*(place P t (node P 4)).1 + (1113917939321/125000000000000)*(place P t (node P 4)).2 + (-305972631931/62500000000000)*(place P t (node P 6)).1 + (1245174658711/250000000000000)*(place P t (node P 6)).2 + (-93283925961/25000000000000)*(place P t (node P 8)).1 + (-2667453731/3906250000000)*(place P t (node P 10)).1 + (-79640583859/31250000000000)*(place P t (node P 10)).2 + (637143251431/250000000000000)*(place P t (C.center (P.site 8))).1 + (-157630284853/12500000000000)*(place P t (C.center (P.site 8))).2 + (44623381299/62500000000000)*(place P t (face P (f1 P key)).witness).1 + (-18483609669/62500000000000)*(place P t (face P (f1 P key)).witness).2 + (24232841/500000000000000)*(place P t (face P (f2 P key)).witness).1 + (-3235923/100000000000000)*(place P t (face P (f2 P key)).witness).2 + (6516109/250000000000000)*(place P t (face P (f3 P key)).witness).1 + (-24251543/250000000000000)*(place P t (face P (f3 P key)).witness).2 + (1781809/250000000000000)*(place P t (face P (f4 P key)).witness).1 + (51265541/1000000000000000)*(place P t (face P (f4 P key)).witness).2 + (1781809/250000000000000)*(place P t (face P (f5 P key)).witness).1 + (-51265541/1000000000000000)*(place P t (face P (f5 P key)).witness).2) ≤ (125187/2500000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z2 := place P t (node P 2)
  let z4 := place P t (node P 4)
  let z6 := place P t (node P 6)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z16 := place P t (C.center (P.site 8))
  let z18 := place P t (face P (f1 P key)).witness
  let z19 := place P t (face P (f2 P key)).witness
  let z20 := place P t (face P (f3 P key)).witness
  let z21 := place P t (face P (f4 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  have rod624 : sqDist z18 z16≤1 := face_rod P t (f1 P key) 8 (by simp [f1])
  have q624 := unit_projection z18 z16 ((92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(-38268343/100000000))≤1) rod624
  dsimp only [dot,vsub] at q624
  have rod653 : sqDist z19 z2≤1 := by
    have ht := face_rod P t (f2 P key) 1 (by simp [f2])
    rw [show P.site 1=P.shell 1 from P.site_shell 1] at ht
    exact ht
  have q653 := unit_projection z19 z2 ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) rod653
  dsimp only [dot,vsub] at q653
  have rod654 : sqDist z19 z2≤1 := by
    have ht := face_rod P t (f2 P key) 1 (by simp [f2])
    rw [show P.site 1=P.shell 1 from P.site_shell 1] at ht
    exact ht
  have q654 := unit_projection z19 z2 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod654
  dsimp only [dot,vsub] at q654
  have rod713 : sqDist z19 z4≤1 := by
    have ht := face_rod P t (f2 P key) 2 (by simp [f2])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q713 := unit_projection z19 z4 ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) rod713
  dsimp only [dot,vsub] at q713
  have rod731 : sqDist z19 z16≤1 := face_rod P t (f2 P key) 8 (by simp [f2])
  have q731 := unit_projection z19 z16 ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) rod731
  dsimp only [dot,vsub] at q731
  have rod803 : sqDist z20 z4≤1 := by
    have ht := face_rod P t (f3 P key) 2 (by simp [f3])
    rw [show P.site 2=P.shell 2 from P.site_shell 2] at ht
    exact ht
  have q803 := unit_projection z20 z4 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod803
  dsimp only [dot,vsub] at q803
  have rod863 : sqDist z20 z6≤1 := by
    have ht := face_rod P t (f3 P key) 3 (by simp [f3])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q863 := unit_projection z20 z6 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod863
  dsimp only [dot,vsub] at q863
  have rod881 : sqDist z20 z16≤1 := face_rod P t (f3 P key) 8 (by simp [f3])
  have q881 := unit_projection z20 z16 ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) rod881
  dsimp only [dot,vsub] at q881
  have rod953 : sqDist z21 z6≤1 := by
    have ht := face_rod P t (f4 P key) 3 (by simp [f4])
    rw [show P.site 3=P.shell 3 from P.site_shell 3] at ht
    exact ht
  have q953 := unit_projection z21 z6 ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) rod953
  dsimp only [dot,vsub] at q953
  have rod967 : sqDist z21 z8≤1 := by
    have ht := face_rod P t (f4 P key) 4 (by simp [f4])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q967 := unit_projection z21 z8 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod967
  dsimp only [dot,vsub] at q967
  have rod1031 : sqDist z21 z16≤1 := face_rod P t (f4 P key) 8 (by simp [f4])
  have q1031 := unit_projection z21 z16 ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) rod1031
  dsimp only [dot,vsub] at q1031
  have rod1103 : sqDist z22 z8≤1 := by
    have ht := face_rod P t (f5 P key) 4 (by simp [f5])
    rw [show P.site 4=P.shell 4 from P.site_shell 4] at ht
    exact ht
  have q1103 := unit_projection z22 z8 ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) rod1103
  dsimp only [dot,vsub] at q1103
  have rod1117 : sqDist z22 z10≤1 := by
    have ht := face_rod P t (f5 P key) 5 (by simp [f5])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1117 := unit_projection z22 z10 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod1117
  dsimp only [dot,vsub] at q1117
  have rod1183 : sqDist z22 z16≤1 := face_rod P t (f5 P key) 8 (by simp [f5])
  have q1183 := unit_projection z22 z16 ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) rod1183
  dsimp only [dot,vsub] at q1183
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q624 (by norm_num : (0 : ℝ) ≤ (483/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left q653 (by norm_num : (0 : ℝ) ≤ (8071/2500000)))
      (mul_le_mul_of_nonneg_left q654 (by norm_num : (0 : ℝ) ≤ (9501/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q713 (by norm_num : (0 : ℝ) ≤ (12161/2500000)))
      (mul_le_mul_of_nonneg_left q731 (by norm_num : (0 : ℝ) ≤ (723/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left q803 (by norm_num : (0 : ℝ) ≤ (12161/2500000)))
      (mul_le_mul_of_nonneg_left q863 (by norm_num : (0 : ℝ) ≤ (12161/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q881 (by norm_num : (0 : ℝ) ≤ (8599/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q953 (by norm_num : (0 : ℝ) ≤ (1649/625000)))
      (mul_le_mul_of_nonneg_left q967 (by norm_num : (0 : ℝ) ≤ (21543/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1031 (by norm_num : (0 : ℝ) ≤ (7357/2500000)))
      (mul_le_mul_of_nonneg_left q1103 (by norm_num : (0 : ℝ) ≤ (21543/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1117 (by norm_num : (0 : ℝ) ≤ (1649/625000)))
      (mul_le_mul_of_nonneg_left q1183 (by norm_num : (0 : ℝ) ≤ (7357/2500000)))))))
  linarith only [chunk_sum]

private theorem part2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((32439/1250000)*P.X 1 + (97317/10000000)*P.arc 1 + (125397/10000000)*P.arc 7 + (-6849999863/7812500000000)*(place P t (node P 0)).1 + (29221577/1000000000000000)*(place P t (node P 1)).1 + (-5118371/200000000000000)*(place P t (node P 1)).2 + (-188194260261/200000000000000)*(place P t (node P 2)).1 + (77952614691/200000000000000)*(place P t (node P 2)).2 + (-52658674447/12500000000000)*(place P t (node P 10)).1 + (-608049987839/250000000000000)*(place P t (node P 10)).2 + (58660030659/50000000000000)*(place P t (node P 12)).1 + (-1113917939321/125000000000000)*(place P t (node P 12)).2 + (3932979498889/1000000000000000)*(place P t (node P 14)).1 + (-1952509515877/1000000000000000)*(place P t (node P 14)).2 + (1379371292537/1000000000000000)*(place P t (node P 15)).1 + (-73913599453/200000000000000)*(place P t (node P 15)).2 + (-458632996933/250000000000000)*(place P t (C.center (P.site 8))).1 + (403317516967/31250000000000)*(place P t (C.center (P.site 8))).2 + (6516109/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (24251543/250000000000000)*(place P t (face P (f6 P key)).witness).2 + (24232841/500000000000000)*(place P t (face P (f7 P key)).witness).1 + (3235923/100000000000000)*(place P t (face P (f7 P key)).witness).2 + (-1265569/25000000000000)*radiusAt P 1 + (-10813/10000000)*radiusAt P 2) ≤ (880680520559/25000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block003.bounds P domain
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have rod1207 : sqDist z23 z10≤1 := by
    have ht := face_rod P t (f6 P key) 5 (by simp [f6])
    rw [show P.site 5=P.shell 5 from P.site_shell 5] at ht
    exact ht
  have q1207 := unit_projection z23 z10 ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) rod1207
  dsimp only [dot,vsub] at q1207
  have rod1267 : sqDist z23 z12≤1 := by
    have ht := face_rod P t (f6 P key) 6 (by simp [f6])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1267 := unit_projection z23 z12 ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) rod1267
  dsimp only [dot,vsub] at q1267
  have rod1333 : sqDist z23 z16≤1 := face_rod P t (f6 P key) 8 (by simp [f6])
  have q1333 := unit_projection z23 z16 ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) rod1333
  dsimp only [dot,vsub] at q1333
  have rod1357 : sqDist z24 z12≤1 := by
    have ht := face_rod P t (f7 P key) 6 (by simp [f7])
    rw [show P.site 6=P.shell 6 from P.site_shell 6] at ht
    exact ht
  have q1357 := unit_projection z24 z12 ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) rod1357
  dsimp only [dot,vsub] at q1357
  have rod1416 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1416 := unit_projection z24 z14 ((-92387953/100000000),(38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(38268343/100000000))≤1) rod1416
  dsimp only [dot,vsub] at q1416
  have rod1417 : sqDist z24 z14≤1 := by
    have ht := face_rod P t (f7 P key) 7 (by simp [f7])
    rw [show P.site 7=P.shell 7 from P.site_shell 7] at ht
    exact ht
  have q1417 := unit_projection z24 z14 ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) rod1417
  dsimp only [dot,vsub] at q1417
  have rod1483 : sqDist z24 z16≤1 := face_rod P t (f7 P key) 8 (by simp [f7])
  have q1483 := unit_projection z24 z16 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod1483
  dsimp only [dot,vsub] at q1483
  have rod1523 : sqDist z0 z1≤1 := node_rod P t 0
  have q1523 := unit_projection z0 z1 ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) rod1523
  dsimp only [dot,vsub] at q1523
  have rod1584 : sqDist z1 z2≤1 := node_rod P t 1
  have q1584 := unit_projection z1 z2 ((92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(-38268343/100000000))≤1) rod1584
  dsimp only [dot,vsub] at q1584
  have rod2190 : sqDist z14 z15≤1 := node_rod P t 14
  have q2190 := unit_projection z14 z15 ((-92387953/100000000),(-38268343/100000000)) (by norm_num [sqNorm] : sqNorm ((-92387953/100000000),(-38268343/100000000))≤1) rod2190
  dsimp only [dot,vsub] at q2190
  have rod2251 : sqDist z15 z0≤1 := node_rod P t 15
  have q2251 := unit_projection z15 z0 ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) rod2251
  dsimp only [dot,vsub] at q2251
  have q2352 : (920939/1000000)+9*P.arc 0+1≤radiusAt P 1 := by
    have h := witness_plane P 0 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 0+1≤radiusAt P 1 at h
    push_cast at h
    linarith only [h]
  rw [sameArc] at q2352
  have q2358 := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (gauge (1:Fin 16)) (radiusAt_bounds P 1).1 (show (0:ℝ)≤radiusAt P 1 from (radiusAt_bounds P 1).1)
    (box_of_inUnitDisk P t _ (node_mem P 1))
    (show (((1649/100000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((1537/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨a2,a3⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((97566483/100000000) : ℚ) by dsimp [data]; norm_num] at q2358
  change -(((48296291/50000000) : ℚ) : ℝ)*z1.1-(((1617619/6250000) : ℚ) : ℝ)*z1.2+(((97566483/100000000) : ℚ) : ℝ)*radiusAt P 1+0*((((6171963/6250000) : ℚ) : ℝ)+((((97566483/100000000) : ℚ) : ℝ)-(((6171963/6250000) : ℚ) : ℝ))/((((1537/20000) : ℚ) : ℝ)-(((1649/100000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1649/100000) : ℚ) : ℝ))-(((97566483/100000000) : ℚ) : ℝ))≤32/10^8 at q2358
  push_cast at q2358
  norm_num at q2358
  have q2393 : (-260857/1000000)+9*P.arc 1+24*P.X 1≤radiusAt P 2 := by
    have original := shell_plane P 1 false _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 1+((24 : ℚ) : ℝ)*P.X 1≤radiusAt P 2 at original
    push_cast at original
    linarith only [original]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1207 (by norm_num : (0 : ℝ) ≤ (12161/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left q1267 (by norm_num : (0 : ℝ) ≤ (12161/2500000)))
      (mul_le_mul_of_nonneg_left q1333 (by norm_num : (0 : ℝ) ≤ (8599/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1357 (by norm_num : (0 : ℝ) ≤ (12161/2500000)))
      (mul_le_mul_of_nonneg_left q1416 (by norm_num : (0 : ℝ) ≤ (9501/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q1417 (by norm_num : (0 : ℝ) ≤ (8071/2500000)))
      (mul_le_mul_of_nonneg_left q1483 (by norm_num : (0 : ℝ) ≤ (723/100000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1523 (by norm_num : (0 : ℝ) ≤ (137/156250)))
      (add_le_add (mul_le_mul_of_nonneg_left q1584 (by norm_num : (0 : ℝ) ≤ (2037/2000000)))
      (mul_le_mul_of_nonneg_left q2190 (by norm_num : (0 : ℝ) ≤ (2037/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2251 (by norm_num : (0 : ℝ) ≤ (137/156250)))
      (mul_le_mul_of_nonneg_left q2352 (by norm_num : (0 : ℝ) ≤ (13933/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2358 (by norm_num : (0 : ℝ) ≤ (357/250000)))
      (mul_le_mul_of_nonneg_left q2393 (by norm_num : (0 : ℝ) ≤ (10813/10000000)))))))
  linarith only [chunk_sum]

private theorem part3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((4549/31250)*P.X 1 + (42879/250000)*P.Y 1 + (857587/5000000)*P.X 2 + (25529/250000)*P.Y 2 + (42879/250000)*P.X 3 + (36883/250000)*P.X 4 + (42879/250000)*P.Y 4 + (25529/250000)*P.X 5 + (79271/625000)*P.arc 1 + (8907/78125)*P.arc 2 + (42879/625000)*P.arc 3 + (39881/312500)*P.arc 4 + (25529/625000)*P.arc 5 + (-210431181819/50000000000000)*(place P t (node P 2)).1 + (-2429849951403/1000000000000000)*(place P t (node P 2)).2 + (-586597750479/500000000000000)*(place P t (node P 4)).1 + (-2227826172663/250000000000000)*(place P t (node P 4)).2 + (2447766038073/500000000000000)*(place P t (node P 6)).1 + (-2490351394017/500000000000000)*(place P t (node P 6)).2 + (3731299962687/1000000000000000)*(place P t (node P 8)).1 + (8649719387/8000000000000)*radiusAt P 2 + (30114171/500000000000000)*radiusAt P 4 + (-3245673/250000000000000)*radiusAt P 6 + (19938873/1000000000000000)*radiusAt P 8 + (-8551/1250000)*radiusAt P 10) ≤ (5995516666143/125000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block003.bounds P domain
  let z2 := place P t (node P 2)
  let z4 := place P t (node P 4)
  let z6 := place P t (node P 6)
  let z8 := place P t (node P 8)
  have q2400 : (-815121/500000)+16*P.arc 1+40*P.X 1≤radiusAt P 2 := by
    have original := shell_plane P 1 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((40 : ℚ) : ℝ)*P.X 1≤radiusAt P 2 at original
    push_cast at original
    linarith only [original]
  have q2453 := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (gauge (2:Fin 16)) (radiusAt_bounds P 2).1 (show (0:ℝ)≤radiusAt P 2 from (radiusAt_bounds P 2).1)
    (box_of_inUnitDisk P t _ (node_mem P 2))
    (show (((491/6250) : ℚ) : ℝ)≤theta P Finset.univ 2 ∧ theta P Finset.univ 2≤(((12153/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a4,a5⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((777071/800000) : ℚ) by dsimp [data]; norm_num] at q2453
  change -(((4330127/5000000) : ℚ) : ℝ)*z2.1-(((49999999/100000000) : ℚ) : ℝ)*z2.2+(((777071/800000) : ℚ) : ℝ)*radiusAt P 2+0*((((24988757/25000000) : ℚ) : ℝ)+((((777071/800000) : ℚ) : ℝ)-(((24988757/25000000) : ℚ) : ℝ))/((((12153/100000) : ℚ) : ℝ)-(((491/6250) : ℚ) : ℝ))*(theta P Finset.univ 2-(((491/6250) : ℚ) : ℝ))-(((777071/800000) : ℚ) : ℝ))≤32/10^8 at q2453
  push_cast at q2453
  norm_num at q2453
  have q2521 : (18837/500000)+16*P.arc 2+14*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((14 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2523 : (-815121/500000)+16*P.arc 2+40*P.X 2≤radiusAt P 4 := by
    have original := shell_plane P 2 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2559 : (-815121/500000)+16*P.arc 1+40*P.Y 1≤radiusAt P 4 := by
    have original := shell_plane P 2 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((40 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at original
    push_cast at original
    linarith only [original]
  have q2582 := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (gauge (4:Fin 16)) (radiusAt_bounds P 4).1 (show (0:ℝ)≤radiusAt P 4 from (radiusAt_bounds P 4).1)
    (box_of_inUnitDisk P t _ (node_mem P 4))
    (show (((10513/50000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((25601/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a8,a9⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((98581031/100000000) : ℚ) by dsimp [data]; norm_num] at q2582
  change -(((13052619/100000000) : ℚ) : ℝ)*z4.1-(((49572243/50000000) : ℚ) : ℝ)*z4.2+(((98581031/100000000) : ℚ) : ℝ)*radiusAt P 4+0*((((99295227/100000000) : ℚ) : ℝ)+((((98581031/100000000) : ℚ) : ℝ)-(((99295227/100000000) : ℚ) : ℝ))/((((25601/100000) : ℚ) : ℝ)-(((10513/50000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((10513/50000) : ℚ) : ℝ))-(((98581031/100000000) : ℚ) : ℝ))≤32/10^8 at q2582
  push_cast at q2582
  norm_num at q2582
  have q2645 : (-815121/500000)+16*P.arc 3+40*P.X 3≤radiusAt P 6 := by
    have original := shell_plane P 3 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+((40 : ℚ) : ℝ)*P.X 3≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2681 : (-815121/500000)+16*P.arc 2+40*P.Y 2≤radiusAt P 6 := by
    have original := shell_plane P 3 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.Y 2≤radiusAt P 6 at original
    push_cast at original
    linarith only [original]
  have q2704 := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((34259/100000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((19517/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((24357051/25000000) : ℚ) by dsimp [data]; norm_num] at q2704
  change -(((-30438071/50000000) : ℚ) : ℝ)*z6.1-(((39667667/50000000) : ℚ) : ℝ)*z6.2+(((24357051/25000000) : ℚ) : ℝ)*radiusAt P 6+0*((((99735573/100000000) : ℚ) : ℝ)+((((24357051/25000000) : ℚ) : ℝ)-(((99735573/100000000) : ℚ) : ℝ))/((((19517/50000) : ℚ) : ℝ)-(((34259/100000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((34259/100000) : ℚ) : ℝ))-(((24357051/25000000) : ℚ) : ℝ))≤32/10^8 at q2704
  push_cast at q2704
  norm_num at q2704
  have q2705 := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (gauge (6:Fin 16)) (radiusAt_bounds P 6).1 (show (0:ℝ)≤radiusAt P 6 from (radiusAt_bounds P 6).1)
    (box_of_inUnitDisk P t _ (node_mem P 6))
    (show (((34259/100000) : ℚ) : ℝ)≤theta P Finset.univ 6 ∧ theta P Finset.univ 6≤(((19517/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a12,a13⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((24483433/25000000) : ℚ) by dsimp [data]; norm_num] at q2705
  change -(((-35355339/50000000) : ℚ) : ℝ)*z6.1-(((35355339/50000000) : ℚ) : ℝ)*z6.2+(((24483433/25000000) : ℚ) : ℝ)*radiusAt P 6+0*((((24483433/25000000) : ℚ) : ℝ)+((((19907173/20000000) : ℚ) : ℝ)-(((24483433/25000000) : ℚ) : ℝ))/((((19517/50000) : ℚ) : ℝ)-(((34259/100000) : ℚ) : ℝ))*(theta P Finset.univ 6-(((34259/100000) : ℚ) : ℝ))-(((24483433/25000000) : ℚ) : ℝ))≤32/10^8 at q2705
  push_cast at q2705
  norm_num at q2705
  have q2767 : (-815121/500000)+16*P.arc 4+40*P.X 4≤radiusAt P 8 := by
    have original := shell_plane P 4 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.X 4≤radiusAt P 8 at original
    push_cast at original
    linarith only [original]
  have q2826 := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (gauge (8:Fin 16)) (radiusAt_bounds P 8).1 (show (0:ℝ)≤radiusAt P 8 from (radiusAt_bounds P 8).1)
    (box_of_inUnitDisk P t _ (node_mem P 8))
    (show (((23791/50000) : ℚ) : ℝ)≤theta P Finset.univ 8 ∧ theta P Finset.univ 8≤(((26209/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a16,a17⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((98848121/100000000) : ℚ) by dsimp [data]; norm_num] at q2826
  change -(((-99999999/100000000) : ℚ) : ℝ)*z8.1-((0 : ℚ) : ℝ)*z8.2+(((98848121/100000000) : ℚ) : ℝ)*radiusAt P 8+0*((((98848121/100000000) : ℚ) : ℝ)+((((98848121/100000000) : ℚ) : ℝ)-(((98848121/100000000) : ℚ) : ℝ))/((((26209/50000) : ℚ) : ℝ)-(((23791/50000) : ℚ) : ℝ))*(theta P Finset.univ 8-(((23791/50000) : ℚ) : ℝ))-(((98848121/100000000) : ℚ) : ℝ))≤32/10^8 at q2826
  push_cast at q2826
  norm_num at q2826
  have q2888 : (-815121/500000)+16*P.arc 5+40*P.X 5≤radiusAt P 10 := by
    have original := shell_plane P 5 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.X 5≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have q2924 : (-815121/500000)+16*P.arc 4+40*P.Y 4≤radiusAt P 10 := by
    have original := shell_plane P 5 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+((40 : ℚ) : ℝ)*P.Y 4≤radiusAt P 10 at original
    push_cast at original
    linarith only [original]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2400 (by norm_num : (0 : ℝ) ≤ (4549/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2453 (by norm_num : (0 : ℝ) ≤ (48597/10000000)))
      (mul_le_mul_of_nonneg_left q2521 (by norm_num : (0 : ℝ) ≤ (4381/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2523 (by norm_num : (0 : ℝ) ≤ (20673/5000000)))
      (mul_le_mul_of_nonneg_left q2559 (by norm_num : (0 : ℝ) ≤ (42879/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2582 (by norm_num : (0 : ℝ) ≤ (44941/5000000)))
      (mul_le_mul_of_nonneg_left q2645 (by norm_num : (0 : ℝ) ≤ (42879/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2681 (by norm_num : (0 : ℝ) ≤ (25529/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2704 (by norm_num : (0 : ℝ) ≤ (2307/5000000)))
      (mul_le_mul_of_nonneg_left q2705 (by norm_num : (0 : ℝ) ≤ (65261/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2767 (by norm_num : (0 : ℝ) ≤ (36883/10000000)))
      (mul_le_mul_of_nonneg_left q2826 (by norm_num : (0 : ℝ) ≤ (37313/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q2888 (by norm_num : (0 : ℝ) ≤ (25529/10000000)))
      (mul_le_mul_of_nonneg_left q2924 (by norm_num : (0 : ℝ) ≤ (42879/10000000)))))))
  linarith only [chunk_sum]

private theorem part4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-3/1250000)*P.X 1 + (1/1250000)*P.Y 1 + (-3/5000000)*P.X 2 + (857587/5000000)*P.Y 5 + (42879/250000)*P.X 6 + (214399/1250000)*P.Y 6 + (45727/625000)*P.arc 5 + (1365653/10000000)*P.arc 6 + (125397/10000000)*P.arc 7 + (2447766038073/500000000000000)*(place P t (node P 10)).1 + (2490351394017/500000000000000)*(place P t (node P 10)).2 + (-586597750479/500000000000000)*(place P t (node P 12)).1 + (2227826172663/250000000000000)*(place P t (node P 12)).2 + (-210431181819/50000000000000)*(place P t (node P 14)).1 + (2429849951403/1000000000000000)*(place P t (node P 14)).2 + (-17241775887/12500000000000)*(place P t (node P 15)).1 + (577489983/1562500000000)*(place P t (node P 15)).2 + (1710196754327/250000000000000)*radiusAt P 10 + (30114171/500000000000000)*radiusAt P 12 + (-680613/8000000000000)*radiusAt P 14 + (-1265569/25000000000000)*radiusAt P 15) ≤ (6469848415633/375000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block003.bounds P domain
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  have q2947 := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((30483/50000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((65741/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((24483433/25000000) : ℚ) by dsimp [data]; norm_num] at q2947
  change -(((-35355339/50000000) : ℚ) : ℝ)*z10.1-(((-35355339/50000000) : ℚ) : ℝ)*z10.2+(((24483433/25000000) : ℚ) : ℝ)*radiusAt P 10+0*((((19907173/20000000) : ℚ) : ℝ)+((((24483433/25000000) : ℚ) : ℝ)-(((19907173/20000000) : ℚ) : ℝ))/((((65741/100000) : ℚ) : ℝ)-(((30483/50000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((30483/50000) : ℚ) : ℝ))-(((24483433/25000000) : ℚ) : ℝ))≤32/10^8 at q2947
  push_cast at q2947
  norm_num at q2947
  have q2948 := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (gauge (10:Fin 16)) (radiusAt_bounds P 10).1 (show (0:ℝ)≤radiusAt P 10 from (radiusAt_bounds P 10).1)
    (box_of_inUnitDisk P t _ (node_mem P 10))
    (show (((30483/50000) : ℚ) : ℝ)≤theta P Finset.univ 10 ∧ theta P Finset.univ 10≤(((65741/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a20,a21⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((24357051/25000000) : ℚ) by dsimp [data]; norm_num] at q2948
  change -(((-30438071/50000000) : ℚ) : ℝ)*z10.1-(((-39667667/50000000) : ℚ) : ℝ)*z10.2+(((24357051/25000000) : ℚ) : ℝ)*radiusAt P 10+0*((((24357051/25000000) : ℚ) : ℝ)+((((99735573/100000000) : ℚ) : ℝ)-(((24357051/25000000) : ℚ) : ℝ))/((((65741/100000) : ℚ) : ℝ)-(((30483/50000) : ℚ) : ℝ))*(theta P Finset.univ 10-(((30483/50000) : ℚ) : ℝ))-(((24357051/25000000) : ℚ) : ℝ))≤32/10^8 at q2948
  push_cast at q2948
  norm_num at q2948
  have q3010 : (-815121/500000)+16*P.arc 6+40*P.X 6≤radiusAt P 12 := by
    have original := shell_plane P 6 false _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.X 6≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3044 : (18837/500000)+16*P.arc 5+14*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (B16.Plane.Short.Radial.row_checked ⟨7,by decide⟩) (by decide)
    change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((14 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3046 : (-815121/500000)+16*P.arc 5+40*P.Y 5≤radiusAt P 12 := by
    have original := shell_plane P 6 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+((40 : ℚ) : ℝ)*P.Y 5≤radiusAt P 12 at original
    push_cast at original
    linarith only [original]
  have q3070 := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (gauge (12:Fin 16)) (radiusAt_bounds P 12).1 (show (0:ℝ)≤radiusAt P 12 from (radiusAt_bounds P 12).1)
    (box_of_inUnitDisk P t _ (node_mem P 12))
    (show (((74399/100000) : ℚ) : ℝ)≤theta P Finset.univ 12 ∧ theta P Finset.univ 12≤(((39487/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨a24,a25⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((98581031/100000000) : ℚ) by dsimp [data]; norm_num] at q3070
  change -(((13052619/100000000) : ℚ) : ℝ)*z12.1-(((-49572243/50000000) : ℚ) : ℝ)*z12.2+(((98581031/100000000) : ℚ) : ℝ)*radiusAt P 12+0*((((98581031/100000000) : ℚ) : ℝ)+((((99295227/100000000) : ℚ) : ℝ)-(((98581031/100000000) : ℚ) : ℝ))/((((39487/50000) : ℚ) : ℝ)-(((74399/100000) : ℚ) : ℝ))*(theta P Finset.univ 12-(((74399/100000) : ℚ) : ℝ))-(((98581031/100000000) : ℚ) : ℝ))≤32/10^8 at q3070
  push_cast at q3070
  norm_num at q3070
  have q3162 : (-260857/1000000)+9*P.arc 6+24*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨5,by decide⟩) (by decide)
    change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+((24 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3169 : (-815121/500000)+16*P.arc 6+40*P.Y 6≤radiusAt P 14 := by
    have original := shell_plane P 7 true _ (B16.Plane.Short.Radial.row_checked ⟨8,by decide⟩) (by decide)
    change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+((40 : ℚ) : ℝ)*P.Y 6≤radiusAt P 14 at original
    push_cast at original
    linarith only [original]
  have q3200 := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (gauge (14:Fin 16)) (radiusAt_bounds P 14).1 (show (0:ℝ)≤radiusAt P 14 from (radiusAt_bounds P 14).1)
    (box_of_inUnitDisk P t _ (node_mem P 14))
    (show (((87847/100000) : ℚ) : ℝ)≤theta P Finset.univ 14 ∧ theta P Finset.univ 14≤(((5759/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨a28,a29⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((777071/800000) : ℚ) by dsimp [data]; norm_num] at q3200
  change -(((4330127/5000000) : ℚ) : ℝ)*z14.1-(((-49999999/100000000) : ℚ) : ℝ)*z14.2+(((777071/800000) : ℚ) : ℝ)*radiusAt P 14+0*((((777071/800000) : ℚ) : ℝ)+((((24988757/25000000) : ℚ) : ℝ)-(((777071/800000) : ℚ) : ℝ))/((((5759/6250) : ℚ) : ℝ)-(((87847/100000) : ℚ) : ℝ))*(theta P Finset.univ 14-(((87847/100000) : ℚ) : ℝ))-(((777071/800000) : ℚ) : ℝ))≤32/10^8 at q3200
  push_cast at q3200
  norm_num at q3200
  have q3206 : (920939/1000000)+9*P.arc 7+1≤radiusAt P 15 := by
    have h := witness_plane P 7 _ (B16.Plane.Short.Radial.row_checked ⟨1,by decide⟩)
    change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at h
    push_cast at h
    linarith only [h]
  have q3229 := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (gauge (15:Fin 16)) (radiusAt_bounds P 15).1 (show (0:ℝ)≤radiusAt P 15 from (radiusAt_bounds P 15).1)
    (box_of_inUnitDisk P t _ (node_mem P 15))
    (show (((18463/20000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((98351/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨a30,a31⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((97566483/100000000) : ℚ) by dsimp [data]; norm_num] at q3229
  change -(((48296291/50000000) : ℚ) : ℝ)*z15.1-(((-1617619/6250000) : ℚ) : ℝ)*z15.2+(((97566483/100000000) : ℚ) : ℝ)*radiusAt P 15+0*((((97566483/100000000) : ℚ) : ℝ)+((((6171963/6250000) : ℚ) : ℝ)-(((97566483/100000000) : ℚ) : ℝ))/((((98351/100000) : ℚ) : ℝ)-(((18463/20000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((18463/20000) : ℚ) : ℝ))-(((97566483/100000000) : ℚ) : ℝ))≤32/10^8 at q3229
  push_cast at q3229
  norm_num at q3229
  have neg2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]
  have pos3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]
  have neg4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q2947 (by norm_num : (0 : ℝ) ≤ (65261/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left q2948 (by norm_num : (0 : ℝ) ≤ (2307/5000000)))
      (mul_le_mul_of_nonneg_left q3010 (by norm_num : (0 : ℝ) ≤ (42879/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3044 (by norm_num : (0 : ℝ) ≤ (4381/10000000)))
      (mul_le_mul_of_nonneg_left q3046 (by norm_num : (0 : ℝ) ≤ (20673/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left q3070 (by norm_num : (0 : ℝ) ≤ (44941/5000000)))
      (mul_le_mul_of_nonneg_left q3162 (by norm_num : (0 : ℝ) ≤ (10813/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3169 (by norm_num : (0 : ℝ) ≤ (4549/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left q3200 (by norm_num : (0 : ℝ) ≤ (48597/10000000)))
      (mul_le_mul_of_nonneg_left q3206 (by norm_num : (0 : ℝ) ≤ (13933/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q3229 (by norm_num : (0 : ℝ) ≤ (357/250000)))
      (mul_le_mul_of_nonneg_left neg2 (by norm_num : (0 : ℝ) ≤ (3/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left pos3 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left neg4 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))))
  linarith only [chunk_sum]

private theorem part5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-13/10000000)*P.Y 2 + (1/1250000)*P.X 3 + (11/10000000)*P.X 4 + (1/1250000)*P.Y 4 + (-13/10000000)*P.X 5 + (-3/5000000)*P.Y 5 + (1/1250000)*P.X 6 + (-3/1250000)*P.Y 6 + (-3/5000000)*P.arc 1 + (-233/400000000)*P.arc 2 + (17/50000000)*P.arc 3 + (157/200000000)*P.arc 4 + (-233/400000000)*P.arc 5 + (-3/5000000)*P.arc 6) ≤ (50688563/60000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]
  have pos6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]
  have pos8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]
  have pos9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]
  have neg10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]
  have neg11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]
  have pos12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]
  have neg13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]
  have neg16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]
  have neg17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]
  have pos18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]
  have pos19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]
  have neg20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]
  have neg21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg5 (by norm_num : (0 : ℝ) ≤ (13/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos6 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left pos8 (by norm_num : (0 : ℝ) ≤ (11/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos9 (by norm_num : (0 : ℝ) ≤ (1/1250000)))
      (mul_le_mul_of_nonneg_left neg10 (by norm_num : (0 : ℝ) ≤ (13/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg11 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left pos12 (by norm_num : (0 : ℝ) ≤ (1/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg13 (by norm_num : (0 : ℝ) ≤ (3/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg16 (by norm_num : (0 : ℝ) ≤ (3/5000000)))
      (mul_le_mul_of_nonneg_left neg17 (by norm_num : (0 : ℝ) ≤ (233/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos18 (by norm_num : (0 : ℝ) ≤ (17/50000000)))
      (mul_le_mul_of_nonneg_left pos19 (by norm_num : (0 : ℝ) ≤ (157/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg20 (by norm_num : (0 : ℝ) ≤ (233/400000000)))
      (mul_le_mul_of_nonneg_left neg21 (by norm_num : (0 : ℝ) ≤ (3/5000000)))))))
  linarith only [chunk_sum]

private theorem part6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-31/50000000)*P.arc 7 + (19154247/500000000000000)*(place P t (node P 0)).1 + (-29221577/1000000000000000)*(place P t (node P 1)).1 + (5118371/200000000000000)*(place P t (node P 1)).2 + (44143003/1000000000000000)*(place P t (node P 2)).1 + (-6382477/500000000000000)*(place P t (node P 2)).2 + (-2556111/500000000000000)*(place P t (node P 4)).1 + (-9705979/250000000000000)*(place P t (node P 4)).2 + (120139/4000000000000)*(place P t (node P 6)).1 + (415319/100000000000000)*(place P t (node P 6)).2 + (57075753/1000000000000000)*(place P t (node P 8)).1 + (120139/4000000000000)*(place P t (node P 10)).1 + (-415319/100000000000000)*(place P t (node P 10)).2 + (-2556111/500000000000000)*(place P t (node P 12)).1) ≤ (81132469/50000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z0 := place P t (node P 0)
  let z1 := place P t (node P 1)
  let z2 := place P t (node P 2)
  let z4 := place P t (node P 4)
  let z6 := place P t (node P 6)
  let z8 := place P t (node P 8)
  let z10 := place P t (node P 10)
  let z12 := place P t (node P 12)
  have neg22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]
  have pos23 : z0.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 0)).1).2]
  have neg25 : -z1.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).1).1]
  have pos26 : z1.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 1)).2).2]
  have pos27 : z2.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 2)).1).2]
  have neg28 : -z2.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 2)).2).1]
  have neg31 : -z4.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).1).1]
  have neg32 : -z4.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 4)).2).1]
  have pos35 : z6.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).1).2]
  have pos36 : z6.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 6)).2).2]
  have pos39 : z8.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 8)).1).2]
  have pos43 : z10.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).1).2]
  have neg44 : -z10.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 10)).2).1]
  have neg47 : -z12.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).1).1]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg22 (by norm_num : (0 : ℝ) ≤ (31/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos23 (by norm_num : (0 : ℝ) ≤ (19154247/500000000000000)))
      (mul_le_mul_of_nonneg_left neg25 (by norm_num : (0 : ℝ) ≤ (29221577/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos26 (by norm_num : (0 : ℝ) ≤ (5118371/200000000000000)))
      (mul_le_mul_of_nonneg_left pos27 (by norm_num : (0 : ℝ) ≤ (44143003/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg28 (by norm_num : (0 : ℝ) ≤ (6382477/500000000000000)))
      (mul_le_mul_of_nonneg_left neg31 (by norm_num : (0 : ℝ) ≤ (2556111/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg32 (by norm_num : (0 : ℝ) ≤ (9705979/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos35 (by norm_num : (0 : ℝ) ≤ (120139/4000000000000)))
      (mul_le_mul_of_nonneg_left pos36 (by norm_num : (0 : ℝ) ≤ (415319/100000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos39 (by norm_num : (0 : ℝ) ≤ (57075753/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos43 (by norm_num : (0 : ℝ) ≤ (120139/4000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg44 (by norm_num : (0 : ℝ) ≤ (415319/100000000000000)))
      (mul_le_mul_of_nonneg_left neg47 (by norm_num : (0 : ℝ) ≤ (2556111/500000000000000)))))))
  linarith only [chunk_sum]

private theorem part7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((9705979/250000000000000)*(place P t (node P 12)).2 + (44143003/1000000000000000)*(place P t (node P 14)).1 + (6382477/500000000000000)*(place P t (node P 14)).2 + (-29221577/1000000000000000)*(place P t (node P 15)).1 + (-5118371/200000000000000)*(place P t (node P 15)).2 + (-8364651/125000000000000)*(place P t (C.center (P.site 8))).1 + (6730689/1000000000000000)*(place P t (face P (f0 P key)).witness).1 + (32158241/1000000000000000)*(place P t (face P (f0 P key)).witness).2 + (6730689/1000000000000000)*(place P t (face P (f1 P key)).witness).1 + (-32158241/1000000000000000)*(place P t (face P (f1 P key)).witness).2 + (-24232841/500000000000000)*(place P t (face P (f2 P key)).witness).1 + (3235923/100000000000000)*(place P t (face P (f2 P key)).witness).2 + (-6516109/250000000000000)*(place P t (face P (f3 P key)).witness).1 + (24251543/250000000000000)*(place P t (face P (f3 P key)).witness).2) ≤ (499135893/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z12 := place P t (node P 12)
  let z14 := place P t (node P 14)
  let z15 := place P t (node P 15)
  let z16 := place P t (C.center (P.site 8))
  let z17 := place P t (face P (f0 P key)).witness
  let z18 := place P t (face P (f1 P key)).witness
  let z19 := place P t (face P (f2 P key)).witness
  let z20 := place P t (face P (f3 P key)).witness
  have pos48 : z12.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 12)).2).2]
  have pos51 : z14.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).1).2]
  have pos52 : z14.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 14)).2).2]
  have neg53 : -z15.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).1).1]
  have neg54 : -z15.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (node_mem P 15)).2).1]
  have neg55 : -z16.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ ((unitDisk_iff (C.center (P.site 8))).mpr (by nlinarith only [C.normalizedCover.radial_wall (P.site 8), sq_nonneg ρ]))).1).1]
  have pos57 : z17.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f0 P key)))).1).2]
  have pos58 : z17.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f0 P key)))).2).2]
  have pos59 : z18.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).1).2]
  have neg60 : -z18.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f1 P key)))).2).1]
  have neg61 : -z19.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f2 P key)))).1).1]
  have pos62 : z19.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f2 P key)))).2).2]
  have neg63 : -z20.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).1).1]
  have pos64 : z20.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f3 P key)))).2).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos48 (by norm_num : (0 : ℝ) ≤ (9705979/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos51 (by norm_num : (0 : ℝ) ≤ (44143003/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos52 (by norm_num : (0 : ℝ) ≤ (6382477/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg53 (by norm_num : (0 : ℝ) ≤ (29221577/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg54 (by norm_num : (0 : ℝ) ≤ (5118371/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg55 (by norm_num : (0 : ℝ) ≤ (8364651/125000000000000)))
      (mul_le_mul_of_nonneg_left pos57 (by norm_num : (0 : ℝ) ≤ (6730689/1000000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos58 (by norm_num : (0 : ℝ) ≤ (32158241/1000000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos59 (by norm_num : (0 : ℝ) ≤ (6730689/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg60 (by norm_num : (0 : ℝ) ≤ (32158241/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg61 (by norm_num : (0 : ℝ) ≤ (24232841/500000000000000)))
      (mul_le_mul_of_nonneg_left pos62 (by norm_num : (0 : ℝ) ≤ (3235923/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg63 (by norm_num : (0 : ℝ) ≤ (6516109/250000000000000)))
      (mul_le_mul_of_nonneg_left pos64 (by norm_num : (0 : ℝ) ≤ (24251543/250000000000000)))))))
  linarith only [chunk_sum]

private theorem part8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-1781809/250000000000000)*(place P t (face P (f4 P key)).witness).1 + (-51265541/1000000000000000)*(place P t (face P (f4 P key)).witness).2 + (-1781809/250000000000000)*(place P t (face P (f5 P key)).witness).1 + (51265541/1000000000000000)*(place P t (face P (f5 P key)).witness).2 + (-6516109/250000000000000)*(place P t (face P (f6 P key)).witness).1 + (-24251543/250000000000000)*(place P t (face P (f6 P key)).witness).2 + (-24232841/500000000000000)*(place P t (face P (f7 P key)).witness).1 + (-3235923/100000000000000)*(place P t (face P (f7 P key)).witness).2 + (1265569/25000000000000)*radiusAt P 1 + (680613/8000000000000)*radiusAt P 2 + (-30114171/500000000000000)*radiusAt P 4 + (3245673/250000000000000)*radiusAt P 6 + (-19938873/1000000000000000)*radiusAt P 8 + (3245673/250000000000000)*radiusAt P 10) ≤ (482345843/200000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  let z21 := place P t (face P (f4 P key)).witness
  let z22 := place P t (face P (f5 P key)).witness
  let z23 := place P t (face P (f6 P key)).witness
  let z24 := place P t (face P (f7 P key)).witness
  have neg65 : -z21.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).1).1]
  have neg66 : -z21.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f4 P key)))).2).1]
  have neg67 : -z22.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).1).1]
  have pos68 : z22.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f5 P key)))).2).2]
  have neg69 : -z23.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).1).1]
  have neg70 : -z23.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f6 P key)))).2).1]
  have neg71 : -z24.1≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).1).1]
  have neg72 : -z24.2≤5 := by linarith only [(abs_le.mp (box_of_inUnitDisk P t _ (face_mem (face P (f7 P key)))).2).1]
  have pos74 : radiusAt P 1≤5 := by linarith only [(radiusAt_bounds P 1).2]
  have pos75 : radiusAt P 2≤5 := by linarith only [(radiusAt_bounds P 2).2]
  have neg77 : -radiusAt P 4≤0 := by linarith only [(radiusAt_bounds P 4).1]
  have pos79 : radiusAt P 6≤5 := by linarith only [(radiusAt_bounds P 6).2]
  have neg81 : -radiusAt P 8≤0 := by linarith only [(radiusAt_bounds P 8).1]
  have pos83 : radiusAt P 10≤5 := by linarith only [(radiusAt_bounds P 10).2]
  have chunk_sum := (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg65 (by norm_num : (0 : ℝ) ≤ (1781809/250000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left neg66 (by norm_num : (0 : ℝ) ≤ (51265541/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg67 (by norm_num : (0 : ℝ) ≤ (1781809/250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left pos68 (by norm_num : (0 : ℝ) ≤ (51265541/1000000000000000)))
      (mul_le_mul_of_nonneg_left neg69 (by norm_num : (0 : ℝ) ≤ (6516109/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg70 (by norm_num : (0 : ℝ) ≤ (24251543/250000000000000)))
      (mul_le_mul_of_nonneg_left neg71 (by norm_num : (0 : ℝ) ≤ (24232841/500000000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg72 (by norm_num : (0 : ℝ) ≤ (3235923/100000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos74 (by norm_num : (0 : ℝ) ≤ (1265569/25000000000000)))
      (mul_le_mul_of_nonneg_left pos75 (by norm_num : (0 : ℝ) ≤ (680613/8000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left neg77 (by norm_num : (0 : ℝ) ≤ (30114171/500000000000000)))
      (mul_le_mul_of_nonneg_left pos79 (by norm_num : (0 : ℝ) ≤ (3245673/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left neg81 (by norm_num : (0 : ℝ) ≤ (19938873/1000000000000000)))
      (mul_le_mul_of_nonneg_left pos83 (by norm_num : (0 : ℝ) ≤ (3245673/250000000000000)))))))
  linarith only [chunk_sum]

private theorem part9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) (t : ℝ)
    (_gauge : ∀ h : Fin 16, place P t (node P h.val) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (length (node P h.val)/U) (2*Real.pi*theta P Finset.univ h.val)) :
    ((-30114171/500000000000000)*radiusAt P 12 + (680613/8000000000000)*radiusAt P 14 + (1265569/25000000000000)*radiusAt P 15) ≤ (27139877/40000000000000) := by
  have domain := domain_of P key hm
  classical
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have neg85 : -radiusAt P 12≤0 := by linarith only [(radiusAt_bounds P 12).1]
  have pos87 : radiusAt P 14≤5 := by linarith only [(radiusAt_bounds P 14).2]
  have pos88 : radiusAt P 15≤5 := by linarith only [(radiusAt_bounds P 15).2]
  have chunk_sum := (add_le_add (mul_le_mul_of_nonneg_left neg85 (by norm_num : (0 : ℝ) ≤ (30114171/500000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left pos87 (by norm_num : (0 : ℝ) ≤ (680613/8000000000000)))
      (mul_le_mul_of_nonneg_left pos88 (by norm_num : (0 : ℝ) ≤ (1265569/25000000000000)))))
  linarith only [chunk_sum]

theorem impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {frame : Classification.EightHub.Source C 15}
    (P : CatalogPlacement C hB frame) (key : P.row=21) (hm : P.repeats={0}) : False := by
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

end DiskCovering.N25.Lower.B15.K8.One.Plane.EightOne.Block007
