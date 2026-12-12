module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block049
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (27/1250), (1841/50000), (99998839/100000000), (49747971/50000000)⟩,
  ⟨(1/16), (92387953/100000000), (38268343/100000000), (162/3125), (471/6250), (3117993/3125000), (99673731/100000000)⟩,
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (162/3125), (471/6250), (19609717/20000000), (12484317/12500000)⟩,
  ⟨(1/6), (49999999/100000000), (4330127/5000000), (2183/12500), (2477/12500), (12484317/12500000), (19609717/20000000)⟩,
  ⟨(3/16), (38268343/100000000), (92387953/100000000), (2183/12500), (2477/12500), (99673731/100000000), (3117993/3125000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (10659/50000), (571/2500), (49747971/50000000), (99998839/100000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (1769/6250), (7341/25000), (99853137/100000000), (99992313/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (1769/6250), (7341/25000), (3338799/5000000), (71581949/100000000)⟩,
  ⟨(11/24), (-48296291/50000000), (1617619/6250000), (1769/6250), (7341/25000), (22617377/50000000), (25534949/50000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (4209/10000), (1348/3125), (99964627/100000000), (777923/781250)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (4209/10000), (1348/3125), (99456559/100000000), (99925593/100000000)⟩,
  ⟨(2/3), (-49999999/100000000), (-4330127/5000000), (4209/10000), (1348/3125), (166223/6250000), (1152373/12500000)⟩,
  ⟨(1/3), (-49999999/100000000), (4330127/5000000), (55377/100000), (28183/50000), (3693711/20000000), (192651/1562500)⟩,
  ⟨(13/24), (-48296291/50000000), (-1617619/6250000), (55377/100000), (28183/50000), (49855489/50000000), (99046719/100000000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (55377/100000), (28183/50000), (99849599/100000000), (99997343/100000000)⟩
]

def valid (d : B16.Plane.Short.Sector) : Bool := d.check

theorem all_checked : data.all valid=true := by native_decide

theorem row_checked (i : Fin data.length) : valid (data.get i)=true :=
  (List.all_eq_true.mp all_checked) _ (List.get_mem data i)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

section
variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)
    (domain : P.Profile [0] none)
include domain

theorem row589 : (-35355339/50000000)*((point P domain 0).1) + (-35355339/50000000)*((point P domain 0).2) + (35355339/50000000)*((point P domain 1).1) + (35355339/50000000)*((point P domain 1).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 0) (point P domain 1)
    ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 0)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row709 : (35355339/50000000)*((point P domain 3).1) + (35355339/50000000)*((point P domain 3).2) + (-35355339/50000000)*((point P domain 4).1) + (-35355339/50000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1400 : (42629733539255725797/116473819668929094400)*(P.X 0) + (14209911179751908599/41597792738903248000)*(P.Y 0) + (184728845336774811787/582369098344645472000)*(P.X 1) + (42629733539255725797/145592274586161368000)*(P.Y 1) + (156309022977270994589/582369098344645472000)*(P.X 2) + (14209911179751908599/58236909834464547200)*(P.Y 2) + (127889200617767177391/582369098344645472000)*(P.X 3) + (14209911179751908599/72796137293080684000)*(P.Y 3) + (14209911179751908599/83195585477806496000)*(P.X 4) + (42629733539255725797/291184549172322736000)*(P.Y 4) + (14209911179751908599/116473819668929094400)*(P.X 5) + (14209911179751908599/145592274586161368000)*(P.Y 5) + (42629733539255725797/582369098344645472000)*(P.X 6) + (14209911179751908599/291184549172322736000)*(P.Y 6) + (14209911179751908599/582369098344645472000)*(P.X 7) + (-49572243/50000000)*((point P domain 0).1) + (-13052619/100000000)*((point P domain 0).2) + (49747971/50000000)*(radiusAt P 0) ≤ (613769858325220877407551/3639806864654034200000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((27/1250) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((1841/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound1 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((49747971/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 0).2+(((49747971/50000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((99998839/100000000) : ℚ) : ℝ)+((((49747971/50000000) : ℚ) : ℝ)-(((99998839/100000000) : ℚ) : ℝ))/((((1841/50000) : ℚ) : ℝ)-(((27/1250) : ℚ) : ℝ))*(theta P Finset.univ 0-(((27/1250) : ℚ) : ℝ))-(((49747971/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1432 : (-177458764124563767/29998513344428518400)*(P.X 0) + (177458764124563767/2142750953173465600)*(P.Y 0) + (2306963933619328971/29998513344428518400)*(P.X 1) + (532376292373691301/7499628336107129600)*(P.Y 1) + (1952046405370201437/29998513344428518400)*(P.X 2) + (177458764124563767/2999851334442851840)*(P.Y 2) + (1597128877121073903/29998513344428518400)*(P.X 3) + (177458764124563767/3749814168053564800)*(P.Y 3) + (177458764124563767/4285501906346931200)*(P.X 4) + (532376292373691301/14999256672214259200)*(P.Y 4) + (177458764124563767/5999702668885703680)*(P.X 5) + (177458764124563767/7499628336107129600)*(P.Y 5) + (532376292373691301/29998513344428518400)*(P.X 6) + (177458764124563767/14999256672214259200)*(P.Y 6) + (177458764124563767/29998513344428518400)*(P.X 7) + (-92387953/100000000)*((point P domain 1).1) + (-38268343/100000000)*((point P domain 1).2) + (99673731/100000000)*(radiusAt P 1) ≤ (34905551594614514435249/937453542013391200000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((162/3125) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((471/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound3 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((99673731/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 1).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((99673731/100000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((3117993/3125000) : ℚ) : ℝ)+((((99673731/100000000) : ℚ) : ℝ)-(((3117993/3125000) : ℚ) : ℝ))/((((471/6250) : ℚ) : ℝ)-(((162/3125) : ℚ) : ℝ))*(theta P Finset.univ 1-(((162/3125) : ℚ) : ℝ))-(((99673731/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1433 : (15876868431182876913/149992566722142592000)*(P.X 0) + (-15876868431182876913/10713754765867328000)*(P.Y 0) + (-206399289605377399869/149992566722142592000)*(P.X 1) + (-47630605293548630739/37498141680535648000)*(P.Y 1) + (-174645552743011646043/149992566722142592000)*(P.X 2) + (-15876868431182876913/14999256672214259200)*(P.Y 2) + (-142891815880645892217/149992566722142592000)*(P.X 3) + (-15876868431182876913/18749070840267824000)*(P.Y 3) + (-15876868431182876913/21427509531734656000)*(P.X 4) + (-47630605293548630739/74996283361071296000)*(P.Y 4) + (-15876868431182876913/29998513344428518400)*(P.X 5) + (-15876868431182876913/37498141680535648000)*(P.Y 5) + (-47630605293548630739/149992566722142592000)*(P.X 6) + (-15876868431182876913/74996283361071296000)*(P.Y 6) + (-15876868431182876913/149992566722142592000)*(P.X 7) + (-4330127/5000000)*((point P domain 1).1) + (-49999999/100000000)*((point P domain 1).2) + (19609717/20000000)*(radiusAt P 1) ≤ (-661922221779311877094699/937453542013391200000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((162/3125) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((471/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block044.bound3 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((19609717/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 1).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((19609717/20000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((19609717/20000000) : ℚ) : ℝ)+((((12484317/12500000) : ℚ) : ℝ)-(((19609717/20000000) : ℚ) : ℝ))/((((471/6250) : ℚ) : ℝ)-(((162/3125) : ℚ) : ℝ))*(theta P Finset.univ 1-(((162/3125) : ℚ) : ℝ))-(((19609717/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1561 : (-15876868431182876913/149992566722142592000)*(P.X 0) + (-15876868431182876913/74996283361071296000)*(P.Y 0) + (-47630605293548630739/149992566722142592000)*(P.X 1) + (47630605293548630739/37498141680535648000)*(P.Y 1) + (174645552743011646043/149992566722142592000)*(P.X 2) + (15876868431182876913/14999256672214259200)*(P.Y 2) + (142891815880645892217/149992566722142592000)*(P.X 3) + (15876868431182876913/18749070840267824000)*(P.Y 3) + (15876868431182876913/21427509531734656000)*(P.X 4) + (47630605293548630739/74996283361071296000)*(P.Y 4) + (15876868431182876913/29998513344428518400)*(P.X 5) + (15876868431182876913/37498141680535648000)*(P.Y 5) + (47630605293548630739/149992566722142592000)*(P.X 6) + (15876868431182876913/74996283361071296000)*(P.Y 6) + (15876868431182876913/149992566722142592000)*(P.X 7) + (-49999999/100000000)*((point P domain 3).1) + (-4330127/5000000)*((point P domain 3).2) + (19609717/20000000)*(radiusAt P 3) ≤ (429612482864510910674051/937453542013391200000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((2183/12500) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((2477/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound7 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((19609717/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 3).2+(((19609717/20000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((12484317/12500000) : ℚ) : ℝ)+((((19609717/20000000) : ℚ) : ℝ)-(((12484317/12500000) : ℚ) : ℝ))/((((2477/12500) : ℚ) : ℝ)-(((2183/12500) : ℚ) : ℝ))*(theta P Finset.univ 3-(((2183/12500) : ℚ) : ℝ))-(((19609717/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1562 : (177458764124563767/29998513344428518400)*(P.X 0) + (177458764124563767/14999256672214259200)*(P.Y 0) + (532376292373691301/29998513344428518400)*(P.X 1) + (-532376292373691301/7499628336107129600)*(P.Y 1) + (-1952046405370201437/29998513344428518400)*(P.X 2) + (-177458764124563767/2999851334442851840)*(P.Y 2) + (-1597128877121073903/29998513344428518400)*(P.X 3) + (-177458764124563767/3749814168053564800)*(P.Y 3) + (-177458764124563767/4285501906346931200)*(P.X 4) + (-532376292373691301/14999256672214259200)*(P.Y 4) + (-177458764124563767/5999702668885703680)*(P.X 5) + (-177458764124563767/7499628336107129600)*(P.Y 5) + (-532376292373691301/29998513344428518400)*(P.X 6) + (-177458764124563767/14999256672214259200)*(P.Y 6) + (-177458764124563767/29998513344428518400)*(P.X 7) + (-38268343/100000000)*((point P domain 3).1) + (-92387953/100000000)*((point P domain 3).2) + (99673731/100000000)*(radiusAt P 3) ≤ (-26095898573204280471001/937453542013391200000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((2183/12500) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((2477/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound7 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((99673731/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((92387953/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((99673731/100000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((99673731/100000000) : ℚ) : ℝ)+((((3117993/3125000) : ℚ) : ℝ)-(((99673731/100000000) : ℚ) : ℝ))/((((2477/12500) : ℚ) : ℝ)-(((2183/12500) : ℚ) : ℝ))*(theta P Finset.univ 3-(((2183/12500) : ℚ) : ℝ))-(((99673731/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1659 : (14209911179751908599/582369098344645472000)*(P.X 0) + (14209911179751908599/291184549172322736000)*(P.Y 0) + (42629733539255725797/582369098344645472000)*(P.X 1) + (14209911179751908599/145592274586161368000)*(P.Y 1) + (-156309022977270994589/582369098344645472000)*(P.X 2) + (-14209911179751908599/58236909834464547200)*(P.Y 2) + (-127889200617767177391/582369098344645472000)*(P.X 3) + (-14209911179751908599/72796137293080684000)*(P.Y 3) + (-14209911179751908599/83195585477806496000)*(P.X 4) + (-42629733539255725797/291184549172322736000)*(P.Y 4) + (-14209911179751908599/116473819668929094400)*(P.X 5) + (-14209911179751908599/145592274586161368000)*(P.Y 5) + (-42629733539255725797/582369098344645472000)*(P.X 6) + (-14209911179751908599/291184549172322736000)*(P.Y 6) + (-14209911179751908599/582369098344645472000)*(P.X 7) + (-13052619/100000000)*((point P domain 4).1) + (-49572243/50000000)*((point P domain 4).2) + (49747971/50000000)*(radiusAt P 4) ≤ (-51880219326103262681957/519972409236290600000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((10659/50000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((571/2500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block045.bound9 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((49747971/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 4).1-(((49572243/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((49747971/50000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((49747971/50000000) : ℚ) : ℝ)+((((99998839/100000000) : ℚ) : ℝ)-(((49747971/50000000) : ℚ) : ℝ))/((((571/2500) : ℚ) : ℝ)-(((10659/50000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((10659/50000) : ℚ) : ℝ))-(((49747971/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1689 : (453807161469210033/25349509044239660000)*(P.X 0) + (453807161469210033/12674754522119830000)*(P.Y 0) + (1361421484407630099/25349509044239660000)*(P.X 1) + (453807161469210033/6337377261059915000)*(P.Y 1) + (453807161469210033/5069901808847932000)*(P.X 2) + (-453807161469210033/2534950904423966000)*(P.Y 2) + (-4084264453222890297/25349509044239660000)*(P.X 3) + (-453807161469210033/3168688630529957500)*(P.Y 3) + (-453807161469210033/3621358434891380000)*(P.X 4) + (-1361421484407630099/12674754522119830000)*(P.Y 4) + (-453807161469210033/5069901808847932000)*(P.X 5) + (-453807161469210033/6337377261059915000)*(P.Y 5) + (-1361421484407630099/25349509044239660000)*(P.X 6) + (-453807161469210033/12674754522119830000)*(P.Y 6) + (-453807161469210033/25349509044239660000)*(P.X 7) + (1617619/6250000)*((point P domain 5).1) + (-48296291/50000000)*((point P domain 5).2) + (99853137/100000000)*(radiusAt P 5) ≤ (-1203943156660944434789/22633490218071125000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((1769/6250) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7341/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound11 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((99853137/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 5).1-(((48296291/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((99853137/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((99853137/100000000) : ℚ) : ℝ)+((((99992313/100000000) : ℚ) : ℝ)-(((99853137/100000000) : ℚ) : ℝ))/((((7341/25000) : ℚ) : ℝ)-(((1769/6250) : ℚ) : ℝ))*(theta P Finset.univ 5-(((1769/6250) : ℚ) : ℝ))-(((99853137/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1695 : (17909353418890103163/28970867479131040000)*(P.X 0) + (17909353418890103163/14485433739565520000)*(P.Y 0) + (53728060256670309489/28970867479131040000)*(P.X 1) + (17909353418890103163/7242716869782760000)*(P.Y 1) + (17909353418890103163/5794173495826208000)*(P.X 2) + (-17909353418890103163/2897086747913104000)*(P.Y 2) + (-161184180770010928467/28970867479131040000)*(P.X 3) + (-17909353418890103163/3621358434891380000)*(P.Y 3) + (-125365473932230722141/28970867479131040000)*(P.X 4) + (-53728060256670309489/14485433739565520000)*(P.Y 4) + (-17909353418890103163/5794173495826208000)*(P.X 5) + (-17909353418890103163/7242716869782760000)*(P.Y 5) + (-53728060256670309489/28970867479131040000)*(P.X 6) + (-17909353418890103163/14485433739565520000)*(P.Y 6) + (-17909353418890103163/28970867479131040000)*(P.X 7) + (4330127/5000000)*((point P domain 5).1) + (-49999999/100000000)*((point P domain 5).2) + (3338799/5000000)*(radiusAt P 5) ≤ (-332594544400473147577993/181067921744569000000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((1769/6250) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7341/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound11 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((3338799/5000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 5).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((3338799/5000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((3338799/5000000) : ℚ) : ℝ)+((((71581949/100000000) : ℚ) : ℝ)-(((3338799/5000000) : ℚ) : ℝ))/((((7341/25000) : ℚ) : ℝ)-(((1769/6250) : ℚ) : ℝ))*(theta P Finset.univ 5-(((1769/6250) : ℚ) : ℝ))-(((3338799/5000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1697 : (2718069346320067611/3621358434891380000)*(P.X 0) + (2718069346320067611/1810679217445690000)*(P.Y 0) + (8154208038960202833/3621358434891380000)*(P.X 1) + (2718069346320067611/905339608722845000)*(P.Y 1) + (2718069346320067611/724271686978276000)*(P.X 2) + (-2718069346320067611/362135843489138000)*(P.Y 2) + (-24462624116880608499/3621358434891380000)*(P.X 3) + (-2718069346320067611/452669804361422500)*(P.Y 3) + (-19026485424240473277/3621358434891380000)*(P.X 4) + (-8154208038960202833/1810679217445690000)*(P.Y 4) + (-2718069346320067611/724271686978276000)*(P.X 5) + (-2718069346320067611/905339608722845000)*(P.Y 5) + (-8154208038960202833/3621358434891380000)*(P.X 6) + (-2718069346320067611/1810679217445690000)*(P.Y 6) + (-2718069346320067611/3621358434891380000)*(P.X 7) + (48296291/50000000)*((point P domain 5).1) + (-1617619/6250000)*((point P domain 5).2) + (22617377/50000000)*(radiusAt P 5) ≤ (-50477258587793105821121/22633490218071125000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((1769/6250) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7341/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound11 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((22617377/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 5).2+(((22617377/50000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((22617377/50000000) : ℚ) : ℝ)+((((25534949/50000000) : ℚ) : ℝ)-(((22617377/50000000) : ℚ) : ℝ))/((((7341/25000) : ℚ) : ℝ)-(((1769/6250) : ℚ) : ℝ))*(theta P Finset.univ 5-(((1769/6250) : ℚ) : ℝ))-(((22617377/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1813 : (-10185893075356759287/200117633662450448000)*(P.X 0) + (-10185893075356759287/100058816831225224000)*(P.Y 0) + (-30557679226070277861/200117633662450448000)*(P.X 1) + (-10185893075356759287/50029408415612612000)*(P.Y 1) + (-10185893075356759287/40023526732490089600)*(P.X 2) + (-30557679226070277861/100058816831225224000)*(P.Y 2) + (-10185893075356759287/28588233380350064000)*(P.X 3) + (10185893075356759287/25014704207806306000)*(P.Y 3) + (10185893075356759287/28588233380350064000)*(P.X 4) + (30557679226070277861/100058816831225224000)*(P.Y 4) + (10185893075356759287/40023526732490089600)*(P.X 5) + (10185893075356759287/50029408415612612000)*(P.Y 5) + (30557679226070277861/200117633662450448000)*(P.X 6) + (10185893075356759287/100058816831225224000)*(P.Y 6) + (10185893075356759287/200117633662450448000)*(P.X 7) + (4330127/5000000)*((point P domain 7).1) + (-49999999/100000000)*((point P domain 7).2) + (777923/781250)*(radiusAt P 7) ≤ (38085454444026247874989/1250735210390315300000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((4209/10000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((1348/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound15 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((777923/781250) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((777923/781250) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((99964627/100000000) : ℚ) : ℝ)+((((777923/781250) : ℚ) : ℝ)-(((99964627/100000000) : ℚ) : ℝ))/((((1348/3125) : ℚ) : ℝ)-(((4209/10000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((4209/10000) : ℚ) : ℝ))-(((777923/781250) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1814 : (6117462441011365713/100058816831225224000)*(P.X 0) + (6117462441011365713/50029408415612612000)*(P.Y 0) + (18352387323034097139/100058816831225224000)*(P.X 1) + (6117462441011365713/25014704207806306000)*(P.Y 1) + (6117462441011365713/20011763366245044800)*(P.X 2) + (18352387323034097139/50029408415612612000)*(P.Y 2) + (6117462441011365713/14294116690175032000)*(P.X 3) + (-6117462441011365713/12507352103903153000)*(P.Y 3) + (-6117462441011365713/14294116690175032000)*(P.X 4) + (-18352387323034097139/50029408415612612000)*(P.Y 4) + (-6117462441011365713/20011763366245044800)*(P.X 5) + (-6117462441011365713/25014704207806306000)*(P.Y 5) + (-18352387323034097139/100058816831225224000)*(P.X 6) + (-6117462441011365713/50029408415612612000)*(P.Y 6) + (-6117462441011365713/100058816831225224000)*(P.X 7) + (92387953/100000000)*((point P domain 7).1) + (-38268343/100000000)*((point P domain 7).2) + (99456559/100000000)*(radiusAt P 7) ≤ (-29271857662605722486257/625367605195157650000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((4209/10000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((1348/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound15 P domain⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((99456559/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((99456559/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((99456559/100000000) : ℚ) : ℝ)+((((99925593/100000000) : ℚ) : ℝ)-(((99456559/100000000) : ℚ) : ℝ))/((((1348/3125) : ℚ) : ℝ)-(((4209/10000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((4209/10000) : ℚ) : ℝ))-(((99456559/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1825 : (21388098205550668203/25014704207806306000)*(P.X 0) + (21388098205550668203/12507352103903153000)*(P.Y 0) + (64164294616652004609/25014704207806306000)*(P.X 1) + (21388098205550668203/6253676051951576500)*(P.Y 1) + (21388098205550668203/5002940841561261200)*(P.X 2) + (64164294616652004609/12507352103903153000)*(P.Y 2) + (21388098205550668203/3573529172543758000)*(P.X 3) + (-21388098205550668203/3126838025975788250)*(P.Y 3) + (-21388098205550668203/3573529172543758000)*(P.X 4) + (-64164294616652004609/12507352103903153000)*(P.Y 4) + (-21388098205550668203/5002940841561261200)*(P.X 5) + (-21388098205550668203/6253676051951576500)*(P.Y 5) + (-64164294616652004609/25014704207806306000)*(P.X 6) + (-21388098205550668203/12507352103903153000)*(P.Y 6) + (-21388098205550668203/25014704207806306000)*(P.X 7) + (49999999/100000000)*((point P domain 7).1) + (4330127/5000000)*((point P domain 7).2) + (166223/6250000)*(radiusAt P 7) ≤ (-102341999884151531738743/156341901298789412500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((4209/10000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((1348/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block046.bound15 P domain⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((166223/6250000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).2+(((166223/6250000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((166223/6250000) : ℚ) : ℝ)+((((1152373/12500000) : ℚ) : ℝ)-(((166223/6250000) : ℚ) : ℝ))/((((1348/3125) : ℚ) : ℝ)-(((4209/10000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((4209/10000) : ℚ) : ℝ))-(((166223/6250000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1928 : (-160135235918772216399/189212561847192632000)*(P.X 0) + (-160135235918772216399/94606280923596316000)*(P.Y 0) + (-480405707756316649197/189212561847192632000)*(P.X 1) + (-160135235918772216399/47303140461798158000)*(P.Y 1) + (-160135235918772216399/37842512369438526400)*(P.X 2) + (-480405707756316649197/94606280923596316000)*(P.Y 2) + (-160135235918772216399/27030365978170376000)*(P.X 3) + (-160135235918772216399/23651570230899079000)*(P.Y 3) + (-1441217123268949947591/189212561847192632000)*(P.X 4) + (480405707756316649197/94606280923596316000)*(P.Y 4) + (160135235918772216399/37842512369438526400)*(P.X 5) + (160135235918772216399/47303140461798158000)*(P.Y 5) + (480405707756316649197/189212561847192632000)*(P.X 6) + (160135235918772216399/94606280923596316000)*(P.Y 6) + (160135235918772216399/189212561847192632000)*(P.X 7) + (49999999/100000000)*((point P domain 9).1) + (-4330127/5000000)*((point P domain 9).2) + (192651/1562500)*(radiusAt P 9) ≤ (-303968629135988682291529/236515702308990790000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55377/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28183/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound19 P domain⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((192651/1562500) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 9).2+(((192651/1562500) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((3693711/20000000) : ℚ) : ℝ)+((((192651/1562500) : ℚ) : ℝ)-(((3693711/20000000) : ℚ) : ℝ))/((((28183/50000) : ℚ) : ℝ)-(((55377/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55377/100000) : ℚ) : ℝ))-(((192651/1562500) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1938 : (-17327441011115478951/189212561847192632000)*(P.X 0) + (-17327441011115478951/94606280923596316000)*(P.Y 0) + (-51982323033346436853/189212561847192632000)*(P.X 1) + (-17327441011115478951/47303140461798158000)*(P.Y 1) + (-17327441011115478951/37842512369438526400)*(P.X 2) + (-51982323033346436853/94606280923596316000)*(P.Y 2) + (-17327441011115478951/27030365978170376000)*(P.X 3) + (-17327441011115478951/23651570230899079000)*(P.Y 3) + (-155946969100039310559/189212561847192632000)*(P.X 4) + (51982323033346436853/94606280923596316000)*(P.Y 4) + (17327441011115478951/37842512369438526400)*(P.X 5) + (17327441011115478951/47303140461798158000)*(P.Y 5) + (51982323033346436853/189212561847192632000)*(P.X 6) + (17327441011115478951/94606280923596316000)*(P.Y 6) + (17327441011115478951/189212561847192632000)*(P.X 7) + (48296291/50000000)*((point P domain 9).1) + (1617619/6250000)*((point P domain 9).2) + (99046719/100000000)*(radiusAt P 9) ≤ (-164454364211373316338677/1182578511544953950000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55377/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28183/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound19 P domain⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((99046719/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 9).2+(((99046719/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((49855489/50000000) : ℚ) : ℝ)+((((99046719/100000000) : ℚ) : ℝ)-(((49855489/50000000) : ℚ) : ℝ))/((((28183/50000) : ℚ) : ℝ)-(((55377/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55377/100000) : ℚ) : ℝ))-(((99046719/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1939 : (120436147870514613/5912892557724769750)*(P.X 0) + (120436147870514613/2956446278862384875)*(P.Y 0) + (361308443611543839/5912892557724769750)*(P.X 1) + (240872295741029226/2956446278862384875)*(P.Y 1) + (120436147870514613/1182578511544953950)*(P.X 2) + (361308443611543839/2956446278862384875)*(P.Y 2) + (120436147870514613/844698936817824250)*(P.X 3) + (481744591482058452/2956446278862384875)*(P.Y 3) + (1083925330834631517/5912892557724769750)*(P.X 4) + (-361308443611543839/2956446278862384875)*(P.Y 4) + (-120436147870514613/1182578511544953950)*(P.X 5) + (-240872295741029226/2956446278862384875)*(P.Y 5) + (-361308443611543839/5912892557724769750)*(P.X 6) + (-120436147870514613/2956446278862384875)*(P.Y 6) + (-120436147870514613/5912892557724769750)*(P.X 7) + (92387953/100000000)*((point P domain 9).1) + (38268343/100000000)*((point P domain 9).2) + (99849599/100000000)*(radiusAt P 9) ≤ (2047919909960461378531/73911156971559621875000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55377/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28183/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound19 P domain⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((99849599/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((99849599/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99849599/100000000) : ℚ) : ℝ)+((((99997343/100000000) : ℚ) : ℝ)-(((99849599/100000000) : ℚ) : ℝ))/((((28183/50000) : ℚ) : ℝ)-(((55377/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55377/100000) : ℚ) : ℝ))-(((99849599/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block049
