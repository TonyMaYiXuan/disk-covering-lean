module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (1813/100000), (4097/100000), (49992787/50000000), (99200671/100000000)⟩,
  ⟨(1/24), (48296291/50000000), (1617619/6250000), (1813/100000), (4097/100000), (98908489/100000000), (99999041/100000000)⟩,
  ⟨(1/16), (92387953/100000000), (38268343/100000000), (4629/100000), (4017/50000), (24870443/25000000), (49686213/50000000)⟩,
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (4629/100000), (4017/50000), (48651787/50000000), (49991157/50000000)⟩,
  ⟨(13/48), (-13052619/100000000), (49572243/50000000), (4629/100000), (4017/50000), (15926781/100000000), (1460963/4000000)⟩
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

theorem row587 : (-4330127/5000000)*((point P domain 0).1) + (-49999999/100000000)*((point P domain 0).2) + (4330127/5000000)*((point P domain 1).1) + (49999999/100000000)*((point P domain 1).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 0) (point P domain 1)
    ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 0)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row588 : (-39667667/50000000)*((point P domain 0).1) + (-30438071/50000000)*((point P domain 0).2) + (39667667/50000000)*((point P domain 1).1) + (30438071/50000000)*((point P domain 1).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 0) (point P domain 1)
    ((-39667667/50000000),(-30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 0)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row590 : (-30438071/50000000)*((point P domain 0).1) + (-39667667/50000000)*((point P domain 0).2) + (30438071/50000000)*((point P domain 1).1) + (39667667/50000000)*((point P domain 1).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 0) (point P domain 1)
    ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 0)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row591 : (-49999999/100000000)*((point P domain 0).1) + (-4330127/5000000)*((point P domain 0).2) + (49999999/100000000)*((point P domain 1).1) + (4330127/5000000)*((point P domain 1).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 0) (point P domain 1)
    ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 0)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row649 : (35355339/50000000)*((point P domain 1).1) + (-35355339/50000000)*((point P domain 1).2) + (-35355339/50000000)*((point P domain 2).1) + (35355339/50000000)*((point P domain 2).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 1) (point P domain 2)
    ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 1)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row697 : (35355339/50000000)*((point P domain 2).1) + (-35355339/50000000)*((point P domain 2).2) + (-35355339/50000000)*((point P domain 3).1) + (35355339/50000000)*((point P domain 3).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 2) (point P domain 3)
    ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 2)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row707 : (4330127/5000000)*((point P domain 3).1) + (49999999/100000000)*((point P domain 3).2) + (-4330127/5000000)*((point P domain 4).1) + (-49999999/100000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row708 : (39667667/50000000)*((point P domain 3).1) + (30438071/50000000)*((point P domain 3).2) + (-39667667/50000000)*((point P domain 4).1) + (-30438071/50000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((39667667/50000000),(30438071/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row710 : (30438071/50000000)*((point P domain 3).1) + (39667667/50000000)*((point P domain 3).2) + (-30438071/50000000)*((point P domain 4).1) + (-39667667/50000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row711 : (49999999/100000000)*((point P domain 3).1) + (4330127/5000000)*((point P domain 3).2) + (-49999999/100000000)*((point P domain 4).1) + (-4330127/5000000)*((point P domain 4).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 3) (point P domain 4)
    ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 3)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1400 : (9504986890005717429/24969608046164262400)*(P.X 0) + (22178302743346674001/62424020115410656000)*(P.Y 0) + (41188276523358108859/124848040230821312000)*(P.X 1) + (9504986890005717429/31212010057705328000)*(P.Y 1) + (34851618596687630573/124848040230821312000)*(P.X 2) + (3168328963335239143/12484804023082131200)*(P.Y 2) + (28514960670017152287/124848040230821312000)*(P.X 3) + (3168328963335239143/15606005028852664000)*(P.Y 3) + (22178302743346674001/124848040230821312000)*(P.X 4) + (9504986890005717429/62424020115410656000)*(P.Y 4) + (3168328963335239143/24969608046164262400)*(P.X 5) + (3168328963335239143/31212010057705328000)*(P.Y 5) + (9504986890005717429/124848040230821312000)*(P.X 6) + (3168328963335239143/62424020115410656000)*(P.Y 6) + (3168328963335239143/124848040230821312000)*(P.X 7) + (-49572243/50000000)*((point P domain 0).1) + (-13052619/100000000)*((point P domain 0).2) + (99200671/100000000)*(radiusAt P 0) ≤ (67767513044817660850939/390150125721316600000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((1813/100000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((4097/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound1 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((99200671/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 0).2+(((99200671/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((49992787/50000000) : ℚ) : ℝ)+((((99200671/100000000) : ℚ) : ℝ)-(((49992787/50000000) : ℚ) : ℝ))/((((4097/100000) : ℚ) : ℝ)-(((1813/100000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((1813/100000) : ℚ) : ℝ))-(((99200671/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1401 : (-11555532537155324619/21848407040393729600)*(P.X 0) + (-3851844179051774873/7803002514426332000)*(P.Y 0) + (-50073974327673073349/109242035201968648000)*(P.X 1) + (-11555532537155324619/27310508800492162000)*(P.Y 1) + (-42370285969569523603/109242035201968648000)*(P.X 2) + (-3851844179051774873/10924203520196864800)*(P.Y 2) + (-34666597611465973857/109242035201968648000)*(P.X 3) + (-3851844179051774873/13655254400246081000)*(P.Y 3) + (-3851844179051774873/15606005028852664000)*(P.X 4) + (-11555532537155324619/54621017600984324000)*(P.Y 4) + (-3851844179051774873/21848407040393729600)*(P.X 5) + (-3851844179051774873/27310508800492162000)*(P.Y 5) + (-11555532537155324619/109242035201968648000)*(P.X 6) + (-3851844179051774873/54621017600984324000)*(P.Y 6) + (-3851844179051774873/109242035201968648000)*(P.X 7) + (-48296291/50000000)*((point P domain 0).1) + (-1617619/6250000)*((point P domain 0).2) + (98908489/100000000)*(radiusAt P 0) ≤ (-17357158391236067538983/68276272001230405000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((1813/100000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((4097/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound1 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((98908489/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 0).2+(((98908489/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((98908489/100000000) : ℚ) : ℝ)+((((99999041/100000000) : ℚ) : ℝ)-(((98908489/100000000) : ℚ) : ℝ))/((((4097/100000) : ℚ) : ℝ)-(((1813/100000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((1813/100000) : ℚ) : ℝ))-(((98908489/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1426 (_domain : P.Profile [0] none) : 24*(P.arc 0) + -1*(radiusAt P 1) ≤ (-491607/500000) := by
  have z := witness_plane P 0 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨8,by decide⟩)
  change (((-8393/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 0+1≤radiusAt P 1 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1427 (_domain : P.Profile [0] none) : 35*(P.arc 0) + -1*(radiusAt P 1) ≤ (-196007/1000000) := by
  have z := witness_plane P 0 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨14,by decide⟩)
  change (((-803993/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 0+1≤radiusAt P 1 at z
  push_cast at z
  linarith only [z]

theorem row1431 : (-475388456611410399/108572425529101940000)*(P.X 0) + (475388456611410399/7755173252078710000)*(P.Y 0) + (6180049935948335187/108572425529101940000)*(P.X 1) + (1426165369834231197/27143106382275485000)*(P.Y 1) + (5229273022725514389/108572425529101940000)*(P.X 2) + (475388456611410399/10857242552910194000)*(P.Y 2) + (4278496109502693591/108572425529101940000)*(P.X 3) + (475388456611410399/13571553191137742500)*(P.Y 3) + (475388456611410399/15510346504157420000)*(P.X 4) + (1426165369834231197/54286212764550970000)*(P.Y 4) + (475388456611410399/21714485105820388000)*(P.X 5) + (475388456611410399/27143106382275485000)*(P.Y 5) + (1426165369834231197/108572425529101940000)*(P.X 6) + (475388456611410399/54286212764550970000)*(P.Y 6) + (475388456611410399/108572425529101940000)*(P.X 7) + (-92387953/100000000)*((point P domain 1).1) + (-38268343/100000000)*((point P domain 1).2) + (49686213/50000000)*(radiusAt P 1) ≤ (18464780188094849511439/678577659556887125000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((4629/100000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((4017/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound3 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((49686213/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 1).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((49686213/50000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((24870443/25000000) : ℚ) : ℝ)+((((49686213/50000000) : ℚ) : ℝ)-(((24870443/25000000) : ℚ) : ℝ))/((((4017/50000) : ℚ) : ℝ)-(((4629/100000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((4629/100000) : ℚ) : ℝ))-(((49686213/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1432 : (1164598681491092031/10857242552910194000)*(P.X 0) + (-1164598681491092031/775517325207871000)*(P.Y 0) + (-15139782859384196403/10857242552910194000)*(P.X 1) + (-3493796044473276093/2714310638227548500)*(P.Y 1) + (-12810585496402012341/10857242552910194000)*(P.X 2) + (-1164598681491092031/1085724255291019400)*(P.Y 2) + (-10481388133419828279/10857242552910194000)*(P.X 3) + (-1164598681491092031/1357155319113774250)*(P.Y 3) + (-1164598681491092031/1551034650415742000)*(P.X 4) + (-3493796044473276093/5428621276455097000)*(P.Y 4) + (-1164598681491092031/2171448510582038800)*(P.X 5) + (-1164598681491092031/2714310638227548500)*(P.Y 5) + (-3493796044473276093/10857242552910194000)*(P.X 6) + (-1164598681491092031/5428621276455097000)*(P.Y 6) + (-1164598681491092031/10857242552910194000)*(P.X 7) + (-4330127/5000000)*((point P domain 1).1) + (-49999999/100000000)*((point P domain 1).2) + (48651787/50000000)*(radiusAt P 1) ≤ (-24599807091893784060619/33928882977844356250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((4629/100000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((4017/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound3 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((48651787/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 1).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((48651787/50000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((48651787/50000000) : ℚ) : ℝ)+((((49991157/50000000) : ℚ) : ℝ)-(((48651787/50000000) : ℚ) : ℝ))/((((4017/50000) : ℚ) : ℝ)-(((4629/100000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((4629/100000) : ℚ) : ℝ))-(((48651787/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1441 : (89548001801908288761/108572425529101940000)*(P.X 0) + (-89548001801908288761/7755173252078710000)*(P.Y 0) + (-1164124023424807753893/108572425529101940000)*(P.X 1) + (-268644005405724866283/27143106382275485000)*(P.Y 1) + (-985028019820991176371/108572425529101940000)*(P.X 2) + (-89548001801908288761/10857242552910194000)*(P.Y 2) + (-805932016217174598849/108572425529101940000)*(P.X 3) + (-89548001801908288761/13571553191137742500)*(P.Y 3) + (-89548001801908288761/15510346504157420000)*(P.X 4) + (-268644005405724866283/54286212764550970000)*(P.Y 4) + (-89548001801908288761/21714485105820388000)*(P.X 5) + (-89548001801908288761/27143106382275485000)*(P.Y 5) + (-268644005405724866283/108572425529101940000)*(P.X 6) + (-89548001801908288761/54286212764550970000)*(P.Y 6) + (-89548001801908288761/108572425529101940000)*(P.X 7) + (13052619/100000000)*((point P domain 1).1) + (-49572243/50000000)*((point P domain 1).2) + (15926781/100000000)*(radiusAt P 1) ≤ (-1891522333489283254396663/339288829778443562500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((4629/100000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((4017/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block036.bound3 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((15926781/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 1).1-(((49572243/50000000) : ℚ) : ℝ)*(point P domain 1).2+(((15926781/100000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((15926781/100000000) : ℚ) : ℝ)+((((1460963/4000000) : ℚ) : ℝ)-(((15926781/100000000) : ℚ) : ℝ))/((((4017/50000) : ℚ) : ℝ)-(((4629/100000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((4629/100000) : ℚ) : ℝ))-(((15926781/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block041
