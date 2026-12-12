module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (8483/50000), (20371/100000), (59373351/100000000), (20467811/50000000)⟩,
  ⟨(1/6), (49999999/100000000), (4330127/5000000), (8483/50000), (20371/100000), (49991157/50000000), (48651787/50000000)⟩,
  ⟨(3/16), (38268343/100000000), (92387953/100000000), (8483/50000), (20371/100000), (49686213/50000000), (24870443/25000000)⟩,
  ⟨(5/24), (1617619/6250000), (48296291/50000000), (20903/100000), (23187/100000), (99999041/100000000), (98908489/100000000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (20903/100000), (23187/100000), (99200671/100000000), (49992787/50000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (27933/100000), (7411/25000), (24924933/25000000), (24988757/25000000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (27933/100000), (7411/25000), (74383113/100000000), (81125163/100000000)⟩,
  ⟨(23/48), (-49572243/50000000), (13052619/100000000), (27933/100000), (7411/25000), (6199857/20000000), (41021593/100000000)⟩,
  ⟨(25/48), (-49572243/50000000), (-13052619/100000000), (27933/100000), (7411/25000), (5336077/100000000), (8009909/50000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (41699/100000), (10841/25000), (99999793/100000000), (99431863/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (41699/100000), (10841/25000), (49585399/50000000), (9997059/10000000)⟩,
  ⟨(23/48), (-49572243/50000000), (13052619/100000000), (41699/100000), (10841/25000), (92465507/100000000), (2398413/2500000)⟩,
  ⟨(13/24), (-48296291/50000000), (-1617619/6250000), (41699/100000), (10841/25000), (14170837/20000000), (77835711/100000000)⟩,
  ⟨(2/3), (-49999999/100000000), (-4330127/5000000), (41699/100000), (10841/25000), (50789/25000000), (2128891/20000000)⟩,
  ⟨(1/3), (-49999999/100000000), (4330127/5000000), (2751/5000), (56747/100000), (4133647/20000000), (9950731/100000000)⟩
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

omit domain in
theorem row1550 (_domain : P.Profile [0] none) : 24*(P.arc 1) + -1*(radiusAt P 3) ≤ (-491607/500000) := by
  have z := witness_plane P 1 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨8,by decide⟩)
  change (((-8393/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1551 (_domain : P.Profile [0] none) : 35*(P.arc 1) + -1*(radiusAt P 3) ≤ (-196007/1000000) := by
  have z := witness_plane P 1 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨14,by decide⟩)
  change (((-803993/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at z
  push_cast at z
  linarith only [z]

theorem row1553 : (-160318320427440294927/217144851058203880000)*(P.X 0) + (-160318320427440294927/108572425529101940000)*(P.Y 0) + (-480954961282320884781/217144851058203880000)*(P.X 1) + (480954961282320884781/54286212764550970000)*(P.Y 1) + (1763501524701843244197/217144851058203880000)*(P.X 2) + (160318320427440294927/21714485105820388000)*(P.Y 2) + (1442864883846962654343/217144851058203880000)*(P.X 3) + (160318320427440294927/27143106382275485000)*(P.Y 3) + (160318320427440294927/31020693008314840000)*(P.X 4) + (480954961282320884781/108572425529101940000)*(P.Y 4) + (160318320427440294927/43428970211640776000)*(P.X 5) + (160318320427440294927/54286212764550970000)*(P.Y 5) + (480954961282320884781/217144851058203880000)*(P.X 6) + (160318320427440294927/108572425529101940000)*(P.Y 6) + (160318320427440294927/217144851058203880000)*(P.X 7) + (-49572243/50000000)*((point P domain 3).1) + (-13052619/100000000)*((point P domain 3).2) + (20467811/50000000)*(radiusAt P 3) ≤ (531134649862322461644121/169644414889221781250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((8483/50000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((20371/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound7 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((20467811/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 3).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((20467811/50000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((59373351/100000000) : ℚ) : ℝ)+((((20467811/50000000) : ℚ) : ℝ)-(((59373351/100000000) : ℚ) : ℝ))/((((20371/100000) : ℚ) : ℝ)-(((8483/50000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((8483/50000) : ℚ) : ℝ))-(((20467811/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1560 : (-1164598681491092031/10857242552910194000)*(P.X 0) + (-1164598681491092031/5428621276455097000)*(P.Y 0) + (-3493796044473276093/10857242552910194000)*(P.X 1) + (3493796044473276093/2714310638227548500)*(P.Y 1) + (12810585496402012341/10857242552910194000)*(P.X 2) + (1164598681491092031/1085724255291019400)*(P.Y 2) + (10481388133419828279/10857242552910194000)*(P.X 3) + (1164598681491092031/1357155319113774250)*(P.Y 3) + (1164598681491092031/1551034650415742000)*(P.X 4) + (3493796044473276093/5428621276455097000)*(P.Y 4) + (1164598681491092031/2171448510582038800)*(P.X 5) + (1164598681491092031/2714310638227548500)*(P.Y 5) + (3493796044473276093/10857242552910194000)*(P.X 6) + (1164598681491092031/5428621276455097000)*(P.Y 6) + (1164598681491092031/10857242552910194000)*(P.X 7) + (-49999999/100000000)*((point P domain 3).1) + (-4330127/5000000)*((point P domain 3).2) + (48651787/50000000)*(radiusAt P 3) ≤ (7716636292181252252503/16964441488922178125000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((8483/50000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((20371/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound7 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((48651787/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 3).2+(((48651787/50000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((49991157/50000000) : ℚ) : ℝ)+((((48651787/50000000) : ℚ) : ℝ)-(((49991157/50000000) : ℚ) : ℝ))/((((20371/100000) : ℚ) : ℝ)-(((8483/50000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((8483/50000) : ℚ) : ℝ))-(((48651787/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1561 : (475388456611410399/108572425529101940000)*(P.X 0) + (475388456611410399/54286212764550970000)*(P.Y 0) + (1426165369834231197/108572425529101940000)*(P.X 1) + (-1426165369834231197/27143106382275485000)*(P.Y 1) + (-5229273022725514389/108572425529101940000)*(P.X 2) + (-475388456611410399/10857242552910194000)*(P.Y 2) + (-4278496109502693591/108572425529101940000)*(P.X 3) + (-475388456611410399/13571553191137742500)*(P.Y 3) + (-475388456611410399/15510346504157420000)*(P.X 4) + (-1426165369834231197/54286212764550970000)*(P.Y 4) + (-475388456611410399/21714485105820388000)*(P.X 5) + (-475388456611410399/27143106382275485000)*(P.Y 5) + (-1426165369834231197/108572425529101940000)*(P.X 6) + (-475388456611410399/54286212764550970000)*(P.Y 6) + (-475388456611410399/108572425529101940000)*(P.X 7) + (-38268343/100000000)*((point P domain 3).1) + (-92387953/100000000)*((point P domain 3).2) + (49686213/50000000)*(radiusAt P 3) ≤ (-14218176203939615419811/678577659556887125000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((8483/50000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((20371/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound7 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((49686213/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((92387953/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((49686213/50000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((49686213/50000000) : ℚ) : ℝ)+((((24870443/25000000) : ℚ) : ℝ)-(((49686213/50000000) : ℚ) : ℝ))/((((20371/100000) : ℚ) : ℝ)-(((8483/50000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((8483/50000) : ℚ) : ℝ))-(((49686213/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1657 : (-3851844179051774873/109242035201968648000)*(P.X 0) + (-3851844179051774873/54621017600984324000)*(P.Y 0) + (-11555532537155324619/109242035201968648000)*(P.X 1) + (-3851844179051774873/27310508800492162000)*(P.Y 1) + (42370285969569523603/109242035201968648000)*(P.X 2) + (3851844179051774873/10924203520196864800)*(P.Y 2) + (34666597611465973857/109242035201968648000)*(P.X 3) + (3851844179051774873/13655254400246081000)*(P.Y 3) + (3851844179051774873/15606005028852664000)*(P.X 4) + (11555532537155324619/54621017600984324000)*(P.Y 4) + (3851844179051774873/21848407040393729600)*(P.X 5) + (3851844179051774873/27310508800492162000)*(P.Y 5) + (11555532537155324619/109242035201968648000)*(P.X 6) + (3851844179051774873/54621017600984324000)*(P.Y 6) + (3851844179051774873/109242035201968648000)*(P.X 7) + (-1617619/6250000)*((point P domain 4).1) + (-48296291/50000000)*((point P domain 4).2) + (98908489/100000000)*(radiusAt P 4) ≤ (325866797848031596889/2438438285758228750000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((20903/100000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((23187/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound9 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((98908489/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((1617619/6250000) : ℚ) : ℝ)*(point P domain 4).1-(((48296291/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((98908489/100000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((99999041/100000000) : ℚ) : ℝ)+((((98908489/100000000) : ℚ) : ℝ)-(((99999041/100000000) : ℚ) : ℝ))/((((23187/100000) : ℚ) : ℝ)-(((20903/100000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((20903/100000) : ℚ) : ℝ))-(((98908489/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1658 : (3168328963335239143/124848040230821312000)*(P.X 0) + (3168328963335239143/62424020115410656000)*(P.Y 0) + (9504986890005717429/124848040230821312000)*(P.X 1) + (3168328963335239143/31212010057705328000)*(P.Y 1) + (-34851618596687630573/124848040230821312000)*(P.X 2) + (-3168328963335239143/12484804023082131200)*(P.Y 2) + (-28514960670017152287/124848040230821312000)*(P.X 3) + (-3168328963335239143/15606005028852664000)*(P.Y 3) + (-22178302743346674001/124848040230821312000)*(P.X 4) + (-9504986890005717429/62424020115410656000)*(P.Y 4) + (-3168328963335239143/24969608046164262400)*(P.X 5) + (-3168328963335239143/31212010057705328000)*(P.Y 5) + (-9504986890005717429/124848040230821312000)*(P.X 6) + (-3168328963335239143/62424020115410656000)*(P.Y 6) + (-3168328963335239143/124848040230821312000)*(P.X 7) + (-13052619/100000000)*((point P domain 4).1) + (-49572243/50000000)*((point P domain 4).2) + (99200671/100000000)*(radiusAt P 4) ≤ (-20571897534915592344843/195075062860658300000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((20903/100000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((23187/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block037.bound9 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((99200671/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 4).1-(((49572243/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((99200671/100000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((99200671/100000000) : ℚ) : ℝ)+((((49992787/50000000) : ℚ) : ℝ)-(((99200671/100000000) : ℚ) : ℝ))/((((23187/100000) : ℚ) : ℝ)-(((20903/100000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((20903/100000) : ℚ) : ℝ))-(((99200671/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1687 : (104054536247667921/5114741742298827625)*(P.X 0) + (208109072495335842/5114741742298827625)*(P.Y 0) + (312163608743003763/5114741742298827625)*(P.X 1) + (416218144990671684/5114741742298827625)*(P.Y 1) + (104054536247667921/1022948348459765525)*(P.X 2) + (-208109072495335842/1022948348459765525)*(P.Y 2) + (-936490826229011289/5114741742298827625)*(P.X 3) + (-832436289981343368/5114741742298827625)*(P.Y 3) + (-104054536247667921/730677391756975375)*(P.X 4) + (-624327217486007526/5114741742298827625)*(P.Y 4) + (-104054536247667921/1022948348459765525)*(P.X 5) + (-416218144990671684/5114741742298827625)*(P.Y 5) + (-312163608743003763/5114741742298827625)*(P.X 6) + (-208109072495335842/5114741742298827625)*(P.Y 6) + (-104054536247667921/5114741742298827625)*(P.X 7) + (1617619/6250000)*((point P domain 5).1) + (-48296291/50000000)*((point P domain 5).2) + (24924933/25000000)*(radiusAt P 5) ≤ (-1126280454925623521101/18266934793924384375000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27933/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7411/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound11 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((24924933/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 5).1-(((48296291/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((24924933/25000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((24924933/25000000) : ℚ) : ℝ)+((((24988757/25000000) : ℚ) : ℝ)-(((24924933/25000000) : ℚ) : ℝ))/((((7411/25000) : ℚ) : ℝ)-(((27933/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27933/100000) : ℚ) : ℝ))-(((24924933/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1692 : (502482459698878707/935267061448928480)*(P.X 0) + (502482459698878707/467633530724464240)*(P.Y 0) + (1507447379096636121/935267061448928480)*(P.X 1) + (502482459698878707/233816765362232120)*(P.Y 1) + (502482459698878707/187053412289785696)*(P.X 2) + (-502482459698878707/93526706144892848)*(P.Y 2) + (-4522342137289908363/935267061448928480)*(P.X 3) + (-502482459698878707/116908382681116060)*(P.Y 3) + (-3517377217892150949/935267061448928480)*(P.X 4) + (-1507447379096636121/467633530724464240)*(P.Y 4) + (-502482459698878707/187053412289785696)*(P.X 5) + (-502482459698878707/233816765362232120)*(P.Y 5) + (-1507447379096636121/935267061448928480)*(P.X 6) + (-502482459698878707/467633530724464240)*(P.Y 6) + (-502482459698878707/935267061448928480)*(P.X 7) + (39667667/50000000)*((point P domain 5).1) + (-30438071/50000000)*((point P domain 5).2) + (74383113/100000000)*(radiusAt P 5) ≤ (-118975261013525469626713/73067739175697537500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27933/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7411/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound11 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((74383113/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((30438071/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((74383113/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((74383113/100000000) : ℚ) : ℝ)+((((81125163/100000000) : ℚ) : ℝ)-(((74383113/100000000) : ℚ) : ℝ))/((((7411/25000) : ℚ) : ℝ)-(((27933/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27933/100000) : ℚ) : ℝ))-(((74383113/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1696 : (65358900167416156053/81835867876781242000)*(P.X 0) + (65358900167416156053/40917933938390621000)*(P.Y 0) + (196076700502248468159/81835867876781242000)*(P.X 1) + (65358900167416156053/20458966969195310500)*(P.Y 1) + (65358900167416156053/16367173575356248400)*(P.X 2) + (-65358900167416156053/8183586787678124200)*(P.Y 2) + (-588230101506745404477/81835867876781242000)*(P.X 3) + (-65358900167416156053/10229483484597655250)*(P.Y 3) + (-65358900167416156053/11690838268111606000)*(P.X 4) + (-196076700502248468159/40917933938390621000)*(P.Y 4) + (-65358900167416156053/16367173575356248400)*(P.X 5) + (-65358900167416156053/20458966969195310500)*(P.Y 5) + (-196076700502248468159/81835867876781242000)*(P.X 6) + (-65358900167416156053/40917933938390621000)*(P.Y 6) + (-65358900167416156053/81835867876781242000)*(P.X 7) + (49572243/50000000)*((point P domain 5).1) + (-13052619/100000000)*((point P domain 5).2) + (6199857/20000000)*(radiusAt P 5) ≤ (-88430580235675791028103/36533869587848768750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27933/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7411/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound11 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((6199857/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((6199857/20000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((6199857/20000000) : ℚ) : ℝ)+((((41021593/100000000) : ℚ) : ℝ)-(((6199857/20000000) : ℚ) : ℝ))/((((7411/25000) : ℚ) : ℝ)-(((27933/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27933/100000) : ℚ) : ℝ))-(((6199857/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1698 : (278689324428477293049/327343471507124968000)*(P.X 0) + (278689324428477293049/163671735753562484000)*(P.Y 0) + (836067973285431879147/327343471507124968000)*(P.X 1) + (278689324428477293049/81835867876781242000)*(P.Y 1) + (278689324428477293049/65468694301424993600)*(P.X 2) + (-278689324428477293049/32734347150712496800)*(P.Y 2) + (-2508203919856295637441/327343471507124968000)*(P.X 3) + (-278689324428477293049/40917933938390621000)*(P.Y 3) + (-278689324428477293049/46763353072446424000)*(P.X 4) + (-836067973285431879147/163671735753562484000)*(P.Y 4) + (-278689324428477293049/65468694301424993600)*(P.X 5) + (-278689324428477293049/81835867876781242000)*(P.Y 5) + (-836067973285431879147/327343471507124968000)*(P.X 6) + (-278689324428477293049/163671735753562484000)*(P.Y 6) + (-278689324428477293049/327343471507124968000)*(P.X 7) + (49572243/50000000)*((point P domain 5).1) + (13052619/100000000)*((point P domain 5).2) + (5336077/100000000)*(radiusAt P 5) ≤ (-377066609188376705048873/146135478351395075000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27933/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((7411/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound11 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((5336077/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((5336077/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((5336077/100000000) : ℚ) : ℝ)+((((8009909/50000000) : ℚ) : ℝ)-(((5336077/100000000) : ℚ) : ℝ))/((((7411/25000) : ℚ) : ℝ)-(((27933/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27933/100000) : ℚ) : ℝ))-(((5336077/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1811 : (-164607372416194653/3539365413724028000)*(P.X 0) + (-164607372416194653/1769682706862014000)*(P.Y 0) + (-493822117248583959/3539365413724028000)*(P.X 1) + (-164607372416194653/884841353431007000)*(P.Y 1) + (-164607372416194653/707873082744805600)*(P.X 2) + (-493822117248583959/1769682706862014000)*(P.Y 2) + (-164607372416194653/505623630532004000)*(P.X 3) + (164607372416194653/442420676715503500)*(P.Y 3) + (164607372416194653/505623630532004000)*(P.X 4) + (493822117248583959/1769682706862014000)*(P.Y 4) + (164607372416194653/707873082744805600)*(P.X 5) + (164607372416194653/884841353431007000)*(P.Y 5) + (493822117248583959/3539365413724028000)*(P.X 6) + (164607372416194653/1769682706862014000)*(P.Y 6) + (164607372416194653/3539365413724028000)*(P.X 7) + (4330127/5000000)*((point P domain 7).1) + (-49999999/100000000)*((point P domain 7).2) + (99431863/100000000)*(radiusAt P 7) ≤ (577943563284086874739/22121033835775175000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41699/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((10841/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound15 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99431863/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((99431863/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((99999793/100000000) : ℚ) : ℝ)+((((99431863/100000000) : ℚ) : ℝ)-(((99999793/100000000) : ℚ) : ℝ))/((((10841/25000) : ℚ) : ℝ)-(((41699/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41699/100000) : ℚ) : ℝ))-(((99431863/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1812 : (559386242606053/8540939704932500)*(P.X 0) + (559386242606053/4270469852466250)*(P.Y 0) + (1678158727818159/8540939704932500)*(P.X 1) + (559386242606053/2135234926233125)*(P.Y 1) + (559386242606053/1708187940986500)*(P.X 2) + (1678158727818159/4270469852466250)*(P.Y 2) + (3915703698242371/8540939704932500)*(P.X 3) + (-1118772485212106/2135234926233125)*(P.Y 3) + (-3915703698242371/8540939704932500)*(P.X 4) + (-1678158727818159/4270469852466250)*(P.Y 4) + (-559386242606053/1708187940986500)*(P.X 5) + (-559386242606053/2135234926233125)*(P.Y 5) + (-1678158727818159/8540939704932500)*(P.X 6) + (-559386242606053/4270469852466250)*(P.Y 6) + (-559386242606053/8540939704932500)*(P.X 7) + (92387953/100000000)*((point P domain 7).1) + (-38268343/100000000)*((point P domain 7).2) + (49585399/50000000)*(radiusAt P 7) ≤ (-2895366109849520463/53380873155828125000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41699/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((10841/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound15 P domain⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((49585399/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((49585399/50000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((49585399/50000000) : ℚ) : ℝ)+((((9997059/10000000) : ℚ) : ℝ)-(((49585399/50000000) : ℚ) : ℝ))/((((10841/25000) : ℚ) : ℝ)-(((41699/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41699/100000) : ℚ) : ℝ))-(((49585399/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1814 : (1437184988976139039/5056236305320040000)*(P.X 0) + (1437184988976139039/2528118152660020000)*(P.Y 0) + (4311554966928417117/5056236305320040000)*(P.X 1) + (1437184988976139039/1264059076330010000)*(P.Y 1) + (1437184988976139039/1011247261064008000)*(P.X 2) + (4311554966928417117/2528118152660020000)*(P.Y 2) + (10060294922832973273/5056236305320040000)*(P.X 3) + (-1437184988976139039/632029538165005000)*(P.Y 3) + (-10060294922832973273/5056236305320040000)*(P.X 4) + (-4311554966928417117/2528118152660020000)*(P.Y 4) + (-1437184988976139039/1011247261064008000)*(P.X 5) + (-1437184988976139039/1264059076330010000)*(P.Y 5) + (-4311554966928417117/5056236305320040000)*(P.X 6) + (-1437184988976139039/2528118152660020000)*(P.Y 6) + (-1437184988976139039/5056236305320040000)*(P.X 7) + (49572243/50000000)*((point P domain 7).1) + (-13052619/100000000)*((point P domain 7).2) + (92465507/100000000)*(radiusAt P 7) ≤ (-929857423808485628223/3950184613531281250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41699/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((10841/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound15 P domain⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((92465507/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 7).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((92465507/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((92465507/100000000) : ℚ) : ℝ)+((((2398413/2500000) : ℚ) : ℝ)-(((92465507/100000000) : ℚ) : ℝ))/((((10841/25000) : ℚ) : ℝ)-(((41699/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41699/100000) : ℚ) : ℝ))-(((92465507/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1817 : (10117537815534888023/17696827068620140000)*(P.X 0) + (10117537815534888023/8848413534310070000)*(P.Y 0) + (30352613446604664069/17696827068620140000)*(P.X 1) + (10117537815534888023/4424206767155035000)*(P.Y 1) + (10117537815534888023/3539365413724028000)*(P.X 2) + (30352613446604664069/8848413534310070000)*(P.Y 2) + (10117537815534888023/2528118152660020000)*(P.X 3) + (-10117537815534888023/2212103383577517500)*(P.Y 3) + (-10117537815534888023/2528118152660020000)*(P.X 4) + (-30352613446604664069/8848413534310070000)*(P.Y 4) + (-10117537815534888023/3539365413724028000)*(P.X 5) + (-10117537815534888023/4424206767155035000)*(P.Y 5) + (-30352613446604664069/17696827068620140000)*(P.X 6) + (-10117537815534888023/8848413534310070000)*(P.Y 6) + (-10117537815534888023/17696827068620140000)*(P.X 7) + (48296291/50000000)*((point P domain 7).1) + (1617619/6250000)*((point P domain 7).2) + (14170837/20000000)*(radiusAt P 7) ≤ (-3273021271222152697923/6912823073679742187500) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41699/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((10841/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound15 P domain⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((14170837/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 7).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 7).2+(((14170837/20000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((14170837/20000000) : ℚ) : ℝ)+((((77835711/100000000) : ℚ) : ℝ)-(((14170837/20000000) : ℚ) : ℝ))/((((10841/25000) : ℚ) : ℝ)-(((41699/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41699/100000) : ℚ) : ℝ))-(((14170837/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1823 : (30262792826613153279/35393654137240280000)*(P.X 0) + (30262792826613153279/17696827068620140000)*(P.Y 0) + (90788378479839459837/35393654137240280000)*(P.X 1) + (30262792826613153279/8848413534310070000)*(P.Y 1) + (30262792826613153279/7078730827448056000)*(P.X 2) + (90788378479839459837/17696827068620140000)*(P.Y 2) + (30262792826613153279/5056236305320040000)*(P.X 3) + (-30262792826613153279/4424206767155035000)*(P.Y 3) + (-30262792826613153279/5056236305320040000)*(P.X 4) + (-90788378479839459837/17696827068620140000)*(P.Y 4) + (-30262792826613153279/7078730827448056000)*(P.X 5) + (-30262792826613153279/8848413534310070000)*(P.Y 5) + (-90788378479839459837/35393654137240280000)*(P.X 6) + (-30262792826613153279/17696827068620140000)*(P.Y 6) + (-30262792826613153279/35393654137240280000)*(P.X 7) + (49999999/100000000)*((point P domain 7).1) + (4330127/5000000)*((point P domain 7).2) + (50789/25000000)*(radiusAt P 7) ≤ (-19580018110405175861443/27651292294718968750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41699/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((10841/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block038.bound15 P domain⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((50789/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).2+(((50789/25000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((50789/25000000) : ℚ) : ℝ)+((((2128891/20000000) : ℚ) : ℝ)-(((50789/25000000) : ℚ) : ℝ))/((((10841/25000) : ℚ) : ℝ)-(((41699/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41699/100000) : ℚ) : ℝ))-(((50789/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1925 : (-624040278428919447/737510143520921375)*(P.X 0) + (-1248080556857838894/737510143520921375)*(P.Y 0) + (-1872120835286758341/737510143520921375)*(P.X 1) + (-2496161113715677788/737510143520921375)*(P.Y 1) + (-624040278428919447/147502028704184275)*(P.X 2) + (-3744241670573516682/737510143520921375)*(P.Y 2) + (-4368281949002436129/737510143520921375)*(P.X 3) + (-4992322227431355576/737510143520921375)*(P.Y 3) + (-5616362505860275023/737510143520921375)*(P.X 4) + (3744241670573516682/737510143520921375)*(P.Y 4) + (624040278428919447/147502028704184275)*(P.X 5) + (2496161113715677788/737510143520921375)*(P.Y 5) + (1872120835286758341/737510143520921375)*(P.X 6) + (1248080556857838894/737510143520921375)*(P.Y 6) + (624040278428919447/737510143520921375)*(P.X 7) + (49999999/100000000)*((point P domain 9).1) + (-4330127/5000000)*((point P domain 9).2) + (9950731/100000000)*(radiusAt P 9) ≤ (-4928419322904004591153/3687550717604606875000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((2751/5000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((56747/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound19 P domain⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((9950731/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 9).2+(((9950731/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((4133647/20000000) : ℚ) : ℝ)+((((9950731/100000000) : ℚ) : ℝ)-(((4133647/20000000) : ℚ) : ℝ))/((((56747/100000) : ℚ) : ℝ)-(((2751/5000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((2751/5000) : ℚ) : ℝ))-(((9950731/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block042
