module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (54337/100000), (1788/3125), (5092397/10000000), (8197049/12500000)⟩,
  ⟨(11/24), (-48296291/50000000), (1617619/6250000), (8473/12500), (70663/100000), (476063/2500000), (214043/20000000)⟩,
  ⟨(7/12), (-4330127/5000000), (-49999999/100000000), (8473/12500), (70663/100000), (82881889/100000000), (14292677/20000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (8473/12500), (70663/100000), (49907929/50000000), (99278499/100000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (8473/12500), (70663/100000), (9817017/10000000), (99994273/100000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (8473/12500), (70663/100000), (3507323/50000000), (24846673/100000000)⟩,
  ⟨(13/16), (38268343/100000000), (-92387953/100000000), (81231/100000), (41909/50000), (12499991/12500000), (19740219/20000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (81231/100000), (41909/50000), (99128833/100000000), (19990727/20000000)⟩,
  ⟨(35/48), (-13052619/100000000), (-49572243/50000000), (94829/100000), (97749/100000), (19278913/100000000), (1053461/100000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (94829/100000), (97749/100000), (22009183/50000000), (26898033/100000000)⟩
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

theorem row1932 : (191106916033482939879/275400892597607476000)*(P.X 0) + (191106916033482939879/137700446298803738000)*(P.Y 0) + (573320748100448819637/275400892597607476000)*(P.X 1) + (191106916033482939879/68850223149401869000)*(P.Y 1) + (191106916033482939879/55080178519521495200)*(P.X 2) + (573320748100448819637/137700446298803738000)*(P.Y 2) + (191106916033482939879/39342984656801068000)*(P.X 3) + (191106916033482939879/34425111574700934500)*(P.Y 3) + (1719962244301346458911/275400892597607476000)*(P.X 4) + (-573320748100448819637/137700446298803738000)*(P.Y 4) + (-191106916033482939879/55080178519521495200)*(P.X 5) + (-191106916033482939879/68850223149401869000)*(P.Y 5) + (-573320748100448819637/275400892597607476000)*(P.X 6) + (-191106916033482939879/137700446298803738000)*(P.Y 6) + (-191106916033482939879/275400892597607476000)*(P.X 7) + (1617619/6250000)*((point P domain 9).1) + (48296291/50000000)*((point P domain 9).2) + (5092397/10000000)*(radiusAt P 9) ≤ (4074401023553242550263/4917873082100133500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54337/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((1788/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound19 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((5092397/10000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 9).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).2+(((5092397/10000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((5092397/10000000) : ℚ) : ℝ)+((((8197049/12500000) : ℚ) : ℝ)-(((5092397/10000000) : ℚ) : ℝ))/((((1788/3125) : ℚ) : ℝ)-(((54337/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54337/100000) : ℚ) : ℝ))-(((5092397/10000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2034 (_domain : P.Profile [0] none) : 9*(P.arc 5) + -1*(radiusAt P 11) ≤ (-1920939/1000000) := by
  have z := witness_plane P 5 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2035 (_domain : P.Profile [0] none) : 16*(P.arc 5) + -1*(radiusAt P 11) ≤ (-1517933/1000000) := by
  have z := witness_plane P 5 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2036 (_domain : P.Profile [0] none) : 24*(P.arc 5) + -1*(radiusAt P 11) ≤ (-491607/500000) := by
  have z := witness_plane P 5 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨8,by decide⟩)
  change (((-8393/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at z
  push_cast at z
  linarith only [z]

theorem row2038 : (-93762840916352139129/110160357039042990400)*(P.X 0) + (-93762840916352139129/55080178519521495200)*(P.Y 0) + (-281288522749056417387/110160357039042990400)*(P.X 1) + (-93762840916352139129/27540089259760747600)*(P.Y 1) + (-93762840916352139129/22032071407808598080)*(P.X 2) + (-281288522749056417387/55080178519521495200)*(P.Y 2) + (-93762840916352139129/15737193862720427200)*(P.X 3) + (-93762840916352139129/13770044629880373800)*(P.Y 3) + (-843865568247169252161/110160357039042990400)*(P.X 4) + (-93762840916352139129/11016035703904299040)*(P.Y 4) + (-1031391250079873530419/110160357039042990400)*(P.X 5) + (93762840916352139129/27540089259760747600)*(P.Y 5) + (281288522749056417387/110160357039042990400)*(P.X 6) + (93762840916352139129/55080178519521495200)*(P.Y 6) + (93762840916352139129/110160357039042990400)*(P.X 7) + (48296291/50000000)*((point P domain 11).1) + (-1617619/6250000)*((point P domain 11).2) + (214043/20000000)*(radiusAt P 11) ≤ (-2788037799246838259393339/860627789367523362500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound23 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((214043/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 11).2+(((214043/20000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((476063/2500000) : ℚ) : ℝ)+((((214043/20000000) : ℚ) : ℝ)-(((476063/2500000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((214043/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2044 : (-37231986035414300157/68850223149401869000)*(P.X 0) + (-37231986035414300157/34425111574700934500)*(P.Y 0) + (-111695958106242900471/68850223149401869000)*(P.X 1) + (-37231986035414300157/17212555787350467250)*(P.Y 1) + (-37231986035414300157/13770044629880373800)*(P.X 2) + (-111695958106242900471/34425111574700934500)*(P.Y 2) + (-37231986035414300157/9835746164200267000)*(P.X 3) + (-37231986035414300157/8606277893675233625)*(P.Y 3) + (-335087874318728701413/68850223149401869000)*(P.X 4) + (-37231986035414300157/6885022314940186900)*(P.Y 4) + (-409551846389557301727/68850223149401869000)*(P.X 5) + (37231986035414300157/17212555787350467250)*(P.Y 5) + (111695958106242900471/68850223149401869000)*(P.X 6) + (37231986035414300157/34425111574700934500)*(P.Y 6) + (37231986035414300157/68850223149401869000)*(P.X 7) + (4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (14292677/20000000)*(radiusAt P 11) ≤ (-442837173054994536665489/215156947341880840625000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound23 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((14292677/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((14292677/20000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((82881889/100000000) : ℚ) : ℝ)+((((14292677/20000000) : ℚ) : ℝ)-(((82881889/100000000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((14292677/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2049 : (-14017207707072094851/550801785195214952000)*(P.X 0) + (-14017207707072094851/275400892597607476000)*(P.Y 0) + (-42051623121216284553/550801785195214952000)*(P.X 1) + (-14017207707072094851/137700446298803738000)*(P.Y 1) + (-14017207707072094851/110160357039042990400)*(P.X 2) + (-42051623121216284553/275400892597607476000)*(P.Y 2) + (-14017207707072094851/78685969313602136000)*(P.X 3) + (-14017207707072094851/68850223149401869000)*(P.Y 3) + (-126154869363648853659/550801785195214952000)*(P.X 4) + (-14017207707072094851/55080178519521495200)*(P.Y 4) + (-154189284777793043361/550801785195214952000)*(P.X 5) + (14017207707072094851/137700446298803738000)*(P.Y 5) + (42051623121216284553/550801785195214952000)*(P.X 6) + (14017207707072094851/275400892597607476000)*(P.Y 6) + (14017207707072094851/550801785195214952000)*(P.X 7) + (38268343/100000000)*((point P domain 11).1) + (92387953/100000000)*((point P domain 11).2) + (99278499/100000000)*(radiusAt P 11) ≤ (-83360058833065150471421/860627789367523362500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound23 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((99278499/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 11).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((99278499/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((49907929/50000000) : ℚ) : ℝ)+((((99278499/100000000) : ℚ) : ℝ)-(((49907929/50000000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((99278499/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2050 : (47582399531957833467/550801785195214952000)*(P.X 0) + (47582399531957833467/275400892597607476000)*(P.Y 0) + (142747198595873500401/550801785195214952000)*(P.X 1) + (47582399531957833467/137700446298803738000)*(P.Y 1) + (47582399531957833467/110160357039042990400)*(P.X 2) + (142747198595873500401/275400892597607476000)*(P.Y 2) + (47582399531957833467/78685969313602136000)*(P.X 3) + (47582399531957833467/68850223149401869000)*(P.Y 3) + (428241595787620501203/550801785195214952000)*(P.X 4) + (47582399531957833467/55080178519521495200)*(P.Y 4) + (523406394851536168137/550801785195214952000)*(P.X 5) + (-47582399531957833467/137700446298803738000)*(P.Y 5) + (-142747198595873500401/550801785195214952000)*(P.X 6) + (-47582399531957833467/275400892597607476000)*(P.Y 6) + (-47582399531957833467/550801785195214952000)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (9817017/10000000)*(radiusAt P 11) ≤ (142128784773896675770201/491787308210013350000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound23 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((9817017/10000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((9817017/10000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((9817017/10000000) : ℚ) : ℝ)+((((99994273/100000000) : ℚ) : ℝ)-(((9817017/10000000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((9817017/10000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2060 : (465155001213560555103/550801785195214952000)*(P.X 0) + (465155001213560555103/275400892597607476000)*(P.Y 0) + (1395465003640681665309/550801785195214952000)*(P.X 1) + (465155001213560555103/137700446298803738000)*(P.Y 1) + (465155001213560555103/110160357039042990400)*(P.X 2) + (1395465003640681665309/275400892597607476000)*(P.Y 2) + (465155001213560555103/78685969313602136000)*(P.X 3) + (465155001213560555103/68850223149401869000)*(P.Y 3) + (4186395010922044995927/550801785195214952000)*(P.X 4) + (465155001213560555103/55080178519521495200)*(P.Y 4) + (5116705013349166106133/550801785195214952000)*(P.X 5) + (-465155001213560555103/137700446298803738000)*(P.Y 5) + (-1395465003640681665309/550801785195214952000)*(P.X 6) + (-465155001213560555103/275400892597607476000)*(P.Y 6) + (-465155001213560555103/550801785195214952000)*(P.X 7) + (-4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (3507323/50000000)*(radiusAt P 11) ≤ (1389418145996844005296933/491787308210013350000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((8473/12500) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((70663/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound23 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((3507323/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((3507323/50000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((3507323/50000000) : ℚ) : ℝ)+((((24846673/100000000) : ℚ) : ℝ)-(((3507323/50000000) : ℚ) : ℝ))/((((70663/100000) : ℚ) : ℝ)-(((8473/12500) : ℚ) : ℝ))*(theta P Finset.univ 11-(((8473/12500) : ℚ) : ℝ))-(((3507323/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2157 (_domain : P.Profile [0] none) : 9*(P.arc 6) + -1*(radiusAt P 13) ≤ (-1920939/1000000) := by
  have z := witness_plane P 6 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2158 (_domain : P.Profile [0] none) : 16*(P.arc 6) + -1*(radiusAt P 13) ≤ (-1517933/1000000) := by
  have z := witness_plane P 6 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at z
  push_cast at z
  linarith only [z]

theorem row2174 : (-33880537848625537437/494937206773192456000)*(P.X 0) + (-33880537848625537437/247468603386596228000)*(P.Y 0) + (-101641613545876612311/494937206773192456000)*(P.X 1) + (-33880537848625537437/123734301693298114000)*(P.Y 1) + (-33880537848625537437/98987441354638491200)*(P.X 2) + (-101641613545876612311/247468603386596228000)*(P.Y 2) + (-33880537848625537437/70705315253313208000)*(P.X 3) + (-33880537848625537437/61867150846649057000)*(P.Y 3) + (-304924840637629836933/494937206773192456000)*(P.X 4) + (-33880537848625537437/49493720677319245600)*(P.Y 4) + (-372685916334880911807/494937206773192456000)*(P.X 5) + (-101641613545876612311/123734301693298114000)*(P.Y 5) + (-33880537848625537437/38072092828707112000)*(P.X 6) + (33880537848625537437/247468603386596228000)*(P.Y 6) + (33880537848625537437/494937206773192456000)*(P.X 7) + (-38268343/100000000)*((point P domain 13).1) + (92387953/100000000)*((point P domain 13).2) + (19740219/20000000)*(radiusAt P 13) ≤ (-1251647719867359683150179/3093357542332452850000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((81231/100000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41909/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound27 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((19740219/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 13).2+(((19740219/20000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((12499991/12500000) : ℚ) : ℝ)+((((19740219/20000000) : ℚ) : ℝ)-(((12499991/12500000) : ℚ) : ℝ))/((((41909/50000) : ℚ) : ℝ)-(((81231/100000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((81231/100000) : ℚ) : ℝ))-(((19740219/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2175 : (10757632189289169789/247468603386596228000)*(P.X 0) + (10757632189289169789/123734301693298114000)*(P.Y 0) + (32272896567867509367/247468603386596228000)*(P.X 1) + (10757632189289169789/61867150846649057000)*(P.Y 1) + (10757632189289169789/49493720677319245600)*(P.X 2) + (32272896567867509367/123734301693298114000)*(P.Y 2) + (10757632189289169789/35352657626656604000)*(P.X 3) + (10757632189289169789/30933575423324528500)*(P.Y 3) + (96818689703602528101/247468603386596228000)*(P.X 4) + (10757632189289169789/24746860338659622800)*(P.Y 4) + (118333954082180867679/247468603386596228000)*(P.X 5) + (32272896567867509367/61867150846649057000)*(P.Y 5) + (10757632189289169789/19036046414353556000)*(P.X 6) + (-10757632189289169789/123734301693298114000)*(P.Y 6) + (-10757632189289169789/247468603386596228000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (99128833/100000000)*(radiusAt P 13) ≤ (2639926474517324931881/11047705508330188750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((81231/100000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41909/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound27 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((99128833/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((99128833/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((99128833/100000000) : ℚ) : ℝ)+((((19990727/20000000) : ℚ) : ℝ)-(((99128833/100000000) : ℚ) : ℝ))/((((41909/50000) : ℚ) : ℝ)-(((81231/100000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((81231/100000) : ℚ) : ℝ))-(((99128833/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2279 (_domain : P.Profile [0] none) : 4*(P.arc 7) + -1*(radiusAt P 15) ≤ (-2122089/1000000) := by
  have z := witness_plane P 7 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨0,by decide⟩)
  change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2280 (_domain : P.Profile [0] none) : 9*(P.arc 7) + -1*(radiusAt P 15) ≤ (-1920939/1000000) := by
  have z := witness_plane P 7 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at z
  push_cast at z
  linarith only [z]

theorem row2294 : (-16979201337285855801/19951635150722320000)*(P.X 0) + (-16979201337285855801/9975817575361160000)*(P.Y 0) + (-50937604011857567403/19951635150722320000)*(P.X 1) + (-16979201337285855801/4987908787680580000)*(P.Y 1) + (-16979201337285855801/3990327030144464000)*(P.X 2) + (-50937604011857567403/9975817575361160000)*(P.Y 2) + (-118854409361000990607/19951635150722320000)*(P.X 3) + (-16979201337285855801/2493954393840290000)*(P.Y 3) + (-152812812035572702209/19951635150722320000)*(P.X 4) + (-16979201337285855801/1995163515072232000)*(P.Y 4) + (-186771214710144413811/19951635150722320000)*(P.X 5) + (-50937604011857567403/4987908787680580000)*(P.Y 5) + (-220729617384716125413/19951635150722320000)*(P.X 6) + (-118854409361000990607/9975817575361160000)*(P.Y 6) + (-50937604011857567403/3990327030144464000)*(P.X 7) + (13052619/100000000)*((point P domain 15).1) + (49572243/50000000)*((point P domain 15).2) + (1053461/100000000)*(radiusAt P 15) ≤ (-431899924464905163287717/62348859846007250000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound31 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((1053461/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((1053461/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((19278913/100000000) : ℚ) : ℝ)+((((1053461/100000000) : ℚ) : ℝ)-(((19278913/100000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((1053461/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2296 : (-446590200732174800937/558645784220224960000)*(P.X 0) + (-446590200732174800937/279322892110112480000)*(P.Y 0) + (-1339770602196524402811/558645784220224960000)*(P.X 1) + (-446590200732174800937/139661446055056240000)*(P.Y 1) + (-446590200732174800937/111729156844044992000)*(P.X 2) + (-1339770602196524402811/279322892110112480000)*(P.Y 2) + (-446590200732174800937/79806540602889280000)*(P.X 3) + (-446590200732174800937/69830723027528120000)*(P.Y 3) + (-4019311806589573208433/558645784220224960000)*(P.X 4) + (-446590200732174800937/55864578422022496000)*(P.Y 4) + (-4912492208053922810307/558645784220224960000)*(P.X 5) + (-1339770602196524402811/139661446055056240000)*(P.Y 5) + (-5805672609518272412181/558645784220224960000)*(P.X 6) + (-446590200732174800937/39903270301444640000)*(P.Y 6) + (-1339770602196524402811/111729156844044992000)*(P.X 7) + (-13052619/100000000)*((point P domain 15).1) + (49572243/50000000)*((point P domain 15).2) + (26898033/100000000)*(radiusAt P 15) ≤ (-11359914377378546191209509/1745768075688203000000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound31 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((26898033/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((26898033/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((22009183/50000000) : ℚ) : ℝ)+((((26898033/100000000) : ℚ) : ℝ)-(((22009183/50000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((26898033/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block034
