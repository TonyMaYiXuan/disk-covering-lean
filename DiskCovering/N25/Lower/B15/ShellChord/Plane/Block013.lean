module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (54939/100000), (28817/50000), (99660929/100000000), (49811071/50000000)⟩,
  ⟨(7/12), (-4330127/5000000), (-49999999/100000000), (54939/100000), (28817/50000), (48867177/50000000), (99903477/100000000)⟩,
  ⟨(37/48), (13052619/100000000), (-49572243/50000000), (54939/100000), (28817/50000), (17846563/100000000), (34173147/100000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (171/250), (14169/20000), (4998791/5000000), (99134891/100000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (171/250), (14169/20000), (49416747/50000000), (99999973/100000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (171/250), (14169/20000), (10869337/100000000), (25952703/100000000)⟩,
  ⟨(29/48), (-39667667/50000000), (-30438071/50000000), (20467/25000), (41971/50000), (22112639/100000000), (9252351/100000000)⟩,
  ⟨(13/16), (38268343/100000000), (-92387953/100000000), (20467/25000), (41971/50000), (4996231/5000000), (98572933/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (20467/25000), (41971/50000), (49788229/50000000), (624543/625000)⟩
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
    (domain : P.Profile [0] (some 0))
include domain

omit domain in
theorem row1947 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 4) + -1*(radiusAt P 9) ≤ (-1920939/1000000) := by
  have z := witness_plane P 4 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1948 (_domain : P.Profile [0] (some 0)) : 16*(P.arc 4) + -1*(radiusAt P 9) ≤ (-1517933/1000000) := by
  have z := witness_plane P 4 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at z
  push_cast at z
  linarith only [z]

theorem row1962 : (-144539028665913249/73657064015337880000)*(P.X 0) + (-144539028665913249/36828532007668940000)*(P.Y 0) + (-433617085997739747/73657064015337880000)*(P.X 1) + (-144539028665913249/18414266003834470000)*(P.Y 1) + (-144539028665913249/14731412803067576000)*(P.X 2) + (-433617085997739747/36828532007668940000)*(P.Y 2) + (-144539028665913249/10522437716476840000)*(P.X 3) + (-144539028665913249/9207133001917235000)*(P.Y 3) + (-1300851257993219241/73657064015337880000)*(P.X 4) + (433617085997739747/36828532007668940000)*(P.Y 4) + (144539028665913249/14731412803067576000)*(P.X 5) + (144539028665913249/18414266003834470000)*(P.Y 5) + (433617085997739747/73657064015337880000)*(P.X 6) + (144539028665913249/36828532007668940000)*(P.Y 6) + (144539028665913249/73657064015337880000)*(P.X 7) + (92387953/100000000)*((point P domain 9).1) + (38268343/100000000)*((point P domain 9).2) + (49811071/50000000)*(radiusAt P 9) ≤ (-222135442184075710033/65765235727980250000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54939/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28817/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound19 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((49811071/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((49811071/50000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99660929/100000000) : ℚ) : ℝ)+((((49811071/50000000) : ℚ) : ℝ)-(((99660929/100000000) : ℚ) : ℝ))/((((28817/50000) : ℚ) : ℝ)-(((54939/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54939/100000) : ℚ) : ℝ))-(((49811071/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1963 : (5143852134942687477/46872677100669560000)*(P.X 0) + (5143852134942687477/23436338550334780000)*(P.Y 0) + (15431556404828062431/46872677100669560000)*(P.X 1) + (5143852134942687477/11718169275167390000)*(P.Y 1) + (5143852134942687477/9374535420133912000)*(P.X 2) + (15431556404828062431/23436338550334780000)*(P.Y 2) + (5143852134942687477/6696096728667080000)*(P.X 3) + (5143852134942687477/5859084637583695000)*(P.Y 3) + (46294669214484187293/46872677100669560000)*(P.X 4) + (-15431556404828062431/23436338550334780000)*(P.Y 4) + (-5143852134942687477/9374535420133912000)*(P.X 5) + (-5143852134942687477/11718169275167390000)*(P.Y 5) + (-15431556404828062431/46872677100669560000)*(P.X 6) + (-5143852134942687477/23436338550334780000)*(P.Y 6) + (-5143852134942687477/46872677100669560000)*(P.X 7) + (4330127/5000000)*((point P domain 9).1) + (49999999/100000000)*((point P domain 9).2) + (48867177/50000000)*(radiusAt P 9) ≤ (370358190727964581729/2615662784635578125000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54939/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28817/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound19 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((48867177/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 9).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((48867177/50000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((48867177/50000000) : ℚ) : ℝ)+((((99903477/100000000) : ℚ) : ℝ)-(((48867177/50000000) : ℚ) : ℝ))/((((28817/50000) : ℚ) : ℝ)-(((54939/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54939/100000) : ℚ) : ℝ))-(((48867177/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1972 : (53235620663969513547/64449931013420645000)*(P.X 0) + (53235620663969513547/32224965506710322500)*(P.Y 0) + (159706861991908540641/64449931013420645000)*(P.X 1) + (53235620663969513547/16112482753355161250)*(P.Y 1) + (53235620663969513547/12889986202684129000)*(P.X 2) + (159706861991908540641/32224965506710322500)*(P.Y 2) + (53235620663969513547/9207133001917235000)*(P.X 3) + (53235620663969513547/8056241376677580625)*(P.Y 3) + (479120585975725621923/64449931013420645000)*(P.X 4) + (-159706861991908540641/32224965506710322500)*(P.Y 4) + (-53235620663969513547/12889986202684129000)*(P.X 5) + (-53235620663969513547/16112482753355161250)*(P.Y 5) + (-159706861991908540641/64449931013420645000)*(P.X 6) + (-53235620663969513547/32224965506710322500)*(P.Y 6) + (-53235620663969513547/64449931013420645000)*(P.X 7) + (-13052619/100000000)*((point P domain 9).1) + (49572243/50000000)*((point P domain 9).2) + (17846563/100000000)*(radiusAt P 9) ≤ (30663726709579441720307/28772290630991359375000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54939/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28817/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound19 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((17846563/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 9).2+(((17846563/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((17846563/100000000) : ℚ) : ℝ)+((((34173147/100000000) : ℚ) : ℝ)-(((17846563/100000000) : ℚ) : ℝ))/((((28817/50000) : ℚ) : ℝ)-(((54939/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54939/100000) : ℚ) : ℝ))-(((17846563/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2071 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 5) + -1*(radiusAt P 11) ≤ (-1920939/1000000) := by
  have z := witness_plane P 5 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2072 (_domain : P.Profile [0] (some 0)) : 16*(P.arc 5) + -1*(radiusAt P 11) ≤ (-1517933/1000000) := by
  have z := witness_plane P 5 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 5+1≤radiusAt P 11 at z
  push_cast at z
  linarith only [z]

theorem row2085 : (-7311981040546096527/155923395253247720000)*(P.X 0) + (-7311981040546096527/77961697626623860000)*(P.Y 0) + (-21935943121638289581/155923395253247720000)*(P.X 1) + (-7311981040546096527/38980848813311930000)*(P.Y 1) + (-7311981040546096527/31184679050649544000)*(P.X 2) + (-21935943121638289581/77961697626623860000)*(P.Y 2) + (-7311981040546096527/22274770750463960000)*(P.X 3) + (-7311981040546096527/19490424406655965000)*(P.Y 3) + (-65807829364914868743/155923395253247720000)*(P.X 4) + (-7311981040546096527/15592339525324772000)*(P.Y 4) + (-80431791446007061797/155923395253247720000)*(P.X 5) + (7311981040546096527/38980848813311930000)*(P.Y 5) + (21935943121638289581/155923395253247720000)*(P.X 6) + (7311981040546096527/77961697626623860000)*(P.Y 6) + (7311981040546096527/155923395253247720000)*(P.X 7) + (38268343/100000000)*((point P domain 11).1) + (92387953/100000000)*((point P domain 11).2) + (99134891/100000000)*(radiusAt P 11) ≤ (-701071494780397709027/3898084881331193000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((171/250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((14169/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound23 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((99134891/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 11).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((99134891/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((4998791/5000000) : ℚ) : ℝ)+((((99134891/100000000) : ℚ) : ℝ)-(((4998791/5000000) : ℚ) : ℝ))/((((14169/20000) : ℚ) : ℝ)-(((171/250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((171/250) : ℚ) : ℝ))-(((99134891/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2086 : (10142678314334706177/155923395253247720000)*(P.X 0) + (10142678314334706177/77961697626623860000)*(P.Y 0) + (30428034943004118531/155923395253247720000)*(P.X 1) + (10142678314334706177/38980848813311930000)*(P.Y 1) + (10142678314334706177/31184679050649544000)*(P.X 2) + (30428034943004118531/77961697626623860000)*(P.Y 2) + (10142678314334706177/22274770750463960000)*(P.X 3) + (10142678314334706177/19490424406655965000)*(P.Y 3) + (91284104829012355593/155923395253247720000)*(P.X 4) + (10142678314334706177/15592339525324772000)*(P.Y 4) + (111569461457681767947/155923395253247720000)*(P.X 5) + (-10142678314334706177/38980848813311930000)*(P.Y 5) + (-30428034943004118531/155923395253247720000)*(P.X 6) + (-10142678314334706177/77961697626623860000)*(P.Y 6) + (-10142678314334706177/155923395253247720000)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (49416747/50000000)*(radiusAt P 11) ≤ (6237756073224144484439/27843463438079950000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((171/250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((14169/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound23 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((49416747/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((49416747/50000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((49416747/50000000) : ℚ) : ℝ)+((((99999973/100000000) : ℚ) : ℝ)-(((49416747/50000000) : ℚ) : ℝ))/((((14169/20000) : ℚ) : ℝ)-(((171/250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((171/250) : ℚ) : ℝ))-(((49416747/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2096 : (65575860875066512029/77961697626623860000)*(P.X 0) + (65575860875066512029/38980848813311930000)*(P.Y 0) + (196727582625199536087/77961697626623860000)*(P.X 1) + (65575860875066512029/19490424406655965000)*(P.Y 1) + (65575860875066512029/15592339525324772000)*(P.X 2) + (196727582625199536087/38980848813311930000)*(P.Y 2) + (65575860875066512029/11137385375231980000)*(P.X 3) + (65575860875066512029/9745212203327982500)*(P.Y 3) + (590182747875598608261/77961697626623860000)*(P.X 4) + (65575860875066512029/7796169762662386000)*(P.Y 4) + (721334469625731632319/77961697626623860000)*(P.X 5) + (-65575860875066512029/19490424406655965000)*(P.Y 5) + (-196727582625199536087/77961697626623860000)*(P.X 6) + (-65575860875066512029/38980848813311930000)*(P.Y 6) + (-65575860875066512029/77961697626623860000)*(P.X 7) + (-4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (10869337/100000000)*(radiusAt P 11) ≤ (40329158893120054990627/13921731719039975000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((171/250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((14169/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound23 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((10869337/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((10869337/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((10869337/100000000) : ℚ) : ℝ)+((((25952703/100000000) : ℚ) : ℝ)-(((10869337/100000000) : ℚ) : ℝ))/((((14169/20000) : ℚ) : ℝ)-(((171/250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((171/250) : ℚ) : ℝ))-(((10869337/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2193 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 6) + -1*(radiusAt P 13) ≤ (-1920939/1000000) := by
  have z := witness_plane P 6 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2194 (_domain : P.Profile [0] (some 0)) : 16*(P.arc 6) + -1*(radiusAt P 13) ≤ (-1517933/1000000) := by
  have z := witness_plane P 6 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 6+1≤radiusAt P 13 at z
  push_cast at z
  linarith only [z]

theorem row2201 : (-374403298762290717/442847723700750125)*(P.X 0) + (-748806597524581434/442847723700750125)*(P.Y 0) + (-1123209896286872151/442847723700750125)*(P.X 1) + (-1497613195049162868/442847723700750125)*(P.Y 1) + (-374403298762290717/88569544740150025)*(P.X 2) + (-2246419792573744302/442847723700750125)*(P.Y 2) + (-2620823091336035019/442847723700750125)*(P.X 3) + (-2995226390098325736/442847723700750125)*(P.Y 3) + (-3369629688860616453/442847723700750125)*(P.X 4) + (-748806597524581434/88569544740150025)*(P.Y 4) + (-4118436286385197887/442847723700750125)*(P.X 5) + (-4492839585147488604/442847723700750125)*(P.Y 5) + (-4867242883909779321/442847723700750125)*(P.X 6) + (748806597524581434/442847723700750125)*(P.Y 6) + (374403298762290717/442847723700750125)*(P.X 7) + (39667667/50000000)*((point P domain 13).1) + (30438071/50000000)*((point P domain 13).2) + (9252351/100000000)*(radiusAt P 13) ≤ (-11102404951621106084431/2214238618503750625000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20467/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41971/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound27 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((9252351/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 13).1-(((-30438071/50000000) : ℚ) : ℝ)*(point P domain 13).2+(((9252351/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((22112639/100000000) : ℚ) : ℝ)+((((9252351/100000000) : ℚ) : ℝ)-(((22112639/100000000) : ℚ) : ℝ))/((((41971/50000) : ℚ) : ℝ)-(((20467/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20467/25000) : ℚ) : ℝ))-(((9252351/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2211 : (-2074073760739113579/23340680025639536000)*(P.X 0) + (-2074073760739113579/11670340012819768000)*(P.Y 0) + (-6222221282217340737/23340680025639536000)*(P.X 1) + (-2074073760739113579/5835170006409884000)*(P.Y 1) + (-2074073760739113579/4668136005127907200)*(P.X 2) + (-6222221282217340737/11670340012819768000)*(P.Y 2) + (-2074073760739113579/3334382860805648000)*(P.X 3) + (-2074073760739113579/2917585003204942000)*(P.Y 3) + (-18666663846652022211/23340680025639536000)*(P.X 4) + (-2074073760739113579/2334068002563953600)*(P.Y 4) + (-22814811368130249369/23340680025639536000)*(P.X 5) + (-6222221282217340737/5835170006409884000)*(P.Y 5) + (-26962958889608476527/23340680025639536000)*(P.X 6) + (2074073760739113579/11670340012819768000)*(P.Y 6) + (2074073760739113579/23340680025639536000)*(P.X 7) + (-38268343/100000000)*((point P domain 13).1) + (92387953/100000000)*((point P domain 13).2) + (98572933/100000000)*(radiusAt P 13) ≤ (-76879645407956671753721/145879250160247100000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20467/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41971/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound27 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((98572933/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 13).2+(((98572933/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((4996231/5000000) : ℚ) : ℝ)+((((98572933/100000000) : ℚ) : ℝ)-(((4996231/5000000) : ℚ) : ℝ))/((((41971/50000) : ℚ) : ℝ)-(((20467/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20467/25000) : ℚ) : ℝ))-(((98572933/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2212 : (4570443557405400879/198395780217936056000)*(P.X 0) + (4570443557405400879/99197890108968028000)*(P.Y 0) + (13711330672216202637/198395780217936056000)*(P.X 1) + (4570443557405400879/49598945054484014000)*(P.Y 1) + (4570443557405400879/39679156043587211200)*(P.X 2) + (13711330672216202637/99197890108968028000)*(P.Y 2) + (4570443557405400879/28342254316848008000)*(P.X 3) + (4570443557405400879/24799472527242007000)*(P.Y 3) + (41133992016648607911/198395780217936056000)*(P.X 4) + (4570443557405400879/19839578021793605600)*(P.Y 4) + (50274879131459409669/198395780217936056000)*(P.X 5) + (13711330672216202637/49598945054484014000)*(P.Y 5) + (59415766246270211427/198395780217936056000)*(P.X 6) + (-4570443557405400879/99197890108968028000)*(P.Y 6) + (-4570443557405400879/198395780217936056000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (49788229/50000000)*(radiusAt P 13) ≤ (22847704027978232690137/177139089480300050000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20467/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((41971/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block008.bound27 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((49788229/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((49788229/50000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((49788229/50000000) : ℚ) : ℝ)+((((624543/625000) : ℚ) : ℝ)-(((49788229/50000000) : ℚ) : ℝ))/((((41971/50000) : ℚ) : ℝ)-(((20467/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20467/25000) : ℚ) : ℝ))-(((49788229/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row2316 (_domain : P.Profile [0] (some 0)) : 4*(P.arc 7) + -1*(radiusAt P 15) ≤ (-2122089/1000000) := by
  have z := witness_plane P 7 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨0,by decide⟩)
  change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row2317 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 7) + -1*(radiusAt P 15) ≤ (-1920939/1000000) := by
  have z := witness_plane P 7 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+1≤radiusAt P 15 at z
  push_cast at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block013
