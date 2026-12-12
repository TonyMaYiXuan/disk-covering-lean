module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block050
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(2/3), (-49999999/100000000), (-4330127/5000000), (55377/100000), (28183/50000), (2371203/3125000), (39888459/50000000)⟩,
  ⟨(19/24), (1617619/6250000), (-48296291/50000000), (55377/100000), (28183/50000), (379871/5000000), (86093/625000)⟩,
  ⟨(11/24), (-48296291/50000000), (1617619/6250000), (34317/50000), (69623/100000), (86093/625000), (379871/5000000)⟩,
  ⟨(7/12), (-4330127/5000000), (-49999999/100000000), (34317/50000), (69623/100000), (39888459/50000000), (2371203/3125000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (34317/50000), (69623/100000), (99997343/100000000), (99849599/100000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (34317/50000), (69623/100000), (99046719/100000000), (49855489/50000000)⟩,
  ⟨(41/48), (30438071/50000000), (-39667667/50000000), (34317/50000), (69623/100000), (1974699/4000000), (27336379/50000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (34317/50000), (69623/100000), (192651/1562500), (3693711/20000000)⟩,
  ⟨(7/12), (-4330127/5000000), (-49999999/100000000), (10233/12500), (8291/10000), (1152373/12500000), (166223/6250000)⟩,
  ⟨(13/16), (38268343/100000000), (-92387953/100000000), (10233/12500), (8291/10000), (99925593/100000000), (99456559/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (10233/12500), (8291/10000), (777923/781250), (99964627/100000000)⟩,
  ⟨(35/48), (-13052619/100000000), (-49572243/50000000), (23909/25000), (12087/12500), (7140429/50000000), (7662157/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (23909/25000), (12087/12500), (71581949/100000000), (3338799/5000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (23909/25000), (12087/12500), (48453027/50000000), (11881067/12500000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (23909/25000), (12087/12500), (99992313/100000000), (99853137/100000000)⟩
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

theorem row1944 : (50845887855064686879/94606280923596316000)*(P.X 0) + (50845887855064686879/47303140461798158000)*(P.Y 0) + (152537663565194060637/94606280923596316000)*(P.X 1) + (50845887855064686879/23651570230899079000)*(P.Y 1) + (50845887855064686879/18921256184719263200)*(P.X 2) + (152537663565194060637/47303140461798158000)*(P.Y 2) + (50845887855064686879/13515182989085188000)*(P.X 3) + (50845887855064686879/11825785115449539500)*(P.Y 3) + (457612990695582181911/94606280923596316000)*(P.X 4) + (-152537663565194060637/47303140461798158000)*(P.Y 4) + (-50845887855064686879/18921256184719263200)*(P.X 5) + (-50845887855064686879/23651570230899079000)*(P.Y 5) + (-152537663565194060637/94606280923596316000)*(P.X 6) + (-50845887855064686879/47303140461798158000)*(P.Y 6) + (-50845887855064686879/94606280923596316000)*(P.X 7) + (49999999/100000000)*((point P domain 9).1) + (4330127/5000000)*((point P domain 9).2) + (2371203/3125000)*(radiusAt P 9) ≤ (43229192775632181503789/59128925577247697500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55377/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28183/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound19 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((2371203/3125000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 9).2+(((2371203/3125000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((2371203/3125000) : ℚ) : ℝ)+((((39888459/50000000) : ℚ) : ℝ)-(((2371203/3125000) : ℚ) : ℝ))/((((28183/50000) : ℚ) : ℝ)-(((55377/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55377/100000) : ℚ) : ℝ))-(((2371203/3125000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1950 : (8057066125451474997/9460628092359631600)*(P.X 0) + (8057066125451474997/4730314046179815800)*(P.Y 0) + (24171198376354424991/9460628092359631600)*(P.X 1) + (8057066125451474997/2365157023089907900)*(P.Y 1) + (8057066125451474997/1892125618471926320)*(P.X 2) + (24171198376354424991/4730314046179815800)*(P.Y 2) + (8057066125451474997/1351518298908518800)*(P.X 3) + (8057066125451474997/1182578511544953950)*(P.Y 3) + (72513595129063274973/9460628092359631600)*(P.X 4) + (-24171198376354424991/4730314046179815800)*(P.Y 4) + (-8057066125451474997/1892125618471926320)*(P.X 5) + (-8057066125451474997/2365157023089907900)*(P.Y 5) + (-24171198376354424991/9460628092359631600)*(P.X 6) + (-8057066125451474997/4730314046179815800)*(P.Y 6) + (-8057066125451474997/9460628092359631600)*(P.X 7) + (-1617619/6250000)*((point P domain 9).1) + (48296291/50000000)*((point P domain 9).2) + (379871/5000000)*(radiusAt P 9) ≤ (171252987799611562859393/147822313943119243750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55377/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28183/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound19 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((379871/5000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((1617619/6250000) : ℚ) : ℝ)*(point P domain 9).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).2+(((379871/5000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((379871/5000000) : ℚ) : ℝ)+((((86093/625000) : ℚ) : ℝ)-(((379871/5000000) : ℚ) : ℝ))/((((28183/50000) : ℚ) : ℝ)-(((55377/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55377/100000) : ℚ) : ℝ))-(((379871/5000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2052 : (-8057066125451474997/9460628092359631600)*(P.X 0) + (-8057066125451474997/4730314046179815800)*(P.Y 0) + (-24171198376354424991/9460628092359631600)*(P.X 1) + (-8057066125451474997/2365157023089907900)*(P.Y 1) + (-8057066125451474997/1892125618471926320)*(P.X 2) + (-24171198376354424991/4730314046179815800)*(P.Y 2) + (-8057066125451474997/1351518298908518800)*(P.X 3) + (-8057066125451474997/1182578511544953950)*(P.Y 3) + (-72513595129063274973/9460628092359631600)*(P.X 4) + (-8057066125451474997/946062809235963160)*(P.Y 4) + (-88627727379966224967/9460628092359631600)*(P.X 5) + (8057066125451474997/2365157023089907900)*(P.Y 5) + (24171198376354424991/9460628092359631600)*(P.X 6) + (8057066125451474997/4730314046179815800)*(P.Y 6) + (8057066125451474997/9460628092359631600)*(P.X 7) + (48296291/50000000)*((point P domain 11).1) + (-1617619/6250000)*((point P domain 11).2) + (379871/5000000)*(radiusAt P 11) ≤ (-28637831453205307580077/9238894621444952734375) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((379871/5000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 11).2+(((379871/5000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((86093/625000) : ℚ) : ℝ)+((((379871/5000000) : ℚ) : ℝ)-(((86093/625000) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((379871/5000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2058 : (-50845887855064686879/94606280923596316000)*(P.X 0) + (-50845887855064686879/47303140461798158000)*(P.Y 0) + (-152537663565194060637/94606280923596316000)*(P.X 1) + (-50845887855064686879/23651570230899079000)*(P.Y 1) + (-50845887855064686879/18921256184719263200)*(P.X 2) + (-152537663565194060637/47303140461798158000)*(P.Y 2) + (-50845887855064686879/13515182989085188000)*(P.X 3) + (-50845887855064686879/11825785115449539500)*(P.Y 3) + (-457612990695582181911/94606280923596316000)*(P.X 4) + (-50845887855064686879/9460628092359631600)*(P.Y 4) + (-559304766405711555669/94606280923596316000)*(P.X 5) + (50845887855064686879/23651570230899079000)*(P.Y 5) + (152537663565194060637/94606280923596316000)*(P.X 6) + (50845887855064686879/47303140461798158000)*(P.Y 6) + (50845887855064686879/94606280923596316000)*(P.X 7) + (4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (2371203/3125000)*(radiusAt P 11) ≤ (-57832103385722482496543/29564462788623848750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((2371203/3125000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((2371203/3125000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((39888459/50000000) : ℚ) : ℝ)+((((2371203/3125000) : ℚ) : ℝ)-(((39888459/50000000) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((2371203/3125000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2063 : (-120436147870514613/5912892557724769750)*(P.X 0) + (-120436147870514613/2956446278862384875)*(P.Y 0) + (-361308443611543839/5912892557724769750)*(P.X 1) + (-240872295741029226/2956446278862384875)*(P.Y 1) + (-120436147870514613/1182578511544953950)*(P.X 2) + (-361308443611543839/2956446278862384875)*(P.Y 2) + (-120436147870514613/844698936817824250)*(P.X 3) + (-481744591482058452/2956446278862384875)*(P.Y 3) + (-1083925330834631517/5912892557724769750)*(P.X 4) + (-120436147870514613/591289255772476975)*(P.Y 4) + (-1324797626575660743/5912892557724769750)*(P.X 5) + (240872295741029226/2956446278862384875)*(P.Y 5) + (361308443611543839/5912892557724769750)*(P.X 6) + (120436147870514613/2956446278862384875)*(P.Y 6) + (120436147870514613/5912892557724769750)*(P.X 7) + (38268343/100000000)*((point P domain 11).1) + (92387953/100000000)*((point P domain 11).2) + (99849599/100000000)*(radiusAt P 11) ≤ (-5479339331946701933969/73911156971559621875000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((99849599/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 11).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((99849599/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((99997343/100000000) : ℚ) : ℝ)+((((99849599/100000000) : ℚ) : ℝ)-(((99997343/100000000) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((99849599/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2064 : (17327441011115478951/189212561847192632000)*(P.X 0) + (17327441011115478951/94606280923596316000)*(P.Y 0) + (51982323033346436853/189212561847192632000)*(P.X 1) + (17327441011115478951/47303140461798158000)*(P.Y 1) + (17327441011115478951/37842512369438526400)*(P.X 2) + (51982323033346436853/94606280923596316000)*(P.Y 2) + (17327441011115478951/27030365978170376000)*(P.X 3) + (17327441011115478951/23651570230899079000)*(P.Y 3) + (155946969100039310559/189212561847192632000)*(P.X 4) + (17327441011115478951/18921256184719263200)*(P.Y 4) + (190601851122270268461/189212561847192632000)*(P.X 5) + (-17327441011115478951/47303140461798158000)*(P.Y 5) + (-51982323033346436853/189212561847192632000)*(P.X 6) + (-17327441011115478951/94606280923596316000)*(P.Y 6) + (-17327441011115478951/189212561847192632000)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (99046719/100000000)*(radiusAt P 11) ≤ (377028167385985400880073/1182578511544953950000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((99046719/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((99046719/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((99046719/100000000) : ℚ) : ℝ)+((((49855489/50000000) : ℚ) : ℝ)-(((99046719/100000000) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((99046719/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2071 : (138390263782310456487/189212561847192632000)*(P.X 0) + (138390263782310456487/94606280923596316000)*(P.Y 0) + (415170791346931369461/189212561847192632000)*(P.X 1) + (138390263782310456487/47303140461798158000)*(P.Y 1) + (138390263782310456487/37842512369438526400)*(P.X 2) + (415170791346931369461/94606280923596316000)*(P.Y 2) + (138390263782310456487/27030365978170376000)*(P.X 3) + (138390263782310456487/23651570230899079000)*(P.Y 3) + (1245512374040794108383/189212561847192632000)*(P.X 4) + (138390263782310456487/18921256184719263200)*(P.Y 4) + (1522292901605415021357/189212561847192632000)*(P.X 5) + (-138390263782310456487/47303140461798158000)*(P.Y 5) + (-415170791346931369461/189212561847192632000)*(P.X 6) + (-138390263782310456487/94606280923596316000)*(P.Y 6) + (-138390263782310456487/189212561847192632000)*(P.X 7) + (-30438071/50000000)*((point P domain 11).1) + (39667667/50000000)*((point P domain 11).2) + (1974699/4000000)*(radiusAt P 11) ≤ (3011234128064416917085897/1182578511544953950000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((1974699/4000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((30438071/50000000) : ℚ) : ℝ)*(point P domain 11).1-(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((1974699/4000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((1974699/4000000) : ℚ) : ℝ)+((((27336379/50000000) : ℚ) : ℝ)-(((1974699/4000000) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((1974699/4000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2074 : (160135235918772216399/189212561847192632000)*(P.X 0) + (160135235918772216399/94606280923596316000)*(P.Y 0) + (480405707756316649197/189212561847192632000)*(P.X 1) + (160135235918772216399/47303140461798158000)*(P.Y 1) + (160135235918772216399/37842512369438526400)*(P.X 2) + (480405707756316649197/94606280923596316000)*(P.Y 2) + (160135235918772216399/27030365978170376000)*(P.X 3) + (160135235918772216399/23651570230899079000)*(P.Y 3) + (1441217123268949947591/189212561847192632000)*(P.X 4) + (160135235918772216399/18921256184719263200)*(P.Y 4) + (1761487595106494380389/189212561847192632000)*(P.X 5) + (-160135235918772216399/47303140461798158000)*(P.Y 5) + (-480405707756316649197/189212561847192632000)*(P.X 6) + (-160135235918772216399/94606280923596316000)*(P.Y 6) + (-160135235918772216399/189212561847192632000)*(P.X 7) + (-4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (192651/1562500)*(radiusAt P 11) ≤ (696876595356337670202221/236515702308990790000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34317/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69623/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block047.bound23 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((192651/1562500) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((192651/1562500) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((192651/1562500) : ℚ) : ℝ)+((((3693711/20000000) : ℚ) : ℝ)-(((192651/1562500) : ℚ) : ℝ))/((((69623/100000) : ℚ) : ℝ)-(((34317/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34317/50000) : ℚ) : ℝ))-(((192651/1562500) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2181 : (-21388098205550668203/25014704207806306000)*(P.X 0) + (-21388098205550668203/12507352103903153000)*(P.Y 0) + (-64164294616652004609/25014704207806306000)*(P.X 1) + (-21388098205550668203/6253676051951576500)*(P.Y 1) + (-21388098205550668203/5002940841561261200)*(P.X 2) + (-64164294616652004609/12507352103903153000)*(P.Y 2) + (-21388098205550668203/3573529172543758000)*(P.X 3) + (-21388098205550668203/3126838025975788250)*(P.Y 3) + (-192492883849956013827/25014704207806306000)*(P.X 4) + (-21388098205550668203/2501470420780630600)*(P.Y 4) + (-235269080261057350233/25014704207806306000)*(P.X 5) + (-64164294616652004609/6253676051951576500)*(P.Y 5) + (-278045276672158686639/25014704207806306000)*(P.X 6) + (21388098205550668203/12507352103903153000)*(P.Y 6) + (21388098205550668203/25014704207806306000)*(P.X 7) + (4330127/5000000)*((point P domain 13).1) + (49999999/100000000)*((point P domain 13).2) + (166223/6250000)*(radiusAt P 13) ≤ (-770720068807609913082493/156341901298789412500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((10233/12500) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((8291/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound27 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((166223/6250000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 13).2+(((166223/6250000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((1152373/12500000) : ℚ) : ℝ)+((((166223/6250000) : ℚ) : ℝ)-(((1152373/12500000) : ℚ) : ℝ))/((((8291/10000) : ℚ) : ℝ)-(((10233/12500) : ℚ) : ℝ))*(theta P Finset.univ 13-(((10233/12500) : ℚ) : ℝ))-(((166223/6250000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2192 : (-6117462441011365713/100058816831225224000)*(P.X 0) + (-6117462441011365713/50029408415612612000)*(P.Y 0) + (-18352387323034097139/100058816831225224000)*(P.X 1) + (-6117462441011365713/25014704207806306000)*(P.Y 1) + (-6117462441011365713/20011763366245044800)*(P.X 2) + (-18352387323034097139/50029408415612612000)*(P.Y 2) + (-6117462441011365713/14294116690175032000)*(P.X 3) + (-6117462441011365713/12507352103903153000)*(P.Y 3) + (-55057161969102291417/100058816831225224000)*(P.X 4) + (-6117462441011365713/10005881683122522400)*(P.Y 4) + (-67292086851125022843/100058816831225224000)*(P.X 5) + (-18352387323034097139/25014704207806306000)*(P.Y 5) + (-79527011733147754269/100058816831225224000)*(P.X 6) + (6117462441011365713/50029408415612612000)*(P.Y 6) + (6117462441011365713/100058816831225224000)*(P.X 7) + (-38268343/100000000)*((point P domain 13).1) + (92387953/100000000)*((point P domain 13).2) + (99456559/100000000)*(radiusAt P 13) ≤ (-220442558944210901017507/625367605195157650000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((10233/12500) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((8291/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound27 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99456559/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 13).2+(((99456559/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((99925593/100000000) : ℚ) : ℝ)+((((99456559/100000000) : ℚ) : ℝ)-(((99925593/100000000) : ℚ) : ℝ))/((((8291/10000) : ℚ) : ℝ)-(((10233/12500) : ℚ) : ℝ))*(theta P Finset.univ 13-(((10233/12500) : ℚ) : ℝ))-(((99456559/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2193 : (10185893075356759287/200117633662450448000)*(P.X 0) + (10185893075356759287/100058816831225224000)*(P.Y 0) + (30557679226070277861/200117633662450448000)*(P.X 1) + (10185893075356759287/50029408415612612000)*(P.Y 1) + (10185893075356759287/40023526732490089600)*(P.X 2) + (30557679226070277861/100058816831225224000)*(P.Y 2) + (10185893075356759287/28588233380350064000)*(P.X 3) + (10185893075356759287/25014704207806306000)*(P.Y 3) + (91673037678210833583/200117633662450448000)*(P.X 4) + (10185893075356759287/20011763366245044800)*(P.Y 4) + (112044823828924352157/200117633662450448000)*(P.X 5) + (30557679226070277861/50029408415612612000)*(P.Y 5) + (132416609979637870731/200117633662450448000)*(P.X 6) + (-10185893075356759287/100058816831225224000)*(P.Y 6) + (-10185893075356759287/200117633662450448000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (777923/781250)*(radiusAt P 13) ≤ (356394613048924975593739/1250735210390315300000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((10233/12500) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((8291/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound27 P domain⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((777923/781250) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((777923/781250) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((777923/781250) : ℚ) : ℝ)+((((99964627/100000000) : ℚ) : ℝ)-(((777923/781250) : ℚ) : ℝ))/((((8291/10000) : ℚ) : ℝ)-(((10233/12500) : ℚ) : ℝ))*(theta P Finset.univ 13-(((10233/12500) : ℚ) : ℝ))-(((777923/781250) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2312 : (-172651256735265960489/202796072353917280000)*(P.X 0) + (-172651256735265960489/101398036176958640000)*(P.Y 0) + (-517953770205797881467/202796072353917280000)*(P.X 1) + (-172651256735265960489/50699018088479320000)*(P.Y 1) + (-172651256735265960489/40559214470783456000)*(P.X 2) + (-517953770205797881467/101398036176958640000)*(P.Y 2) + (-172651256735265960489/28970867479131040000)*(P.X 3) + (-172651256735265960489/25349509044239660000)*(P.Y 3) + (-1553861310617393644401/202796072353917280000)*(P.X 4) + (-172651256735265960489/20279607235391728000)*(P.Y 4) + (-1899163824087925565379/202796072353917280000)*(P.X 5) + (-517953770205797881467/50699018088479320000)*(P.Y 5) + (-2244466337558457486357/202796072353917280000)*(P.X 6) + (-172651256735265960489/14485433739565520000)*(P.Y 6) + (-517953770205797881467/40559214470783456000)*(P.X 7) + (13052619/100000000)*((point P domain 15).1) + (49572243/50000000)*((point P domain 15).2) + (7662157/100000000)*(radiusAt P 15) ≤ (-8601657856215540709687909/1267475452211983000000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23909/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12087/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound31 P domain⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((7662157/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((7662157/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((7140429/50000000) : ℚ) : ℝ)+((((7662157/100000000) : ℚ) : ℝ)-(((7140429/50000000) : ℚ) : ℝ))/((((12087/12500) : ℚ) : ℝ)-(((23909/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23909/25000) : ℚ) : ℝ))-(((7662157/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2317 : (-17909353418890103163/28970867479131040000)*(P.X 0) + (-17909353418890103163/14485433739565520000)*(P.Y 0) + (-53728060256670309489/28970867479131040000)*(P.X 1) + (-17909353418890103163/7242716869782760000)*(P.Y 1) + (-17909353418890103163/5794173495826208000)*(P.X 2) + (-53728060256670309489/14485433739565520000)*(P.Y 2) + (-125365473932230722141/28970867479131040000)*(P.X 3) + (-17909353418890103163/3621358434891380000)*(P.Y 3) + (-161184180770010928467/28970867479131040000)*(P.X 4) + (-17909353418890103163/2897086747913104000)*(P.Y 4) + (-197002887607791134793/28970867479131040000)*(P.X 5) + (-53728060256670309489/7242716869782760000)*(P.Y 5) + (-232821594445571341119/28970867479131040000)*(P.X 6) + (-125365473932230722141/14485433739565520000)*(P.Y 6) + (-53728060256670309489/5794173495826208000)*(P.X 7) + (-49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) + (3338799/5000000)*(radiusAt P 15) ≤ (-892261838740788871421743/181067921744569000000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23909/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12087/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound31 P domain⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((3338799/5000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 15).2+(((3338799/5000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((71581949/100000000) : ℚ) : ℝ)+((((3338799/5000000) : ℚ) : ℝ)-(((71581949/100000000) : ℚ) : ℝ))/((((12087/12500) : ℚ) : ℝ)-(((23909/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23909/25000) : ℚ) : ℝ))-(((3338799/5000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2321 : (-24227021065642469451/101398036176958640000)*(P.X 0) + (-24227021065642469451/50699018088479320000)*(P.Y 0) + (-72681063196927408353/101398036176958640000)*(P.X 1) + (-24227021065642469451/25349509044239660000)*(P.Y 1) + (-24227021065642469451/20279607235391728000)*(P.X 2) + (-72681063196927408353/50699018088479320000)*(P.Y 2) + (-24227021065642469451/14485433739565520000)*(P.X 3) + (-24227021065642469451/12674754522119830000)*(P.Y 3) + (-218043189590782225059/101398036176958640000)*(P.X 4) + (-24227021065642469451/10139803617695864000)*(P.Y 4) + (-266497231722067163961/101398036176958640000)*(P.X 5) + (-72681063196927408353/25349509044239660000)*(P.Y 5) + (-314951273853352102863/101398036176958640000)*(P.X 6) + (-24227021065642469451/7242716869782760000)*(P.Y 6) + (-72681063196927408353/20279607235391728000)*(P.X 7) + (-4330127/5000000)*((point P domain 15).1) + (49999999/100000000)*((point P domain 15).2) + (11881067/12500000)*(radiusAt P 15) ≤ (-1207014213715301116600991/633737726105991500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23909/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12087/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound31 P domain⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((11881067/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 15).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 15).2+(((11881067/12500000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((48453027/50000000) : ℚ) : ℝ)+((((11881067/12500000) : ℚ) : ℝ)-(((48453027/50000000) : ℚ) : ℝ))/((((12087/12500) : ℚ) : ℝ)-(((23909/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23909/25000) : ℚ) : ℝ))-(((11881067/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2323 : (-453807161469210033/25349509044239660000)*(P.X 0) + (-453807161469210033/12674754522119830000)*(P.Y 0) + (-1361421484407630099/25349509044239660000)*(P.X 1) + (-453807161469210033/6337377261059915000)*(P.Y 1) + (-453807161469210033/5069901808847932000)*(P.X 2) + (-1361421484407630099/12674754522119830000)*(P.Y 2) + (-453807161469210033/3621358434891380000)*(P.X 3) + (-453807161469210033/3168688630529957500)*(P.Y 3) + (-4084264453222890297/25349509044239660000)*(P.X 4) + (-453807161469210033/2534950904423966000)*(P.Y 4) + (-4991878776161310363/25349509044239660000)*(P.X 5) + (-1361421484407630099/6337377261059915000)*(P.Y 5) + (-5899493099099730429/25349509044239660000)*(P.X 6) + (-453807161469210033/1810679217445690000)*(P.Y 6) + (-1361421484407630099/5069901808847932000)*(P.X 7) + (-48296291/50000000)*((point P domain 15).1) + (1617619/6250000)*((point P domain 15).2) + (99853137/100000000)*(radiusAt P 15) ≤ (-22609075892539424574773/158434431526497875000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23909/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12087/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block048.bound31 P domain⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((99853137/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 15).2+(((99853137/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((99992313/100000000) : ℚ) : ℝ)+((((99853137/100000000) : ℚ) : ℝ)-(((99992313/100000000) : ℚ) : ℝ))/((((12087/12500) : ℚ) : ℝ)-(((23909/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23909/25000) : ℚ) : ℝ))-(((99853137/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block050
