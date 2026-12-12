module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (2013/10000), (951/4000), (98471061/100000000), (99854609/100000000)⟩,
  ⟨(7/24), (-1617619/6250000), (48296291/50000000), (27251/100000), (30171/100000), (12409561/12500000), (99800959/100000000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (27251/100000), (30171/100000), (71451663/100000000), (83016411/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (27251/100000), (30171/100000), (61708531/100000000), (75029109/100000000)⟩,
  ⟨(25/48), (-49572243/50000000), (-13052619/100000000), (27251/100000), (30171/100000), (1053461/100000000), (19278913/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (20591/50000), (43769/100000), (19990727/20000000), (99128833/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (20591/50000), (43769/100000), (19740219/20000000), (12499991/12500000)⟩,
  ⟨(1/3), (-49999999/100000000), (4330127/5000000), (54337/100000), (1788/3125), (24846673/100000000), (3507323/50000000)⟩,
  ⟨(13/24), (-48296291/50000000), (-1617619/6250000), (54337/100000), (1788/3125), (99994273/100000000), (9817017/10000000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (54337/100000), (1788/3125), (99278499/100000000), (49907929/50000000)⟩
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

theorem row1651 : (9773419901552103929/348675322514164380000)*(P.X 0) + (9773419901552103929/174337661257082190000)*(P.Y 0) + (9773419901552103929/116225107504721460000)*(P.X 1) + (9773419901552103929/87168830628541095000)*(P.Y 1) + (-107507618917073143219/348675322514164380000)*(P.X 2) + (-9773419901552103929/34867532251416438000)*(P.Y 2) + (-9773419901552103929/38741702501573820000)*(P.X 3) + (-9773419901552103929/43584415314270547500)*(P.Y 3) + (-9773419901552103929/49810760359166340000)*(P.X 4) + (-9773419901552103929/58112553752360730000)*(P.Y 4) + (-9773419901552103929/69735064502832876000)*(P.X 5) + (-9773419901552103929/87168830628541095000)*(P.Y 5) + (-9773419901552103929/116225107504721460000)*(P.X 6) + (-9773419901552103929/174337661257082190000)*(P.Y 6) + (-9773419901552103929/348675322514164380000)*(P.X 7) + (-13052619/100000000)*((point P domain 4).1) + (-49572243/50000000)*((point P domain 4).2) + (98471061/100000000)*(radiusAt P 4) ≤ (-17425961194424399416823/145281384380901825000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((2013/10000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((951/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound9 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((98471061/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 4).1-(((49572243/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((98471061/100000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((98471061/100000000) : ℚ) : ℝ)+((((99854609/100000000) : ℚ) : ℝ)-(((98471061/100000000) : ℚ) : ℝ))/((((951/4000) : ℚ) : ℝ)-(((2013/10000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((2013/10000) : ℚ) : ℝ))-(((98471061/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1663 (_domain : P.Profile [0] none) : 4*(P.arc 2) + -1*(radiusAt P 5) ≤ (-2122089/1000000) := by
  have z := witness_plane P 2 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨0,by decide⟩)
  change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1664 (_domain : P.Profile [0] none) : 9*(P.arc 2) + -1*(radiusAt P 5) ≤ (-1920939/1000000) := by
  have z := witness_plane P 2 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at z
  push_cast at z
  linarith only [z]

theorem row1679 : (13681019473640171019/558645784220224960000)*(P.X 0) + (13681019473640171019/279322892110112480000)*(P.Y 0) + (41043058420920513057/558645784220224960000)*(P.X 1) + (13681019473640171019/139661446055056240000)*(P.Y 1) + (13681019473640171019/111729156844044992000)*(P.X 2) + (-13681019473640171019/55864578422022496000)*(P.Y 2) + (-123129175262761539171/558645784220224960000)*(P.X 3) + (-13681019473640171019/69830723027528120000)*(P.Y 3) + (-13681019473640171019/79806540602889280000)*(P.X 4) + (-41043058420920513057/279322892110112480000)*(P.Y 4) + (-13681019473640171019/111729156844044992000)*(P.X 5) + (-13681019473640171019/139661446055056240000)*(P.Y 5) + (-41043058420920513057/558645784220224960000)*(P.X 6) + (-13681019473640171019/279322892110112480000)*(P.Y 6) + (-13681019473640171019/558645784220224960000)*(P.X 7) + (1617619/6250000)*((point P domain 5).1) + (-48296291/50000000)*((point P domain 5).2) + (12409561/12500000)*(radiusAt P 5) ≤ (-33559401107393284453367/436442018922050750000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27251/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((30171/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound11 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((12409561/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 5).1-(((48296291/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((12409561/12500000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((12409561/12500000) : ℚ) : ℝ)+((((99800959/100000000) : ℚ) : ℝ)-(((12409561/12500000) : ℚ) : ℝ))/((((30171/100000) : ℚ) : ℝ)-(((27251/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27251/100000) : ℚ) : ℝ))-(((12409561/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1684 : (75417679240482896343/139661446055056240000)*(P.X 0) + (75417679240482896343/69830723027528120000)*(P.Y 0) + (226253037721448689029/139661446055056240000)*(P.X 1) + (75417679240482896343/34915361513764060000)*(P.Y 1) + (75417679240482896343/27932289211011248000)*(P.X 2) + (-75417679240482896343/13966144605505624000)*(P.Y 2) + (-678759113164346067087/139661446055056240000)*(P.X 3) + (-75417679240482896343/17457680756882030000)*(P.Y 3) + (-75417679240482896343/19951635150722320000)*(P.X 4) + (-226253037721448689029/69830723027528120000)*(P.Y 4) + (-75417679240482896343/27932289211011248000)*(P.X 5) + (-75417679240482896343/34915361513764060000)*(P.Y 5) + (-226253037721448689029/139661446055056240000)*(P.X 6) + (-75417679240482896343/69830723027528120000)*(P.Y 6) + (-75417679240482896343/139661446055056240000)*(P.X 7) + (39667667/50000000)*((point P domain 5).1) + (-30438071/50000000)*((point P domain 5).2) + (71451663/100000000)*(radiusAt P 5) ≤ (-184999532261543030965319/109110504730512687500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27251/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((30171/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound11 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((71451663/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((30438071/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((71451663/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((71451663/100000000) : ℚ) : ℝ)+((((83016411/100000000) : ℚ) : ℝ)-(((71451663/100000000) : ℚ) : ℝ))/((((30171/100000) : ℚ) : ℝ)-(((27251/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27251/100000) : ℚ) : ℝ))-(((71451663/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1685 : (173736095054009508621/279322892110112480000)*(P.X 0) + (173736095054009508621/139661446055056240000)*(P.Y 0) + (521208285162028525863/279322892110112480000)*(P.X 1) + (173736095054009508621/69830723027528120000)*(P.Y 1) + (173736095054009508621/55864578422022496000)*(P.X 2) + (-173736095054009508621/27932289211011248000)*(P.Y 2) + (-1563624855486085577589/279322892110112480000)*(P.X 3) + (-173736095054009508621/34915361513764060000)*(P.Y 3) + (-173736095054009508621/39903270301444640000)*(P.X 4) + (-521208285162028525863/139661446055056240000)*(P.Y 4) + (-173736095054009508621/55864578422022496000)*(P.X 5) + (-173736095054009508621/69830723027528120000)*(P.Y 5) + (-521208285162028525863/279322892110112480000)*(P.X 6) + (-173736095054009508621/139661446055056240000)*(P.Y 6) + (-173736095054009508621/279322892110112480000)*(P.X 7) + (4330127/5000000)*((point P domain 5).1) + (-49999999/100000000)*((point P domain 5).2) + (61708531/100000000)*(radiusAt P 5) ≤ (-426174571336762297119193/218221009461025375000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27251/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((30171/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound11 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((61708531/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 5).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((61708531/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((61708531/100000000) : ℚ) : ℝ)+((((75029109/100000000) : ℚ) : ℝ)-(((61708531/100000000) : ℚ) : ℝ))/((((30171/100000) : ℚ) : ℝ)-(((27251/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27251/100000) : ℚ) : ℝ))-(((61708531/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1690 : (16979201337285855801/19951635150722320000)*(P.X 0) + (16979201337285855801/9975817575361160000)*(P.Y 0) + (50937604011857567403/19951635150722320000)*(P.X 1) + (16979201337285855801/4987908787680580000)*(P.Y 1) + (16979201337285855801/3990327030144464000)*(P.X 2) + (-16979201337285855801/1995163515072232000)*(P.Y 2) + (-152812812035572702209/19951635150722320000)*(P.X 3) + (-16979201337285855801/2493954393840290000)*(P.Y 3) + (-118854409361000990607/19951635150722320000)*(P.X 4) + (-50937604011857567403/9975817575361160000)*(P.Y 4) + (-16979201337285855801/3990327030144464000)*(P.X 5) + (-16979201337285855801/4987908787680580000)*(P.Y 5) + (-50937604011857567403/19951635150722320000)*(P.X 6) + (-16979201337285855801/9975817575361160000)*(P.Y 6) + (-16979201337285855801/19951635150722320000)*(P.X 7) + (49572243/50000000)*((point P domain 5).1) + (13052619/100000000)*((point P domain 5).2) + (1053461/100000000)*(radiusAt P 5) ≤ (-41649975892453416599273/15587214961501812500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((27251/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((30171/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound11 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((1053461/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((1053461/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((1053461/100000000) : ℚ) : ℝ)+((((19278913/100000000) : ℚ) : ℝ)-(((1053461/100000000) : ℚ) : ℝ))/((((30171/100000) : ℚ) : ℝ)-(((27251/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((27251/100000) : ℚ) : ℝ))-(((1053461/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1788 (_domain : P.Profile [0] none) : 9*(P.arc 3) + -1*(radiusAt P 7) ≤ (-1920939/1000000) := by
  have z := witness_plane P 3 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1789 (_domain : P.Profile [0] none) : 16*(P.arc 3) + -1*(radiusAt P 7) ≤ (-1517933/1000000) := by
  have z := witness_plane P 3 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at z
  push_cast at z
  linarith only [z]

theorem row1802 : (-10757632189289169789/247468603386596228000)*(P.X 0) + (-10757632189289169789/123734301693298114000)*(P.Y 0) + (-32272896567867509367/247468603386596228000)*(P.X 1) + (-10757632189289169789/61867150846649057000)*(P.Y 1) + (-10757632189289169789/49493720677319245600)*(P.X 2) + (-32272896567867509367/123734301693298114000)*(P.Y 2) + (-10757632189289169789/35352657626656604000)*(P.X 3) + (10757632189289169789/30933575423324528500)*(P.Y 3) + (10757632189289169789/35352657626656604000)*(P.X 4) + (32272896567867509367/123734301693298114000)*(P.Y 4) + (10757632189289169789/49493720677319245600)*(P.X 5) + (10757632189289169789/61867150846649057000)*(P.Y 5) + (32272896567867509367/247468603386596228000)*(P.X 6) + (10757632189289169789/123734301693298114000)*(P.Y 6) + (10757632189289169789/247468603386596228000)*(P.X 7) + (4330127/5000000)*((point P domain 7).1) + (-49999999/100000000)*((point P domain 7).2) + (99128833/100000000)*(radiusAt P 7) ≤ (3341370051713893455709/154667877116622642500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((20591/50000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((43769/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound15 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((99128833/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((99128833/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((19990727/20000000) : ℚ) : ℝ)+((((99128833/100000000) : ℚ) : ℝ)-(((19990727/20000000) : ℚ) : ℝ))/((((43769/100000) : ℚ) : ℝ)-(((20591/50000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((20591/50000) : ℚ) : ℝ))-(((99128833/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1803 : (33880537848625537437/494937206773192456000)*(P.X 0) + (33880537848625537437/247468603386596228000)*(P.Y 0) + (101641613545876612311/494937206773192456000)*(P.X 1) + (33880537848625537437/123734301693298114000)*(P.Y 1) + (33880537848625537437/98987441354638491200)*(P.X 2) + (101641613545876612311/247468603386596228000)*(P.Y 2) + (33880537848625537437/70705315253313208000)*(P.X 3) + (-33880537848625537437/61867150846649057000)*(P.Y 3) + (-33880537848625537437/70705315253313208000)*(P.X 4) + (-101641613545876612311/247468603386596228000)*(P.Y 4) + (-33880537848625537437/98987441354638491200)*(P.X 5) + (-33880537848625537437/123734301693298114000)*(P.Y 5) + (-101641613545876612311/494937206773192456000)*(P.X 6) + (-33880537848625537437/247468603386596228000)*(P.Y 6) + (-33880537848625537437/494937206773192456000)*(P.X 7) + (92387953/100000000)*((point P domain 7).1) + (-38268343/100000000)*((point P domain 7).2) + (19740219/20000000)*(radiusAt P 7) ≤ (-192880912097811638243929/3093357542332452850000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((20591/50000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((43769/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block027.bound15 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((19740219/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((19740219/20000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((19740219/20000000) : ℚ) : ℝ)+((((12499991/12500000) : ℚ) : ℝ)-(((19740219/20000000) : ℚ) : ℝ))/((((43769/100000) : ℚ) : ℝ)-(((20591/50000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((20591/50000) : ℚ) : ℝ))-(((19740219/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1910 (_domain : P.Profile [0] none) : 9*(P.arc 4) + -1*(radiusAt P 9) ≤ (-1920939/1000000) := by
  have z := witness_plane P 4 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1911 (_domain : P.Profile [0] none) : 16*(P.arc 4) + -1*(radiusAt P 9) ≤ (-1517933/1000000) := by
  have z := witness_plane P 4 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1912 (_domain : P.Profile [0] none) : 24*(P.arc 4) + -1*(radiusAt P 9) ≤ (-491607/500000) := by
  have z := witness_plane P 4 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨8,by decide⟩)
  change (((-8393/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 4+1≤radiusAt P 9 at z
  push_cast at z
  linarith only [z]

theorem row1914 : (-465155001213560555103/550801785195214952000)*(P.X 0) + (-465155001213560555103/275400892597607476000)*(P.Y 0) + (-1395465003640681665309/550801785195214952000)*(P.X 1) + (-465155001213560555103/137700446298803738000)*(P.Y 1) + (-465155001213560555103/110160357039042990400)*(P.X 2) + (-1395465003640681665309/275400892597607476000)*(P.Y 2) + (-465155001213560555103/78685969313602136000)*(P.X 3) + (-465155001213560555103/68850223149401869000)*(P.Y 3) + (-4186395010922044995927/550801785195214952000)*(P.X 4) + (1395465003640681665309/275400892597607476000)*(P.Y 4) + (465155001213560555103/110160357039042990400)*(P.X 5) + (465155001213560555103/137700446298803738000)*(P.Y 5) + (1395465003640681665309/550801785195214952000)*(P.X 6) + (465155001213560555103/275400892597607476000)*(P.Y 6) + (465155001213560555103/550801785195214952000)*(P.X 7) + (49999999/100000000)*((point P domain 9).1) + (-4330127/5000000)*((point P domain 9).2) + (3507323/50000000)*(radiusAt P 9) ≤ (-4810166765945859309890219/3442511157470093450000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54337/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((1788/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound19 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((3507323/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 9).2+(((3507323/50000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((24846673/100000000) : ℚ) : ℝ)+((((3507323/50000000) : ℚ) : ℝ)-(((24846673/100000000) : ℚ) : ℝ))/((((1788/3125) : ℚ) : ℝ)-(((54337/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54337/100000) : ℚ) : ℝ))-(((3507323/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1924 : (-47582399531957833467/550801785195214952000)*(P.X 0) + (-47582399531957833467/275400892597607476000)*(P.Y 0) + (-142747198595873500401/550801785195214952000)*(P.X 1) + (-47582399531957833467/137700446298803738000)*(P.Y 1) + (-47582399531957833467/110160357039042990400)*(P.X 2) + (-142747198595873500401/275400892597607476000)*(P.Y 2) + (-47582399531957833467/78685969313602136000)*(P.X 3) + (-47582399531957833467/68850223149401869000)*(P.Y 3) + (-428241595787620501203/550801785195214952000)*(P.X 4) + (142747198595873500401/275400892597607476000)*(P.Y 4) + (47582399531957833467/110160357039042990400)*(P.X 5) + (47582399531957833467/137700446298803738000)*(P.Y 5) + (142747198595873500401/550801785195214952000)*(P.X 6) + (47582399531957833467/275400892597607476000)*(P.Y 6) + (47582399531957833467/550801785195214952000)*(P.X 7) + (48296291/50000000)*((point P domain 9).1) + (1617619/6250000)*((point P domain 9).2) + (9817017/10000000)*(radiusAt P 9) ≤ (-492048491956405565452343/3442511157470093450000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54337/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((1788/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound19 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((9817017/10000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 9).2+(((9817017/10000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99994273/100000000) : ℚ) : ℝ)+((((9817017/10000000) : ℚ) : ℝ)-(((99994273/100000000) : ℚ) : ℝ))/((((1788/3125) : ℚ) : ℝ)-(((54337/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54337/100000) : ℚ) : ℝ))-(((9817017/10000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1925 : (14017207707072094851/550801785195214952000)*(P.X 0) + (14017207707072094851/275400892597607476000)*(P.Y 0) + (42051623121216284553/550801785195214952000)*(P.X 1) + (14017207707072094851/137700446298803738000)*(P.Y 1) + (14017207707072094851/110160357039042990400)*(P.X 2) + (42051623121216284553/275400892597607476000)*(P.Y 2) + (14017207707072094851/78685969313602136000)*(P.X 3) + (14017207707072094851/68850223149401869000)*(P.Y 3) + (126154869363648853659/550801785195214952000)*(P.X 4) + (-42051623121216284553/275400892597607476000)*(P.Y 4) + (-14017207707072094851/110160357039042990400)*(P.X 5) + (-14017207707072094851/137700446298803738000)*(P.Y 5) + (-42051623121216284553/550801785195214952000)*(P.X 6) + (-14017207707072094851/275400892597607476000)*(P.Y 6) + (-14017207707072094851/550801785195214952000)*(P.X 7) + (92387953/100000000)*((point P domain 9).1) + (38268343/100000000)*((point P domain 9).2) + (99278499/100000000)*(radiusAt P 9) ≤ (7471250393838740157719/245893654105006675000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((54337/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((1788/3125) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block028.bound19 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99278499/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((99278499/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99278499/100000000) : ℚ) : ℝ)+((((49907929/50000000) : ℚ) : ℝ)-(((99278499/100000000) : ℚ) : ℝ))/((((1788/3125) : ℚ) : ℝ)-(((54337/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((54337/100000) : ℚ) : ℝ))-(((99278499/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block033
