module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (-693/100000), (4983/100000), (1969647/2000000), (98344899/100000000)⟩,
  ⟨(-3/16), (38268343/100000000), (-92387953/100000000), (-693/100000), (4983/100000), (52817/125000), (7952389/100000000)⟩,
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (15537/100000), (17797/100000), (66349279/100000000), (3443309/6250000)⟩,
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (15537/100000), (17797/100000), (22482613/25000000), (82836159/100000000)⟩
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

theorem row1191 : (-99999999/100000000)*((point P domain 12).1) + (99999999/100000000)*((point P domain 13).1) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 12) (point P domain 13)
    ((-99999999/100000000),0) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 12)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1192 : (-49572243/50000000)*((point P domain 12).1) + (-13052619/100000000)*((point P domain 12).2) + (49572243/50000000)*((point P domain 13).1) + (13052619/100000000)*((point P domain 13).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 12) (point P domain 13)
    ((-49572243/50000000),(-13052619/100000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 12)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1246 : (-30438071/50000000)*((point P domain 13).1) + (-39667667/50000000)*((point P domain 13).2) + (30438071/50000000)*((point P domain 14).1) + (39667667/50000000)*((point P domain 14).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 13) (point P domain 14)
    ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 13)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1247 : (-49999999/100000000)*((point P domain 13).1) + (-4330127/5000000)*((point P domain 13).2) + (49999999/100000000)*((point P domain 14).1) + (4330127/5000000)*((point P domain 14).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 13) (point P domain 14)
    ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 13)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1294 : (-30438071/50000000)*((point P domain 14).1) + (-39667667/50000000)*((point P domain 14).2) + (30438071/50000000)*((point P domain 15).1) + (39667667/50000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 14) (point P domain 15)
    ((-30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 14)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1295 : (-49999999/100000000)*((point P domain 14).1) + (-4330127/5000000)*((point P domain 14).2) + (49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 14) (point P domain 15)
    ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 14)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1352 : (-30438071/50000000)*((point P domain 0).1) + (39667667/50000000)*((point P domain 0).2) + (30438071/50000000)*((point P domain 15).1) + (-39667667/50000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 15) (point P domain 0)
    ((30438071/50000000),(-39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 15)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1353 : (-35355339/50000000)*((point P domain 0).1) + (35355339/50000000)*((point P domain 0).2) + (35355339/50000000)*((point P domain 15).1) + (-35355339/50000000)*((point P domain 15).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 15) (point P domain 0)
    ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 15)
  dsimp only [dot,vsub] at h
  linarith only [h]

omit domain in
theorem row1410 (_domain : P.Profile [0] (some 0)) : 14*(P.Y 7) + 9*(P.arc 7) + -1*(radiusAt P 0) ≤ (-380813/1000000) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨2,by decide⟩) (by decide)
  change (((380813/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+((14 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1411 (_domain : P.Profile [0] (some 0)) : 24*(P.Y 7) + 9*(P.arc 7) + -1*(radiusAt P 0) ≤ (260857/1000000) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨3,by decide⟩) (by decide)
  change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 7+((24 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1417 (_domain : P.Profile [0] (some 0)) : 24*(P.Y 7) + 16*(P.arc 7) + -1*(radiusAt P 0) ≤ (1743/3125) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨6,by decide⟩) (by decide)
  change (((-1743/3125) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 7+((24 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

theorem row1432 : (353075462871410247/13162612998065574400)*(P.X 0) + (117691820957136749/4700933213594848000)*(P.Y 0) + (1529993672442777737/65813064990327872000)*(P.X 1) + (353075462871410247/16453266247581968000)*(P.Y 1) + (1294610030528504239/65813064990327872000)*(P.X 2) + (117691820957136749/6581306499032787200)*(P.Y 2) + (1059226388614230741/65813064990327872000)*(P.X 3) + (117691820957136749/8226633123790984000)*(P.Y 3) + (117691820957136749/9401866427189696000)*(P.X 4) + (353075462871410247/32906532495163936000)*(P.Y 4) + (117691820957136749/13162612998065574400)*(P.X 5) + (117691820957136749/16453266247581968000)*(P.Y 5) + (353075462871410247/65813064990327872000)*(P.X 6) + (117691820957136749/32906532495163936000)*(P.Y 6) + (117691820957136749/65813064990327872000)*(P.X 7) + (-49572243/50000000)*((point P domain 0).1) + (-13052619/100000000)*((point P domain 0).2) + (98344899/100000000)*(radiusAt P 0) ≤ (1232619347416588336213/102832914047387300000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((-693/100000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((4983/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound1 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((98344899/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 0).2+(((98344899/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((1969647/2000000) : ℚ) : ℝ)+((((98344899/100000000) : ℚ) : ℝ)-(((1969647/2000000) : ℚ) : ℝ))/((((4983/100000) : ℚ) : ℝ)-(((-693/100000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((-693/100000) : ℚ) : ℝ))-(((98344899/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1443 : (12587255459218099281/1880373285437939200)*(P.X 0) + (29370262738175564989/4700933213594848000)*(P.Y 0) + (54544773656611763551/9401866427189696000)*(P.X 1) + (12587255459218099281/2350466606797424000)*(P.Y 1) + (46153270017133030697/9401866427189696000)*(P.X 2) + (4195751819739366427/940186642718969600)*(P.Y 2) + (37761766377654297843/9401866427189696000)*(P.X 3) + (4195751819739366427/1175233303398712000)*(P.Y 3) + (29370262738175564989/9401866427189696000)*(P.X 4) + (12587255459218099281/4700933213594848000)*(P.Y 4) + (4195751819739366427/1880373285437939200)*(P.X 5) + (4195751819739366427/2350466606797424000)*(P.Y 5) + (12587255459218099281/9401866427189696000)*(P.X 6) + (4195751819739366427/4700933213594848000)*(P.Y 6) + (4195751819739366427/9401866427189696000)*(P.X 7) + (-38268343/100000000)*((point P domain 0).1) + (92387953/100000000)*((point P domain 0).2) + (7952389/100000000)*(radiusAt P 0) ≤ (43942113509063598184819/14690416292483900000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((-693/100000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((4983/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound1 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((7952389/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 0).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 0).2+(((7952389/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((52817/125000) : ℚ) : ℝ)+((((7952389/100000000) : ℚ) : ℝ)-(((52817/125000) : ℚ) : ℝ))/((((4983/100000) : ℚ) : ℝ)-(((-693/100000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((-693/100000) : ℚ) : ℝ))-(((7952389/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1578 (_domain : P.Profile [0] (some 0)) : 16*(P.arc 1) + -1*(radiusAt P 3) ≤ (-1517933/1000000) := by
  have z := witness_plane P 1 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1579 (_domain : P.Profile [0] (some 0)) : 24*(P.arc 1) + -1*(radiusAt P 3) ≤ (-491607/500000) := by
  have z := witness_plane P 1 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨8,by decide⟩)
  change (((-8393/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+1≤radiusAt P 3 at z
  push_cast at z
  linarith only [z]

theorem row1582 : (-58725130021228031463/86475306324500576000)*(P.X 0) + (-58725130021228031463/43237653162250288000)*(P.Y 0) + (-176175390063684094389/86475306324500576000)*(P.X 1) + (176175390063684094389/21618826581125144000)*(P.Y 1) + (645976430233508346093/86475306324500576000)*(P.X 2) + (58725130021228031463/8647530632450057600)*(P.Y 2) + (528526170191052283167/86475306324500576000)*(P.X 3) + (58725130021228031463/10809413290562572000)*(P.Y 3) + (58725130021228031463/12353615189214368000)*(P.X 4) + (176175390063684094389/43237653162250288000)*(P.Y 4) + (58725130021228031463/17295061264900115200)*(P.X 5) + (58725130021228031463/21618826581125144000)*(P.Y 5) + (176175390063684094389/86475306324500576000)*(P.X 6) + (58725130021228031463/43237653162250288000)*(P.Y 6) + (58725130021228031463/86475306324500576000)*(P.X 7) + (-49572243/50000000)*((point P domain 3).1) + (-13052619/100000000)*((point P domain 3).2) + (3443309/6250000)*(radiusAt P 3) ≤ (121972107407705810563019/38605047466294900000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound7 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((3443309/6250000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 3).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((3443309/6250000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((66349279/100000000) : ℚ) : ℝ)+((((3443309/6250000) : ℚ) : ℝ)-(((66349279/100000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((3443309/6250000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1585 : (-185057249466050839377/432376531622502880000)*(P.X 0) + (-185057249466050839377/216188265811251440000)*(P.Y 0) + (-555171748398152518131/432376531622502880000)*(P.X 1) + (555171748398152518131/108094132905625720000)*(P.Y 1) + (2035629744126559233147/432376531622502880000)*(P.X 2) + (185057249466050839377/43237653162250288000)*(P.Y 2) + (1665515245194457554393/432376531622502880000)*(P.X 3) + (185057249466050839377/54047066452812860000)*(P.Y 3) + (185057249466050839377/61768075946071840000)*(P.X 4) + (555171748398152518131/216188265811251440000)*(P.Y 4) + (185057249466050839377/86475306324500576000)*(P.X 5) + (185057249466050839377/108094132905625720000)*(P.Y 5) + (555171748398152518131/432376531622502880000)*(P.X 6) + (185057249466050839377/216188265811251440000)*(P.Y 6) + (185057249466050839377/432376531622502880000)*(P.X 7) + (-4330127/5000000)*((point P domain 3).1) + (-49999999/100000000)*((point P domain 3).2) + (82836159/100000000)*(radiusAt P 3) ≤ (384363968909063539457869/193025237331474500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound7 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((82836159/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 3).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((82836159/100000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((22482613/25000000) : ℚ) : ℝ)+((((82836159/100000000) : ℚ) : ℝ)-(((22482613/25000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((82836159/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block011
