module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/6), (49999999/100000000), (4330127/5000000), (15537/100000), (17797/100000), (24937051/25000000), (99747907/100000000)⟩,
  ⟨(-1/16), (92387953/100000000), (-38268343/100000000), (15537/100000), (17797/100000), (20051027/100000000), (2992149/50000000)⟩,
  ⟨(-1/48), (49572243/50000000), (-13052619/100000000), (15537/100000), (17797/100000), (44724089/100000000), (31615907/100000000)⟩,
  ⟨(11/48), (13052619/100000000), (49572243/50000000), (2121/10000), (24269/100000), (24856401/25000000), (3985569/4000000)⟩,
  ⟨(5/16), (-38268343/100000000), (92387953/100000000), (28161/100000), (1937/6250), (19624481/20000000), (99986861/100000000)⟩,
  ⟨(23/48), (-49572243/50000000), (13052619/100000000), (28161/100000), (1937/6250), (16179027/50000000), (48589611/100000000)⟩,
  ⟨(25/48), (-49572243/50000000), (-13052619/100000000), (28161/100000), (1937/6250), (3383003/50000000), (24312747/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (41551/100000), (44387/100000), (99997359/100000000), (98542809/100000000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (41551/100000), (44387/100000), (3095219/3125000), (19983983/20000000)⟩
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

theorem row1589 : (-7747354541378133/432376531622502880000)*(P.X 0) + (-7747354541378133/216188265811251440000)*(P.Y 0) + (-23242063624134399/432376531622502880000)*(P.X 1) + (23242063624134399/108094132905625720000)*(P.Y 1) + (85220899955159463/432376531622502880000)*(P.X 2) + (7747354541378133/43237653162250288000)*(P.Y 2) + (69726190872403197/432376531622502880000)*(P.X 3) + (7747354541378133/54047066452812860000)*(P.Y 3) + (7747354541378133/61768075946071840000)*(P.X 4) + (23242063624134399/216188265811251440000)*(P.Y 4) + (7747354541378133/86475306324500576000)*(P.X 5) + (7747354541378133/108094132905625720000)*(P.Y 5) + (23242063624134399/432376531622502880000)*(P.X 6) + (7747354541378133/216188265811251440000)*(P.Y 6) + (7747354541378133/432376531622502880000)*(P.X 7) + (-49999999/100000000)*((point P domain 3).1) + (-4330127/5000000)*((point P domain 3).2) + (99747907/100000000)*(radiusAt P 3) ≤ (16153023458388454081/193025237331474500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound7 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((99747907/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 3).2+(((99747907/100000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((24937051/25000000) : ℚ) : ℝ)+((((99747907/100000000) : ℚ) : ℝ)-(((24937051/25000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((99747907/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1601 : (-366935814143048765781/432376531622502880000)*(P.X 0) + (-366935814143048765781/216188265811251440000)*(P.Y 0) + (-1100807442429146297343/432376531622502880000)*(P.X 1) + (1100807442429146297343/108094132905625720000)*(P.Y 1) + (4036293955573536423591/432376531622502880000)*(P.X 2) + (366935814143048765781/43237653162250288000)*(P.Y 2) + (3302422327287438892029/432376531622502880000)*(P.X 3) + (366935814143048765781/54047066452812860000)*(P.Y 3) + (366935814143048765781/61768075946071840000)*(P.X 4) + (1100807442429146297343/216188265811251440000)*(P.Y 4) + (366935814143048765781/86475306324500576000)*(P.X 5) + (366935814143048765781/108094132905625720000)*(P.Y 5) + (1100807442429146297343/432376531622502880000)*(P.X 6) + (366935814143048765781/216188265811251440000)*(P.Y 6) + (366935814143048765781/432376531622502880000)*(P.X 7) + (-92387953/100000000)*((point P domain 3).1) + (38268343/100000000)*((point P domain 3).2) + (2992149/50000000)*(radiusAt P 3) ≤ (762125747743188232598977/193025237331474500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound7 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((2992149/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((2992149/50000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((20051027/100000000) : ℚ) : ℝ)+((((2992149/50000000) : ℚ) : ℝ)-(((20051027/100000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((2992149/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1603 : (-170965881055405889199/216188265811251440000)*(P.X 0) + (-170965881055405889199/108094132905625720000)*(P.Y 0) + (-512897643166217667597/216188265811251440000)*(P.X 1) + (512897643166217667597/54047066452812860000)*(P.Y 1) + (1880624691609464781189/216188265811251440000)*(P.X 2) + (170965881055405889199/21618826581125144000)*(P.Y 2) + (1538692929498653002791/216188265811251440000)*(P.X 3) + (170965881055405889199/27023533226406430000)*(P.Y 3) + (170965881055405889199/30884037973035920000)*(P.X 4) + (512897643166217667597/108094132905625720000)*(P.Y 4) + (170965881055405889199/43237653162250288000)*(P.X 5) + (170965881055405889199/54047066452812860000)*(P.Y 5) + (512897643166217667597/216188265811251440000)*(P.X 6) + (170965881055405889199/108094132905625720000)*(P.Y 6) + (170965881055405889199/216188265811251440000)*(P.X 7) + (-49572243/50000000)*((point P domain 3).1) + (13052619/100000000)*((point P domain 3).2) + (31615907/100000000)*(radiusAt P 3) ≤ (355096165836116004902243/96512618665737250000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((15537/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((17797/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block005.bound7 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((31615907/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 3).1-(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((31615907/100000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((44724089/100000000) : ℚ) : ℝ)+((((31615907/100000000) : ℚ) : ℝ)-(((44724089/100000000) : ℚ) : ℝ))/((((17797/100000) : ℚ) : ℝ)-(((15537/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((15537/100000) : ℚ) : ℝ))-(((31615907/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1627 (_domain : P.Profile [0] (some 0)) : 40*(P.X 2) + 16*(P.arc 2) + -1*(radiusAt P 4) ≤ (815121/500000) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨7,by decide⟩) (by decide)
  change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1633 (_domain : P.Profile [0] (some 0)) : 40*(P.X 2) + 24*(P.arc 2) + -1*(radiusAt P 4) ≤ (1010033/500000) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨13,by decide⟩) (by decide)
  change (((-1010033/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1667 (_domain : P.Profile [0] (some 0)) : 14*(P.Y 1) + 24*(P.arc 1) + -1*(radiusAt P 4) ≤ (28419/62500) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨11,by decide⟩) (by decide)
  change (((-28419/62500) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+((14 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1668 (_domain : P.Profile [0] (some 0)) : 24*(P.Y 1) + 24*(P.arc 1) + -1*(radiusAt P 4) ≤ (1008603/1000000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨12,by decide⟩) (by decide)
  change (((-1008603/1000000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+((24 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

theorem row1687 : (6036097722057961107/1170477708171005584000)*(P.X 0) + (6036097722057961107/585238854085502792000)*(P.Y 0) + (18108293166173883321/1170477708171005584000)*(P.X 1) + (6036097722057961107/292619427042751396000)*(P.Y 1) + (-66397074942637572177/1170477708171005584000)*(P.X 2) + (-6036097722057961107/117047770817100558400)*(P.Y 2) + (-54324879498521649963/1170477708171005584000)*(P.X 3) + (-6036097722057961107/146309713521375698000)*(P.Y 3) + (-6036097722057961107/167211101167286512000)*(P.X 4) + (-18108293166173883321/585238854085502792000)*(P.Y 4) + (-6036097722057961107/234095541634201116800)*(P.X 5) + (-6036097722057961107/292619427042751396000)*(P.Y 5) + (-18108293166173883321/1170477708171005584000)*(P.X 6) + (-6036097722057961107/585238854085502792000)*(P.Y 6) + (-6036097722057961107/1170477708171005584000)*(P.X 7) + (-13052619/100000000)*((point P domain 4).1) + (-49572243/50000000)*((point P domain 4).2) + (24856401/25000000)*(radiusAt P 4) ≤ (-154914107081201229799987/7315485676068784900000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((2121/10000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((24269/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound9 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((24856401/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((13052619/100000000) : ℚ) : ℝ)*(point P domain 4).1-(((49572243/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((24856401/25000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((24856401/25000000) : ℚ) : ℝ)+((((3985569/4000000) : ℚ) : ℝ)-(((24856401/25000000) : ℚ) : ℝ))/((((24269/100000) : ℚ) : ℝ)-(((2121/10000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((2121/10000) : ℚ) : ℝ))-(((24856401/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1700 (_domain : P.Profile [0] (some 0)) : 4*(P.arc 2) + -1*(radiusAt P 5) ≤ (-2122089/1000000) := by
  have z := witness_plane P 2 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨0,by decide⟩)
  change (((1122089/1000000) : ℚ) : ℝ)+((4 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1701 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 2) + -1*(radiusAt P 5) ≤ (-1920939/1000000) := by
  have z := witness_plane P 2 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+1≤radiusAt P 5 at z
  push_cast at z
  linarith only [z]

theorem row1717 : (6079377802525129773/67702320853058941000)*(P.X 0) + (6079377802525129773/33851160426529470500)*(P.Y 0) + (18238133407575389319/67702320853058941000)*(P.X 1) + (6079377802525129773/16925580213264735250)*(P.Y 1) + (6079377802525129773/13540464170611788200)*(P.X 2) + (-6079377802525129773/6770232085305894100)*(P.Y 2) + (-54714400222726167957/67702320853058941000)*(P.X 3) + (-6079377802525129773/8462790106632367625)*(P.Y 3) + (-6079377802525129773/9671760121865563000)*(P.X 4) + (-18238133407575389319/33851160426529470500)*(P.Y 4) + (-6079377802525129773/13540464170611788200)*(P.X 5) + (-6079377802525129773/16925580213264735250)*(P.Y 5) + (-18238133407575389319/67702320853058941000)*(P.X 6) + (-6079377802525129773/33851160426529470500)*(P.Y 6) + (-6079377802525129773/67702320853058941000)*(P.X 7) + (38268343/100000000)*((point P domain 5).1) + (-92387953/100000000)*((point P domain 5).2) + (19624481/20000000)*(radiusAt P 5) ≤ (-2844233519795339311351/10578487633290459531250) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((28161/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((1937/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound11 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((19624481/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 5).1-(((92387953/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((19624481/20000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((19624481/20000000) : ℚ) : ℝ)+((((99986861/100000000) : ℚ) : ℝ)-(((19624481/20000000) : ℚ) : ℝ))/((((1937/6250) : ℚ) : ℝ)-(((28161/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28161/100000) : ℚ) : ℝ))-(((19624481/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1725 : (423406150968309846273/541618566824471528000)*(P.X 0) + (423406150968309846273/270809283412235764000)*(P.Y 0) + (1270218452904929538819/541618566824471528000)*(P.X 1) + (423406150968309846273/135404641706117882000)*(P.Y 1) + (423406150968309846273/108323713364894305600)*(P.X 2) + (-423406150968309846273/54161856682447152800)*(P.Y 2) + (-3810655358714788616457/541618566824471528000)*(P.X 3) + (-423406150968309846273/67702320853058941000)*(P.Y 3) + (-423406150968309846273/77374080974924504000)*(P.X 4) + (-1270218452904929538819/270809283412235764000)*(P.Y 4) + (-423406150968309846273/108323713364894305600)*(P.X 5) + (-423406150968309846273/135404641706117882000)*(P.Y 5) + (-1270218452904929538819/541618566824471528000)*(P.X 6) + (-423406150968309846273/270809283412235764000)*(P.Y 6) + (-423406150968309846273/541618566824471528000)*(P.X 7) + (49572243/50000000)*((point P domain 5).1) + (-13052619/100000000)*((point P domain 5).2) + (16179027/50000000)*(radiusAt P 5) ≤ (-3961810812991908407104933/1692558021326473525000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((28161/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((1937/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound11 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((16179027/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((16179027/50000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((16179027/50000000) : ℚ) : ℝ)+((((48589611/100000000) : ℚ) : ℝ)-(((16179027/50000000) : ℚ) : ℝ))/((((1937/6250) : ℚ) : ℝ)-(((28161/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28161/100000) : ℚ) : ℝ))-(((16179027/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1727 : (457713210682612400049/541618566824471528000)*(P.X 0) + (457713210682612400049/270809283412235764000)*(P.Y 0) + (1373139632047837200147/541618566824471528000)*(P.X 1) + (457713210682612400049/135404641706117882000)*(P.Y 1) + (457713210682612400049/108323713364894305600)*(P.X 2) + (-457713210682612400049/54161856682447152800)*(P.Y 2) + (-4119418896143511600441/541618566824471528000)*(P.X 3) + (-457713210682612400049/67702320853058941000)*(P.Y 3) + (-457713210682612400049/77374080974924504000)*(P.X 4) + (-1373139632047837200147/270809283412235764000)*(P.Y 4) + (-457713210682612400049/108323713364894305600)*(P.X 5) + (-457713210682612400049/135404641706117882000)*(P.Y 5) + (-1373139632047837200147/541618566824471528000)*(P.X 6) + (-457713210682612400049/270809283412235764000)*(P.Y 6) + (-457713210682612400049/541618566824471528000)*(P.X 7) + (49572243/50000000)*((point P domain 5).1) + (13052619/100000000)*((point P domain 5).2) + (3383003/50000000)*(radiusAt P 5) ≤ (-856564394147727480557393/338511604265294705000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((28161/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((1937/6250) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block006.bound11 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((3383003/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((3383003/50000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((3383003/50000000) : ℚ) : ℝ)+((((24312747/100000000) : ℚ) : ℝ)-(((3383003/50000000) : ℚ) : ℝ))/((((1937/6250) : ℚ) : ℝ)-(((28161/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28161/100000) : ℚ) : ℝ))-(((3383003/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1824 (_domain : P.Profile [0] (some 0)) : 9*(P.arc 3) + -1*(radiusAt P 7) ≤ (-1920939/1000000) := by
  have z := witness_plane P 3 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨1,by decide⟩)
  change (((920939/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1825 (_domain : P.Profile [0] (some 0)) : 16*(P.arc 3) + -1*(radiusAt P 7) ≤ (-1517933/1000000) := by
  have z := witness_plane P 3 _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨4,by decide⟩)
  change (((517933/1000000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 3+1≤radiusAt P 7 at z
  push_cast at z
  linarith only [z]

theorem row1838 : (-758849464522664199/10851503041428479360)*(P.X 0) + (-758849464522664199/5425751520714239680)*(P.Y 0) + (-2276548393567992597/10851503041428479360)*(P.X 1) + (-758849464522664199/2712875760357119840)*(P.Y 1) + (-758849464522664199/2170300608285695872)*(P.X 2) + (-2276548393567992597/5425751520714239680)*(P.Y 2) + (-758849464522664199/1550214720204068480)*(P.X 3) + (758849464522664199/1356437880178559920)*(P.Y 3) + (758849464522664199/1550214720204068480)*(P.X 4) + (2276548393567992597/5425751520714239680)*(P.Y 4) + (758849464522664199/2170300608285695872)*(P.X 5) + (758849464522664199/2712875760357119840)*(P.Y 5) + (2276548393567992597/10851503041428479360)*(P.X 6) + (758849464522664199/5425751520714239680)*(P.Y 6) + (758849464522664199/10851503041428479360)*(P.X 7) + (4330127/5000000)*((point P domain 7).1) + (-49999999/100000000)*((point P domain 7).2) + (98542809/100000000)*(radiusAt P 7) ≤ (5900122408557723075221/211943418777899987500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41551/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((44387/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound15 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((98542809/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((98542809/100000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((99997359/100000000) : ℚ) : ℝ)+((((98542809/100000000) : ℚ) : ℝ)-(((99997359/100000000) : ℚ) : ℝ))/((((44387/100000) : ℚ) : ℝ)-(((41551/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41551/100000) : ℚ) : ℝ))-(((98542809/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1839 : (3252871577994594489/77510736010203424000)*(P.X 0) + (3252871577994594489/38755368005101712000)*(P.Y 0) + (9758614733983783467/77510736010203424000)*(P.X 1) + (3252871577994594489/19377684002550856000)*(P.Y 1) + (3252871577994594489/15502147202040684800)*(P.X 2) + (9758614733983783467/38755368005101712000)*(P.Y 2) + (22770101045962161423/77510736010203424000)*(P.X 3) + (-3252871577994594489/9688842001275428000)*(P.Y 3) + (-22770101045962161423/77510736010203424000)*(P.X 4) + (-9758614733983783467/38755368005101712000)*(P.Y 4) + (-3252871577994594489/15502147202040684800)*(P.X 5) + (-3252871577994594489/19377684002550856000)*(P.Y 5) + (-9758614733983783467/77510736010203424000)*(P.X 6) + (-3252871577994594489/38755368005101712000)*(P.Y 6) + (-3252871577994594489/77510736010203424000)*(P.X 7) + (92387953/100000000)*((point P domain 7).1) + (-38268343/100000000)*((point P domain 7).2) + (3095219/3125000)*(radiusAt P 7) ≤ (-4329533314942800163147/121110525015942850000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((41551/100000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((44387/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block007.bound15 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((3095219/3125000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((3095219/3125000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((3095219/3125000) : ℚ) : ℝ)+((((19983983/20000000) : ℚ) : ℝ)-(((3095219/3125000) : ℚ) : ℝ))/((((44387/100000) : ℚ) : ℝ)-(((41551/100000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((41551/100000) : ℚ) : ℝ))-(((3095219/3125000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block012
