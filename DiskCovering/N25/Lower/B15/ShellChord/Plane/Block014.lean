module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014
open DiskCovering.Geometry.Basic (length sqNorm)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(3/4), 0, (-99999999/100000000), (47779/50000), (97951/100000), (27548971/100000000), (12838711/100000000)⟩,
  ⟨(41/48), (30438071/50000000), (-39667667/50000000), (47779/50000), (97951/100000), (80376549/100000000), (35278987/50000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (47779/50000), (97951/100000), (46518063/50000000), (86494477/100000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (47779/50000), (97951/100000), (24996259/25000000), (49558049/50000000)⟩,
  ⟨(47/48), (49572243/50000000), (-13052619/100000000), (47779/50000), (97951/100000), (19780771/20000000), (99999767/100000000)⟩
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

theorem row2331 : (-19186127881456749957/22891084959571889200)*(P.X 0) + (-19186127881456749957/11445542479785944600)*(P.Y 0) + (-57558383644370249871/22891084959571889200)*(P.X 1) + (-19186127881456749957/5722771239892972300)*(P.Y 1) + (-19186127881456749957/4578216991914377840)*(P.X 2) + (-57558383644370249871/11445542479785944600)*(P.Y 2) + (-19186127881456749957/3270154994224555600)*(P.X 3) + (-19186127881456749957/2861385619946486150)*(P.Y 3) + (-172675150933110749613/22891084959571889200)*(P.X 4) + (-19186127881456749957/2289108495957188920)*(P.Y 4) + (-211047406696024249527/22891084959571889200)*(P.X 5) + (-57558383644370249871/5722771239892972300)*(P.Y 5) + (-249419662458937749441/22891084959571889200)*(P.X 6) + (-19186127881456749957/1635077497112277800)*(P.Y 6) + (-57558383644370249871/4578216991914377840)*(P.X 7) + (99999999/100000000)*((point P domain 15).2) + (12838711/100000000)*(radiusAt P 15) ≤ (-612469138681946901037471/89418300623327692187500) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound31 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((12838711/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -((0 : ℚ) : ℝ)*(point P domain 15).1-(((-99999999/100000000) : ℚ) : ℝ)*(point P domain 15).2+(((12838711/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((27548971/100000000) : ℚ) : ℝ)+((((12838711/100000000) : ℚ) : ℝ)-(((27548971/100000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((12838711/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2336 : (-10244846008903946427/18312867967657511360)*(P.X 0) + (-10244846008903946427/9156433983828755680)*(P.Y 0) + (-30734538026711839281/18312867967657511360)*(P.X 1) + (-10244846008903946427/4578216991914377840)*(P.Y 1) + (-10244846008903946427/3662573593531502272)*(P.X 2) + (-30734538026711839281/9156433983828755680)*(P.Y 2) + (-10244846008903946427/2616123995379644480)*(P.X 3) + (-10244846008903946427/2289108495957188920)*(P.Y 3) + (-92203614080135517843/18312867967657511360)*(P.X 4) + (-10244846008903946427/1831286796765751136)*(P.Y 4) + (-112693306097943410697/18312867967657511360)*(P.X 5) + (-30734538026711839281/4578216991914377840)*(P.Y 5) + (-133182998115751303551/18312867967657511360)*(P.X 6) + (-10244846008903946427/1308061997689822240)*(P.Y 6) + (-30734538026711839281/3662573593531502272)*(P.X 7) + (-30438071/50000000)*((point P domain 15).1) + (39667667/50000000)*((point P domain 15).2) + (35278987/50000000)*(radiusAt P 15) ≤ (-3270410738281512702440183/715346404986621537500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound31 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((35278987/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((30438071/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((35278987/50000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((80376549/100000000) : ℚ) : ℝ)+((((35278987/50000000) : ℚ) : ℝ)-(((80376549/100000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((35278987/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2338 : (-170641326896470445661/457821699191437784000)*(P.X 0) + (-170641326896470445661/228910849595718892000)*(P.Y 0) + (-511923980689411336983/457821699191437784000)*(P.X 1) + (-170641326896470445661/114455424797859446000)*(P.Y 1) + (-170641326896470445661/91564339838287556800)*(P.X 2) + (-511923980689411336983/228910849595718892000)*(P.Y 2) + (-170641326896470445661/65403099884491112000)*(P.X 3) + (-170641326896470445661/57227712398929723000)*(P.Y 3) + (-1535771942068234010949/457821699191437784000)*(P.X 4) + (-170641326896470445661/45782169919143778400)*(P.Y 4) + (-1877054595861174902271/457821699191437784000)*(P.X 5) + (-511923980689411336983/114455424797859446000)*(P.Y 5) + (-2218337249654115793593/457821699191437784000)*(P.X 6) + (-170641326896470445661/32701549942245556000)*(P.Y 6) + (-511923980689411336983/91564339838287556800)*(P.X 7) + (-39667667/50000000)*((point P domain 15).1) + (30438071/50000000)*((point P domain 15).2) + (86494477/100000000)*(radiusAt P 15) ≤ (-2178918874230181524926417/715346404986621537500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound31 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((86494477/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((39667667/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-30438071/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((86494477/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((46518063/50000000) : ℚ) : ℝ)+((((86494477/100000000) : ℚ) : ℝ)-(((46518063/50000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((86494477/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2341 : (-1619040586935072663/32701549942245556000)*(P.X 0) + (-1619040586935072663/16350774971122778000)*(P.Y 0) + (-4857121760805217989/32701549942245556000)*(P.X 1) + (-1619040586935072663/8175387485561389000)*(P.Y 1) + (-1619040586935072663/6540309988449111200)*(P.X 2) + (-4857121760805217989/16350774971122778000)*(P.Y 2) + (-11333284108545508641/32701549942245556000)*(P.X 3) + (-1619040586935072663/4087693742780694500)*(P.Y 3) + (-14571365282415653967/32701549942245556000)*(P.X 4) + (-1619040586935072663/3270154994224555600)*(P.Y 4) + (-17809446456285799293/32701549942245556000)*(P.X 5) + (-4857121760805217989/8175387485561389000)*(P.Y 5) + (-21047527630155944619/32701549942245556000)*(P.X 6) + (-11333284108545508641/16350774971122778000)*(P.Y 6) + (-4857121760805217989/6540309988449111200)*(P.X 7) + (-48296291/50000000)*((point P domain 15).1) + (1617619/6250000)*((point P domain 15).2) + (49558049/50000000)*(radiusAt P 15) ≤ (-20673512903798971711069/51096171784758681250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound31 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((49558049/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 15).2+(((49558049/50000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((24996259/25000000) : ℚ) : ℝ)+((((49558049/50000000) : ℚ) : ℝ)-(((24996259/25000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((49558049/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2342 : (3573408590130804921/57227712398929723000)*(P.X 0) + (3573408590130804921/28613856199464861500)*(P.Y 0) + (10720225770392414763/57227712398929723000)*(P.X 1) + (3573408590130804921/14306928099732430750)*(P.Y 1) + (3573408590130804921/11445542479785944600)*(P.X 2) + (10720225770392414763/28613856199464861500)*(P.Y 2) + (3573408590130804921/8175387485561389000)*(P.X 3) + (3573408590130804921/7153464049866215375)*(P.Y 3) + (32160677311177244289/57227712398929723000)*(P.X 4) + (3573408590130804921/5722771239892972300)*(P.Y 4) + (39307494491438854131/57227712398929723000)*(P.X 5) + (10720225770392414763/14306928099732430750)*(P.Y 5) + (46454311671700463973/57227712398929723000)*(P.X 6) + (3573408590130804921/4087693742780694500)*(P.Y 6) + (10720225770392414763/11445542479785944600)*(P.X 7) + (-49572243/50000000)*((point P domain 15).1) + (13052619/100000000)*((point P domain 15).2) + (19780771/20000000)*(radiusAt P 15) ≤ (173964364848762773828489/357673202493310768750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((47779/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97951/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block009.bound31 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((19780771/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 15).2+(((19780771/20000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((19780771/20000000) : ℚ) : ℝ)+((((99999767/100000000) : ℚ) : ℝ)-(((19780771/20000000) : ℚ) : ℝ))/((((97951/100000) : ℚ) : ℝ)-(((47779/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((47779/50000) : ℚ) : ℝ))-(((19780771/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2344 : (49572243/50000000)*((point P domain 0).1) + (13052619/100000000)*((point P domain 0).2) + -1*(radiusAt P 0) ≤ 0 := by
  have z := Z_projection P (domain.1 0 (by decide)) 0 ((49572243/50000000),(13052619/100000000)) (by norm_num [sqNorm])
  change (49572243/50000000)*(point P domain 0).1+(13052619/100000000)*(point P domain 0).2≤radiusAt P 0 at z
  linarith only [z]

theorem row2345 : (48296291/50000000)*((point P domain 0).1) + (1617619/6250000)*((point P domain 0).2) + -1*(radiusAt P 0) ≤ 0 := by
  have z := Z_projection P (domain.1 0 (by decide)) 0 ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm])
  change (48296291/50000000)*(point P domain 0).1+(1617619/6250000)*(point P domain 0).2≤radiusAt P 0 at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block014
