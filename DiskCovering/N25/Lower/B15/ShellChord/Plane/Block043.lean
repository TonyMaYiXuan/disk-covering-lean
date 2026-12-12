module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(13/24), (-48296291/50000000), (-1617619/6250000), (2751/5000), (56747/100000), (99856297/100000000), (12336077/12500000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (2751/5000), (56747/100000), (49850757/50000000), (49975623/50000000)⟩,
  ⟨(2/3), (-49999999/100000000), (-4330127/5000000), (2751/5000), (56747/100000), (74398509/100000000), (81197351/100000000)⟩,
  ⟨(7/12), (-4330127/5000000), (-49999999/100000000), (68253/100000), (3499/5000), (81197351/100000000), (74398509/100000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (68253/100000), (3499/5000), (49975623/50000000), (49850757/50000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (68253/100000), (3499/5000), (12336077/12500000), (99856297/100000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (68253/100000), (3499/5000), (11426719/50000000), (33262203/100000000)⟩,
  ⟨(11/12), (4330127/5000000), (-49999999/100000000), (68253/100000), (3499/5000), (9950731/100000000), (4133647/20000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (20409/25000), (83301/100000), (77835711/100000000), (14170837/20000000)⟩,
  ⟨(13/16), (38268343/100000000), (-92387953/100000000), (20409/25000), (83301/100000), (9997059/10000000), (49585399/50000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (20409/25000), (83301/100000), (99431863/100000000), (99999793/100000000)⟩,
  ⟨(35/48), (-13052619/100000000), (-49572243/50000000), (23839/25000), (97067/100000), (8009909/50000000), (5336077/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (23839/25000), (97067/100000), (1137489/1562500), (65022807/100000000)⟩,
  ⟨(41/48), (30438071/50000000), (-39667667/50000000), (23839/25000), (97067/100000), (81125163/100000000), (74383113/100000000)⟩,
  ⟨(15/16), (92387953/100000000), (-38268343/100000000), (23839/25000), (97067/100000), (99491311/100000000), (19567209/20000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (23839/25000), (97067/100000), (24988757/25000000), (24924933/25000000)⟩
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

theorem row1935 : (-30459389556333197709/330404544297372776000)*(P.X 0) + (-30459389556333197709/165202272148686388000)*(P.Y 0) + (-91378168668999593127/330404544297372776000)*(P.X 1) + (-30459389556333197709/82601136074343194000)*(P.Y 1) + (-30459389556333197709/66080908859474555200)*(P.X 2) + (-91378168668999593127/165202272148686388000)*(P.Y 2) + (-30459389556333197709/47200649185338968000)*(P.X 3) + (-30459389556333197709/41300568037171597000)*(P.Y 3) + (-274134506006998779381/330404544297372776000)*(P.X 4) + (91378168668999593127/165202272148686388000)*(P.Y 4) + (30459389556333197709/66080908859474555200)*(P.X 5) + (30459389556333197709/82601136074343194000)*(P.Y 5) + (91378168668999593127/330404544297372776000)*(P.X 6) + (30459389556333197709/165202272148686388000)*(P.Y 6) + (30459389556333197709/330404544297372776000)*(P.X 7) + (48296291/50000000)*((point P domain 9).1) + (1617619/6250000)*((point P domain 9).2) + (12336077/12500000)*(radiusAt P 9) ≤ (-2349175256961193226857/16133034389520155078125) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((2751/5000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((56747/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound19 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((12336077/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 9).2+(((12336077/12500000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99856297/100000000) : ℚ) : ℝ)+((((12336077/12500000) : ℚ) : ℝ)-(((99856297/100000000) : ℚ) : ℝ))/((((56747/100000) : ℚ) : ℝ)-(((2751/5000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((2751/5000) : ℚ) : ℝ))-(((12336077/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1936 : (232655404560779691/11800162296334742000)*(P.X 0) + (232655404560779691/5900081148167371000)*(P.Y 0) + (697966213682339073/11800162296334742000)*(P.X 1) + (232655404560779691/2950040574083685500)*(P.Y 1) + (232655404560779691/2360032459266948400)*(P.X 2) + (697966213682339073/5900081148167371000)*(P.Y 2) + (1628587831925457837/11800162296334742000)*(P.X 3) + (232655404560779691/1475020287041842750)*(P.Y 3) + (2093898641047017219/11800162296334742000)*(P.X 4) + (-697966213682339073/5900081148167371000)*(P.Y 4) + (-232655404560779691/2360032459266948400)*(P.X 5) + (-232655404560779691/2950040574083685500)*(P.Y 5) + (-697966213682339073/11800162296334742000)*(P.X 6) + (-232655404560779691/5900081148167371000)*(P.Y 6) + (-232655404560779691/11800162296334742000)*(P.X 7) + (92387953/100000000)*((point P domain 9).1) + (38268343/100000000)*((point P domain 9).2) + (49850757/50000000)*(radiusAt P 9) ≤ (1895001870472143252679/73751014352092137500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((2751/5000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((56747/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound19 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((49850757/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((49850757/50000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((49850757/50000000) : ℚ) : ℝ)+((((49975623/50000000) : ℚ) : ℝ)-(((49850757/50000000) : ℚ) : ℝ))/((((56747/100000) : ℚ) : ℝ)-(((2751/5000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((2751/5000) : ℚ) : ℝ))-(((49850757/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1941 : (88675150580492236569/165202272148686388000)*(P.X 0) + (88675150580492236569/82601136074343194000)*(P.Y 0) + (266025451741476709707/165202272148686388000)*(P.X 1) + (88675150580492236569/41300568037171597000)*(P.Y 1) + (88675150580492236569/33040454429737277600)*(P.X 2) + (266025451741476709707/82601136074343194000)*(P.Y 2) + (88675150580492236569/23600324592669484000)*(P.X 3) + (88675150580492236569/20650284018585798500)*(P.Y 3) + (798076355224430129121/165202272148686388000)*(P.X 4) + (-266025451741476709707/82601136074343194000)*(P.Y 4) + (-88675150580492236569/33040454429737277600)*(P.X 5) + (-88675150580492236569/41300568037171597000)*(P.Y 5) + (-266025451741476709707/165202272148686388000)*(P.X 6) + (-88675150580492236569/82601136074343194000)*(P.Y 6) + (-88675150580492236569/165202272148686388000)*(P.X 7) + (49999999/100000000)*((point P domain 9).1) + (4330127/5000000)*((point P domain 9).2) + (74398509/100000000)*(radiusAt P 9) ≤ (722259431882653564227281/1032514200929289925000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((2751/5000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((56747/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound19 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((74398509/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 9).2+(((74398509/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((74398509/100000000) : ℚ) : ℝ)+((((81197351/100000000) : ℚ) : ℝ)-(((74398509/100000000) : ℚ) : ℝ))/((((56747/100000) : ℚ) : ℝ)-(((2751/5000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((2751/5000) : ℚ) : ℝ))-(((74398509/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2055 : (-88675150580492236569/165202272148686388000)*(P.X 0) + (-88675150580492236569/82601136074343194000)*(P.Y 0) + (-266025451741476709707/165202272148686388000)*(P.X 1) + (-88675150580492236569/41300568037171597000)*(P.Y 1) + (-88675150580492236569/33040454429737277600)*(P.X 2) + (-266025451741476709707/82601136074343194000)*(P.Y 2) + (-88675150580492236569/23600324592669484000)*(P.X 3) + (-88675150580492236569/20650284018585798500)*(P.Y 3) + (-798076355224430129121/165202272148686388000)*(P.X 4) + (-88675150580492236569/16520227214868638800)*(P.Y 4) + (-88675150580492236569/15018388377153308000)*(P.X 5) + (88675150580492236569/41300568037171597000)*(P.Y 5) + (266025451741476709707/165202272148686388000)*(P.X 6) + (88675150580492236569/82601136074343194000)*(P.Y 6) + (88675150580492236569/165202272148686388000)*(P.X 7) + (4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (74398509/100000000)*(radiusAt P 11) ≤ (-2048839023757728828553969/1032514200929289925000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((68253/100000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((3499/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound23 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((74398509/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((74398509/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((81197351/100000000) : ℚ) : ℝ)+((((74398509/100000000) : ℚ) : ℝ)-(((81197351/100000000) : ℚ) : ℝ))/((((3499/5000) : ℚ) : ℝ)-(((68253/100000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((68253/100000) : ℚ) : ℝ))-(((74398509/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2060 : (-232655404560779691/11800162296334742000)*(P.X 0) + (-232655404560779691/5900081148167371000)*(P.Y 0) + (-697966213682339073/11800162296334742000)*(P.X 1) + (-232655404560779691/2950040574083685500)*(P.Y 1) + (-232655404560779691/2360032459266948400)*(P.X 2) + (-697966213682339073/5900081148167371000)*(P.Y 2) + (-1628587831925457837/11800162296334742000)*(P.X 3) + (-232655404560779691/1475020287041842750)*(P.Y 3) + (-2093898641047017219/11800162296334742000)*(P.X 4) + (-232655404560779691/1180016229633474200)*(P.Y 4) + (-232655404560779691/1072742026939522000)*(P.X 5) + (232655404560779691/2950040574083685500)*(P.Y 5) + (697966213682339073/11800162296334742000)*(P.X 6) + (232655404560779691/5900081148167371000)*(P.Y 6) + (232655404560779691/11800162296334742000)*(P.X 7) + (38268343/100000000)*((point P domain 11).1) + (92387953/100000000)*((point P domain 11).2) + (49850757/50000000)*(radiusAt P 11) ≤ (-5375479522052222091071/73751014352092137500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((68253/100000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((3499/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound23 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((49850757/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 11).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((49850757/50000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((49975623/50000000) : ℚ) : ℝ)+((((49850757/50000000) : ℚ) : ℝ)-(((49975623/50000000) : ℚ) : ℝ))/((((3499/5000) : ℚ) : ℝ)-(((68253/100000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((68253/100000) : ℚ) : ℝ))-(((49850757/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2061 : (30459389556333197709/330404544297372776000)*(P.X 0) + (30459389556333197709/165202272148686388000)*(P.Y 0) + (91378168668999593127/330404544297372776000)*(P.X 1) + (30459389556333197709/82601136074343194000)*(P.Y 1) + (30459389556333197709/66080908859474555200)*(P.X 2) + (91378168668999593127/165202272148686388000)*(P.Y 2) + (30459389556333197709/47200649185338968000)*(P.X 3) + (30459389556333197709/41300568037171597000)*(P.Y 3) + (274134506006998779381/330404544297372776000)*(P.X 4) + (30459389556333197709/33040454429737277600)*(P.Y 4) + (30459389556333197709/30036776754306616000)*(P.X 5) + (-30459389556333197709/82601136074343194000)*(P.Y 5) + (-91378168668999593127/330404544297372776000)*(P.X 6) + (-30459389556333197709/165202272148686388000)*(P.Y 6) + (-30459389556333197709/330404544297372776000)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (12336077/12500000)*(radiusAt P 11) ≤ (46511535053169978240611/147502028704184275000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((68253/100000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((3499/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound23 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((12336077/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((12336077/12500000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((12336077/12500000) : ℚ) : ℝ)+((((99856297/100000000) : ℚ) : ℝ)-(((12336077/12500000) : ℚ) : ℝ))/((((3499/5000) : ℚ) : ℝ)-(((68253/100000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((68253/100000) : ℚ) : ℝ))-(((12336077/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2070 : (54303294810025429317/66080908859474555200)*(P.X 0) + (54303294810025429317/33040454429737277600)*(P.Y 0) + (162909884430076287951/66080908859474555200)*(P.X 1) + (54303294810025429317/16520227214868638800)*(P.Y 1) + (54303294810025429317/13216181771894911040)*(P.X 2) + (162909884430076287951/33040454429737277600)*(P.Y 2) + (54303294810025429317/9440129837067793600)*(P.X 3) + (54303294810025429317/8260113607434319400)*(P.Y 3) + (488729653290228863853/66080908859474555200)*(P.X 4) + (54303294810025429317/6608090885947455520)*(P.Y 4) + (54303294810025429317/6007355350861323200)*(P.X 5) + (-54303294810025429317/16520227214868638800)*(P.Y 5) + (-162909884430076287951/66080908859474555200)*(P.X 6) + (-54303294810025429317/33040454429737277600)*(P.Y 6) + (-54303294810025429317/66080908859474555200)*(P.X 7) + (-39667667/50000000)*((point P domain 11).1) + (30438071/50000000)*((point P domain 11).2) + (11426719/50000000)*(radiusAt P 11) ≤ (414605703075193338174263/147502028704184275000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((68253/100000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((3499/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound23 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((11426719/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((39667667/50000000) : ℚ) : ℝ)*(point P domain 11).1-(((-30438071/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((11426719/50000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((11426719/50000000) : ℚ) : ℝ)+((((33262203/100000000) : ℚ) : ℝ)-(((11426719/50000000) : ℚ) : ℝ))/((((3499/5000) : ℚ) : ℝ)-(((68253/100000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((68253/100000) : ℚ) : ℝ))-(((11426719/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2071 : (624040278428919447/737510143520921375)*(P.X 0) + (1248080556857838894/737510143520921375)*(P.Y 0) + (1872120835286758341/737510143520921375)*(P.X 1) + (2496161113715677788/737510143520921375)*(P.Y 1) + (624040278428919447/147502028704184275)*(P.X 2) + (3744241670573516682/737510143520921375)*(P.Y 2) + (4368281949002436129/737510143520921375)*(P.X 3) + (4992322227431355576/737510143520921375)*(P.Y 3) + (5616362505860275023/737510143520921375)*(P.X 4) + (1248080556857838894/147502028704184275)*(P.Y 4) + (624040278428919447/67046376683720125)*(P.X 5) + (-2496161113715677788/737510143520921375)*(P.Y 5) + (-1872120835286758341/737510143520921375)*(P.X 6) + (-1248080556857838894/737510143520921375)*(P.Y 6) + (-624040278428919447/737510143520921375)*(P.X 7) + (-4330127/5000000)*((point P domain 11).1) + (49999999/100000000)*((point P domain 11).2) + (9950731/100000000)*(radiusAt P 11) ≤ (10672587637818981583847/3687550717604606875000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((68253/100000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((3499/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block039.bound23 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((9950731/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 11).1-(((-49999999/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((9950731/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((9950731/100000000) : ℚ) : ℝ)+((((4133647/20000000) : ℚ) : ℝ)-(((9950731/100000000) : ℚ) : ℝ))/((((3499/5000) : ℚ) : ℝ)-(((68253/100000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((68253/100000) : ℚ) : ℝ))-(((9950731/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2183 : (-10117537815534888023/17696827068620140000)*(P.X 0) + (-10117537815534888023/8848413534310070000)*(P.Y 0) + (-30352613446604664069/17696827068620140000)*(P.X 1) + (-10117537815534888023/4424206767155035000)*(P.Y 1) + (-10117537815534888023/3539365413724028000)*(P.X 2) + (-30352613446604664069/8848413534310070000)*(P.Y 2) + (-10117537815534888023/2528118152660020000)*(P.X 3) + (-10117537815534888023/2212103383577517500)*(P.Y 3) + (-91057840339813992207/17696827068620140000)*(P.X 4) + (-10117537815534888023/1769682706862014000)*(P.Y 4) + (-111292915970883768253/17696827068620140000)*(P.X 5) + (-30352613446604664069/4424206767155035000)*(P.Y 5) + (-131527991601953544299/17696827068620140000)*(P.X 6) + (10117537815534888023/8848413534310070000)*(P.Y 6) + (10117537815534888023/17696827068620140000)*(P.X 7) + (1617619/6250000)*((point P domain 13).1) + (48296291/50000000)*((point P domain 13).2) + (14170837/20000000)*(radiusAt P 13) ≤ (-184270698537509846942759/55302584589437937500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20409/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((83301/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound27 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((14170837/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 13).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 13).2+(((14170837/20000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((77835711/100000000) : ℚ) : ℝ)+((((14170837/20000000) : ℚ) : ℝ)-(((77835711/100000000) : ℚ) : ℝ))/((((83301/100000) : ℚ) : ℝ)-(((20409/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20409/25000) : ℚ) : ℝ))-(((14170837/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2188 : (-559386242606053/8540939704932500)*(P.X 0) + (-559386242606053/4270469852466250)*(P.Y 0) + (-1678158727818159/8540939704932500)*(P.X 1) + (-559386242606053/2135234926233125)*(P.Y 1) + (-559386242606053/1708187940986500)*(P.X 2) + (-1678158727818159/4270469852466250)*(P.Y 2) + (-3915703698242371/8540939704932500)*(P.X 3) + (-1118772485212106/2135234926233125)*(P.Y 3) + (-5034476183454477/8540939704932500)*(P.X 4) + (-559386242606053/854093970493250)*(P.Y 4) + (-6153248668666583/8540939704932500)*(P.X 5) + (-1678158727818159/2135234926233125)*(P.Y 5) + (-7272021153878689/8540939704932500)*(P.X 6) + (559386242606053/4270469852466250)*(P.Y 6) + (559386242606053/8540939704932500)*(P.X 7) + (-38268343/100000000)*((point P domain 13).1) + (92387953/100000000)*((point P domain 13).2) + (49585399/50000000)*(radiusAt P 13) ≤ (-20376186191288676713/53380873155828125000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20409/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((83301/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound27 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((49585399/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 13).2+(((49585399/50000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((9997059/10000000) : ℚ) : ℝ)+((((49585399/50000000) : ℚ) : ℝ)-(((9997059/10000000) : ℚ) : ℝ))/((((83301/100000) : ℚ) : ℝ)-(((20409/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20409/25000) : ℚ) : ℝ))-(((49585399/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2189 : (164607372416194653/3539365413724028000)*(P.X 0) + (164607372416194653/1769682706862014000)*(P.Y 0) + (493822117248583959/3539365413724028000)*(P.X 1) + (164607372416194653/884841353431007000)*(P.Y 1) + (164607372416194653/707873082744805600)*(P.X 2) + (493822117248583959/1769682706862014000)*(P.Y 2) + (164607372416194653/505623630532004000)*(P.X 3) + (164607372416194653/442420676715503500)*(P.Y 3) + (1481466351745751877/3539365413724028000)*(P.X 4) + (164607372416194653/353936541372402800)*(P.Y 4) + (1810681096578141183/3539365413724028000)*(P.X 5) + (493822117248583959/884841353431007000)*(P.Y 5) + (2139895841410530489/3539365413724028000)*(P.X 6) + (-164607372416194653/1769682706862014000)*(P.Y 6) + (-164607372416194653/3539365413724028000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (99431863/100000000)*(radiusAt P 13) ≤ (5721923951290169780989/22121033835775175000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20409/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((83301/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound27 P domain⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((99431863/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((99431863/100000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((99431863/100000000) : ℚ) : ℝ)+((((99999793/100000000) : ℚ) : ℝ)-(((99431863/100000000) : ℚ) : ℝ))/((((83301/100000) : ℚ) : ℝ)-(((20409/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20409/25000) : ℚ) : ℝ))-(((99431863/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2308 : (-278689324428477293049/327343471507124968000)*(P.X 0) + (-278689324428477293049/163671735753562484000)*(P.Y 0) + (-836067973285431879147/327343471507124968000)*(P.X 1) + (-278689324428477293049/81835867876781242000)*(P.Y 1) + (-278689324428477293049/65468694301424993600)*(P.X 2) + (-836067973285431879147/163671735753562484000)*(P.Y 2) + (-278689324428477293049/46763353072446424000)*(P.X 3) + (-278689324428477293049/40917933938390621000)*(P.Y 3) + (-2508203919856295637441/327343471507124968000)*(P.X 4) + (-278689324428477293049/32734347150712496800)*(P.Y 4) + (-3065582568713250223539/327343471507124968000)*(P.X 5) + (-836067973285431879147/81835867876781242000)*(P.Y 5) + (-3622961217570204809637/327343471507124968000)*(P.X 6) + (-278689324428477293049/23381676536223212000)*(P.Y 6) + (-836067973285431879147/65468694301424993600)*(P.X 7) + (13052619/100000000)*((point P domain 15).1) + (49572243/50000000)*((point P domain 15).2) + (5336077/100000000)*(radiusAt P 15) ≤ (-218562092453549832476023/31967135889367672656250) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23839/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97067/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound31 P domain⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((5336077/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-13052619/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-49572243/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((5336077/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((8009909/50000000) : ℚ) : ℝ)+((((5336077/100000000) : ℚ) : ℝ)-(((8009909/50000000) : ℚ) : ℝ))/((((97067/100000) : ℚ) : ℝ)-(((23839/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23839/25000) : ℚ) : ℝ))-(((5336077/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2313 : (-28978940533971667203/46763353072446424000)*(P.X 0) + (-28978940533971667203/23381676536223212000)*(P.Y 0) + (-86936821601915001609/46763353072446424000)*(P.X 1) + (-28978940533971667203/11690838268111606000)*(P.Y 1) + (-28978940533971667203/9352670614489284800)*(P.X 2) + (-86936821601915001609/23381676536223212000)*(P.Y 2) + (-202852583737801670421/46763353072446424000)*(P.X 3) + (-28978940533971667203/5845419134055803000)*(P.Y 3) + (-260810464805745004827/46763353072446424000)*(P.X 4) + (-28978940533971667203/4676335307244642400)*(P.Y 4) + (-318768345873688339233/46763353072446424000)*(P.X 5) + (-86936821601915001609/11690838268111606000)*(P.Y 5) + (-376726226941631673639/46763353072446424000)*(P.X 6) + (-202852583737801670421/23381676536223212000)*(P.Y 6) + (-86936821601915001609/9352670614489284800)*(P.X 7) + (-49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) + (65022807/100000000)*(radiusAt P 15) ≤ (-11363366326206248245001/2283366849240548046875) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23839/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97067/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound31 P domain⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((65022807/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 15).2+(((65022807/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((1137489/1562500) : ℚ) : ℝ)+((((65022807/100000000) : ℚ) : ℝ)-(((1137489/1562500) : ℚ) : ℝ))/((((97067/100000) : ℚ) : ℝ)-(((23839/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23839/25000) : ℚ) : ℝ))-(((65022807/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2314 : (-502482459698878707/935267061448928480)*(P.X 0) + (-502482459698878707/467633530724464240)*(P.Y 0) + (-1507447379096636121/935267061448928480)*(P.X 1) + (-502482459698878707/233816765362232120)*(P.Y 1) + (-502482459698878707/187053412289785696)*(P.X 2) + (-1507447379096636121/467633530724464240)*(P.Y 2) + (-3517377217892150949/935267061448928480)*(P.X 3) + (-502482459698878707/116908382681116060)*(P.Y 3) + (-4522342137289908363/935267061448928480)*(P.X 4) + (-502482459698878707/93526706144892848)*(P.Y 4) + (-5527307056687665777/935267061448928480)*(P.X 5) + (-1507447379096636121/233816765362232120)*(P.Y 5) + (-6532271976085423191/935267061448928480)*(P.X 6) + (-3517377217892150949/467633530724464240)*(P.Y 6) + (-1507447379096636121/187053412289785696)*(P.X 7) + (-30438071/50000000)*((point P domain 15).1) + (39667667/50000000)*((point P domain 15).2) + (74383113/100000000)*(radiusAt P 15) ≤ (-78814367958349991137147/18266934793924384375000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨13,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23839/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97067/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound31 P domain⟩)
  rw [show min (data.get ⟨13,by decide⟩).first (data.get ⟨13,by decide⟩).last = ((74383113/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((30438071/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((74383113/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((81125163/100000000) : ℚ) : ℝ)+((((74383113/100000000) : ℚ) : ℝ)-(((81125163/100000000) : ℚ) : ℝ))/((((97067/100000) : ℚ) : ℝ)-(((23839/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23839/25000) : ℚ) : ℝ))-(((74383113/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2318 : (-21589112057725280637/163671735753562484000)*(P.X 0) + (-21589112057725280637/81835867876781242000)*(P.Y 0) + (-64767336173175841911/163671735753562484000)*(P.X 1) + (-21589112057725280637/40917933938390621000)*(P.Y 1) + (-21589112057725280637/32734347150712496800)*(P.X 2) + (-64767336173175841911/81835867876781242000)*(P.Y 2) + (-21589112057725280637/23381676536223212000)*(P.X 3) + (-21589112057725280637/20458966969195310500)*(P.Y 3) + (-194302008519527525733/163671735753562484000)*(P.X 4) + (-21589112057725280637/16367173575356248400)*(P.Y 4) + (-237480232634978087007/163671735753562484000)*(P.X 5) + (-64767336173175841911/40917933938390621000)*(P.Y 5) + (-280658456750428648281/163671735753562484000)*(P.X 6) + (-21589112057725280637/11690838268111606000)*(P.Y 6) + (-64767336173175841911/32734347150712496800)*(P.X 7) + (-92387953/100000000)*((point P domain 15).1) + (38268343/100000000)*((point P domain 15).2) + (19567209/20000000)*(radiusAt P 15) ≤ (-135450048132234472325917/127868543557470690625000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨14,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23839/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97067/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound31 P domain⟩)
  rw [show min (data.get ⟨14,by decide⟩).first (data.get ⟨14,by decide⟩).last = ((19567209/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 15).2+(((19567209/20000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((99491311/100000000) : ℚ) : ℝ)+((((19567209/20000000) : ℚ) : ℝ)-(((99491311/100000000) : ℚ) : ℝ))/((((97067/100000) : ℚ) : ℝ)-(((23839/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23839/25000) : ℚ) : ℝ))-(((19567209/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2319 : (-104054536247667921/5114741742298827625)*(P.X 0) + (-208109072495335842/5114741742298827625)*(P.Y 0) + (-312163608743003763/5114741742298827625)*(P.X 1) + (-416218144990671684/5114741742298827625)*(P.Y 1) + (-104054536247667921/1022948348459765525)*(P.X 2) + (-624327217486007526/5114741742298827625)*(P.Y 2) + (-104054536247667921/730677391756975375)*(P.X 3) + (-832436289981343368/5114741742298827625)*(P.Y 3) + (-936490826229011289/5114741742298827625)*(P.X 4) + (-208109072495335842/1022948348459765525)*(P.Y 4) + (-1144599898724347131/5114741742298827625)*(P.X 5) + (-1248654434972015052/5114741742298827625)*(P.Y 5) + (-1352708971219682973/5114741742298827625)*(P.X 6) + (-208109072495335842/730677391756975375)*(P.Y 6) + (-312163608743003763/1022948348459765525)*(P.X 7) + (-48296291/50000000)*((point P domain 15).1) + (1617619/6250000)*((point P domain 15).2) + (24924933/25000000)*(radiusAt P 15) ≤ (-20890780215437854772707/127868543557470690625000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨15,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((23839/25000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97067/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block040.bound31 P domain⟩)
  rw [show min (data.get ⟨15,by decide⟩).first (data.get ⟨15,by decide⟩).last = ((24924933/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 15).2+(((24924933/25000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((24988757/25000000) : ℚ) : ℝ)+((((24924933/25000000) : ℚ) : ℝ)-(((24988757/25000000) : ℚ) : ℝ))/((((97067/100000) : ℚ) : ℝ)-(((23839/25000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((23839/25000) : ℚ) : ℝ))-(((24924933/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block043
