module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/16), (92387953/100000000), (38268343/100000000), (16339/100000), (863/5000), (2517867/3125000), (38505629/50000000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (28757/100000), (29871/100000), (77742267/100000000), (81950827/100000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (28757/100000), (29871/100000), (34433677/50000000), (2305303/3125000)⟩,
  ⟨(7/16), (-92387953/100000000), (38268343/100000000), (21239/50000), (43601/100000), (12460099/12500000), (99995617/100000000)⟩,
  ⟨(9/16), (-92387953/100000000), (-38268343/100000000), (55729/100000), (28427/50000), (12493303/12500000), (24981999/25000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (34519/50000), (35053/50000), (19872887/20000000), (19979119/20000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (20629/25000), (20859/25000), (24967041/25000000), (99997919/100000000)⟩,
  ⟨(7/8), (35355339/50000000), (-35355339/50000000), (48117/50000), (24321/25000), (170633/200000), (81691947/100000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (48117/50000), (24321/25000), (91395389/100000000), (44260591/50000000)⟩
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

theorem row1586 : (-15479431751747061309/29367167081439908000)*(P.X 0) + (-15479431751747061309/14683583540719954000)*(P.Y 0) + (-46438295255241183927/29367167081439908000)*(P.X 1) + (46438295255241183927/7341791770359977000)*(P.Y 1) + (170273749269217674399/29367167081439908000)*(P.X 2) + (15479431751747061309/2936716708143990800)*(P.Y 2) + (139314885765723551781/29367167081439908000)*(P.X 3) + (15479431751747061309/3670895885179988500)*(P.Y 3) + (15479431751747061309/4195309583062844000)*(P.X 4) + (46438295255241183927/14683583540719954000)*(P.Y 4) + (15479431751747061309/5873433416287981600)*(P.X 5) + (15479431751747061309/7341791770359977000)*(P.Y 5) + (46438295255241183927/29367167081439908000)*(P.X 6) + (15479431751747061309/14683583540719954000)*(P.Y 6) + (15479431751747061309/29367167081439908000)*(P.X 7) + (-92387953/100000000)*((point P domain 3).1) + (-38268343/100000000)*((point P domain 3).2) + (38505629/50000000)*(radiusAt P 3) ≤ (458423430062323383545851/183544794258999425000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((16339/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((863/5000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound7 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((38505629/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((38505629/50000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((2517867/3125000) : ℚ) : ℝ)+((((38505629/50000000) : ℚ) : ℝ)-(((2517867/3125000) : ℚ) : ℝ))/((((863/5000) : ℚ) : ℝ)-(((16339/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((16339/100000) : ℚ) : ℝ))-(((38505629/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1723 : (1372272997839324723/2664089912762545400)*(P.X 0) + (1372272997839324723/1332044956381272700)*(P.Y 0) + (4116818993517974169/2664089912762545400)*(P.X 1) + (1372272997839324723/666022478190636350)*(P.Y 1) + (1372272997839324723/532817982552509080)*(P.X 2) + (-1372272997839324723/266408991276254540)*(P.Y 2) + (-12350456980553922507/2664089912762545400)*(P.X 3) + (-1372272997839324723/333011239095318175)*(P.Y 3) + (-1372272997839324723/380584273251792200)*(P.X 4) + (-4116818993517974169/1332044956381272700)*(P.Y 4) + (-1372272997839324723/532817982552509080)*(P.X 5) + (-1372272997839324723/666022478190636350)*(P.Y 5) + (-4116818993517974169/2664089912762545400)*(P.X 6) + (-1372272997839324723/1332044956381272700)*(P.Y 6) + (-1372272997839324723/2664089912762545400)*(P.X 7) + (39667667/50000000)*((point P domain 5).1) + (-30438071/50000000)*((point P domain 5).2) + (77742267/100000000)*(radiusAt P 5) ≤ (-31078546058341324757779/20813202443457385937500) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((28757/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((29871/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound11 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((77742267/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((30438071/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((77742267/100000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((77742267/100000000) : ℚ) : ℝ)+((((81950827/100000000) : ℚ) : ℝ)-(((77742267/100000000) : ℚ) : ℝ))/((((29871/100000) : ℚ) : ℝ)-(((28757/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28757/100000) : ℚ) : ℝ))-(((77742267/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1724 : (63939699591058517319/106563596510501816000)*(P.X 0) + (63939699591058517319/53281798255250908000)*(P.Y 0) + (191819098773175551957/106563596510501816000)*(P.X 1) + (63939699591058517319/26640899127625454000)*(P.Y 1) + (63939699591058517319/21312719302100363200)*(P.X 2) + (-63939699591058517319/10656359651050181600)*(P.Y 2) + (-575457296319526655871/106563596510501816000)*(P.X 3) + (-63939699591058517319/13320449563812727000)*(P.Y 3) + (-63939699591058517319/15223370930071688000)*(P.X 4) + (-191819098773175551957/53281798255250908000)*(P.Y 4) + (-63939699591058517319/21312719302100363200)*(P.X 5) + (-63939699591058517319/26640899127625454000)*(P.Y 5) + (-191819098773175551957/106563596510501816000)*(P.X 6) + (-63939699591058517319/53281798255250908000)*(P.Y 6) + (-63939699591058517319/106563596510501816000)*(P.X 7) + (4330127/5000000)*((point P domain 5).1) + (-49999999/100000000)*((point P domain 5).2) + (34433677/50000000)*(radiusAt P 5) ≤ (-115845926406360519578201/66602247819063635000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((28757/100000) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((29871/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block015.bound11 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((34433677/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 5).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 5).2+(((34433677/50000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((34433677/50000000) : ℚ) : ℝ)+((((2305303/3125000) : ℚ) : ℝ)-(((34433677/50000000) : ℚ) : ℝ))/((((29871/100000) : ℚ) : ℝ)-(((28757/100000) : ℚ) : ℝ))*(theta P Finset.univ 5-(((28757/100000) : ℚ) : ℝ))-(((34433677/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1844 : (46927578518314011/1227708836945817280)*(P.X 0) + (46927578518314011/613854418472908640)*(P.Y 0) + (140782735554942033/1227708836945817280)*(P.X 1) + (46927578518314011/306927209236454320)*(P.Y 1) + (46927578518314011/245541767389163456)*(P.X 2) + (140782735554942033/613854418472908640)*(P.Y 2) + (328493049628198077/1227708836945817280)*(P.X 3) + (-46927578518314011/153463604618227160)*(P.Y 3) + (-328493049628198077/1227708836945817280)*(P.X 4) + (-140782735554942033/613854418472908640)*(P.Y 4) + (-46927578518314011/245541767389163456)*(P.X 5) + (-46927578518314011/306927209236454320)*(P.Y 5) + (-140782735554942033/1227708836945817280)*(P.X 6) + (-46927578518314011/613854418472908640)*(P.Y 6) + (-46927578518314011/1227708836945817280)*(P.X 7) + (92387953/100000000)*((point P domain 7).1) + (-38268343/100000000)*((point P domain 7).2) + (12460099/12500000)*(radiusAt P 7) ≤ (-5158452683183820368311/191829505772783950000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((21239/50000) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((43601/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016.bound15 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((12460099/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 7).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((12460099/12500000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((12460099/12500000) : ℚ) : ℝ)+((((99995617/100000000) : ℚ) : ℝ)-(((12460099/12500000) : ℚ) : ℝ))/((((43601/100000) : ℚ) : ℝ)-(((21239/50000) : ℚ) : ℝ))*(theta P Finset.univ 7-(((21239/50000) : ℚ) : ℝ))-(((12460099/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1968 : (-13352810464694747/5978657793452750000)*(P.X 0) + (-13352810464694747/2989328896726375000)*(P.Y 0) + (-40058431394084241/5978657793452750000)*(P.X 1) + (-13352810464694747/1494664448363187500)*(P.Y 1) + (-13352810464694747/1195731558690550000)*(P.X 2) + (-40058431394084241/2989328896726375000)*(P.Y 2) + (-13352810464694747/854093970493250000)*(P.X 3) + (-13352810464694747/747332224181593750)*(P.Y 3) + (-120175294182252723/5978657793452750000)*(P.X 4) + (40058431394084241/2989328896726375000)*(P.Y 4) + (13352810464694747/1195731558690550000)*(P.X 5) + (13352810464694747/1494664448363187500)*(P.Y 5) + (40058431394084241/5978657793452750000)*(P.X 6) + (13352810464694747/2989328896726375000)*(P.Y 6) + (13352810464694747/5978657793452750000)*(P.X 7) + (92387953/100000000)*((point P domain 9).1) + (38268343/100000000)*((point P domain 9).2) + (24981999/25000000)*(radiusAt P 9) ≤ (-133235738311601974813/37366611209079687500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55729/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((28427/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block016.bound19 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((24981999/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 9).1-(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 9).2+(((24981999/25000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((12493303/12500000) : ℚ) : ℝ)+((((24981999/25000000) : ℚ) : ℝ)-(((12493303/12500000) : ℚ) : ℝ))/((((28427/50000) : ℚ) : ℝ)-(((55729/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55729/100000) : ℚ) : ℝ))-(((24981999/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2093 : (16494648221093511/243245962796477600)*(P.X 0) + (16494648221093511/121622981398238800)*(P.Y 0) + (49483944663280533/243245962796477600)*(P.X 1) + (16494648221093511/60811490699119400)*(P.Y 1) + (16494648221093511/48649192559295520)*(P.X 2) + (49483944663280533/121622981398238800)*(P.Y 2) + (115462537547654577/243245962796477600)*(P.X 3) + (16494648221093511/30405745349559700)*(P.Y 3) + (148451833989841599/243245962796477600)*(P.X 4) + (16494648221093511/24324596279647760)*(P.Y 4) + (181441130432028621/243245962796477600)*(P.X 5) + (-16494648221093511/60811490699119400)*(P.Y 5) + (-49483944663280533/243245962796477600)*(P.X 6) + (-16494648221093511/121622981398238800)*(P.Y 6) + (-16494648221093511/243245962796477600)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (19872887/20000000)*(radiusAt P 11) ≤ (1827856875080105386241/7601436337389925000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((34519/50000) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((35053/50000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017.bound23 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((19872887/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((19872887/20000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((19872887/20000000) : ℚ) : ℝ)+((((19979119/20000000) : ℚ) : ℝ)-(((19872887/20000000) : ℚ) : ℝ))/((((35053/50000) : ℚ) : ℝ)-(((34519/50000) : ℚ) : ℝ))*(theta P Finset.univ 11-(((34519/50000) : ℚ) : ℝ))-(((19872887/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2222 : (676941406408430739/35202337087849792000)*(P.X 0) + (676941406408430739/17601168543924896000)*(P.Y 0) + (2030824219225292217/35202337087849792000)*(P.X 1) + (676941406408430739/8800584271962448000)*(P.Y 1) + (676941406408430739/7040467417569958400)*(P.X 2) + (2030824219225292217/17601168543924896000)*(P.Y 2) + (676941406408430739/5028905298264256000)*(P.X 3) + (676941406408430739/4400292135981224000)*(P.Y 3) + (6092472657675876651/35202337087849792000)*(P.X 4) + (676941406408430739/3520233708784979200)*(P.Y 4) + (7446355470492738129/35202337087849792000)*(P.X 5) + (2030824219225292217/8800584271962448000)*(P.Y 5) + (8800238283309599607/35202337087849792000)*(P.X 6) + (-676941406408430739/17601168543924896000)*(P.Y 6) + (-676941406408430739/35202337087849792000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (24967041/25000000)*(radiusAt P 13) ≤ (24126939070477055668283/220014606799061200000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((20629/25000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((20859/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block017.bound27 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((24967041/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((24967041/25000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((24967041/25000000) : ℚ) : ℝ)+((((99997919/100000000) : ℚ) : ℝ)-(((24967041/25000000) : ℚ) : ℝ))/((((20859/25000) : ℚ) : ℝ)-(((20629/25000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((20629/25000) : ℚ) : ℝ))-(((24967041/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2349 : (-31515933945023272839/66960967286670800000)*(P.X 0) + (-31515933945023272839/33480483643335400000)*(P.Y 0) + (-94547801835069818517/66960967286670800000)*(P.X 1) + (-31515933945023272839/16740241821667700000)*(P.Y 1) + (-31515933945023272839/13392193457334160000)*(P.X 2) + (-94547801835069818517/33480483643335400000)*(P.Y 2) + (-31515933945023272839/9565852469524400000)*(P.X 3) + (-31515933945023272839/8370120910833850000)*(P.Y 3) + (-283643405505209455551/66960967286670800000)*(P.X 4) + (-31515933945023272839/6696096728667080000)*(P.Y 4) + (-346675273395256001229/66960967286670800000)*(P.X 5) + (-94547801835069818517/16740241821667700000)*(P.Y 5) + (-409707141285302546907/66960967286670800000)*(P.X 6) + (-31515933945023272839/4782926234762200000)*(P.Y 6) + (-94547801835069818517/13392193457334160000)*(P.X 7) + (-35355339/50000000)*((point P domain 15).1) + (35355339/50000000)*((point P domain 15).2) + (81691947/100000000)*(radiusAt P 15) ≤ (-1588686580312743587199551/418506045541692500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((48117/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((24321/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018.bound31 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((81691947/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((35355339/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-35355339/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((81691947/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((170633/200000) : ℚ) : ℝ)+((((81691947/100000000) : ℚ) : ℝ)-(((170633/200000) : ℚ) : ℝ))/((((24321/25000) : ℚ) : ℝ)-(((48117/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((48117/50000) : ℚ) : ℝ))-(((81691947/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2350 : (-3570226175134009863/9565852469524400000)*(P.X 0) + (-3570226175134009863/4782926234762200000)*(P.Y 0) + (-10710678525402029589/9565852469524400000)*(P.X 1) + (-3570226175134009863/2391463117381100000)*(P.Y 1) + (-3570226175134009863/1913170493904880000)*(P.X 2) + (-10710678525402029589/4782926234762200000)*(P.Y 2) + (-3570226175134009863/1366550352789200000)*(P.X 3) + (-3570226175134009863/1195731558690550000)*(P.Y 3) + (-32132035576206088767/9565852469524400000)*(P.X 4) + (-3570226175134009863/956585246952440000)*(P.Y 4) + (-39272487926474108493/9565852469524400000)*(P.X 5) + (-10710678525402029589/2391463117381100000)*(P.Y 5) + (-46412940276742128219/9565852469524400000)*(P.X 6) + (-3570226175134009863/683275176394600000)*(P.Y 6) + (-10710678525402029589/1913170493904880000)*(P.X 7) + (-39667667/50000000)*((point P domain 15).1) + (30438071/50000000)*((point P domain 15).2) + (44260591/50000000)*(radiusAt P 15) ≤ (-179971512130625364135167/59786577934527500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((48117/50000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((24321/25000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block018.bound31 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((44260591/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((39667667/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-30438071/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((44260591/50000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((91395389/100000000) : ℚ) : ℝ)+((((44260591/50000000) : ℚ) : ℝ)-(((91395389/100000000) : ℚ) : ℝ))/((((24321/25000) : ℚ) : ℝ)-(((48117/50000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((48117/50000) : ℚ) : ℝ))-(((44260591/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block019
