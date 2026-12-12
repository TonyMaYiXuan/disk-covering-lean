module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/16), (92387953/100000000), (38268343/100000000), (1117/20000), (7239/100000), (1248909/1250000), (24951747/25000000)⟩,
  ⟨(1/12), (4330127/5000000), (49999999/100000000), (1117/20000), (7239/100000), (24628183/25000000), (99763703/100000000)⟩,
  ⟨(1/6), (49999999/100000000), (4330127/5000000), (17761/100000), (3883/20000), (99763703/100000000), (24628183/25000000)⟩,
  ⟨(3/16), (38268343/100000000), (92387953/100000000), (17761/100000), (3883/20000), (24951747/25000000), (1248909/1250000)⟩,
  ⟨(19/48), (-39667667/50000000), (30438071/50000000), (893/3125), (5827/20000), (15404389/20000000), (79214053/100000000)⟩,
  ⟨(11/24), (-48296291/50000000), (1617619/6250000), (893/3125), (5827/20000), (9350451/20000000), (4982759/10000000)⟩,
  ⟨(5/12), (-4330127/5000000), (49999999/100000000), (1324/3125), (859/2000), (24975731/25000000), (49837541/50000000)⟩,
  ⟨(13/24), (-48296291/50000000), (-1617619/6250000), (55609/100000), (7023/12500), (99589641/100000000), (99197761/100000000)⟩,
  ⟨(11/16), (-38268343/100000000), (-92387953/100000000), (4301/6250), (69391/100000), (4999957/5000000), (49959453/50000000)⟩,
  ⟨(17/24), (-1617619/6250000), (-48296291/50000000), (4301/6250), (69391/100000), (99197761/100000000), (99589641/100000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (1641/2000), (10329/12500), (49837541/50000000), (24975731/25000000)⟩,
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (19173/20000), (12053/12500), (35284923/50000000), (34019163/50000000)⟩,
  ⟨(43/48), (39667667/50000000), (-30438071/50000000), (19173/20000), (12053/12500), (23077907/25000000), (4545221/5000000)⟩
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

theorem row1056 : (-30438071/50000000)*((point P domain 10).1) + (39667667/50000000)*((point P domain 10).2) + (30438071/50000000)*((point P domain 11).1) + (-39667667/50000000)*((point P domain 11).2) ≤ 1 := by
  have h := B16.Plane.unit_projection (point P domain 10) (point P domain 11)
    ((-30438071/50000000),(39667667/50000000)) (by norm_num [sqNorm]) (Z_next P (domain.1 0 (by decide)) 10)
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem row1432 : (-689514554182653837/79109599922966788000)*(P.X 0) + (689514554182653837/5650685708783342000)*(P.Y 0) + (8963689204374499881/79109599922966788000)*(P.X 1) + (2068543662547961511/19777399980741697000)*(P.Y 1) + (7584660096009192207/79109599922966788000)*(P.X 2) + (689514554182653837/7910959992296678800)*(P.Y 2) + (6205630987643884533/79109599922966788000)*(P.X 3) + (689514554182653837/9888699990370848500)*(P.Y 3) + (689514554182653837/11301371417566684000)*(P.X 4) + (2068543662547961511/39554799961483394000)*(P.Y 4) + (689514554182653837/15821919984593357600)*(P.X 5) + (689514554182653837/19777399980741697000)*(P.Y 5) + (2068543662547961511/79109599922966788000)*(P.X 6) + (689514554182653837/39554799961483394000)*(P.Y 6) + (689514554182653837/79109599922966788000)*(P.X 7) + (-92387953/100000000)*((point P domain 1).1) + (-38268343/100000000)*((point P domain 1).2) + (24951747/25000000)*(radiusAt P 1) ≤ (6832439272195878354227/123608749879635606250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((1117/20000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((7239/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound3 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((24951747/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((92387953/100000000) : ℚ) : ℝ)*(point P domain 1).1-(((38268343/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((24951747/25000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((1248909/1250000) : ℚ) : ℝ)+((((24951747/25000000) : ℚ) : ℝ)-(((1248909/1250000) : ℚ) : ℝ))/((((7239/100000) : ℚ) : ℝ)-(((1117/20000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1117/20000) : ℚ) : ℝ))-(((24951747/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1433 : (32632039925866479519/316438399691867152000)*(P.X 0) + (-32632039925866479519/22602742835133368000)*(P.Y 0) + (-424216519036264233747/316438399691867152000)*(P.X 1) + (-97896119777599438557/79109599922966788000)*(P.Y 1) + (-358952439184531274709/316438399691867152000)*(P.X 2) + (-32632039925866479519/31643839969186715200)*(P.Y 2) + (-293688359332798315671/316438399691867152000)*(P.X 3) + (-32632039925866479519/39554799961483394000)*(P.Y 3) + (-32632039925866479519/45205485670266736000)*(P.X 4) + (-97896119777599438557/158219199845933576000)*(P.Y 4) + (-32632039925866479519/63287679938373430400)*(P.X 5) + (-32632039925866479519/79109599922966788000)*(P.Y 5) + (-97896119777599438557/316438399691867152000)*(P.X 6) + (-32632039925866479519/158219199845933576000)*(P.Y 6) + (-32632039925866479519/316438399691867152000)*(P.X 7) + (-4330127/5000000)*((point P domain 1).1) + (-49999999/100000000)*((point P domain 1).2) + (24628183/25000000)*(radiusAt P 1) ≤ (-673688147831113777802603/988869999037084850000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 1 := by
    have h := radius_min P 1
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 1) (radiusAt_bounds P 1).1 minimum (Z_box P (domain.1 0 (by decide)) 1)
    (show (((1117/20000) : ℚ) : ℝ)≤theta P Finset.univ 1 ∧ theta P Finset.univ 1≤(((7239/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound2 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound3 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((24628183/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((4330127/5000000) : ℚ) : ℝ)*(point P domain 1).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 1).2+(((24628183/25000000) : ℚ) : ℝ)*radiusAt P 1+(52170737652378/23914631173811)*((((24628183/25000000) : ℚ) : ℝ)+((((99763703/100000000) : ℚ) : ℝ)-(((24628183/25000000) : ℚ) : ℝ))/((((7239/100000) : ℚ) : ℝ)-(((1117/20000) : ℚ) : ℝ))*(theta P Finset.univ 1-(((1117/20000) : ℚ) : ℝ))-(((24628183/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at1 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1561 : (-32632039925866479519/316438399691867152000)*(P.X 0) + (-32632039925866479519/158219199845933576000)*(P.Y 0) + (-97896119777599438557/316438399691867152000)*(P.X 1) + (97896119777599438557/79109599922966788000)*(P.Y 1) + (358952439184531274709/316438399691867152000)*(P.X 2) + (32632039925866479519/31643839969186715200)*(P.Y 2) + (293688359332798315671/316438399691867152000)*(P.X 3) + (32632039925866479519/39554799961483394000)*(P.Y 3) + (32632039925866479519/45205485670266736000)*(P.X 4) + (97896119777599438557/158219199845933576000)*(P.Y 4) + (32632039925866479519/63287679938373430400)*(P.X 5) + (32632039925866479519/79109599922966788000)*(P.Y 5) + (97896119777599438557/316438399691867152000)*(P.X 6) + (32632039925866479519/158219199845933576000)*(P.Y 6) + (32632039925866479519/316438399691867152000)*(P.X 7) + (-49999999/100000000)*((point P domain 3).1) + (-4330127/5000000)*((point P domain 3).2) + (24628183/25000000)*(radiusAt P 3) ≤ (224019112310273227831511/494434999518542425000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((17761/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((3883/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound7 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((24628183/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((4330127/5000000) : ℚ) : ℝ)*(point P domain 3).2+(((24628183/25000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((99763703/100000000) : ℚ) : ℝ)+((((24628183/25000000) : ℚ) : ℝ)-(((99763703/100000000) : ℚ) : ℝ))/((((3883/20000) : ℚ) : ℝ)-(((17761/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((17761/100000) : ℚ) : ℝ))-(((24628183/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1562 : (689514554182653837/79109599922966788000)*(P.X 0) + (689514554182653837/39554799961483394000)*(P.Y 0) + (2068543662547961511/79109599922966788000)*(P.X 1) + (-2068543662547961511/19777399980741697000)*(P.Y 1) + (-7584660096009192207/79109599922966788000)*(P.X 2) + (-689514554182653837/7910959992296678800)*(P.Y 2) + (-6205630987643884533/79109599922966788000)*(P.X 3) + (-689514554182653837/9888699990370848500)*(P.Y 3) + (-689514554182653837/11301371417566684000)*(P.X 4) + (-2068543662547961511/39554799961483394000)*(P.Y 4) + (-689514554182653837/15821919984593357600)*(P.X 5) + (-689514554182653837/19777399980741697000)*(P.Y 5) + (-2068543662547961511/79109599922966788000)*(P.X 6) + (-689514554182653837/39554799961483394000)*(P.Y 6) + (-689514554182653837/79109599922966788000)*(P.X 7) + (-38268343/100000000)*((point P domain 3).1) + (-92387953/100000000)*((point P domain 3).2) + (24951747/25000000)*(radiusAt P 3) ≤ (-10037184255636968938421/247217499759271212500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 3 := by
    have h := radius_min P 3
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨3,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 3) (radiusAt_bounds P 3).1 minimum (Z_box P (domain.1 0 (by decide)) 3)
    (show (((17761/100000) : ℚ) : ℝ)≤theta P Finset.univ 3 ∧ theta P Finset.univ 3≤(((3883/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound6 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block051.bound7 P domain⟩)
  rw [show min (data.get ⟨3,by decide⟩).first (data.get ⟨3,by decide⟩).last = ((24951747/25000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((38268343/100000000) : ℚ) : ℝ)*(point P domain 3).1-(((92387953/100000000) : ℚ) : ℝ)*(point P domain 3).2+(((24951747/25000000) : ℚ) : ℝ)*radiusAt P 3+(52170737652378/23914631173811)*((((24951747/25000000) : ℚ) : ℝ)+((((1248909/1250000) : ℚ) : ℝ)-(((24951747/25000000) : ℚ) : ℝ))/((((3883/20000) : ℚ) : ℝ)-(((17761/100000) : ℚ) : ℝ))*(theta P Finset.univ 3-(((17761/100000) : ℚ) : ℝ))-(((24951747/25000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at3 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1695 : (14295486421709879103/26736557652320698000)*(P.X 0) + (14295486421709879103/13368278826160349000)*(P.Y 0) + (42886459265129637309/26736557652320698000)*(P.X 1) + (14295486421709879103/6684139413080174500)*(P.Y 1) + (14295486421709879103/5347311530464139600)*(P.X 2) + (-14295486421709879103/2673655765232069800)*(P.Y 2) + (-128659377795388911927/26736557652320698000)*(P.X 3) + (-14295486421709879103/3342069706540087250)*(P.Y 3) + (-14295486421709879103/3819508236045814000)*(P.X 4) + (-42886459265129637309/13368278826160349000)*(P.Y 4) + (-14295486421709879103/5347311530464139600)*(P.X 5) + (-14295486421709879103/6684139413080174500)*(P.Y 5) + (-42886459265129637309/26736557652320698000)*(P.X 6) + (-14295486421709879103/13368278826160349000)*(P.Y 6) + (-14295486421709879103/26736557652320698000)*(P.X 7) + (39667667/50000000)*((point P domain 5).1) + (-30438071/50000000)*((point P domain 5).2) + (15404389/20000000)*(radiusAt P 5) ≤ (-261593052557753773064401/167103485327004362500000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨4,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((893/3125) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((5827/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound11 P domain⟩)
  rw [show min (data.get ⟨4,by decide⟩).first (data.get ⟨4,by decide⟩).last = ((15404389/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((30438071/50000000) : ℚ) : ℝ)*(point P domain 5).2+(((15404389/20000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((15404389/20000000) : ℚ) : ℝ)+((((79214053/100000000) : ℚ) : ℝ)-(((15404389/20000000) : ℚ) : ℝ))/((((5827/20000) : ℚ) : ℝ)-(((893/3125) : ℚ) : ℝ))*(theta P Finset.univ 5-(((893/3125) : ℚ) : ℝ))-(((15404389/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1698 : (16044249547817589663/21389246121856558400)*(P.X 0) + (16044249547817589663/10694623060928279200)*(P.Y 0) + (48132748643452768989/21389246121856558400)*(P.X 1) + (16044249547817589663/5347311530464139600)*(P.Y 1) + (16044249547817589663/4277849224371311680)*(P.X 2) + (-16044249547817589663/2138924612185655840)*(P.Y 2) + (-144398245930358306967/21389246121856558400)*(P.X 3) + (-16044249547817589663/2673655765232069800)*(P.Y 3) + (-16044249547817589663/3055606588836651200)*(P.X 4) + (-48132748643452768989/10694623060928279200)*(P.Y 4) + (-16044249547817589663/4277849224371311680)*(P.X 5) + (-16044249547817589663/5347311530464139600)*(P.Y 5) + (-48132748643452768989/21389246121856558400)*(P.X 6) + (-16044249547817589663/10694623060928279200)*(P.Y 6) + (-16044249547817589663/21389246121856558400)*(P.X 7) + (48296291/50000000)*((point P domain 5).1) + (-1617619/6250000)*((point P domain 5).2) + (9350451/20000000)*(radiusAt P 5) ≤ (-1467968398485109147650601/668413941308017450000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 5 := by
    have h := radius_min P 5
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨5,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 5) (radiusAt_bounds P 5).1 minimum (Z_box P (domain.1 0 (by decide)) 5)
    (show (((893/3125) : ℚ) : ℝ)≤theta P Finset.univ 5 ∧ theta P Finset.univ 5≤(((5827/20000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound10 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound11 P domain⟩)
  rw [show min (data.get ⟨5,by decide⟩).first (data.get ⟨5,by decide⟩).last = ((9350451/20000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 5).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 5).2+(((9350451/20000000) : ℚ) : ℝ)*radiusAt P 5+(52170737652378/23914631173811)*((((9350451/20000000) : ℚ) : ℝ)+((((4982759/10000000) : ℚ) : ℝ)-(((9350451/20000000) : ℚ) : ℝ))/((((5827/20000) : ℚ) : ℝ)-(((893/3125) : ℚ) : ℝ))*(theta P Finset.univ 5-(((893/3125) : ℚ) : ℝ))-(((9350451/20000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at5 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1815 : (-990557100682759023/18557753790877336000)*(P.X 0) + (-990557100682759023/9278876895438668000)*(P.Y 0) + (-2971671302048277069/18557753790877336000)*(P.X 1) + (-990557100682759023/4639438447719334000)*(P.Y 1) + (-990557100682759023/3711550758175467200)*(P.X 2) + (-2971671302048277069/9278876895438668000)*(P.Y 2) + (-990557100682759023/2651107684411048000)*(P.X 3) + (990557100682759023/2319719223859667000)*(P.Y 3) + (990557100682759023/2651107684411048000)*(P.X 4) + (2971671302048277069/9278876895438668000)*(P.Y 4) + (990557100682759023/3711550758175467200)*(P.X 5) + (990557100682759023/4639438447719334000)*(P.Y 5) + (2971671302048277069/18557753790877336000)*(P.X 6) + (990557100682759023/9278876895438668000)*(P.Y 6) + (990557100682759023/18557753790877336000)*(P.X 7) + (4330127/5000000)*((point P domain 7).1) + (-49999999/100000000)*((point P domain 7).2) + (49837541/50000000)*(radiusAt P 7) ≤ (3887973735687410919947/115985961192983350000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 7 := by
    have h := radius_min P 7
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨6,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 7) (radiusAt_bounds P 7).1 minimum (Z_box P (domain.1 0 (by decide)) 7)
    (show (((1324/3125) : ℚ) : ℝ)≤theta P Finset.univ 7 ∧ theta P Finset.univ 7≤(((859/2000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound14 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block052.bound15 P domain⟩)
  rw [show min (data.get ⟨6,by decide⟩).first (data.get ⟨6,by decide⟩).last = ((49837541/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 7).1-(((49999999/100000000) : ℚ) : ℝ)*(point P domain 7).2+(((49837541/50000000) : ℚ) : ℝ)*radiusAt P 7+(52170737652378/23914631173811)*((((24975731/25000000) : ℚ) : ℝ)+((((49837541/50000000) : ℚ) : ℝ)-(((24975731/25000000) : ℚ) : ℝ))/((((859/2000) : ℚ) : ℝ)-(((1324/3125) : ℚ) : ℝ))*(theta P Finset.univ 7-(((1324/3125) : ℚ) : ℝ))-(((49837541/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at7 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1941 : (-255558358390173633/2750182584988265000)*(P.X 0) + (-255558358390173633/1375091292494132500)*(P.Y 0) + (-766675075170520899/2750182584988265000)*(P.X 1) + (-255558358390173633/687545646247066250)*(P.Y 1) + (-255558358390173633/550036516997653000)*(P.X 2) + (-766675075170520899/1375091292494132500)*(P.Y 2) + (-255558358390173633/392883226426895000)*(P.X 3) + (-255558358390173633/343772823123533125)*(P.Y 3) + (-2300025225511562697/2750182584988265000)*(P.X 4) + (766675075170520899/1375091292494132500)*(P.Y 4) + (255558358390173633/550036516997653000)*(P.X 5) + (255558358390173633/687545646247066250)*(P.Y 5) + (766675075170520899/2750182584988265000)*(P.X 6) + (255558358390173633/1375091292494132500)*(P.Y 6) + (255558358390173633/2750182584988265000)*(P.X 7) + (48296291/50000000)*((point P domain 9).1) + (1617619/6250000)*((point P domain 9).2) + (99197761/100000000)*(radiusAt P 9) ≤ (-2378987257888956373067/17188641156176656250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 9 := by
    have h := radius_min P 9
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨7,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 9) (radiusAt_bounds P 9).1 minimum (Z_box P (domain.1 0 (by decide)) 9)
    (show (((55609/100000) : ℚ) : ℝ)≤theta P Finset.univ 9 ∧ theta P Finset.univ 9≤(((7023/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound18 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound19 P domain⟩)
  rw [show min (data.get ⟨7,by decide⟩).first (data.get ⟨7,by decide⟩).last = ((99197761/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 9).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 9).2+(((99197761/100000000) : ℚ) : ℝ)*radiusAt P 9+(52170737652378/23914631173811)*((((99589641/100000000) : ℚ) : ℝ)+((((99197761/100000000) : ℚ) : ℝ)-(((99589641/100000000) : ℚ) : ℝ))/((((7023/12500) : ℚ) : ℝ)-(((55609/100000) : ℚ) : ℝ))*(theta P Finset.univ 9-(((55609/100000) : ℚ) : ℝ))-(((99197761/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at9 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2066 : (-149495248742889159/7857664528537900000)*(P.X 0) + (-149495248742889159/3928832264268950000)*(P.Y 0) + (-448485746228667477/7857664528537900000)*(P.X 1) + (-149495248742889159/1964416132134475000)*(P.Y 1) + (-149495248742889159/1571532905707580000)*(P.X 2) + (-448485746228667477/3928832264268950000)*(P.Y 2) + (-1046466741200224113/7857664528537900000)*(P.X 3) + (-149495248742889159/982208066067237500)*(P.Y 3) + (-1345457238686002431/7857664528537900000)*(P.X 4) + (-149495248742889159/785766452853790000)*(P.Y 4) + (-1644447736171780749/7857664528537900000)*(P.X 5) + (149495248742889159/1964416132134475000)*(P.Y 5) + (448485746228667477/7857664528537900000)*(P.X 6) + (149495248742889159/3928832264268950000)*(P.Y 6) + (149495248742889159/7857664528537900000)*(P.X 7) + (38268343/100000000)*((point P domain 11).1) + (92387953/100000000)*((point P domain 11).2) + (49959453/50000000)*(radiusAt P 11) ≤ (-841504826341458807061/12277600825840468750000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨8,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((4301/6250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69391/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound23 P domain⟩)
  rw [show min (data.get ⟨8,by decide⟩).first (data.get ⟨8,by decide⟩).last = ((49959453/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-38268343/100000000) : ℚ) : ℝ)*(point P domain 11).1-(((-92387953/100000000) : ℚ) : ℝ)*(point P domain 11).2+(((49959453/50000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((4999957/5000000) : ℚ) : ℝ)+((((49959453/50000000) : ℚ) : ℝ)-(((4999957/5000000) : ℚ) : ℝ))/((((69391/100000) : ℚ) : ℝ)-(((4301/6250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((4301/6250) : ℚ) : ℝ))-(((49959453/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2067 : (255558358390173633/2750182584988265000)*(P.X 0) + (255558358390173633/1375091292494132500)*(P.Y 0) + (766675075170520899/2750182584988265000)*(P.X 1) + (255558358390173633/687545646247066250)*(P.Y 1) + (255558358390173633/550036516997653000)*(P.X 2) + (766675075170520899/1375091292494132500)*(P.Y 2) + (255558358390173633/392883226426895000)*(P.X 3) + (255558358390173633/343772823123533125)*(P.Y 3) + (2300025225511562697/2750182584988265000)*(P.X 4) + (255558358390173633/275018258498826500)*(P.Y 4) + (2811141942291909963/2750182584988265000)*(P.X 5) + (-255558358390173633/687545646247066250)*(P.Y 5) + (-766675075170520899/2750182584988265000)*(P.X 6) + (-255558358390173633/1375091292494132500)*(P.Y 6) + (-255558358390173633/2750182584988265000)*(P.X 7) + (1617619/6250000)*((point P domain 11).1) + (48296291/50000000)*((point P domain 11).2) + (99197761/100000000)*(radiusAt P 11) ≤ (5607211441803969658183/17188641156176656250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 11 := by
    have h := radius_min P 11
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨9,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 11) (radiusAt_bounds P 11).1 minimum (Z_box P (domain.1 0 (by decide)) 11)
    (show (((4301/6250) : ℚ) : ℝ)≤theta P Finset.univ 11 ∧ theta P Finset.univ 11≤(((69391/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound22 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block053.bound23 P domain⟩)
  rw [show min (data.get ⟨9,by decide⟩).first (data.get ⟨9,by decide⟩).last = ((99197761/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 11).1-(((-48296291/50000000) : ℚ) : ℝ)*(point P domain 11).2+(((99197761/100000000) : ℚ) : ℝ)*radiusAt P 11+(52170737652378/23914631173811)*((((99197761/100000000) : ℚ) : ℝ)+((((99589641/100000000) : ℚ) : ℝ)-(((99197761/100000000) : ℚ) : ℝ))/((((69391/100000) : ℚ) : ℝ)-(((4301/6250) : ℚ) : ℝ))*(theta P Finset.univ 11-(((4301/6250) : ℚ) : ℝ))-(((99197761/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at11 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2197 : (990557100682759023/18557753790877336000)*(P.X 0) + (990557100682759023/9278876895438668000)*(P.Y 0) + (2971671302048277069/18557753790877336000)*(P.X 1) + (990557100682759023/4639438447719334000)*(P.Y 1) + (990557100682759023/3711550758175467200)*(P.X 2) + (2971671302048277069/9278876895438668000)*(P.Y 2) + (990557100682759023/2651107684411048000)*(P.X 3) + (990557100682759023/2319719223859667000)*(P.Y 3) + (8915013906144831207/18557753790877336000)*(P.X 4) + (990557100682759023/1855775379087733600)*(P.Y 4) + (10896128107510349253/18557753790877336000)*(P.X 5) + (2971671302048277069/4639438447719334000)*(P.Y 5) + (12877242308875867299/18557753790877336000)*(P.X 6) + (-990557100682759023/9278876895438668000)*(P.Y 6) + (-990557100682759023/18557753790877336000)*(P.X 7) + (-49999999/100000000)*((point P domain 13).1) + (4330127/5000000)*((point P domain 13).2) + (49837541/50000000)*(radiusAt P 13) ≤ (4977554733146232912671/16569423027569050000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 13 := by
    have h := radius_min P 13
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨10,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 13) (radiusAt_bounds P 13).1 minimum (Z_box P (domain.1 0 (by decide)) 13)
    (show (((1641/2000) : ℚ) : ℝ)≤theta P Finset.univ 13 ∧ theta P Finset.univ 13≤(((10329/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound26 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound27 P domain⟩)
  rw [show min (data.get ⟨10,by decide⟩).first (data.get ⟨10,by decide⟩).last = ((49837541/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 13).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 13).2+(((49837541/50000000) : ℚ) : ℝ)*radiusAt P 13+(52170737652378/23914631173811)*((((49837541/50000000) : ℚ) : ℝ)+((((24975731/25000000) : ℚ) : ℝ)-(((49837541/50000000) : ℚ) : ℝ))/((((10329/12500) : ℚ) : ℝ)-(((1641/2000) : ℚ) : ℝ))*(theta P Finset.univ 13-(((1641/2000) : ℚ) : ℝ))-(((49837541/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at13 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2323 : (-206361352783981179/334206970654008725)*(P.X 0) + (-412722705567962358/334206970654008725)*(P.Y 0) + (-619084058351943537/334206970654008725)*(P.X 1) + (-825445411135924716/334206970654008725)*(P.Y 1) + (-206361352783981179/66841394130801745)*(P.X 2) + (-1238168116703887074/334206970654008725)*(P.Y 2) + (-206361352783981179/47743852950572675)*(P.X 3) + (-1650890822271849432/334206970654008725)*(P.Y 3) + (-1857252175055830611/334206970654008725)*(P.X 4) + (-412722705567962358/66841394130801745)*(P.Y 4) + (-2269974880623792969/334206970654008725)*(P.X 5) + (-2476336233407774148/334206970654008725)*(P.Y 5) + (-206361352783981179/25708228511846825)*(P.X 6) + (-412722705567962358/47743852950572675)*(P.Y 6) + (-619084058351943537/66841394130801745)*(P.X 7) + (-49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) + (34019163/50000000)*(radiusAt P 15) ≤ (-204499960013590842605071/41775871331751090625000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨11,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((19173/20000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12053/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound31 P domain⟩)
  rw [show min (data.get ⟨11,by decide⟩).first (data.get ⟨11,by decide⟩).last = ((34019163/50000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 15).2+(((34019163/50000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((35284923/50000000) : ℚ) : ℝ)+((((34019163/50000000) : ℚ) : ℝ)-(((35284923/50000000) : ℚ) : ℝ))/((((12053/12500) : ℚ) : ℝ)-(((19173/20000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((19173/20000) : ℚ) : ℝ))-(((34019163/50000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2326 : (-4588442461895471289/13368278826160349000)*(P.X 0) + (-4588442461895471289/6684139413080174500)*(P.Y 0) + (-13765327385686413867/13368278826160349000)*(P.X 1) + (-4588442461895471289/3342069706540087250)*(P.Y 1) + (-4588442461895471289/2673655765232069800)*(P.X 2) + (-13765327385686413867/6684139413080174500)*(P.Y 2) + (-4588442461895471289/1909754118022907000)*(P.X 3) + (-4588442461895471289/1671034853270043625)*(P.Y 3) + (-41295982157059241601/13368278826160349000)*(P.X 4) + (-4588442461895471289/1336827882616034900)*(P.Y 4) + (-50472867080850184179/13368278826160349000)*(P.X 5) + (-13765327385686413867/3342069706540087250)*(P.Y 5) + (-4588442461895471289/1028329140473873000)*(P.X 6) + (-4588442461895471289/954877059011453500)*(P.Y 6) + (-13765327385686413867/2673655765232069800)*(P.X 7) + (-39667667/50000000)*((point P domain 15).1) + (30438071/50000000)*((point P domain 15).2) + (4545221/5000000)*(radiusAt P 15) ≤ (-227352708807901054577963/83551742663502181250000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨12,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((19173/20000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((12053/12500) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block054.bound31 P domain⟩)
  rw [show min (data.get ⟨12,by decide⟩).first (data.get ⟨12,by decide⟩).last = ((4545221/5000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((39667667/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-30438071/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((4545221/5000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((23077907/25000000) : ℚ) : ℝ)+((((4545221/5000000) : ℚ) : ℝ)-(((23077907/25000000) : ℚ) : ℝ))/((((12053/12500) : ℚ) : ℝ)-(((19173/20000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((19173/20000) : ℚ) : ℝ))-(((4545221/5000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block055
