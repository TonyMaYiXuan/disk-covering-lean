module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(1/48), (49572243/50000000), (13052619/100000000), (49/4000), (487/10000), (99854609/100000000), (98471061/100000000)⟩,
  ⟨(1/24), (48296291/50000000), (1617619/6250000), (49/4000), (487/10000), (98296743/100000000), (9990237/10000000)⟩,
  ⟨(5/24), (1617619/6250000), (48296291/50000000), (2013/10000), (951/4000), (9990237/10000000), (98296743/100000000)⟩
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

omit domain in
theorem row1385 (_domain : P.Profile [0] none) : 24*(P.Y 7) + 16*(P.arc 7) + -1*(radiusAt P 0) ≤ (1743/3125) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨6,by decide⟩) (by decide)
  change (((-1743/3125) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 7+((24 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1386 (_domain : P.Profile [0] none) : 40*(P.Y 7) + 16*(P.arc 7) + -1*(radiusAt P 0) ≤ (815121/500000) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨7,by decide⟩) (by decide)
  change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 7+((40 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1392 (_domain : P.Profile [0] none) : 40*(P.Y 7) + 24*(P.arc 7) + -1*(radiusAt P 0) ≤ (1010033/500000) := by
  have z := shell_plane P 0 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨13,by decide⟩) (by decide)
  change (((-1010033/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 7+((40 : ℚ) : ℝ)*P.Y 7≤radiusAt P 0 at z
  push_cast at z
  linarith only [z]

theorem row1400 : (9773419901552103929/23245021500944292000)*(P.X 0) + (9773419901552103929/24905380179583170000)*(P.Y 0) + (127054458720177351077/348675322514164380000)*(P.X 1) + (9773419901552103929/29056276876180365000)*(P.Y 1) + (107507618917073143219/348675322514164380000)*(P.X 2) + (9773419901552103929/34867532251416438000)*(P.Y 2) + (9773419901552103929/38741702501573820000)*(P.X 3) + (9773419901552103929/43584415314270547500)*(P.Y 3) + (9773419901552103929/49810760359166340000)*(P.X 4) + (9773419901552103929/58112553752360730000)*(P.Y 4) + (9773419901552103929/69735064502832876000)*(P.X 5) + (9773419901552103929/87168830628541095000)*(P.Y 5) + (9773419901552103929/116225107504721460000)*(P.X 6) + (9773419901552103929/174337661257082190000)*(P.Y 6) + (9773419901552103929/348675322514164380000)*(P.X 7) + (-49572243/50000000)*((point P domain 0).1) + (-13052619/100000000)*((point P domain 0).2) + (98471061/100000000)*(radiusAt P 0) ≤ (82106640063068230773281/435844153142705475000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((49/4000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((487/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound1 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((98471061/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49572243/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((13052619/100000000) : ℚ) : ℝ)*(point P domain 0).2+(((98471061/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((99854609/100000000) : ℚ) : ℝ)+((((98471061/100000000) : ℚ) : ℝ)-(((99854609/100000000) : ℚ) : ℝ))/((((487/10000) : ℚ) : ℝ)-(((49/4000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((49/4000) : ℚ) : ℝ))-(((98471061/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row1401 : (-5040974164095788501/10331120667086352000)*(P.X 0) + (-5040974164095788501/11069057857592520000)*(P.Y 0) + (-65532664133245250513/154966810006295280000)*(P.X 1) + (-5040974164095788501/12913900833857940000)*(P.Y 1) + (-55450715805053673511/154966810006295280000)*(P.X 2) + (-5040974164095788501/15496681000629528000)*(P.Y 2) + (-5040974164095788501/17218534445143920000)*(P.X 3) + (-5040974164095788501/19370851250786910000)*(P.Y 3) + (-5040974164095788501/22138115715185040000)*(P.X 4) + (-5040974164095788501/25827801667715880000)*(P.Y 4) + (-5040974164095788501/30993362001259056000)*(P.X 5) + (-5040974164095788501/38741702501573820000)*(P.Y 5) + (-5040974164095788501/51655603335431760000)*(P.X 6) + (-5040974164095788501/77483405003147640000)*(P.Y 6) + (-5040974164095788501/154966810006295280000)*(P.X 7) + (-48296291/50000000)*((point P domain 0).1) + (-1617619/6250000)*((point P domain 0).2) + (98296743/100000000)*(radiusAt P 0) ≤ (-23012016065735273248009/96854256253934550000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 0 := by
    have h := radius_min P 0
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 0) (radiusAt_bounds P 0).1 minimum (Z_box P (domain.1 0 (by decide)) 0)
    (show (((49/4000) : ℚ) : ℝ)≤theta P Finset.univ 0 ∧ theta P Finset.univ 0≤(((487/10000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound0 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound1 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((98296743/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 0).1-(((1617619/6250000) : ℚ) : ℝ)*(point P domain 0).2+(((98296743/100000000) : ℚ) : ℝ)*radiusAt P 0+(28256106478567/23914631173811)*((((98296743/100000000) : ℚ) : ℝ)+((((9990237/10000000) : ℚ) : ℝ)-(((98296743/100000000) : ℚ) : ℝ))/((((487/10000) : ℚ) : ℝ)-(((49/4000) : ℚ) : ℝ))*(theta P Finset.univ 0-(((49/4000) : ℚ) : ℝ))-(((98296743/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at0 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

omit domain in
theorem row1584 (_domain : P.Profile [0] none) : 24*(P.X 2) + 9*(P.arc 2) + -1*(radiusAt P 4) ≤ (260857/1000000) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨3,by decide⟩) (by decide)
  change (((-260857/1000000) : ℚ) : ℝ)+((9 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1590 (_domain : P.Profile [0] none) : 24*(P.X 2) + 16*(P.arc 2) + -1*(radiusAt P 4) ≤ (1743/3125) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨6,by decide⟩) (by decide)
  change (((-1743/3125) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((24 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1591 (_domain : P.Profile [0] none) : 40*(P.X 2) + 16*(P.arc 2) + -1*(radiusAt P 4) ≤ (815121/500000) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨7,by decide⟩) (by decide)
  change (((-815121/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1597 (_domain : P.Profile [0] none) : 40*(P.X 2) + 24*(P.arc 2) + -1*(radiusAt P 4) ≤ (1010033/500000) := by
  have z := shell_plane P 2 false _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨13,by decide⟩) (by decide)
  change (((-1010033/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 2+((40 : ℚ) : ℝ)*P.X 2≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1625 (_domain : P.Profile [0] none) : 14*(P.Y 1) + 16*(P.arc 1) + -1*(radiusAt P 4) ≤ (-18837/500000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨5,by decide⟩) (by decide)
  change (((18837/500000) : ℚ) : ℝ)+((16 : ℚ) : ℝ)*P.arc 1+((14 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1629 (_domain : P.Profile [0] none) : 3*(P.Y 1) + 24*(P.arc 1) + -1*(radiusAt P 4) ≤ (45681/1000000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨9,by decide⟩) (by decide)
  change (((-45681/1000000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1630 (_domain : P.Profile [0] none) : 7*(P.Y 1) + 24*(P.arc 1) + -1*(radiusAt P 4) ≤ (76147/500000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨10,by decide⟩) (by decide)
  change (((-76147/500000) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1631 (_domain : P.Profile [0] none) : 14*(P.Y 1) + 24*(P.arc 1) + -1*(radiusAt P 4) ≤ (28419/62500) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨11,by decide⟩) (by decide)
  change (((-28419/62500) : ℚ) : ℝ)+((24 : ℚ) : ℝ)*P.arc 1+((14 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1635 (_domain : P.Profile [0] none) : 3*(P.Y 1) + 35*(P.arc 1) + -1*(radiusAt P 4) ≤ (830607/1000000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨15,by decide⟩) (by decide)
  change (((-830607/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1636 (_domain : P.Profile [0] none) : 7*(P.Y 1) + 35*(P.arc 1) + -1*(radiusAt P 4) ≤ (116077/125000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨16,by decide⟩) (by decide)
  change (((-116077/125000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 1+((7 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

omit domain in
theorem row1637 (_domain : P.Profile [0] none) : 14*(P.Y 1) + 35*(P.arc 1) + -1*(radiusAt P 4) ≤ (1209429/1000000) := by
  have z := shell_plane P 2 true _ (DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial.row_checked ⟨17,by decide⟩) (by decide)
  change (((-1209429/1000000) : ℚ) : ℝ)+((35 : ℚ) : ℝ)*P.arc 1+((14 : ℚ) : ℝ)*P.Y 1≤radiusAt P 4 at z
  push_cast at z
  linarith only [z]

theorem row1650 : (-5040974164095788501/154966810006295280000)*(P.X 0) + (-5040974164095788501/77483405003147640000)*(P.Y 0) + (-5040974164095788501/51655603335431760000)*(P.X 1) + (-5040974164095788501/38741702501573820000)*(P.Y 1) + (55450715805053673511/154966810006295280000)*(P.X 2) + (5040974164095788501/15496681000629528000)*(P.Y 2) + (5040974164095788501/17218534445143920000)*(P.X 3) + (5040974164095788501/19370851250786910000)*(P.Y 3) + (5040974164095788501/22138115715185040000)*(P.X 4) + (5040974164095788501/25827801667715880000)*(P.Y 4) + (5040974164095788501/30993362001259056000)*(P.X 5) + (5040974164095788501/38741702501573820000)*(P.Y 5) + (5040974164095788501/51655603335431760000)*(P.X 6) + (5040974164095788501/77483405003147640000)*(P.Y 6) + (5040974164095788501/154966810006295280000)*(P.X 7) + (-1617619/6250000)*((point P domain 4).1) + (-48296291/50000000)*((point P domain 4).2) + (98296743/100000000)*(radiusAt P 4) ≤ (277254316962458873723/2306053720331775000000) := by
  have minimum : (28256106478567/23914631173811)≤radiusAt P 4 := by
    have h := radius_min P 4
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 4) (radiusAt_bounds P 4).1 minimum (Z_box P (domain.1 0 (by decide)) 4)
    (show (((2013/10000) : ℚ) : ℝ)≤theta P Finset.univ 4 ∧ theta P Finset.univ 4≤(((951/4000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound8 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block026.bound9 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((98296743/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((1617619/6250000) : ℚ) : ℝ)*(point P domain 4).1-(((48296291/50000000) : ℚ) : ℝ)*(point P domain 4).2+(((98296743/100000000) : ℚ) : ℝ)*radiusAt P 4+(28256106478567/23914631173811)*((((9990237/10000000) : ℚ) : ℝ)+((((98296743/100000000) : ℚ) : ℝ)-(((9990237/10000000) : ℚ) : ℝ))/((((951/4000) : ℚ) : ℝ)-(((2013/10000) : ℚ) : ℝ))*(theta P Finset.univ 4-(((2013/10000) : ℚ) : ℝ))-(((98296743/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at4 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block032
