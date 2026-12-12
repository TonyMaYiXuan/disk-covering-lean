module

public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Radial
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles
public import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029
meta import DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029

@[expose] public section

namespace DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open DiskCovering.N25.Lower.B15.ShellChord.Physical
open scoped BigOperators

def data : List B16.Plane.Short.Sector := [
  ⟨(5/6), (49999999/100000000), (-4330127/5000000), (94829/100000), (97749/100000), (75029109/100000000), (61708531/100000000)⟩,
  ⟨(41/48), (30438071/50000000), (-39667667/50000000), (94829/100000), (97749/100000), (83016411/100000000), (71451663/100000000)⟩,
  ⟨(23/24), (48296291/50000000), (-1617619/6250000), (94829/100000), (97749/100000), (99800959/100000000), (12409561/12500000)⟩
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

theorem row2299 : (-173736095054009508621/279322892110112480000)*(P.X 0) + (-173736095054009508621/139661446055056240000)*(P.Y 0) + (-521208285162028525863/279322892110112480000)*(P.X 1) + (-173736095054009508621/69830723027528120000)*(P.Y 1) + (-173736095054009508621/55864578422022496000)*(P.X 2) + (-521208285162028525863/139661446055056240000)*(P.Y 2) + (-173736095054009508621/39903270301444640000)*(P.X 3) + (-173736095054009508621/34915361513764060000)*(P.Y 3) + (-1563624855486085577589/279322892110112480000)*(P.X 4) + (-173736095054009508621/27932289211011248000)*(P.Y 4) + (-1911097045594104594831/279322892110112480000)*(P.X 5) + (-521208285162028525863/69830723027528120000)*(P.Y 5) + (-2258569235702123612073/279322892110112480000)*(P.X 6) + (-173736095054009508621/19951635150722320000)*(P.Y 6) + (-521208285162028525863/55864578422022496000)*(P.X 7) + (-49999999/100000000)*((point P domain 15).1) + (4330127/5000000)*((point P domain 15).2) + (61708531/100000000)*(radiusAt P 15) ≤ (-4419324770565947760679897/872884037844101500000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨0,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound31 P domain⟩)
  rw [show min (data.get ⟨0,by decide⟩).first (data.get ⟨0,by decide⟩).last = ((61708531/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((49999999/100000000) : ℚ) : ℝ)*(point P domain 15).1-(((-4330127/5000000) : ℚ) : ℝ)*(point P domain 15).2+(((61708531/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((75029109/100000000) : ℚ) : ℝ)+((((61708531/100000000) : ℚ) : ℝ)-(((75029109/100000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((61708531/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2300 : (-75417679240482896343/139661446055056240000)*(P.X 0) + (-75417679240482896343/69830723027528120000)*(P.Y 0) + (-226253037721448689029/139661446055056240000)*(P.X 1) + (-75417679240482896343/34915361513764060000)*(P.Y 1) + (-75417679240482896343/27932289211011248000)*(P.X 2) + (-226253037721448689029/69830723027528120000)*(P.Y 2) + (-75417679240482896343/19951635150722320000)*(P.X 3) + (-75417679240482896343/17457680756882030000)*(P.Y 3) + (-678759113164346067087/139661446055056240000)*(P.X 4) + (-75417679240482896343/13966144605505624000)*(P.Y 4) + (-829594471645311859773/139661446055056240000)*(P.X 5) + (-226253037721448689029/34915361513764060000)*(P.Y 5) + (-980429830126277652459/139661446055056240000)*(P.X 6) + (-75417679240482896343/9975817575361160000)*(P.Y 6) + (-226253037721448689029/27932289211011248000)*(P.X 7) + (-30438071/50000000)*((point P domain 15).1) + (39667667/50000000)*((point P domain 15).2) + (71451663/100000000)*(radiusAt P 15) ≤ (-1918399367178717379220651/436442018922050750000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨1,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound31 P domain⟩)
  rw [show min (data.get ⟨1,by decide⟩).first (data.get ⟨1,by decide⟩).last = ((71451663/100000000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((30438071/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-39667667/50000000) : ℚ) : ℝ)*(point P domain 15).2+(((71451663/100000000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((83016411/100000000) : ℚ) : ℝ)+((((71451663/100000000) : ℚ) : ℝ)-(((83016411/100000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((71451663/100000000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

theorem row2305 : (-13681019473640171019/558645784220224960000)*(P.X 0) + (-13681019473640171019/279322892110112480000)*(P.Y 0) + (-41043058420920513057/558645784220224960000)*(P.X 1) + (-13681019473640171019/139661446055056240000)*(P.Y 1) + (-13681019473640171019/111729156844044992000)*(P.X 2) + (-41043058420920513057/279322892110112480000)*(P.Y 2) + (-13681019473640171019/79806540602889280000)*(P.X 3) + (-13681019473640171019/69830723027528120000)*(P.Y 3) + (-123129175262761539171/558645784220224960000)*(P.X 4) + (-13681019473640171019/55864578422022496000)*(P.Y 4) + (-150491214210041881209/558645784220224960000)*(P.X 5) + (-41043058420920513057/139661446055056240000)*(P.Y 5) + (-177853253157322223247/558645784220224960000)*(P.X 6) + (-13681019473640171019/39903270301444640000)*(P.Y 6) + (-41043058420920513057/111729156844044992000)*(P.X 7) + (-48296291/50000000)*((point P domain 15).1) + (1617619/6250000)*((point P domain 15).2) + (12409561/12500000)*(radiusAt P 15) ≤ (-348003533705200809985343/1745768075688203000000000) := by
  have minimum : (52170737652378/23914631173811)≤radiusAt P 15 := by
    have h := radius_min P 15
    norm_num [DiskCovering.N25.Lower.B15.ShellChord.Chart.U,Residual.Capacity.upper,Classification.AngularCaps.upper] at h ⊢
    exact h
  have z := B16.Plane.Short.Sector.sound _ (row_checked ⟨2,by decide⟩)
    (Z_gauge P (domain.1 0 (by decide)) 15) (radiusAt_bounds P 15).1 minimum (Z_box P (domain.1 0 (by decide)) 15)
    (show (((94829/100000) : ℚ) : ℝ)≤theta P Finset.univ 15 ∧ theta P Finset.univ 15≤(((97749/100000) : ℚ) : ℝ) by
      push_cast; exact ⟨DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound30 P domain,DiskCovering.N25.Lower.B15.ShellChord.Plane.Block029.bound31 P domain⟩)
  rw [show min (data.get ⟨2,by decide⟩).first (data.get ⟨2,by decide⟩).last = ((12409561/12500000) : ℚ) by dsimp [data]; norm_num] at z
  change -(((48296291/50000000) : ℚ) : ℝ)*(point P domain 15).1-(((-1617619/6250000) : ℚ) : ℝ)*(point P domain 15).2+(((12409561/12500000) : ℚ) : ℝ)*radiusAt P 15+(52170737652378/23914631173811)*((((99800959/100000000) : ℚ) : ℝ)+((((12409561/12500000) : ℚ) : ℝ)-(((99800959/100000000) : ℚ) : ℝ))/((((97749/100000) : ℚ) : ℝ)-(((94829/100000) : ℚ) : ℝ))*(theta P Finset.univ 15-(((94829/100000) : ℚ) : ℝ))-(((12409561/12500000) : ℚ) : ℝ))≤32/10^8 at z
  rw [DiskCovering.N25.Lower.B15.ShellChord.Plane.Angles.at15 P] at z
  push_cast at z
  norm_num at z
  linarith only [z]

end

end DiskCovering.N25.Lower.B15.ShellChord.Plane.Block035
