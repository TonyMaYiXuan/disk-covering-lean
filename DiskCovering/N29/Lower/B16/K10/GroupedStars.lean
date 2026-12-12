module

public import DiskCovering.N29.Lower.B16.K10.HighExit
public import DiskCovering.N29.Lower.Classification.OriginalFourArea
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar
meta import DiskCovering.N29.Lower.B16.K10.HighExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners tripleArea)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalScaled Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical

def loss : Nat → ℚ
  | 4 => 119/100 | 5 => 27/100 | 7 => 1/5 | 8 => 7/10 | 9 => 7/5 | _ => 0
abbrev Curve := Fin 4
def deg (t : Curve) := ![5,7,8,9] t
def coef (t : Curve) : ℚ := ![-1/2,401/1000,7071/10000,47/50] t
def intercept (t : Curve) : ℚ := ![18733/10000,91/100,327/500,12/25] t
set_option maxHeartbeats 2000000 in
theorem curves : ∀ t : Curve,B15.Classification.FifteenStarPrice.replay (coef t) (intercept t) 18 0 (22/7)=true := by native_decide

noncomputable section
private theorem line (t : Curve) {y : ℝ} (hy : y∈Set.Icc (0:ℝ) Real.pi) :
    DiskCovering.N29.Lower.Classification.FivePrice.f y ≤ (intercept t:ℝ)+(coef t:ℝ)*y := by
  have val := B15.Classification.FifteenStarPrice.replay_sound (curves t) (y:=y) (by
    constructor
    · simpa using hy.1
    · push_cast;linarith [hy.2,Real.pi_lt_d4])
  dsimp only [DiskCovering.N29.Lower.Classification.FivePrice.f]
  linarith only [val]

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
private theorem single (t : Curve) (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (hf : f∈D.labels.1) {z : Fin n} (hz : z∈f) :
    raw T d f ≤ r^2*((intercept t:ℝ)+(coef t:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z) := by
  have rp := cover_radius_pos M.covering
  have sz : (f.erase z).card=2 := by rw [Finset.card_erase_of_mem hz,(D.incidences.faces f hf).1]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp sz
  have aa := Finset.mem_erase.mp (show a∈f.erase z by rw [eq];simp)
  have bb := Finset.mem_erase.mp (show b∈f.erase z by rw [eq];simp)
  obtain ⟨ang,R,lo,hi,_,pay⟩ := DiskCovering.N29.Lower.Classification.OriginalScaled.physical (inv_pos.mpr rp) (by simp [rp.ne']) M T pos hf hz aa.2 bb.2 aa.1.symm bb.1.symm ab
  let θ := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z
  have sq : R^2≤1 := by nlinarith only [lo,hi,mul_nonneg lo (sub_nonneg.mpr hi)]
  have h := mul_le_mul_of_nonneg_right sq (DiskCovering.N29.Lower.Classification.FivePrice.f_nonneg ang)
  change (r⁻¹)^2*raw T d f≤R^2*DiskCovering.N29.Lower.Classification.FivePrice.f θ at pay
  have target := line t ang
  calc
    _ = r^2*((r⁻¹)^2*raw T d f) := by field_simp [rp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pay.trans (by simpa only [one_mul] using h)).trans target) (sq_nonneg r)

private theorem cash (t : Curve) : (deg t:ℝ)*(intercept t:ℝ)+(coef t:ℝ)*(2*Real.pi)
    ≤ (deg t:ℝ)*(faceCap:ℝ)-(loss (deg t):ℝ) := by
  fin_cases t <;> norm_num [deg,intercept,coef,loss,faceCap] <;> linarith only [Real.pi_lt_d6,Real.pi_gt_d6]

theorem star (z : Fin n) (no : z∉positiveOwners d) (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) :
    let Fs := D.labels.1.filter (fun f=>z∈f)
    (∑ f∈Fs,raw T d f) ≤ ((Fs.card:ℝ)*(faceCap:ℝ)-(loss Fs.card:ℝ))*r^2 := by
  let Fs := D.labels.1.filter (fun f=>z∈f)
  change (∑ f∈Fs,raw T d f) ≤ ((Fs.card:ℝ)*(faceCap:ℝ)-(loss Fs.card:ℝ))*r^2
  have terms := (original_degree D no).2
  change Fs.card=(neighbors D.labels.1 z).card at terms
  by_cases four : Fs.card=4
  · have paid := DiskCovering.N29.Lower.Classification.FourLink.star D M T no (terms.symm.trans four)
    rw [four]
    apply paid.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
    norm_num [loss,faceCap]
  by_cases represented : ∃t : Curve,Fs.card=deg t
  · obtain ⟨t,eq⟩ := represented
    have h := Finset.sum_le_sum (s:=Fs) fun f hf =>
      single t M T pos (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
    have ang := DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
    change ∑ f∈Fs,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z=2*Real.pi at ang
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,ang,eq] at h
    rw [eq]
    have fee := mul_le_mul_of_nonneg_right (cash t) (sq_nonneg r)
    linarith only [h,fee]
  · have missing (k : Nat) (hk : k=5 ∨ k=7 ∨ k=8 ∨ k=9) : Fs.card≠k := by
      intro h;apply represented
      rcases hk with rfl|rfl|rfl|rfl
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    have free : loss Fs.card=0 := by
      have f5:=missing 5 (by decide);have f7:=missing 7 (by decide)
      have f8:=missing 8 (by decide);have f9:=missing 9 (by decide)
      unfold loss
      split <;> simp_all
    have base := Finset.sum_le_sum (s:=Fs) fun f hf => raw_cap T M.covering (Finset.mem_filter.mp hf).1
    rw [free]
    simpa only [Finset.sum_const,nsmul_eq_mul,Rat.cast_zero,sub_zero,mul_assoc] using base

theorem grade_general (k : Nat) (F : FaceSet n) (G : Finset (Fin n))
    (M : CappedMinimum 29 n r d) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (allowed : F⊆D.labels.1) (inside : ∀ i∈G,i∉positiveOwners d ∧ ∀ f∈D.labels.1,i∈f → f∈F)
    (overlap : ∀ f∈F,(G.filter (fun i=>i∈f)).card ≤ k) :
    (∑ i∈G,(loss ((D.labels.1.filter (fun f=>i∈f)).card):ℝ))*r^2 ≤
    k*((F.card:ℝ)*(faceCap:ℝ)*r^2-∑ f∈F,raw T d f) := by
  let slack := fun f => (faceCap:ℝ)*r^2-raw T d f
  have posSlack (f) (m : f∈F) : 0 ≤ slack f := sub_nonneg.mpr (raw_cap T M.covering (allowed m))
  have atStar (i) (m : i∈G) : (loss ((D.labels.1.filter (fun f=>i∈f)).card):ℝ)*r^2 ≤ ∑ f∈F.filter (fun f=>i∈f),slack f := by
    have all : F.filter (fun f=>i∈f)=D.labels.1.filter (fun f=>i∈f) := by
      ext f;simp only [Finset.mem_filter];exact ⟨fun ⟨a,b⟩=>⟨allowed a,b⟩,fun ⟨a,b⟩=>⟨(inside i m).2 _ a b,b⟩⟩
    rw [all]
    have upper:=star i (inside i m).1 M T pos
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith only [upper]
  have lower := Finset.sum_le_sum atStar
  simp_rw [Finset.sum_filter] at lower
  rw [←Finset.sum_mul,Finset.sum_comm] at lower
  have perFace (f) (m : f∈F) : (∑ i∈G,if i∈f then slack f else 0) ≤ (k:ℝ)*slack f := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap _ m) (posSlack _ m)
  have upper := Finset.sum_le_sum perFace
  rw [←Finset.mul_sum] at upper
  exact lower.trans (by simpa [slack,Finset.sum_sub_distrib,mul_assoc] using upper)
theorem grade_cap (k : Nat) (F : FaceSet n) (G : Finset (Fin n)) (z : Fin 3 → Fin n)
    (M : CappedMinimum 29 n r d) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (allowed : F⊆D.labels.1) (inside : ∀ i : Fin 3,z i∉positiveOwners d ∧ ∀ f∈D.labels.1,z i∈f → f∈F)
    (used : ∀ i∈G,∃ j,z j=i) (overlap : ∀ f∈F,(G.filter (fun i=>i∈f)).card ≤ k) :
    (∑ i∈G,(loss ((D.labels.1.filter (fun f=>i∈f)).card):ℝ))*r^2 ≤
    k*((F.card:ℝ)*(faceCap:ℝ)*r^2-∑ f∈F,raw T d f) := by
  apply grade_general k F G M T pos allowed _ overlap
  intro i hi;obtain ⟨j,rfl⟩:=used i hi;exact inside j

theorem five_star {z : Fin n} (no : z∉positiveOwners d) (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (size : (D.labels.1.filter (fun f=>z∈f)).card=5) :
    (∑ f∈D.labels.1.filter (fun f=>z∈f),raw T d f)≤(249/40:ℝ)*r^2 := by
  let Fs:=D.labels.1.filter (fun f=>z∈f)
  have paid:=Finset.sum_le_sum (s:=Fs) fun f hf=>
    single 0 M T pos (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2
  have ang:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
  change ∑ f∈Fs,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z=2*Real.pi at ang
  change Fs.card=5 at size
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,ang,size] at paid
  apply paid.trans
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  norm_num [intercept,coef];linarith only [Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
