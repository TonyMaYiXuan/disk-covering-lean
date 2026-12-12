module

public import DiskCovering.N24.Lower.Candidate.Bernstein.KernelForm
public import DiskCovering.N24.Lower.Candidate.CenterBalance

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.Bernstein
open Geometry.Basic (length)
open scoped BigOperators
open DiskCovering.Energy.Simplex.QuinticSimplex DiskCovering.Energy.Analytic.CosinePolynomial DiskCovering.Energy.Harmonic.HarmonicFourier
noncomputable section

private def avg (x : Anchor → ℝ) (f : Index → ℝ) : ℝ :=
  average5 x (fun i j k l m => f (tuple i j k l m))

private theorem avg_linear (x : Anchor → ℝ) (f g : Index → ℝ) (a b : ℝ) :
    avg x (fun v => a*f v+b*g v) = a*avg x f + b*avg x g := by
  unfold avg
  rw [average5_add,average5_smul,average5_smul]

private theorem avg_const (x : Anchor → ℝ) (hs : ∑ j,x j=1) (c : ℝ) :
    avg x (fun _ => c)=c := average5_const x hs c

private theorem avg_le (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (f g : Index → ℝ) (h : ∀ v,f v≤g v) :
    avg x f≤avg x g := average5_mono x hx _ _ (fun _ _ _ _ _ => h _)

private theorem avg_list {α : Type*} (x : Anchor → ℝ) (L : List α) (f : α → Index → ℝ) :
    avg x (fun v => (L.map (fun m => f m v)).sum) = (L.map (fun m => avg x (f m))).sum := by
  induction L with
  | nil => simp [avg,average5]
  | cons m L ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold avg at ih ⊢
    rw [average5_add,ih]

private theorem map_le {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ m∈L,f m≤g m) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h m (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun m => f m-g m)).sum=(L.map f).sum-(L.map g).sum := by
  induction L with
  | nil => simp
  | cons m L ih => simp [ih]; ring

private theorem avg_low (m : HessianMode) (hm : m∈hModes) (base : ℝ)
    (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) :
    avg x (fun v => lowValue m.value (trigAt source v m.phase)) - (deltaQ m.value:ℝ) ≤
      -(coeff m:ℝ)*Real.cos (modePhase m (DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i))) := by
  have ok := List.all_eq_true.mp checked_rounded.1 m hm
  have h := (abs_le.mp (averaged_error hm ok x hx hs)).1
  have lo : avg x (fun v => lowValue m.value (trigAt source v m.phase)) =
      avg x (fun v => roundedValue m.value (trigAt source v m.phase))-(m.value.error:ℝ)/10^10 := by
    have a := avg_linear x (fun v => roundedValue m.value (trigAt source v m.phase))
      (fun _ => (m.value.error:ℝ)/10^10) 1 (-1)
    rw [avg_const x hs ((m.value.error : ℝ) / 10^10)] at a
    simpa only [low_eq, one_mul, neg_one_mul, sub_eq_add_neg] using a
  rw [lo,phase_lift m hm _ _ hs]
  push_cast at h
  unfold avg
  linarith only [h]

theorem simplex_second (base : ℝ) (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1)
    (h : Anchor → ℝ) (hz : h 0=0) :
    (∑ i,h i^2)/20000 ≤ second rawFrequencyReal (trueCoefficients criticalWeight exactResponse radius)
      (DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i)) h := by
  let θ := DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i)
  let power := fun m => (modePhase m h)^2
  let norm := ∑ i,h i^2
  have normpos : 0≤norm := Finset.sum_nonneg fun i _ => sq_nonneg _
  let F := fun (m : HessianMode) v => lowValue m.value (trigAt source v m.phase)*power m
  let E := fun (m : HessianMode) => (deltaQ m.value:ℝ)*(frequencyNorm m:ℝ)*norm
  let H := fun (m : HessianMode) => -(coeff m:ℝ)*Real.cos (modePhase m θ)*power m
  have perMode (m : HessianMode) (hm : m∈hModes) : avg x (F m)-E m≤ H m := by
    have firstBound := mul_le_mul_of_nonneg_right (avg_low m hm base x hx hs) (sq_nonneg (modePhase m h))
    have he := mul_le_mul_of_nonneg_left (mode_power m h hz)
      (show 0≤(deltaQ m.value:ℝ) by unfold deltaQ uScale tScale; positivity)
    have eq : avg x (F m)=avg x (fun v => lowValue m.value (trigAt source v m.phase))*power m := by
      unfold F avg
      simp_rw [mul_comm _ (power m),average5_smul]
    rw [eq]
    dsimp [E,H,power,norm,θ] at *
    linarith
  have sum := map_le hModes _ _ perMode
  rw [map_sub,← avg_list] at sum
  have he : (hModes.map E).sum=(boundH:ℝ)*norm := by
    simp only [E, boundH, List.sum_map_mul_right, Rat.cast_list_sum, List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    exact (Rat.cast_mul _ _).symm
  rw [he] at sum
  have lower := avg_le x hx (fun _ => (1/10000:ℝ)*norm)
    (fun v => (hModes.map (fun m => F m v)).sum) (fun v => rank_lower v h hz)
  rw [avg_const x hs] at lower
  have budget : (boundH:ℝ)≤4/100000 := by
    have b := (Rat.cast_le (K := ℝ)).mpr checked_budgets.1
    norm_num at b ⊢
    exact b
  have bound := mul_le_mul_of_nonneg_right budget normpos
  have hot := (abs_le.mp (true_curvature_error θ h)).1
  rw [grouped_second] at hot
  change _ ≤ second rawFrequencyReal (trueCoefficients criticalWeight exactResponse radius) θ h -
    (hModes.map H).sum at hot
  change norm/20000 ≤ _
  linarith

private theorem scalar_freq_of_mem {p : HessianMode × ScalarMode} (h : p∈scalarRows) :
    p.1∈hModes :=
  (List.mem_filter.mp (List.of_mem_zip h).1).1

private theorem avg_high (p : HessianMode × ScalarMode) (hp : p∈scalarRows) (e : Rod)
    (base : ℝ) (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) :
    let r := p.2.rods.getD e.val ⟨0,0,0⟩
    (rodCoeff p.1 e:ℝ)*Real.cos (modePhase p.1 (DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i))) ≤
    avg x (fun v => highValue r (trigAt source v p.1.phase))+(deltaQ r:ℝ) := by
  let r := p.2.rods.getD e.val ⟨0,0,0⟩
  have ok := List.all_eq_true.mp (List.all_eq_true.mp checked_rounded.2 p hp) e (List.mem_finRange e)
  have hm := scalar_freq_of_mem hp
  have h := (abs_le.mp (averaged_error hm ok x hx hs)).2
  have hi : avg x (fun v => highValue r (trigAt source v p.1.phase)) =
      avg x (fun v => roundedValue r (trigAt source v p.1.phase))+(r.error:ℝ)/10^10 := by
    have a := avg_linear x (fun v => roundedValue r (trigAt source v p.1.phase))
      (fun _ => (r.error:ℝ)/10^10) 1 1
    rw [avg_const x hs ((r.error : ℝ) / 10^10)] at a
    simpa only [high_eq, one_mul] using a
  dsimp only
  rw [phase_lift p.1 hm _ _ hs,hi]
  unfold avg
  linarith only [h]

theorem simplex_rod (base : ℝ) (x : Anchor → ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) (e : Rod) :
    let θ := DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i)
    sqDist (harmonic exactResponse θ (edges e).1) (harmonic exactResponse θ (edges e).2) ≤ (9/2)*radius^2 := by
  let θ := DiskCovering.N24.Lower.Candidate.GapChart.lift base (fun i => DiskCovering.N24.Lower.Candidate.GapChart.cap-DiskCovering.N24.Lower.Candidate.GapChart.deficit*x i)
  let F := fun (p : HessianMode × ScalarMode) v =>
    highValue (p.2.rods.getD e.val ⟨0,0,0⟩) (trigAt source v p.1.phase)
  let H := fun (m : HessianMode) => (rodCoeff m e:ℝ)*Real.cos (modePhase m θ)
  have h := map_le scalarRows (fun p => H p.1) _
    (fun p hp => avg_high p hp e base x hx hs)
  have eqF : scalarRows.map Prod.fst=scalarFrequencyRows := by
    have len : scalarFrequencyRows.length=source.scalar.toList.length := by simpa using congrArg List.length scalar_phases
    exact List.map_fst_zip (by omega)
  have ht : (scalarRows.map (fun p => H p.1)).sum=DiskCovering.Energy.Harmonic.HarmonicFourier.quadratic (rows proposal e) θ := by
    rw [grouped_rod,←eqF,List.map_map]
    rfl
  rw [ht,List.sum_map_add,←avg_list] at h
  have lim := avg_le x hx (fun v => (scalarRows.map (fun p => F p v)).sum) (fun _ => (2707:ℝ)/10000)
      (fun v => rank_upper v e)
  rw [avg_const x hs] at lim
  have budget : (boundX e:ℝ)≤1/1000000 := by
    have b := (Rat.cast_le (K := ℝ)).mpr (checked_budgets.2 e)
    norm_num at b ⊢
    exact b
  have sumE : (scalarRows.map (fun p => (deltaQ (p.2.rods.getD e.val ⟨0,0,0⟩):ℝ))).sum=(boundX e:ℝ) := by
    simp only [boundX, Rat.cast_list_sum, List.map_map]
    rfl
  rw [sumE] at h
  have er := (abs_le.mp (rod_error proposal model_checked θ e)).2
  have hr := Upper.radius_mem.1
  have bound : (2707:ℝ)/10000+1/1000000+1/10^11 ≤ (9/2)*(Upper.radiusBox.lo:ℝ) := by
    norm_num [Upper.radiusBox]
  rw [DiskCovering.N24.Root.radius_sq]
  linarith

theorem whole_simplex : WholeSimplex exactResponse := ⟨simplex_rod,simplex_second⟩

theorem physical_lower {ρ : ℝ} (z : Physical ρ) : radius≤ρ := lower_of_simplex whole_simplex z

end
end DiskCovering.N24.Lower.Candidate.Bernstein
