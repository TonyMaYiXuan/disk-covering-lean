module

public import DiskCovering.N24.Lower.B13.Degree
public import DiskCovering.N24.Lower.B13.OriginalTriangle

@[expose] public section

namespace DiskCovering.N24.Lower.B13.MultiStar
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N24.Lower.B13.OriginalTriangle Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

abbrev A₀ : ℝ := 1299039/1000000
abbrev extra : ℝ := 574230/1000000
variable {n : ℕ} {d : Fin n→Point} {R : ℝ}

private theorem height_bound (h : NormalizedCover d R) (hr : 0<R)
    (f : VoronoiFace d) {i : Fin n} (hi : i∈f.val) : area f/R^2≤height (corner f i) := by
  let v : IncidentFace d i := ⟨f,hi⟩
  rw [corner,dite_eq_left hi]
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [height,mul_comm (R^2)] using
    (Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site h v).trans (Geometry.UnitDiskVoronoi.VoronoiStarArea.one_triangle h v)

private theorem base (h : NormalizedCover d R) (hr : 0<R) (f : VoronoiFace d) :
    area f/R^2≤A₀ := (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    ((DiskCovering.N24.Lower.B14.original_face_area_le h f).trans (mul_le_mul_of_nonneg_right
      (DiskCovering.N24.Lower.B14.coarse_A.trans (by norm_num [A₀])) (sq_nonneg R)))

def flag (s : Finset (Fin n)) (i : Fin n) : ℝ := if i∈s then 1 else 0

def mass (s : Finset (Fin n)) (f : VoronoiFace d) : ℝ := ∑ i∈f.val,flag s i*corner f i

def count (s : Finset (Fin n)) (f : VoronoiFace d) : ℝ := ∑ i∈f.val,flag s i

/-- The same selected vertex is charged once in each genuine face. The
two-selected row uses the complementary corner of that triangle. -/
theorem charged_with_saving (h : NormalizedCover d R) (hr : 0<R) (s : Finset (Fin n)) (f : VoronoiFace d) :
    area f/R^2+mass s f/2+(if count s f=2 then 544/10000 else 0) ≤ A₀+extra*count s f := by
  let a := f.labels 0
  let b := f.labels 1
  let c := f.labels 2
  have ab : a≠b := f.labels.injective.ne (by decide)
  have ac : a≠c := f.labels.injective.ne (by decide)
  have bc : b≠c := f.labels.injective.ne (by decide)
  have faces : f.val={a,b,c} := by
    ext i
    simpa only [Finset.mem_insert,Finset.mem_singleton] using f.mem_iff_labels i
  have H := sum_angles h faces ab ac bc
  have pos (i : Fin n) (hi : i∈f.val) : area f/R^2+corner f i/2 ≤1873268/1000000 := by
    linarith only [height_bound h hr f hi,DiskCovering.N24.Lower.B13.Degree.positive_height (corner_mem f i)]
  have neg (i : Fin n) (hi : i∈f.val) : area f/R^2-corner f i/2 ≤822291/1000000 := by
    linarith only [height_bound h hr f hi,DiskCovering.N24.Lower.B13.Degree.negative_height (corner_mem f i)]
  have p₁ := pos a (f.labels_mem 0)
  have p₂ := pos b (f.labels_mem 1)
  have p₃ := pos c (f.labels_mem 2)
  have n₁ := neg a (f.labels_mem 0)
  have n₂ := neg b (f.labels_mem 1)
  have n₃ := neg c (f.labels_mem 2)
  have hb := base h hr f
  simp only [mass,count,faces,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    ab,ac,bc,or_self,not_false_eq_true,Finset.sum_singleton]
  by_cases ha : a∈s <;> by_cases hb' : b∈s <;> by_cases hc : c∈s <;>
    simp [flag, ha, hb', hc] <;>
    norm_num [A₀,extra] at * <;> linarith only [H,p₁,p₂,p₃,n₁,n₂,n₃,hb,Real.pi_lt_d20]

theorem charged (h : NormalizedCover d R) (hr : 0<R) (s : Finset (Fin n)) (f : VoronoiFace d) :
    area f/R^2+mass s f/2 ≤ A₀+extra*count s f := by
  have H := charged_with_saving h hr s f
  split at H <;> linarith only [H]

private theorem total_mass (h : NormalizedCover d R) (s : Finset (Fin n))
    (hi : ∀ i∈s,i∉unitBoundaryCells d) :
    (∑ f : VoronoiFace d,mass s f)=s.card*(2*Real.pi) := by
  have join (f : VoronoiFace d) : mass s f=∑ i∈s,corner f i := by
    unfold mass
    calc
      _ = ∑ i,flag s i*corner f i := Finset.sum_subset (Finset.subset_univ _)
        (fun i _ ni => by simp [corner,ni])
      _ = ∑ i∈s,corner f i := by
        simp only [flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
        simp
  simp_rw [join]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i∈s,2*Real.pi := Finset.sum_congr rfl (fun i hsi => sum_star h (hi i hsi))
    _ = _ := by simp [nsmul_eq_mul]

private theorem total_count (h : NormalizedCover d R) (s : Finset (Fin n))
    (hi : ∀ i∈s,i∉unitBoundaryCells d) (hd : ∀ i∈s,(neighbors d i).card=5) :
    (∑ f : VoronoiFace d,count s f)=s.card*5 := by
  have join (f : VoronoiFace d) : count s f=∑ i∈s,if i∈f.val then (1:ℝ) else 0 := by
    classical
    unfold count flag
    simp only [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Finset.inter_comm]
  have fiber (i : Fin n) (hsi : i∈s) : (∑ f : VoronoiFace d,if i∈f.val then (1:ℝ) else 0)=5 := by
    have H := incident_card_eq_neighbor_card h (hi i hsi)
    have hs : (Finset.univ.filter (fun f : VoronoiFace d => i∈f.val)).card=5 := by
      change Fintype.card {f : VoronoiFace d // i∈f.val} = _ at H
      rw [Fintype.card_subtype] at H
      exact H.trans (hd i hsi)
    simp only [←Finset.sum_filter,Finset.sum_const,hs,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  simp_rw [join]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i∈s,(5:ℝ) := Finset.sum_congr rfl (fun i hsi => fiber i hsi)
    _ = _ := by simp [nsmul_eq_mul]

/-- This bound charges arbitrary overlapping selected five-valent stars,
including two or three selected corners on the very same original face. -/
theorem at_most_two {m : ℕ} {T : ℝ} (D : RadialStrictVoronoiCover m T)
    (hR : T≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (s : Finset (Fin D.m))
    (hi : ∀ i∈s,i∉unitBoundaryCells D.center) (hd : ∀ i∈s,(neighbors D.center i).card=5) :
    s.card≤2 := by
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at hf
  have hsize : Fintype.card (VoronoiFace D.center)=33 := by rw [Fintype.card_coe]; omega
  let i : Fin D.B := ⟨0,D.boundary.count_pos⟩
  have hr := (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos i)
    ((D.halfArc_lt_pi_div_six i).trans (by linarith [Real.pi_pos]))).trans_le (D.halfArc_sine_le i)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => charged D.normalizedCover hr s f)
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    total_mass D.normalizedCover s hi,total_count D.normalizedCover s hi hd,Finset.sum_const,
    Finset.card_univ,hsize,nsmul_eq_mul,Nat.cast_ofNat] at H
  have sharp := (lt_div_iff₀ (sq_pos_of_pos hr)).mpr (Minimality.B13OwnerArea.sharp_area_actual D hR hb)
  by_contra! bad
  have h3 : (3:ℝ)≤s.card := by exact_mod_cast (show 3≤s.card by omega)
  have cash : 27/100 ≤ Real.pi-5*extra := by dsimp [extra]; linarith only [Real.pi_gt_d20]
  have cost := mul_le_mul h3 cash (by norm_num : (0:ℝ)≤27/100) (Nat.cast_nonneg s.card)
  dsimp only [A₀,extra] at H cost
  nlinarith only [sharp,H,cost]

/-- Two genuine full stars of valence five cannot share an edge. Each of
the two distinct original faces containing that edge earns the tighter
two-selected-vertices payment from its complementary third angle. -/
theorem nonadjacent {m : ℕ} {T : ℝ} (D : RadialStrictVoronoiCover m T)
    (hR : T≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) {i j : Fin D.m}
    (hi : i∉unitBoundaryCells D.center) (hj : j∉unitBoundaryCells D.center)
    (di : (neighbors D.center i).card=5) (dj : (neighbors D.center j).card=5) :
    j∉neighbors D.center i := by
  intro edge
  have ij := (mem_neighbors.mp edge).1
  obtain ⟨f,fi,fj⟩ := neighbor_has_face D.normalizedCover hi edge
  obtain ⟨g,gf,gi,gj⟩ := interior_edge_second_face D.normalizedCover hi f fi fj ij
  let s : Finset (Fin D.m) := {i,j}
  have sc : s.card=2 := by simp [s,ij]
  have si (k) (hk : k∈s) : k∉unitBoundaryCells D.center := by
    rcases (show k=i ∨ k=j by simpa [s] using hk) with rfl | rfl <;> assumption
  have sd (k) (hk : k∈s) : (neighbors D.center k).card=5 := by
    rcases (show k=i ∨ k=j by simpa [s] using hk) with rfl | rfl <;> assumption
  have two (t : VoronoiFace D.center) (ti : i∈t.val) (tj : j∈t.val) : count s t=2 := by
    have ss : s⊆t.val := Finset.insert_subset ti (Finset.singleton_subset_iff.mpr tj)
    simp only [count,flag,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ss,Finset.sum_const,sc,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  let saved (t : VoronoiFace D.center) : ℝ := if count s t=2 then 544/10000 else 0
  have bonus : 2*(544/10000)≤∑ t : VoronoiFace D.center,saved t := by
    have H := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({g,f} : Finset (VoronoiFace D.center))) (f:=saved)
      (fun t _ _ => by dsimp only [saved]; split <;> norm_num)
    have e : (2:ℝ)*(544/10000) = 544/10000 + 544/10000 := by ring
    rw [e]
    simpa [saved,gf,two f fi fj,two g gi gj] using H
  have hf := Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at hf
  have hsize : Fintype.card (VoronoiFace D.center)=33 := by rw [Fintype.card_coe]; omega
  let v : Fin D.B := ⟨0,D.boundary.count_pos⟩
  have hr := (Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos v)
    ((D.halfArc_lt_pi_div_six v).trans (by linarith [Real.pi_pos]))).trans_le (D.halfArc_sine_le v)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => charged_with_saving D.normalizedCover hr s t)
  change (∑ t : VoronoiFace D.center,(area t/D.rho^2+mass s t/2+saved t))≤_ at H
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    total_mass D.normalizedCover s si,total_count D.normalizedCover s si sd,Finset.sum_const,
    Finset.card_univ,hsize,sc,nsmul_eq_mul,Nat.cast_ofNat] at H
  have sharp := (lt_div_iff₀ (sq_pos_of_pos hr)).mpr (Minimality.B13OwnerArea.sharp_area_actual D hR hb)
  norm_num only [A₀,extra] at H
  linarith only [sharp,H,bonus,Real.pi_gt_d20]

end
end DiskCovering.N24.Lower.B13.MultiStar
