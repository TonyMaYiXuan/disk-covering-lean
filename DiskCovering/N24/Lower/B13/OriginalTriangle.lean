module

public import DiskCovering.N24.Lower.Exact.Kernels.TriangleCertificate
public import DiskCovering.Geometry.FiniteComplex.FiniteSubcomplexFilling
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

namespace DiskCovering.N24.Lower.B13.OriginalTriangle
open Geometry.Basic (cross length length_nonneg length_vsub_swap vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open Geometry.Basic.VectorAngle Geometry.Wheel.WheelTriangleGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {R : ℝ}

def corner (f : VoronoiFace d) (i : Fin n) : ℝ :=
  if hi : i∈f.val then faceAngle (⟨f,hi⟩ : IncidentFace d i) else 0

theorem corner_mem (f : VoronoiFace d) (i : Fin n) : corner f i∈Set.Icc (0:ℝ) Real.pi := by
  unfold corner
  split
  · exact angle_mem_Icc _ _
  · exact ⟨le_rfl,Real.pi_pos.le⟩

private theorem pairs {a b c : Fin n} (s : IncidentFace d a) (hf : s.val.val={a,b,c}) :
    (other s 0=b ∧ other s 1=c) ∨ (other s 0=c ∧ other s 1=b) := by
  have h (j : Fin 2) : other s j=b ∨ other s j=c := by
    have hh := other_mem s j
    rw [hf] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_left (other_ne s j)
  rcases h 0 with h₀|h₀ <;> rcases h 1 with h₁|h₁
  · exact False.elim (other_distinct s (h₀.trans h₁.symm))
  · exact Or.inl ⟨h₀,h₁⟩
  · exact Or.inr ⟨h₀,h₁⟩
  · exact False.elim (other_distinct s (h₀.trans h₁.symm))

private theorem at_triplet {f : VoronoiFace d} {a b c : Fin n}
    (hf : f.val={a,b,c}) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    corner f a=angle (vsub (d b) (d a)) (vsub (d c) (d a)) := by
  have ha : a∈f.val := by rw [hf]; simp
  rw [corner,dite_eq_left ha]
  exact faceAngle_eq_of_vertices _ hab.symm hac.symm hbc hf

theorem sum_angles (h : NormalizedCover d R) {f : VoronoiFace d} {a b c : Fin n}
    (hf : f.val={a,b,c}) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    corner f a+corner f b+corner f c=Real.pi := by
  have hf' : f.val={b,c,a} := by rw [hf]; ext i; simp; tauto
  have hf'' : f.val={c,a,b} := by rw [hf]; ext i; simp; tauto
  rw [at_triplet hf hab hac hbc,at_triplet hf' hbc hab.symm hac.symm,
    at_triplet hf'' hac.symm hbc.symm hab]
  exact Geometry.Basic.TriangleChordAngles.triangle_angle_sum (h.no_three_collinear a b c hab hbc hac)

private theorem opposite_bound (h : NormalizedCover d R) (hr : 0<R)
    {f : VoronoiFace d} {a b c : Fin n} (hf : f.val={a,b,c}) :
    length (vsub (d b) (d c))≤2*R*Real.sin (corner f a) := by
  have ha : a∈f.val := by rw [hf]; simp
  let v : IncidentFace d a := ⟨f,ha⟩
  have ho := (div_le_iff₀ (by positivity : 0<2*R)).mp (chord_ratio_le_sine h hr le_rfl v)
  rw [corner,dite_eq_left ha]
  obtain ⟨h₀,h₁⟩|⟨h₀,h₁⟩ := pairs v hf
  · simpa only [oppositeLength,h₀,h₁,mul_comm (2*R),v] using ho
  · simpa only [oppositeLength,h₀,h₁,length_vsub_swap (d c) (d b),mul_comm (2*R),v] using ho

private theorem abs_cross (u v : Point) :
    |cross u v|=length u*length v*Real.sin (angle u v) := by
  by_cases h : 0≤cross u v
  · exact (abs_of_nonneg h).trans (cross_eq_of_nonneg h)
  · rw [abs_of_neg (lt_of_not_ge h),cross_eq_of_nonpos (le_of_lt (lt_of_not_ge h)),neg_neg]

/-- All three angles use their genuine incidences on the same original
circumcircle. Either orientation of the labelled triangle is allowed. -/
theorem area_le (h : NormalizedCover d R) (hr : 0<R)
    {f : VoronoiFace d} {a b c : Fin n} (hf : f.val={a,b,c}) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤R^2*DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c) := by
  have haft : a∈f.val := by rw [hf]; simp
  let v : IncidentFace d a := ⟨f,haft⟩
  have hf' : f.val={b,c,a} := by rw [hf]; ext i; simp; tauto
  have hf'' : f.val={c,b,a} := by rw [hf]; ext i; simp; tauto
  have hb := opposite_bound h hr hf'
  have hc := opposite_bound h hr hf''
  have pos (i : Fin n) : 0≤Real.sin (corner f i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (corner_mem f i).1 (corner_mem f i).2
  have bound := Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site h v
  rw [abs_cross] at bound
  have hp : length (ray₀ v)*length (ray₁ v) =
      length (vsub (d b) (d a))*length (vsub (d c) (d a)) := by
    obtain ⟨h₀,h₁⟩|⟨h₀,h₁⟩ := pairs v hf <;> rw [ray₀,ray₁,h₀,h₁]; ring
  have ang : angle (ray₀ v) (ray₁ v) = corner f a := by rw [corner,dite_eq_left haft]; rfl
  rw [hp,ang] at bound
  have upper := mul_le_mul hc hb (length_nonneg _) (mul_nonneg (by positivity) (pos c))
  have fac := mul_le_mul_of_nonneg_right upper (pos a)
  unfold DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area
  nlinarith only [bound,fac]

/-- Apply a compact full-angle row directly to an actual normalized Voronoi
triangle. Central labels, face labels and corner prices keep the same order. -/
theorem certificate (h : NormalizedCover d R) (hr : 0<R)
    {f : VoronoiFace d} {a b c : Fin n} (hf : f.val={a,b,c}) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (C : DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.Certificate) (ok : C.check=true) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f / R^2 + (C.a.price:ℝ)*corner f a +
       (C.b.price:ℝ)*corner f b + (C.c.price:ℝ)*corner f c ≤ (C.upper:ℝ) := by
  have H := DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.certificate_sound C ok (corner_mem f a).1 (corner_mem f b).1
    (corner_mem f c).1 (sum_angles h hf hab hac hbc)
  have U := (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    (show Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c)*R^2 by
      simpa only [mul_comm (R^2)] using area_le h hr hf)
  linarith only [H,U]

/-- Vertex prices cancel over their complete original Voronoi stars. Each
nonincident corner is defined to contribute zero. -/
theorem sum_star (h : NormalizedCover d R) {i : Fin n} (hi : i∉unitBoundaryCells d) :
    (∑ f : VoronoiFace d,corner f i)=2*Real.pi := by
  classical
  have H := Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi h hi
  have he : (∑ s : IncidentFace d i,corner s.val i)=∑ s : IncidentFace d i,faceAngle s := by
    apply Finset.sum_congr rfl
    intro f _
    exact dite_eq_left f.property
  rw [←he, Geometry.FiniteComplex.FiniteCycleFilling.sum_predicate_of_zero (fun f : VoronoiFace d => i∈f.val)
    (fun f => corner f i) (fun f hf => dite_eq_right hf)] at H
  exact H

end
end DiskCovering.N24.Lower.B13.OriginalTriangle
