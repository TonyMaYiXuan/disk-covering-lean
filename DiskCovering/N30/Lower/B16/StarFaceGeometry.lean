module

public import DiskCovering.N30.Lower.B16.StarAngleSupport
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation

@[expose] public section

namespace DiskCovering.N30.Lower.B16.StarFaceGeometry
open Geometry.Basic (cross length length_vsub_swap vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.B16.StarAngleSupport Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}

def vertexAngle (z a b : Point) : ℝ := angle (vsub a z) (vsub b z)

def angleAt (z : Fin n) (f : VoronoiFace c) : ℝ :=
  if hz : z ∈ f.val then faceAngle (⟨f,hz⟩ : IncidentFace c z) else 0

def area (f : VoronoiFace c) (u : ℝ) : ℝ :=
  |orient (c (f.labels 0)) (c (f.labels 1)) (c (f.labels 2))| / (2*u^2)

def star (c : Fin n → Point) (z : Fin n) : Finset (VoronoiFace c) :=
  Finset.univ.filter (fun f => z ∈ f.val)

@[simp] theorem mem_star (f : VoronoiFace c) (z : Fin n) : f ∈ star c z ↔ z ∈ f.val := by
  simp [star]

theorem named_angle {f : VoronoiFace c} {z a b : Fin n}
    (hz : z ∈ f.val) (ha : a ∈ f.val) (hb : b ∈ f.val)
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) :
    angleAt z f = vertexAngle (c z) (c a) (c b) := by
  let g : IncidentFace c z := ⟨f,hz⟩
  have mem (p : Fin n) (hp : p ∈ f.val) (hn : z ≠ p) :
      p = other g 0 ∨ p = other g 1 := by
    change p ∈ g.val.val at hp
    rw [face_eq g] at hp
    simpa only [Finset.mem_insert, Finset.mem_singleton, Ne.symm hn, false_or] using hp
  rw [angleAt, dite_eq_left hz]
  change angle (vsub (c (other g 0)) (c z)) (vsub (c (other g 1)) (c z)) = _
  rcases mem a ha hza with rfl | rfl <;> rcases mem b hb hzb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact angle_symm _ _
  · exact (hab rfl).elim

theorem named_area {f : VoronoiFace c} {z a b : Fin n}
    (hz : z ∈ f.val) (ha : a ∈ f.val) (hb : b ∈ f.val)
    (hza : z ≠ a) (hzb : z ≠ b) (hab : a ≠ b) :
    area f r = |orient (c z) (c a) (c b)| / (2*r^2) := by
  let p := c (f.labels 0)
  let q := c (f.labels 1)
  let s := c (f.labels 2)
  have h1 := orient_rotate p q s
  have h2 := orient_rotate q s p
  have h3 := orient_swap p q s
  have h4 := orient_rotate p s q
  have h5 := orient_rotate s q p
  change |orient p q s| / _ = _
  rcases (f.mem_iff_labels z).mp hz with rfl | rfl | rfl <;>
    rcases (f.mem_iff_labels a).mp ha with rfl | rfl | rfl <;>
    rcases (f.mem_iff_labels b).mp hb with rfl | rfl | rfl <;>
    first | exact (hza rfl).elim | exact (hzb rfl).elim | exact (hab rfl).elim |
      simp_all only [p,q,s,abs_neg]

theorem circle_area {p q s o : Point} {R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hRr : R ≤ r)
    (hp : sqDist p o = R^2) (hq : sqDist q o = R^2) (hs : sqDist s o = R^2)
    (hne : orient p q s ≠ 0) :
    |orient p q s|/(2*r^2) ≤ faceSupport (vertexAngle p q s) := by
  let A := vertexAngle p q s
  let B := vertexAngle q s p
  let C := vertexAngle s p q
  have hsum : A+B+C=Real.pi := Geometry.Basic.TriangleChordAngles.triangle_angle_sum hne
  have hqr := Geometry.Basic.TriangleChordAngles.actual_sine hR hq hs hp
    (show orient q s p ≠ 0 by rwa [orient_rotate p q s])
  have hsr := Geometry.Basic.TriangleChordAngles.actual_sine hR hs hp hq
    (show orient s p q ≠ 0 by rwa [orient_rotate q s p, orient_rotate p q s])
  change length (vsub s p) = 2*R*Real.sin B at hqr
  change length (vsub p q) = 2*R*Real.sin C at hsr
  rw [length_vsub_swap p q] at hsr
  have hd : |orient p q s| = length (vsub q p) * length (vsub s p) * Real.sin A := by
    by_cases h : 0 ≤ orient p q s
    · rw [abs_of_nonneg h]
      exact cross_eq_of_nonneg h
    · rw [abs_of_neg (lt_of_not_ge h)]
      change -(cross (vsub q p) (vsub s p)) =
        length (vsub q p) * length (vsub s p) * Real.sin (angle (vsub q p) (vsub s p))
      rw [cross_eq_of_nonpos (le_of_lt (lt_of_not_ge h)), neg_neg]
  have hSin (z a b : Point) : 0 ≤ Real.sin (vertexAngle z a b) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2
  have hA : 0 ≤ Real.sin A := hSin _ _ _
  have hB : 0 ≤ Real.sin B := hSin _ _ _
  have hC : 0 ≤ Real.sin C := hSin _ _ _
  have hand := Real.two_mul_sin_mul_sin B C
  rw [show B+C=Real.pi-A by linarith,Real.cos_pi_sub] at hand
  have hp2 : 2*Real.sin B*Real.sin C ≤ 1+Real.cos A := by
    linarith only [hand,Real.cos_le_one (B-C)]
  have hscale := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hR hRr)
    (mul_nonneg (mul_nonneg hA hB) hC)
  have hbound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp2 hA) (sq_nonneg r)
  rw [hd,hqr,hsr]
  unfold faceSupport
  change _ ≤ Real.sin A * (1 + Real.cos A)
  apply (div_le_iff₀ (by positivity : 0 < 2*r^2)).mpr
  linarith only [hscale,hbound]

theorem face_bound (h : NormalizedCover c r) (hr : 0 < r) {z : Fin n}
    (f : VoronoiFace c) (hz : z ∈ f.val) : area f r ≤ faceSupport (angleAt z f) := by
  let g : IncidentFace c z := ⟨f,hz⟩
  have hz0 := (other_ne g 0).symm
  have hz1 := (other_ne g 1).symm
  have hab := other_distinct g
  rw [named_area hz (other_mem g 0) (other_mem g 1) hz0 hz1 hab,
    named_angle hz (other_mem g 0) (other_mem g 1) hz0 hz1 hab]
  obtain ⟨hR,hRr⟩ := radius_bound h g
  obtain ⟨hp,hq,hs⟩ := face_equidistances h g
  exact circle_area hr hR hRr hp hq hs (face_cross_ne h g)

theorem angle_domain {z : Fin n} {f : VoronoiFace c} (hz : z∈f.val) :
    angleAt z f ∈ Set.Icc 0 Real.pi := by
  rw [angleAt,dite_eq_left hz]
  exact angle_mem_Icc _ _

theorem remaining {z w : Fin n} (h : NormalizedCover c r) {f : VoronoiFace c}
    (hz : z ∈ f.val) (hw : w ∈ f.val) (hn : z ≠ w) :
    ∃ v ∈ f.val, angleAt z f + angleAt w f + angleAt v f = Real.pi := by
  let g : IncidentFace c z := ⟨f,hz⟩
  have obtainThird : ∃ v ∈ f.val, z≠v ∧ w≠v := by
    by_cases h0 : w = other g 0
    · exact ⟨other g 1,other_mem g 1,(other_ne g 1).symm,by simpa only [h0] using other_distinct g⟩
    · exact ⟨other g 0,other_mem g 0,(other_ne g 0).symm,h0⟩
  obtain ⟨v,hv,hzv,hwv⟩ := obtainThird
  refine ⟨v,hv,?_⟩
  rw [named_angle hz hw hv hn hzv hwv,
    named_angle hw hv hz hwv hn.symm hzv.symm,
    named_angle hv hz hw hzv.symm hwv.symm hn]
  exact Geometry.Basic.TriangleChordAngles.triangle_angle_sum (h.no_three_collinear z w v hn hwv hzv)

theorem all_angles {z : Fin n} (h : NormalizedCover c r) (hz : z ∉ unitBoundaryCells c)
    {S : Finset (VoronoiFace c)} (hS : star c z ⊆ S) :
    ∑ f ∈ S, angleAt z f = 2*Real.pi := by
  have hh := Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi h hz
  calc
    _ = ∑ f ∈ star c z, angleAt z f := (Finset.sum_subset hS
      (by
        intro f _ hf
        have hn : z ∉ f.val := fun hm => hf ((mem_star f z).mpr hm)
        simp [angleAt,hn])).symm
    _ = ∑ f : IncidentFace c z, angleAt z f.val :=
      Finset.sum_subtype (star c z) (fun f => mem_star f z) (angleAt z)
    _ = ∑ f : IncidentFace c z, faceAngle f := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [angleAt,dite_eq_left f.property]
    _ = _ := hh

theorem star_card (h : NormalizedCover c r) {z : Fin n} (hz : z ∉ unitBoundaryCells c) :
    (star c z).card = (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card := by
  have h1 : (∑ _f ∈ star c z, 1 : ℕ) = ∑ _f : IncidentFace c z, 1 :=
    Finset.sum_subtype (star c z) (fun f => mem_star f z) (fun _ => 1)
  simpa using h1.trans (by simpa using incident_card_eq_neighbor_card h hz)

end
end DiskCovering.N30.Lower.B16.StarFaceGeometry
