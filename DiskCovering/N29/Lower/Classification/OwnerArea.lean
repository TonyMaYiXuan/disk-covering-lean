module

public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.N29.Lower.Classification.WeakDiagram

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators
noncomputable section

/-- Rational upper bound for twice the signed area of a triangle whose
three actual sites have a common witness in their radius-r disks. -/
theorem triangle_shoelace_sharp {r : ℝ} (w a b c : Point)
    (ha : sqDist w a ≤ r^2) (hb : sqDist w b ≤ r^2) (hc : sqDist w c ≤ r^2) :
    cross a b + cross b c + cross c a ≤ (25980762114/10000000000 : ℝ)*r^2 := by
  let e := sqDist a b
  let g := sqDist b c
  let k := sqDist c a
  let s := e+g+k
  let A := cross a b+cross b c+cross c a
  have centroid : s+(a.1+b.1+c.1-3*w.1)^2+(a.2+b.2+c.2-3*w.2)^2 =
      3*(sqDist w a+sqDist w b+sqDist w c) := by dsimp [s,e,g,k,sqDist]; ring
  have hs : s ≤ 9*r^2 := by
    linarith only [centroid,ha,hb,hc,sq_nonneg (a.1+b.1+c.1-3*w.1),sq_nonneg (a.2+b.2+c.2-3*w.2)]
  have hs0 : 0 ≤ s := by dsimp [s,e,g,k,sqDist]; positivity
  have hsq := pow_le_pow_left₀ hs0 hs 2
  have disc : s^2-12*A^2=2*((e-g)^2+(g-k)^2+(k-e)^2) := by
    dsimp [s,e,g,k,A,cross,sqDist]; ring
  have ha2 : 12*A^2 ≤ s^2 := by linarith only [disc,sq_nonneg (e-g),sq_nonneg (g-k),sq_nonneg (k-e)]
  change A ≤ _
  by_contra hn
  have hpos : (0 : ℝ) ≤ (25980762114/10000000000)*r^2 := by positivity
  have hl := mul_self_lt_mul_self hpos (lt_of_not_ge hn)
  nlinarith only [hsq,ha2,hl,sq_nonneg (r^2)]

theorem triangle_shoelace_le {r : ℝ} (w a b c : Point)
    (ha : sqDist w a ≤ r^2) (hb : sqDist w b ≤ r^2) (hc : sqDist w c ≤ r^2) :
    cross a b + cross b c + cross c a ≤ (26/10 : ℝ)*r^2 := by
  exact (triangle_shoelace_sharp w a b c ha hb hc).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg r))

theorem face_shoelace_le {n : ℕ} {d : Fin n → Point} {σ : ℝ}
    (h : NormalizedCover d σ) (f : VoronoiFace d) :
    (∑ e ∈ directedEdges (positiveTriangle f),cross (d e.1) (d e.2)) ≤ (26/10 : ℝ)*σ^2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hm (v) (hv : v∈t.vertices) : sqDist f.witness (d v) ≤ σ^2 :=
    cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ ((positiveTriangle_vertices f) ▸ hv))
  have bound := triangle_shoelace_le f.witness (d t.a) (d t.b) (d t.c)
    (hm t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])) (hm t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (hm t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  change (∑ e ∈ directedEdges t,cross (d e.1) (d e.2)) ≤ _
  simpa only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton,Prod.fst,Prod.snd,add_assoc] using bound

/-- The complete oriented owner polygon is the boundary of the actual
Voronoi faces. Each positive face spends the same squared radius once. -/
theorem owner_area_bound {n : ℕ} {d : Fin n → Point} {σ : ℝ}
    (h : NormalizedCover d σ) (C : BoundaryCycle d) (hr : σ < 1/2) :
    (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i)))) ≤
      ((voronoiFaces d).card : ℝ)*(26/10)*σ^2 := by
  classical
  let E := fun f : VoronoiFace d => directedEdges (positiveTriangle f)
  let flux := fun e : Fin n × Fin n => cross (d e.1) (d e.2)
  have hsum := sum_faces_eq_boundary (Finset.univ : Finset (VoronoiFace d)) E flux
    (fun f _ g _ e h₁ h₂ => directed_edge_unique h f g e h₁ h₂)
    (fun e _ => by dsimp [flux,cross]; ring)
  rw [show boundaryEdges Finset.univ E = outerEdges C from full_boundary_eq_outer C h hr] at hsum
  have hrim : (∑ e ∈ outerEdges C,flux e) = ∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))) := by
    rw [outerEdges,Finset.sum_image (fun _ _ _ _ eq => C.owner_injective (congrArg Prod.fst eq))]
  rw [← hrim,← hsum]
  calc
    _ ≤ ∑ _f : VoronoiFace d,(26/10 : ℝ)*σ^2 :=
      Finset.sum_le_sum (fun f _ => face_shoelace_le h f)
    _ = _ := by
      have hc : Fintype.card (VoronoiFace d) = (voronoiFaces d).card := Fintype.card_coe _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,mul_assoc]

/-- Closed-limit transfer fixes both retained label sets. The physical
vertices may coalesce in the limit and the radius loses its inflation. -/
theorem Recurs.owner_area_bound {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (freq : Recurs d mark r K) :
    (∑ e ∈ K.2,cross (d e.1) (d e.2)) ≤ (K.1.card : ℝ)*(26/10)*r^2 := by
  classical
  let A := {v : (Fin n → Point) × ℝ |
    (∑ e ∈ K.2,cross (v.1 e.1) (v.1 e.2)) ≤ (K.1.card : ℝ)*(26/10)*v.2^2}
  have hc : IsClosed A := by
    unfold A
    exact isClosed_le (by fun_prop [cross]) (by fun_prop)
  change (d,r) ∈ A
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨ε,h₀,hε,e,C,ha,hr,hF,hR⟩ := freq (δ/4) (by positivity)
  refine ⟨(e,r+2*ε),?_,?_⟩
  · change (∑ ij ∈ K.2,cross (e ij.1) (e ij.2)) ≤ (K.1.card : ℝ)*_*(r+2*ε)^2
    rw [← hF,← hR,rimPairs,Finset.sum_image]
    · exact Classification.owner_area_bound ha.normalized C hr
    · intro i _ j _ he
      exact C.owner_injective (congrArg Prod.fst he)
  · rw [Prod.dist_eq,max_lt_iff]
    constructor
    · exact (dist_pi_lt_iff hδ).mpr (fun i =>
        (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i]))
    · change dist r (r+2*ε) < δ
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith

end
end DiskCovering.N29.Lower.Classification
