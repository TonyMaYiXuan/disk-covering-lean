module

public import DiskCovering.N30.Lower.B15.PositiveCells.Reactions

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (sqDist_pos vadd vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (private_centers_injective)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance Classification.LimitDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The physical leg stays in the Voronoi cell of its actual limiting centre,
including the two separately labelled incident centres at each switch. -/
theorem tip_nearest (l : Leg (original M).val) (j : Fin (original M).val.m) :
    let s:=scaled M
    sqDist (tip s l) (s.c (site l)) ≤ sqDist (tip s l) (s.c j) := by
  let D:=original M
  have sc (x a b : Point) (h : sqDist x a≤sqDist x b) :
      sqDist (vsmul (Q M) x) (vsmul (Q M) a)≤sqDist (vsmul (Q M) x) (vsmul (Q M) b) := by
    rw [sqDist_scale,sqDist_scale]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  rcases l with ⟨f,i,hi⟩ | ⟨k,b⟩
  · have ht : labels D f ∈ (shape D).1 := Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
    have hm : Fin.cast D.property i ∈ vertices (labels D f) := by
      rw [←positiveTriangle_vertices f] at hi
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with h|h|h <;> subst i <;> simp [vertices,labels]
    exact sc _ _ _ (((limit_contacts M _ ht).2 _ hm).2.2 (Fin.cast D.property j))
  · have ht := (limit_switch M _ _ _ (original_switch M k)).2
    cases b
    · exact sc _ _ _ ((ht _ (Finset.mem_insert_self _ _)).2.2 (Fin.cast D.property j))
    · exact sc _ _ _ ((ht _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.2
        (Fin.cast D.property j))

theorem distinct_sites : Function.Injective (scaled M).c := by
  intro i j h
  have he := congrArg (fun p => sqDist p ((scaled M).c j)) h
  change sqDist (vsmul (Q M) _) (vsmul (Q M) _) = sqDist _ _ at he
  rw [sqDist_scale,show sqDist ((scaled M).c j) ((scaled M).c j)=0 by simp [sqDist]] at he
  have hQ : 0<Q M := zero_lt_one.trans (admissible M).1
  by_contra hne
  have hu : Fin.cast (original M).property i ≠ Fin.cast (original M).property j := by
    intro eqn
    exact hne (Fin.ext (congrArg (fun i : Fin M.count => i.val) eqn))
  have hd := sqDist_pos ((private_centers_injective M.private_minimum).ne hu)
  exact (mul_pos (sq_pos_of_pos hQ) hd).ne' he

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

def legPoint (s : State D) (l : Leg D) (t : ℝ) : Point :=
  vadd (vsmul (1-t) (s.c (site l))) (vsmul t (tip s l))

private theorem affine_difference (c q b : Point) (t : ℝ) :
    let p:=vadd (vsmul (1-t) c) (vsmul t q)
    sqDist p b - sqDist p c = (1-t)*sqDist c b+t*(sqDist q b-sqDist q c) := by
  dsimp [vadd,vsmul,sqDist]; ring

theorem interior_nearest (l : Leg (original M).val) {t : ℝ} (ht : 0≤t) (ht' : t<1)
    (j : Fin (original M).val.m) (hne : j≠site l) :
    let s:=scaled M
    sqDist (legPoint s l t) (s.c (site l)) < sqDist (legPoint s l t) (s.c j) := by
  let s:=scaled M
  have hh:=affine_difference (s.c (site l)) (tip s l) (s.c j) t
  have hd:=sqDist_pos ((distinct_sites M).ne hne.symm)
  have hdiff:=sub_nonneg.mpr (tip_nearest M l j)
  change sqDist (legPoint s l t) _ < sqDist (legPoint s l t) _
  change sqDist (legPoint s l t) _ - sqDist (legPoint s l t) _ = _ at hh
  linarith only [hh,add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hd) (mul_nonneg ht hdiff)]

/-- Distinct site labels cannot have intersecting half-open leg interiors,
even at the non-generic limiting positions. -/
theorem disjoint_sites (l k : Leg (original M).val) (hne : site l≠site k)
    {t u : ℝ} (ht : 0≤t) (ht' : t<1) (hu : 0≤u) (hu' : u<1) :
    legPoint (scaled M) l t ≠ legPoint (scaled M) k u := by
  intro h
  have a:=interior_nearest M l ht ht' (site k) hne.symm
  have b:=interior_nearest M k hu hu' (site l) hne
  dsimp only at a
  rw [h] at a
  exact (not_lt_of_ge a.le) b

theorem leg_distance (s : State D) (l : Leg D) (t : ℝ) :
    sqDist (legPoint s l t) (s.c (site l)) = t^2*sqDist (tip s l) (s.c (site l)) := by
  dsimp [legPoint,vadd,vsmul,sqDist]; ring

/-- A loaded witness is on no half-open rod of the positive physical graph.
Coincident witness positions remain a single geometric vertex. -/
theorem tip_not_interior {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (l k : Leg (original M).val) (hl : 0<w l) (hk : 0<w k) {u : ℝ} (hu : 0≤u) (hu' : u<1) :
    tip (scaled M) l ≠ legPoint (scaled M) k u := by
  intro h
  have hnear := tip_nearest M l (site k)
  dsimp only at hnear
  rw [unit_of_positive H l hl,h,leg_distance,unit_of_positive H k hk,mul_one] at hnear
  nlinarith only [hnear,mul_pos (sub_pos.mpr hu') (by linarith : 0<1+u)]

/-- Positive rods at one common site cannot overlap in their interiors
unless their witness positions are equal. A doubled incidence label at that
position therefore does not produce a second geometric edge. -/
theorem common_site_intersection {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (l k : Leg (original M).val) (hl : 0<w l) (hk : 0<w k) (hi : site l=site k)
    {t u : ℝ} (ht : 0<t) (hu : 0≤u)
    (he : legPoint (scaled M) l t = legPoint (scaled M) k u) :
    tip (scaled M) l = tip (scaled M) k := by
  let s:=scaled M
  have ha:=leg_distance s l t
  have hb:=leg_distance s k u
  rw [unit_of_positive H l hl,mul_one,he,hi] at ha
  rw [unit_of_positive H k hk,mul_one] at hb
  have htu : t=u := (sq_eq_sq_iff_eq_or_eq_neg.mp (ha.symm.trans hb)).resolve_right (by linarith)
  subst u
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp [legPoint,vadd,vsmul] at hx hy
  rw [hi] at hx hy
  apply Prod.ext
  · apply mul_left_cancel₀ ht.ne'
    linarith only [hx]
  · apply mul_left_cancel₀ ht.ne'
    linarith only [hy]

end
end DiskCovering.N30.Lower.B15.PositiveCells
