module

public import DiskCovering.N24.Lower.B15.Circle.Exclusion
meta import DiskCovering.N24.Lower.B15.Circle.Exclusion

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (length sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover radialProjectionAt radialProjectionAt_nonexpansive sqDist_vsmul)
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Wheel.PolarChordDistance B14.SupportCircle DiskCovering.Geometry.Radial.RadialNormalization
open scoped BigOperators Classical
noncomputable section

def clip (p : Point) := vsmul (1/comparisonRadius) (radialProjectionAt DiskCovering.N24.Lower.B15.Radial.radialLimit p)
def rad (p : Point) := length (radialProjectionAt DiskCovering.N24.Lower.B15.Radial.radialLimit p)/comparisonRadius
private theorem Upos : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
theorem clip_contract {u : ℝ} (h : 0≤u) (hu : u≤comparisonRadius) {p q : Point}
    (hd : sqDist p q≤u^2) : sqDist (clip p) (clip q)≤1 := by
  rw [clip,clip,sqDist_vsmul]
  have hi:=(radialProjectionAt_nonexpansive (DiskCovering.N24.Lower.B15.Radial.wall_pos.trans_le DiskCovering.N24.Lower.B15.Radial.radialLimit_ge) p q).trans
    (hd.trans (pow_le_pow_left₀ h hu 2))
  calc
    _ ≤ (1/comparisonRadius)^2*comparisonRadius^2 := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = 1 := by field_simp [Upos.ne']

theorem radial_scale {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))
    (hu : D.rho≤comparisonRadius) (i : Fin P.size) :
    let p:=DiskCovering.N24.Lower.B15.Radial.witness D P i
    clip p=vsmul (rad p) (DiskCovering.N24.Lower.B15.Radial.project p) := by
  let p:=DiskCovering.N24.Lower.B15.Radial.witness D P i
  have pos : 0<length p := by
    have h:= (DiskCovering.N24.Lower.B15.Radial.lengths D P i).1
    have h':=comparison_lt_quarter
    change 0<length (DiskCovering.N24.Lower.B15.Radial.witness D P i)
    linarith
  obtain ⟨t,_,ht⟩:=DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase pos
  have a:=DiskCovering.N24.Lower.B15.Radial.project_witness D P hu i t ht
  have b:=DiskCovering.N24.Lower.B15.Radial.clip_polar t ht
  change vsmul _ (radialProjectionAt DiskCovering.N24.Lower.B15.Radial.radialLimit p)=vsmul (rad p) (DiskCovering.N24.Lower.B15.Radial.project p)
  change DiskCovering.N24.Lower.B15.Radial.project p=polarPoint 1 t at a
  rw [a]
  conv_lhs => rw [b]
  apply Prod.ext <;> dsimp [rad,vsmul,polarPoint] <;> ring

private theorem scaled_chord (p q : Point) (r s : ℝ) (hp : sqNorm p=1) (hq : sqNorm q=1) :
    sqDist (vsmul r p) (vsmul s q)=(r-s)^2+r*s*sqDist p q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  dsimp [sqNorm] at hp hq
  dsimp [sqDist,vsmul]
  linear_combination (r^2-r*s)*hp+(s^2-r*s)*hq

private theorem image_sum {I J : Type} [DecidableEq I] [DecidableEq J]
    (s : Finset I) (o : I → J) (f : J → ℝ) (hn : ∀ j,0≤f j) :
    ∑ j∈s.image o,f j ≤ ∑ i∈s,f (o i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.image_insert,Finset.sum_insert hi]
    by_cases used : o i∈s.image o
    · rw [Finset.insert_eq_of_mem used]; linarith [hn (o i)]
    · rw [Finset.sum_insert used]; linarith

structure RadialFrame (K : ℕ) (z : V → Point) where
  x : Port → ℝ
  nonneg : ∀ i,0≤x i
  total : ∑ i,x i=1
  r : Port → ℝ
  a : Port → ℝ
  bounds : ∀ i,2≤r i ∧ r i≤3
  bins : ∀ i,∃ k : Radial.DirectPrice.Bin,(Radial.DirectPrice.tmin k:ℝ)≤r i ∧ a i≤(Radial.DirectPrice.high k:ℝ)
  resource : 1-(15-(K:ℝ))*(Radial.SevenGapData.cap:ℝ) ≤ ∑ i,a i
  metric : ∀ p : Pair,sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2))=
    (r (pair p).1-r (pair p).2)^2+r (pair p).1*r (pair p).2*(2*(1-mode x p))

theorem radial_frame {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
    (H : ActualLayer D C) (L : Labels D C) (a : Action) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (F : Port → VoronoiFace D.center) (K : ℕ) (hk : K≤(used D C.rim).card) :
    Nonempty (RadialFrame K (positionBy D C H L a clip F)) := by
  let e : Port ≃ Fin C.rim.size :=
    (Equiv.ofBijective (edgePort a) (Finite.injective_iff_bijective.mp (by
      intro x y equal
      unfold edgePort at equal
      have hit := perm_site a equal
      by_cases dir : a.val<8
      · simpa only [dir,ite_true] using hit
      · simp only [dir,ite_false] at hit
        exact (finRotate 8).injective hit))).trans (finCongr H.shells.symm)
  let W := fun j : Port => DiskCovering.N24.Lower.B15.Radial.witness D C.rim (e j)
  let r:=fun j => rad (W j)
  let arcs:=fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D C.rim (e j))
  obtain ⟨Z⟩:=angular_frame D C H L a hu F
  have bins (j : Port) : ∃ k : Radial.DirectPrice.Bin,(Radial.DirectPrice.tmin k:ℝ)≤r j ∧ arcs j≤(Radial.DirectPrice.high k:ℝ) := by
    have dom:=DiskCovering.N24.Lower.B15.Radial.arc_domain D hu (owner D C.rim (e j))
    obtain ⟨k,hk⟩:=Radial.DirectPrice.choose_bin dom
    exact ⟨k,(Radial.DirectPrice.grid_floor dom k hk).trans (DiskCovering.N24.Lower.B15.Radial.clipped_radial D C.rim hu),hk.2⟩
  have two : ∀ k : Radial.DirectPrice.Bin,(2:ℚ)≤Radial.DirectPrice.tmin k := by native_decide
  have bounds (j) : 2≤r j ∧ r j≤3 := by
    obtain ⟨k,h,_⟩:=bins j
    refine ⟨(show (2:ℝ)≤Radial.DirectPrice.tmin k by exact_mod_cast two k).trans h,?_⟩
    apply (div_le_iff₀ Upos).mpr
    rw [DiskCovering.N24.Lower.B15.Radial.projected_length]
    apply (min_le_right _ _).trans
    have lr : Real.sqrt (1-comparisonRadius^2)≤4*comparisonRadius := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num [comparisonRadius,comparisonQ]
    dsimp [DiskCovering.N24.Lower.B15.Radial.radialLimit]; linarith
  have res:=(Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D C.rim) (fun j _=>(DiskCovering.N24.Lower.B15.Radial.arc_domain D hu j).2.trans DiskCovering.N24.Lower.B15.Radial.arc_cap)
  change 1-((D.B:ℝ)-((used D C.rim).card:ℝ))*(Radial.SevenGapData.cap:ℝ)≤∑ i∈used D C.rim,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i at res
  rw [show (D.B : ℝ) = 15 by exact_mod_cast hb] at res
  have all:=image_sum Finset.univ (owner D C.rim) (Energy.Analytic.RadialStrictVoronoiCover.arc D) (fun j=>(DiskCovering.N24.Lower.B15.Radial.arc_domain D hu j).1)
  have pay : 1-(15-(K:ℝ))*(Radial.SevenGapData.cap:ℝ)≤∑ j,arcs j := by
    change _≤∑ j,(fun k=>(Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D C.rim k)) (e j)
    rw [Equiv.sum_comp e (fun j => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D C.rim j))]
    have rank : (K:ℝ)≤(used D C.rim).card := by exact_mod_cast hk
    have cap : (0:ℝ)≤(Radial.SevenGapData.cap:ℝ) := by norm_num [Radial.SevenGapData.cap]
    have relax:=mul_le_mul_of_nonneg_right rank cap
    change ∑ j∈used D C.rim,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j≤_ at all
    linarith
  refine ⟨⟨Z.x,Z.nonneg,Z.total,r,arcs,bounds,bins,pay,?_⟩⟩
  intro p
  let point:=fun j=>position D C H L a F (anchor j)
  have un (j) : sqNorm (point j)=1 := by simp [point,Z.polar,sqNorm_polarPoint]
  have actual (j) : positionBy D C H L a clip F (anchor j)=vsmul (r j) (point j) := by
    change positionBy D C H L a clip F (anchor j)=vsmul (r j) (position D C H L a F (anchor j))
    rw [positionBy_anchor,position_anchor]
    exact radial_scale D C.rim hu (e j)
  rw [actual,actual,scaled_chord _ _ _ _ (un _) (un _)]
  exact congrArg (fun co=>(r (pair p).1-r (pair p).2)^2+
    r (pair p).1*r (pair p).2*co) (mode_dist _ Z p)

end
end DiskCovering.N24.Lower.B15.Circle
