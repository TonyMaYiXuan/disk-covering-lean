module

public import DiskCovering.N24.Lower.B14.K8
public import DiskCovering.N24.Lower.Minimality.B15Area
public import DiskCovering.N24.Lower.B14.ActualLayers
public import DiskCovering.N24.Lower.B13.Degree
public import DiskCovering.N24.Lower.B15.Radial.SevenRadiusData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SingleDeepArea
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

private theorem seven_arc_margin :
    (43984480561/1000000000000 : ℚ) =
    1-7*B15.Radial.SevenRadiusData.ordinary.intercept +
      B15.Radial.SevenRadiusData.ordinary.price*(1-7*B15.Radial.SevenGapData.cap) := by
  decide +kernel

/-- Removing one edge leaves seven distinct actual guards in the
eight-guard case and when this is either copy of the repeated guard.
The retained responsibilities and the full signed winding give a strictly
positive angle even before monotonicity of the entire rim is known. -/
theorem turn_lower_of_seven_distinct (hu : D.rho≤comparisonRadius) (hb : D.B=14)
    (hk : C.rim.size=8) (i : Fin C.rim.size)
    (distinct : Set.InjOn (DiskCovering.N24.Lower.B14.SupportCircle.owner D C.rim)
      (↑((Finset.univ : Finset (Fin C.rim.size)).erase i))) :
    (43984480561/1000000000000 : ℝ) ≤ DiskCovering.Geometry.Basic.SignedAngle.turn
      (D.center (C.rim.vertex i)) (D.center (C.rim.vertex (finRotate C.rim.size i))) := by
  let I := (Finset.univ : Finset (Fin C.rim.size)).erase i
  let j := DiskCovering.N24.Lower.B14.SupportCircle.owner D C.rim
  let J := I.image j
  let a := fun x => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (j x)
  let t := fun x => DiskCovering.Geometry.Basic.SignedAngle.turn
    (D.center (C.rim.vertex x)) (D.center (C.rim.vertex (finRotate C.rim.size x)))
  let cap : ℝ := B15.Radial.SevenGapData.cap
  let b : ℝ := B15.Radial.SevenRadiusData.ordinary.intercept
  let p : ℝ := B15.Radial.SevenRadiusData.ordinary.price
  have hc : I.card=7 := by simp [I,Finset.card_erase_of_mem,hk]
  have imageCard : J.card=7 := (Finset.card_image_iff.mpr distinct).trans hc
  have budget := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) J
    (fun x _ => (B15.Radial.arc_domain D hu x).2.trans B15.Radial.arc_cap)
  change 1-((D.B:ℝ)-(J.card:ℝ))*cap≤∑ x∈J,(Energy.Analytic.RadialStrictVoronoiCover.arc D) x at budget
  have hB : (D.B : ℝ) = 14 := by exact_mod_cast hb
  have hJ : (J.card : ℝ) = 7 := by exact_mod_cast imageCard
  rw [hB, hJ] at budget
  dsimp only [J] at budget
  rw [Finset.sum_image distinct] at budget
  change 1-((14:ℝ)-7)*cap≤∑ x∈I,a x at budget
  have price : 0≤p := by
    change (0:ℝ)≤((B15.Radial.SevenRadiusData.ordinary.price:ℚ):ℝ)
    exact_mod_cast (show (0:ℚ)≤B15.Radial.SevenRadiusData.ordinary.price by decide +kernel)
  have edge (x : Fin C.rim.size) : t x ≤ b-p*a x := by
    apply (B15.Radial.face_turn_bound D C.rim hu x).trans
    exact Energy.SupportCapacity.TangentCertificate.sound_third B15.Radial.SevenRadiusData.checked
      (by norm_num [B15.Radial.SevenGapData.r]) (Or.inl rfl)
      B15.Radial.arc_cap (B15.Radial.arc_domain D hu _)
  have total := Finset.sum_le_sum (s:=I) (fun x _ => edge x)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,hc,nsmul_eq_mul] at total
  have winding : ∑ x,t x=1 := C.winding hu
  have full := Finset.sum_erase_add Finset.univ t (Finset.mem_univ i)
  rw [winding] at full
  change (∑ x∈I,t x)+t i=1 at full
  have mass := mul_le_mul_of_nonneg_left budget price
  have capValue : cap = (9861 / 125000 : ℝ) := by
    norm_num [cap, B15.Radial.SevenGapData.cap]
  have margin : (43984480561/1000000000000:ℝ)=1-7*b+p*(1-7*cap) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) seven_arc_margin
    push_cast at h
    rw [capValue]
    exact h
  rw [capValue] at mass
  norm_num only [sub_self, show (14 : ℝ) - 7 = 7 by norm_num] at mass
  change (43984480561/1000000000000:ℝ) ≤ t i
  norm_num only [Nat.cast_ofNat] at total
  linarith only [mass,total,full,margin]

/-- The complete central sum counts the eight original faces, including
all faces of the original star of the unique deep vertex. -/
def centralArea : ℝ := ∑ f ∈ faces D.center (originalBlock C.root), area f

theorem card_eight (hk : C.rim.size=8) (hd : (deepSites D.center).card=1) :
    (faces D.center (originalBlock C.root)).card=8 := by
  have count := C.counts.2.1
  have euler := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover C.root C.rootDeep C.allDeep
    (by have := C.patchRange; omega) C.rim
  rw [central_face_card]
  omega

/-- A physical central area above 10.2 times the squared radius rules out
every degree but six. Both affine angle bounds hold on the whole interval
from zero to π. The strict π and equilateral-area budgets have rational slack. -/
theorem degree_six_of_area (hk : C.rim.size=8) (hd : (deepSites D.center).card=1)
    (lower : (51/5)*D.rho^2 < centralArea D C) (v : Fin D.m)
    (hv : v∈deepSites D.center) : (neighbors D.center v).card=6 := by
  let Q := faces D.center (originalBlock C.root)
  let S := Finset.univ.filter (fun f : VoronoiFace D.center=>v∈f.val)
  let g := (neighbors D.center v).card
  obtain ⟨vi,ns⟩ := Finset.mem_sdiff.mp hv
  have hi := mem_interiorSites.mp vi
  have sub : S⊆Q := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (C.allDeep hv) ns f
        (Finset.mem_filter.mp hf).2⟩
  have qc : Q.card=8 := card_eight D C hk hd
  have sc : S.card=g := by
    have eq := incident_card_eq_neighbor_card D.normalizedCover hi
    change Fintype.card {f : VoronoiFace D.center // v∈f.val}=_ at eq
    rwa [Fintype.card_subtype] at eq
  have small : g≤8 := by
    have h := Finset.card_le_card sub
    rwa [sc,qc] at h
  have large : 4≤g := interior_degree_at_least_four D.normalizedCover D.prepared.private_points v hi
  have loss :
      (∑ f : IncidentFace D.center v,(A*D.rho^2-area f.val)) ≤
      (8:ℝ)*A*D.rho^2 - centralArea D C := by
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.sum_predicate (fun f : VoronoiFace D.center => v ∈ f.val)
      (fun f => A * D.rho^2 - area f)]
    calc
      _ ≤ ∑ f∈Q,(A*D.rho^2-area f) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub
          (fun f _ _ => sub_nonneg.mpr (original_face_area_le D.normalizedCover f))
      _ = _ := by
        change (∑ f∈Q,(A*D.rho^2-area f)) = 8*A*D.rho^2 - ∑ f∈Q,area f
        rw [Finset.sum_sub_distrib,Finset.sum_const,qc,nsmul_eq_mul]
        norm_num; ring
  have price (p b : ℝ) (encl : ∀ t∈Set.Icc (0:ℝ) Real.pi,height t≤b+p*t) :
      (51/5:ℝ) < (8-(g:ℝ))*A + g*b + p*(2*Real.pi) := by
    have starPrice := (sum_affine D.normalizedCover hi p b encl).trans loss
    change ((g:ℝ)*(A-b)-p*(2*Real.pi))*D.rho^2 ≤ _ at starPrice
    by_contra! bad
    have bound := mul_le_mul_of_nonneg_right bad (sq_nonneg D.rho)
    nlinarith only [starPrice,bound,lower]
  have lo := price (-(1/2)) (1873268/1000000)
    (fun t ht=>by linarith only [B13.Degree.positive_height ht])
  have hiPrice := price (1/2) (822291/1000000)
    (fun t ht=>by linarith only [B13.Degree.negative_height ht])
  by_contra neq
  change g≠6 at neq
  have options : g=4 ∨ g=5 ∨ g=7 ∨ g=8 := by omega
  rcases options with h|h|h|h <;> rw [h] at lo hiPrice <;>
    norm_num at lo hiPrice <;>
    linarith only [lo,hiPrice,coarse_A,Real.pi_lt_d20,Real.pi_gt_d20]

theorem degree_six_of_shell_area (hk : C.rim.size=8) (hd : (deepSites D.center).card=1)
    (lower : (51/5)*D.rho^2 <
      (∑ i : Fin C.rim.size,cross (D.center (C.rim.vertex i))
        (D.center (C.rim.vertex (finRotate C.rim.size i))))/2)
    (v : Fin D.m) (hv : v∈deepSites D.center) : (neighbors D.center v).card=6 := by
  rw [shell_area_eq_sum D.normalizedCover C.rim] at lower
  exact degree_six_of_area D C hk hd lower v hv

/-- Eight distinct guards force the unique deep vertex to have degree six
in the actual original complex. The single sector charge is evaluated
with both actual shell endpoints and that sector's boundary owner. -/
theorem degree_six_eight_guards (hR : R≤comparisonRadius) (hb : D.B=14)
    (hk : C.rim.size=8) (hd : (deepSites D.center).card=1)
    (guards : (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card=8)
    (v : Fin D.m) (hv : v∈deepSites D.center) : (neighbors D.center v).card=6 := by
  let j := DiskCovering.N24.Lower.B14.SupportCircle.owner D C.rim
  let x := fun i => D.center (C.rim.vertex i)
  let next := finRotate C.rim.size
  let gap := fun i => DiskCovering.Geometry.Basic.SignedAngle.value (x i) (x (next i))
  let arc := fun i => (Energy.Analytic.RadialStrictVoronoiCover.arc D) (j i)
  let area := fun i => cross (x i) (x (next i))
  let r : ℝ := 250/1019
  have hu := D.rho_lt.le.trans hR
  have hc : (Finset.univ.image j).card=(Finset.univ : Finset (Fin C.rim.size)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact guards.trans hk.symm
  have inj : Function.Injective j := by
    intro k i eq
    exact Finset.card_image_iff.mp hc (Finset.mem_univ _) (Finset.mem_univ _) eq
  have nonnegative (i : Fin C.rim.size) : 0≤gap i := by
    have t := turn_lower_of_seven_distinct D C hu hb hk i inj.injOn
    change (43984480561/1000000000000:ℝ)≤gap i/(2*Real.pi) at t
    simpa using (le_div_iff₀ (by positivity : 0<2*Real.pi)).mp
      ((by norm_num : (0:ℝ)≤43984480561/1000000000000).trans t)
  have e (i : Fin C.rim.size) : DiskCovering.N24.Lower.B14.EightAreaGrid.plane (arc i) (gap i)≤area i/2/r^2 :=
    Minimality.B15Area.sector_price D C.rim DiskCovering.N24.Lower.B14.EightAreaGrid.plane
      (fun hi hp => DiskCovering.N24.Lower.B14.EightAreaGrid.tree_sound DiskCovering.N24.Lower.B14.EightAreaGrid.accepted hi hp) hR i (nonnegative i)
  have mass := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.selected_arc_lower D.boundary) j inj
    (fun k => (B15.Radial.arc_domain D hu k).2.trans B15.Radial.arc_cap)
  change 1-((D.B:ℝ)-(C.rim.size:ℝ))*(B15.Radial.SevenGapData.cap:ℝ)≤∑ i,arc i at mass
  have hB : (D.B : ℝ) = 14 := by exact_mod_cast hb
  have hsize : (C.rim.size : ℝ) = 8 := by exact_mod_cast hk
  have winding := C.winding hu
  change (∑ i,gap i/(2*Real.pi))=1 at winding
  rw [←Finset.sum_div] at winding
  have total : ∑ i,gap i=2*Real.pi := by
    simpa using (div_eq_iff (by positivity : (2:ℝ)*Real.pi≠0)).mp winding
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i)
  simp only [DiskCovering.N24.Lower.B14.EightAreaGrid.plane,DiskCovering.N24.Lower.B14.EightAreaGrid.planeFor,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hk,nsmul_eq_mul] at bound
  rw [←Finset.sum_div,←Finset.sum_div] at bound
  rw [hB,hsize] at mass
  have strict : (51/5:ℝ)<(∑ i,area i)/2/r^2 := by
    norm_num only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat,
      Nat.cast_ofNat, Rat.cast_one] at bound mass
    rw [show r^2 = (62500/1038361 : ℝ) by norm_num [r]]
    norm_num at bound mass
    linarith only [bound,mass,Real.pi_gt_d20]
  have rad : D.rho≤r := hu.trans (by norm_num [r,comparisonRadius,comparisonQ])
  have pos : 0<r := by norm_num [r]
  have cmp := (sq_le_sq₀ D.radius_nonneg pos.le).mpr rad
  refine degree_six_of_shell_area D C hk hd ?_ v hv
  exact (mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ)≤51/5)).trans_lt
    ((lt_div_iff₀ (sq_pos_of_pos pos)).mp strict)

end
end DiskCovering.N24.Lower.B14.SingleDeepArea
