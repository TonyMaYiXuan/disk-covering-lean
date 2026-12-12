module

public import DiskCovering.N24.Lower.B15.Radial.SevenRods
public import DiskCovering.N24.Lower.B15.Radial.SevenRadiusData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Basic.SignedAngle Energy.SupportCapacity
open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialWheelTransport B14.SupportCircle
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N24.Lower.B15.Radial.SevenGapData
open scoped BigOperators Classical
noncomputable section

private theorem in_cell (a : ℝ) (ha : 0≤a) (hu : a≤(cap:ℝ)) :
    ∃ i : Fin 20,(SevenRadiusCell.lo i:ℝ)≤a ∧ a≤(SevenRadiusCell.hi i:ℝ) := by
  let k := ⌊250*a⌋₊
  have hl : (k:ℝ)≤250*a := Nat.floor_le (by positivity)
  have hh : 250*a<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k<20 := by
    by_contra! h
    have h' : (20:ℝ)≤k := by exact_mod_cast h
    norm_num [cap] at hu
    linarith
  refine ⟨⟨k,hk⟩,?_⟩
  simp only [SevenRadiusCell.lo,SevenRadiusCell.hi,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
  norm_num
  constructor <;> linarith

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {root : InteriorVertex D.center} (P : Data D.center (originalBlock root))

theorem short_face (hu : D.rho≤comparisonRadius) (i : Fin P.size)
    (hs : length (shell D P i)≤3*comparisonRadius/2 ∨
          length (shell D P (finRotate P.size i))≤3*comparisonRadius/2) :
    turn (shell D P i) (shell D P (finRotate P.size i))+(3/4)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P i)≤7/40 := by
  let j := owner D P i
  let a := (Energy.Analytic.RadialStrictVoronoiCover.arc D) j
  let f := P.outsideFace i
  have cov := covers_mono_radius D.covering hu
  have ho : D.boundary.owner j=P.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
  have mem : D.boundary.owner j∈f.val := by rw [ho]; dsimp [f]; rw [P.outside_vertices]; simp
  have L (v) (hv : v∈f.val) := cell_distance_le cov (f.witness_mem D.normalizedCover.no_three_collinear v hv)
  obtain ⟨pp,pm⟩ := boundary_arc_endpoint_bounds D.boundary cov j
  have sq : sqNorm (arcMidpoint D.boundary j)=1 := boundaryPoint_sqNorm _
  have rpos : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hw := DiskCovering.N24.Lower.Geometry.SupportCapacityWitness.witness_lower sq rpos pp pm (L _ mem)
  have outside (k) (h : P.vertex k∈f.val) : sqDist (shell D P k) f.witness≤comparisonRadius^2 := by
    rw [sqDist_swap]; exact L _ h
  have lx := outside i (by dsimp [f]; rw [P.outside_vertices]; simp)
  have ly := outside (finRotate P.size i) (by dsimp [f]; rw [P.outside_vertices]; simp)
  have dom := arc_domain D hu j
  obtain ⟨b,hb⟩ := in_cell a dom.1 (dom.2.trans arc_cap)
  have ck := SevenRadiusData.all b
  have ht : turn (shell D P i) (shell D P (finRotate P.size i)) ≤
      |turn (shell D P i) (shell D P (finRotate P.size i))| := le_abs_self _
  refine (add_le_add ht (le_refl _)).trans ?_
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  rcases hs with hh|hh
  · exact SevenRadiusCell.angle_sound ck hb hw lx ly hh
  · rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
    exact SevenRadiusCell.angle_sound ck hb hw ly lx hh

/-- A putative short site charges its two adjoining actual edges at the
short-shell price. The other five edges use the ordinary single-owner
price, and the seven distinct original owners carry their full resource. -/
theorem seven_radius (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hd : deepSites D.center⊆originalBlock root) (i : Fin P.size) : 3*D.rho/2≤length (shell D P i) := by
  by_contra! too
  have small : length (shell D P i)≤3*comparisonRadius/2 := by linarith
  let old := (finRotate P.size).symm i
  let mark : Finset (Fin P.size) := {i,old}
  let s (j) := turn (shell D P j) (shell D P (finRotate P.size j))
  let a (j) := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P j)
  let cost (j) := s j+(3/4)*a j
  let b : ℝ := SevenRadiusData.ordinary.intercept
  have hprev : finRotate P.size old=i := (finRotate P.size).apply_symm_apply i
  have diff : i≠old := by
    intro e
    exact P.consecutive_ne D.normalizedCover old (congrArg P.vertex (e.symm.trans hprev.symm))
  have two : mark.card=2 := Finset.card_pair diff
  have five : (Finset.univ\mark).card=5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), two, Finset.card_univ, Fintype.card_fin, h7]
  have hs : ∑ j,s j=1 := rim_sum D P hu hd
  have distinct := Minimality.OriginalCapacity.fifteen_seven_distinct D P hu hb h7 hs
  have hmem : (Finset.univ.image (owner D P)).card=(Finset.univ : Finset (Fin P.size)).card := by
    simpa only [used,Finset.card_univ,Fintype.card_fin,h7] using distinct
  have inj : Function.Injective (owner D P) := fun _ _ e =>
    (Finset.card_image_iff.mp hmem) (Finset.mem_univ _) (Finset.mem_univ _) e
  have resource := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (used D P) (fun k _ => (arc_domain D hu k).2.trans arc_cap)
  change 1-((D.B:ℝ)-((used D P).card:ℝ))*(cap:ℝ) ≤ ∑ j∈used D P,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at resource
  have hB : (D.B : ℝ) = 15 := by exact_mod_cast hb
  have hused : ((used D P).card : ℝ) = 7 := by exact_mod_cast distinct
  rw [hB, hused, used, Finset.sum_image (fun _ _ _ _ e => inj e)] at resource
  have pay : 1-8*(cap:ℝ)≤∑ j,a j := by
    convert resource using 1
    norm_num
  have hc (j) : cost j≤b := by
    have ordinary := Energy.SupportCapacity.TangentCertificate.sound_third SevenRadiusData.checked
      (by norm_num [r]) (Or.inl rfl) arc_cap (arc_domain D hu (owner D P j))
    have p : (SevenRadiusData.ordinary.price:ℝ)=3/4 := by
      change (((750000000000:ℚ)/1000000000000:ℚ):ℝ)=3/4
      norm_num
    change F comparisonRadius ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner D P j)) ≤ b-(SevenRadiusData.ordinary.price:ℝ)*a j at ordinary
    rw [p] at ordinary
    dsimp [cost,s]
    linarith [face_turn_bound D P hu j]
  have hm (j) (hj : j∈mark) : cost j≤7/40 := by
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact short_face D P hu j (Or.inl small)
    · have e := Finset.mem_singleton.mp h
      subst j
      exact short_face D P hu old (Or.inr (hprev.symm ▸ small))
  have m := Finset.sum_le_sum hm
  have o := Finset.sum_le_sum (s:=Finset.univ\mark) (fun j _ => hc j)
  rw [Finset.sum_const,two,nsmul_eq_mul] at m
  rw [Finset.sum_const,five,nsmul_eq_mul] at o
  have parts := Finset.sum_sdiff (Finset.subset_univ mark) (f:=cost)
  change (∑ j∈Finset.univ\mark,cost j)+(∑ j∈mark,cost j)=∑ j,cost j at parts
  have total : (∑ j,cost j)=1+(3/4)*∑ j,a j := by
    dsimp only [cost]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hs]
  have capValue : (cap : ℝ) = 9861 / 125000 := by norm_num [cap]
  have numeric : 2*(7/40)+5*b-(3/4)*(1-8*(cap:ℝ))<1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr SevenRadiusData.margin
    push_cast at h
    rw [capValue]
    exact h
  rw [capValue] at pay
  norm_num only [Nat.cast_ofNat] at m o
  linarith only [numeric, m, o, parts, total, pay]

/-- The actual original seven-shell patch supplies all twenty rods without
a radial separation, angle, no-chord, fan, or label-run hypothesis. -/
theorem seven_physical (h7 : P.size=7) (hu : D.rho≤comparisonRadius) (hb : D.B=15)
    (hroot : root.val∉shellSites D.center) (hd : deepSites D.center⊆originalBlock root)
    (hsize : (∃ v,deepSites D.center={v}) ∨ (originalBlock root).card=9) :
    Nonempty (SevenRods D P) :=
  seven_rods D P h7 hu hroot hd hsize (seven_radius D P h7 hu hb hd) (seven_gap D P h7 hu hb hd)

end
end DiskCovering.N24.Lower.B15.Radial
