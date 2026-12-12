module

public import DiskCovering.Geometry.Basic.ActualFaceSupport
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-!
An actual affine-support carrier near the origin.

For a small target point q, minimize the maximum of the real lifted affine
site functions on the unit disk.  Its minimizer lies strictly inside the
disk.  If q were outside the convex hull of its active sites, strict
separation would provide one direction decreasing every active affine
function; the finitely many inactive gaps persist on a common open set.

This construction does not assume that the origin avoids the site lines.
It therefore also applies before that extra genericity condition has been
constructed.  Extracting the full triangular neighborhood and its winding
is a separate obligation; a point carrier is not called a triangulated disk.
-/
namespace DiskCovering.Geometry.CentralPatch
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedCover cross dot dot_le_length_mul exists_point_avoiding_finite_perturbation_curves length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg unitDisk_iff vadd vsmul vsub weighted_sqDist_identity)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open scoped BigOperators Topology
open DiskCovering.Geometry.UnitDiskVoronoi Basic.ActualFaceSupport

noncomputable section

namespace AffineCarrier
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedCover cross dot dot_le_length_mul exists_point_avoiding_finite_perturbation_curves length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg unitDisk_iff vadd vsmul vsub weighted_sqDist_identity)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

def affinePower {m : Nat} (c : Fin m → Point) (q p : Point) (i : Fin m) : ℝ :=
  2 * dot p (vsub (c i) q) - sqNorm (c i)

def power {m : Nat} (hm : 0 < m) (c : Fin m → Point) (q p : Point) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hm⟩,Finset.mem_univ _⟩ (affinePower c q p)

def active {m : Nat} (hm : 0 < m) (c : Fin m → Point) (q p : Point) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => affinePower c q p i = power hm c q p)

def activePoints {m : Nat} (hm : 0 < m) (c : Fin m → Point) (q p : Point) :
    Finset Point := by
  classical
  exact (active hm c q p).image c

theorem affinePower_le {m : Nat} (hm : 0 < m) (c : Fin m → Point)
    (q p : Point) (i : Fin m) : affinePower c q p i ≤ power hm c q p :=
  Finset.le_sup' _ (Finset.mem_univ i)

theorem power_continuous {m : Nat} (hm : 0 < m) (c : Fin m → Point) (q : Point) :
    Continuous (power hm c q) := by
  apply Continuous.finset_sup'_apply
  intro i _
  fun_prop [affinePower,dot,vsub,sqNorm]

theorem power_zero_le_zero {m : Nat} (hm : 0 < m) (c : Fin m → Point) (q : Point) :
    power hm c q (0,0) ≤ 0 := by
  apply Finset.sup'_le
  intro i _
  have hn := sqNorm_nonneg (c i)
  dsimp [affinePower,dot,vsub]
  linarith

theorem power_distance_identity {m : Nat} (c : Fin m → Point)
    (q p : Point) (i : Fin m) :
    affinePower c q p i = sqNorm p-sqDist p (c i)-2*dot p q := by
  dsimp [affinePower,dot,vsub,sqNorm,sqDist]
  ring

theorem active_iff_nearest {m : Nat} (hm : 0 < m) (c : Fin m → Point)
    (q p : Point) (hp : inUnitDisk p) (i : Fin m) :
    i ∈ active hm c q p ↔ VoronoiCell c i p := by
  classical
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro he
    refine ⟨hp,?_⟩
    intro j
    have hj := affinePower_le hm c q p j
    rw [← he,power_distance_identity,power_distance_identity] at hj
    linarith
  · intro hi
    apply le_antisymm (affinePower_le hm c q p i)
    apply Finset.sup'_le
    intro j _
    rw [power_distance_identity,power_distance_identity]
    linarith [hi.2 j]

private theorem compact_unitDisk : IsCompact {p : Point | inUnitDisk p} := by
  have hc : IsClosed {p : Point | inUnitDisk p} := by
    apply isClosed_le
    · fun_prop [sqDist,inUnitDisk]
    · fun_prop
  have hsub : {p : Point | inUnitDisk p} ⊆
      Set.Icc ((-1 : ℝ),(-1 : ℝ)) (1,1) := by
    intro p hp
    change (p.1-0)^2+(p.2-0)^2 ≤ 1 at hp
    constructor <;> constructor <;>
      nlinarith [sq_nonneg p.1,sq_nonneg p.2,
        sq_nonneg (p.1-1),sq_nonneg (p.1+1),
        sq_nonneg (p.2-1),sq_nonneg (p.2+1)]
  exact isCompact_Icc.of_isClosed_subset hc hsub

private theorem ray_enters_open (p d : Point) (U : Set Point)
    (hU : IsOpen U) (hp : p ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → vadd p (vsmul t d) ∈ U := by
  have hc : Continuous (fun t : ℝ => vadd p (vsmul t d)) := by
    fun_prop [vadd,vsmul]
  have hh : (fun t : ℝ => vadd p (vsmul t d)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    apply (hU.preimage hc).mem_nhds
    simpa [vadd,vsmul] using hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,hδ,?_⟩
  intro t ht
  apply hball
  simpa [Metric.mem_ball,Real.dist_eq] using ht

/-- An interior minimum has the target in the convex hull of its actual
active centers.  The finite inactive gaps are handled simultaneously. -/
theorem minimizer_in_active_hull {m : Nat} (hm : 0 < m) (c : Fin m → Point)
    (q p : Point) (hp : sqNorm p < 1)
    (hmin : ∀ x, inUnitDisk x → power hm c q p ≤ power hm c q x) :
    q ∈ convexHull ℝ (↑(activePoints hm c q p) : Set Point) := by
  classical
  by_contra hnot
  obtain ⟨f,a,hqa,hsep⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (↑(activePoints hm c q p) : Set Point))
    ((activePoints hm c q p).finite_toSet.isClosed_convexHull ℝ) hnot
  let d : Point := (-f (1,0),-f (0,1))
  have fcoords (x : Point) : f x = x.1*f (1,0)+x.2*f (0,1) := by
    have he : x = x.1 • ((1,0) : Point)+x.2 • ((0,1) : Point) := by
      ext <;> simp
    calc
      f x = f (x.1 • ((1,0) : Point)+x.2 • ((0,1) : Point)) := congrArg f he
      _ = x.1*f (1,0)+x.2*f (0,1) := by
        simp only [map_add, map_smul, smul_eq_mul]
  have hdecrease (i : Fin m) (hi : i ∈ active hm c q p) :
      dot d (vsub (c i) q) < 0 := by
    have him : c i ∈ (↑(activePoints hm c q p) : Set Point) :=
      Finset.mem_image.mpr ⟨i,hi,rfl⟩
    have hfi := hsep (c i) (subset_convexHull ℝ _ him)
    have hfc := fcoords (c i)
    have hfq := fcoords q
    dsimp [d,dot,vsub]
    nlinarith
  let U : Set Point := {x | sqNorm x < 1} ∩
    ⋂ i : Fin m, {x | i ∈ active hm c q p ∨ affinePower c q x i < power hm c q p}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · apply isOpen_lt
      · fun_prop [sqNorm]
      · fun_prop
    · apply isOpen_iInter_of_finite
      intro i
      by_cases hi : i ∈ active hm c q p
      · simp [hi]
      · simpa [hi] using isOpen_lt
          (show Continuous (fun x : Point => affinePower c q x i) by
            fun_prop [affinePower,dot,vsub,sqNorm]) continuous_const
  have hpU : p ∈ U := by
    refine ⟨hp,Set.mem_iInter.mpr ?_⟩
    intro i
    by_cases hi : i ∈ active hm c q p
    · exact Or.inl hi
    · right
      have hne : affinePower c q p i ≠ power hm c q p := by
        simpa [active] using hi
      exact lt_of_le_of_ne (affinePower_le hm c q p i) hne
  obtain ⟨δ,hδ,hnear⟩ := ray_enters_open p d U hU hpU
  let t : ℝ := δ/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htδ : |t| < δ := by rw [abs_of_pos ht]; dsimp [t]; linarith
  let x : Point := vadd p (vsmul t d)
  have hxU : x ∈ U := hnear t htδ
  have hstrict : power hm c q x < power hm c q p := by
    apply (Finset.sup'_lt_iff _).mpr
    intro i _
    rcases Set.mem_iInter.mp hxU.2 i with hi | hi
    · have hid : affinePower c q x i =
          affinePower c q p i+2*t*dot d (vsub (c i) q) := by
        dsimp [affinePower,x,vadd,vsmul,dot,vsub]
        ring
      have ha : affinePower c q p i = power hm c q p :=
        (Finset.mem_filter.mp hi).2
      have hn := mul_neg_of_pos_of_neg (show 0 < 2*t by linarith) (hdecrease i hi)
      rw [hid,ha]
      linarith
    · exact hi
  have hx : inUnitDisk x := (unitDisk_iff x).mpr hxU.1.le
  exact (not_lt_of_ge (hmin x hx)) hstrict

/-- The target q is carried by nearest centers of an actual interior
Voronoi point, for every q in the indicated open neighborhood of zero. -/
theorem exists_carrier {budget : Nat} {ρ : ℝ} (C : PreparedCover budget ρ)
    (q : Point) (hsmall : 2*length q+ρ^2 < 1) :
    ∃ p : Point, sqNorm p < 1 ∧
      q ∈ convexHull ℝ (↑(activePoints C.positive C.center q p) : Set Point) ∧
      ∀ i ∈ active C.positive C.center q p, VoronoiCell C.center i p := by
  have hzero : (0,0) ∈ {p : Point | inUnitDisk p} := by
    norm_num [inUnitDisk,sqDist]
  obtain ⟨p,hp,hmin⟩ := compact_unitDisk.exists_isMinOn ⟨(0,0),hzero⟩
    (power_continuous C.positive C.center q).continuousOn
  have hmin' := isMinOn_iff.mp hmin
  have hp0 : power C.positive C.center q p ≤ 0 :=
    (hmin' (0,0) hzero).trans (power_zero_le_zero C.positive C.center q)
  have hple : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp
  have hpint : sqNorm p < 1 := by
    by_contra! hn
    have he : sqNorm p = 1 := le_antisymm hple hn
    obtain ⟨i,hi⟩ := C.cover.2 p hp
    have hd := dot_le_length_mul p q
    have hl : length p = 1 := by simp [length,he]
    rw [hl,one_mul] at hd
    have hv := affinePower_le C.positive C.center q p i
    rw [power_distance_identity,he] at hv
    linarith
  refine ⟨p,hpint,minimizer_in_active_hull C.positive C.center q p hpint
    (fun x hx => hmin' x hx),?_⟩
  intro i hi
  exact (active_iff_nearest C.positive C.center q p hp i).mp hi

/-- Every point in a finite convex hull of a common radius-r ball remains
within that same ball.  The proof keeps the actual barycentric weights. -/
theorem hull_distance_le (s : Finset Point) (p q : Point) (r : ℝ)
    (hq : q ∈ convexHull ℝ (↑s : Set Point))
    (hs : ∀ x ∈ s, sqDist p x ≤ r^2) : sqDist q p ≤ r^2 := by
  classical
  obtain ⟨w,hw,hw1,hqsum⟩ := Finset.mem_convexHull'.mp hq
  have hx : (∑ x ∈ s,w x*x.1) = q.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hqsum
  have hy : (∑ x ∈ s,w x*x.2) = q.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hqsum
  have hid := weighted_sqDist_identity s w id p q hw1 hx hy
  have hn : 0 ≤ ∑ x ∈ s,w x*sqDist q x := by
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (hw x hx) (by unfold sqDist; positivity)
  have hu : (∑ x ∈ s,w x*sqDist p x) ≤ r^2 := by
    calc
      _ ≤ ∑ x ∈ s,w x*r^2 :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hs x hx) (hw x hx))
      _ = r^2 := by rw [← Finset.sum_mul,hw1,one_mul]
  dsimp only [id] at hid
  linarith

/-- The carrier witness and each of its active actual centers are at most
rho and two rho from the target.  This estimate is independent of any
assumed triangular-disk or winding theorem. -/
theorem carrier_bounds {budget : Nat} {ρ : ℝ} (C : PreparedCover budget ρ)
    (q : Point) (hsmall : 2*length q+ρ^2 < 1) :
    ∃ p : Point, sqNorm p < 1 ∧
      q ∈ convexHull ℝ (↑(activePoints C.positive C.center q p) : Set Point) ∧
      sqDist q p ≤ ρ^2 ∧
      ∀ i ∈ active C.positive C.center q p,
        VoronoiCell C.center i p ∧ sqDist q (C.center i) ≤ 4*ρ^2 := by
  obtain ⟨p,hp,hq,hcells⟩ := exists_carrier C q hsmall
  have hball : ∀ x ∈ activePoints C.positive C.center q p, sqDist p x ≤ ρ^2 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact cell_distance_le C.cover (hcells i hi)
  have hqp := hull_distance_le _ p q ρ hq hball
  refine ⟨p,hp,hq,hqp,?_⟩
  intro i hi
  have hpi := cell_distance_le C.cover (hcells i hi)
  have hip : sqDist (C.center i) p ≤ ρ^2 := by
    have he : sqDist (C.center i) p = sqDist p (C.center i) := by unfold sqDist; ring
    simpa [he] using hpi
  exact ⟨hcells i hi,Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hqp hip⟩

def GenericTarget {m : Nat} (c : Fin m → Point) (q : Point) : Prop :=
  (∀ i,q ≠ c i) ∧
    ∀ i j,i ≠ j → cross (vsub (c i) q) (vsub (c j) q) ≠ 0

private def siteVertical {m : Nat} (c : Fin m → Point) (i : Fin m) :
    PerturbationCurve := .line 1 0 (-(c i).1) (Or.inl (by norm_num))

private def siteLine {m : Nat} (c : Fin m → Point) (hc : Function.Injective c)
    (ij : {e : Fin m × Fin m // e.1 ≠ e.2}) : PerturbationCurve :=
  .line ((c ij.val.1).2-(c ij.val.2).2)
    ((c ij.val.2).1-(c ij.val.1).1)
    ((c ij.val.1).1*(c ij.val.2).2-(c ij.val.1).2*(c ij.val.2).1) (by
      by_contra! hn
      apply ij.prop
      apply hc
      apply Prod.ext <;> linarith [hn.1,hn.2])

/-- Generic target points occur in every nonempty open coordinate box.
This avoids only finitely many genuine lines; it does not perturb or
replace any of the covering centers. -/
theorem generic_target_in_box {m : Nat} (c : Fin m → Point)
    (hc : Function.Injective c) {xlo xhi ylo yhi : ℝ}
    (hx : xlo < xhi) (hy : ylo < yhi) :
    ∃ q : Point,q.1 ∈ Set.Ioo xlo xhi ∧ q.2 ∈ Set.Ioo ylo yhi ∧ GenericTarget c q := by
  classical
  let curves : Finset PerturbationCurve :=
    Finset.univ.image (siteVertical c) ∪ Finset.univ.image (siteLine c hc)
  obtain ⟨q,hqx,hqy,havoid⟩ :=
    exists_point_avoiding_finite_perturbation_curves curves hx hy
  refine ⟨q,hqx,hqy,?_,?_⟩
  · intro i heq
    have hmem : siteVertical c i ∈ curves :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    apply havoid (siteVertical c i) hmem
    simp [siteVertical,Basic.PerturbationCurve.contains,heq]
  · intro i j hij hcross
    let ij : {e : Fin m × Fin m // e.1 ≠ e.2} := ⟨(i,j),hij⟩
    have hmem : siteLine c hc ij ∈ curves :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ij,Finset.mem_univ _,rfl⟩)
    apply havoid (siteLine c hc ij) hmem
    change ((c i).2-(c j).2)*q.1+((c j).1-(c i).1)*q.2+
      ((c i).1*(c j).2-(c i).2*(c j).1) = 0
    dsimp [cross,vsub] at hcross
    nlinarith

theorem generic_target_arbitrarily_close {m : Nat} (c : Fin m → Point)
    (hc : Function.Injective c) (q : Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Point, length (vsub x q) < ε ∧ GenericTarget c x := by
  obtain ⟨x,hx,hy,hg⟩ := generic_target_in_box c hc
    (show q.1-ε/3 < q.1+ε/3 by linarith)
    (show q.2-ε/3 < q.2+ε/3 by linarith)
  have hxabs : |x.1-q.1| < ε/3 := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyabs : |x.2-q.2| < ε/3 := abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hxx : (x.1-q.1)^2 < (ε/3)^2 := by
    have hh := mul_pos (sub_pos.mpr hxabs)
      (show 0 < ε/3+|x.1-q.1| by linarith [abs_nonneg (x.1-q.1)])
    nlinarith [sq_abs (x.1-q.1)]
  have hyy : (x.2-q.2)^2 < (ε/3)^2 := by
    have hh := mul_pos (sub_pos.mpr hyabs)
      (show 0 < ε/3+|x.2-q.2| by linarith [abs_nonneg (x.2-q.2)])
    nlinarith [sq_abs (x.2-q.2)]
  refine ⟨x,?_,hg⟩
  have hs := length_sq (vsub x q)
  have hl := length_nonneg (vsub x q)
  dsimp [sqNorm,vsub] at hs
  dsimp only [vsub] at hl ⊢
  nlinarith [sq_pos_of_pos hε]

theorem active_card_le_three {budget : Nat} {ρ : ℝ} (C : PreparedCover budget ρ)
    (q p : Point) (hp : inUnitDisk p) :
    (active C.positive C.center q p).card ≤ 3 := by
  classical
  by_contra! hlarge
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (by omega :
    4 ≤ (active C.positive C.center q p).card)
  let f : Fin 4 ↪o Fin C.m := s.orderEmbOfFin hcard
  have hc (i : Fin 4) : VoronoiCell C.center (f i) p :=
    (active_iff_nearest C.positive C.center q p hp (f i)).mp
      (hs (s.orderEmbOfFin_mem hcard i))
  exact no_four_way_voronoi_tie_of_no_cocircular C.center C.general_position.no_four
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    (f.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    (hc 0) (hc 1) (hc 2) (hc 3)

theorem generic_carrier_has_three_sites {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (q p : Point) (hp : inUnitDisk p)
    (hq : q ∈ convexHull ℝ (↑(activePoints C.positive C.center q p) : Set Point))
    (hg : GenericTarget C.center q) :
    (active C.positive C.center q p).card = 3 := by
  classical
  have hle := active_card_le_three C q p hp
  have hpos : 0 < (active C.positive C.center q p).card := by
    by_contra! hn
    have he : active C.positive C.center q p = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    simp [activePoints, he] at hq
  by_contra hne
  have hsmall : (active C.positive C.center q p).card = 1 ∨
      (active C.positive C.center q p).card = 2 := by omega
  rcases hsmall with h1 | h2
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    have heq : q = C.center i := by
      simpa [activePoints,hi] using hq
    exact hg.1 i heq
  · obtain ⟨i,j,hij,hset⟩ := Finset.card_eq_two.mp h2
    have hseg : q ∈ segment ℝ (C.center i) (C.center j) := by
      simpa [activePoints,hset,convexHull_pair] using hq
    obtain ⟨a,b,ha,hb,hab,hqeq⟩ := hseg
    have hbone : b = 1-a := by linarith
    apply hg.2 i j hij
    rw [← hqeq,hbone]
    dsimp [cross,vsub]
    ring

/-- A generic target near zero lies in an actual Voronoi triangle.  The
face is built from the complete active set of the same minimizer. -/
theorem generic_target_in_actual_face {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (q : Point)
    (hsmall : 2*length q+ρ^2 < 1) (hg : GenericTarget C.center q) :
    ∃ f : C.Face,
      q ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      sqDist q (C.faceWitness f) ≤ ρ^2 ∧
      ∀ i ∈ f.val,sqDist q (C.center i) ≤ 4*ρ^2 := by
  classical
  obtain ⟨p,hp,hq,hqp,hcells⟩ := carrier_bounds C q hsmall
  have hpD := (unitDisk_iff p).mpr hp.le
  have hthree := generic_carrier_has_three_sites C q p hpD hq hg
  let f : C.Face := ⟨active C.positive C.center q p,
    (mem_voronoiFaces_iff C.center _).mpr
      ⟨hthree,p,fun i hi => (hcells i hi).1⟩⟩
  have hpw : p = C.faceWitness f :=
    f.unique_witness C.general_position.no_three (fun i hi => (hcells i hi).1)
  refine ⟨f,hq,?_,fun i hi => (hcells i hi).2⟩
  simpa only [hpw] using hqp

/-- A generic target within distance 1-3*rho of the origin lies in a
genuine III triangle.  This gives a local carrier without silently adding
an origin-genericity assumption to the prepared cover. -/
theorem generic_target_in_inner_face {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (q : Point)
    (hsmall : 2*length q+ρ^2 < 1) (hcore : length q+3*ρ < 1)
    (hg : GenericTarget C.center q) :
    ∃ f : C.Face,
      q ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val,i ∉ C.boundaryOwners := by
  obtain ⟨f,hq,_hw,hclose⟩ := generic_target_in_actual_face C q hsmall hg
  refine ⟨f,hq,?_⟩
  intro i hi hb
  obtain ⟨b,hbunit,hcell⟩ : ∃ b,sqNorm b = 1 ∧ VoronoiCell C.center i b := by
    simpa only [Basic.PreparedCover.boundaryOwners,unitBoundaryCells,
      Finset.mem_filter,Finset.mem_univ,true_and] using hb
  have hbc := cell_distance_le C.cover hcell
  have hlbc : length (vsub b (C.center i)) ≤ ρ :=
    length_le_of_sq_le C.cover.1 hbc
  have hlcq : length (vsub (C.center i) q) ≤ 2*ρ := by
    apply length_le_of_sq_le (by linarith [C.cover.1])
    have he : sqDist (C.center i) q = sqDist q (C.center i) := by
      unfold sqDist
      ring
    change sqDist (C.center i) q ≤ (2*ρ)^2
    rw [he]
    nlinarith [hclose i hi]
  have hbcq := length_vsub_triangle b (C.center i) q
  have hbq0 := length_vsub_triangle b q (0,0)
  have hb0 : length (vsub b (0,0)) = 1 := by
    have he : vsub b (0,0) = b := by ext <;> simp [vsub]
    rw [he]
    simp [length, hbunit]
  have hq0 : length (vsub q (0,0)) = length q := by
    congr 1
    ext <;> simp [vsub]
  rw [hb0,hq0] at hbq0
  linarith

/-- Every sufficiently small neighborhood of zero contains a point of a
real III face.  This is an unconditional source of a nonempty actual III
family, including covers having a center or an internal edge at zero. -/
theorem inner_face_exists {budget : Nat} {ρ : ℝ} (C : PreparedCover budget ρ)
    (hρ : ρ < 1/3) :
    ∃ f : C.Face,∀ i ∈ f.val,i ∉ C.boundaryOwners := by
  have hρ0 := C.cover.1
  have hsq : ρ^2 < 1 := by nlinarith
  let ε : ℝ := min ((1-ρ^2)/4) ((1-3*ρ)/2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨q,hq,hg⟩ := generic_target_arbitrarily_close C.center C.centers_injective
    (0,0) hε
  have hqnorm : length q < ε := by
    have he : vsub q (0,0) = q := by ext <;> simp [vsub]
    simpa only [he] using hq
  have hε1 : ε ≤ (1-ρ^2)/4 := min_le_left _ _
  have hε2 : ε ≤ (1-3*ρ)/2 := min_le_right _ _
  have hsmall : 2*length q+ρ^2 < 1 := by linarith
  have hcore : length q+3*ρ < 1 := by linarith
  obtain ⟨f,_hq,hinner⟩ := generic_target_in_inner_face C q hsmall hcore hg
  exact ⟨f,hinner⟩

private theorem point_dist_le_length (p q : Point) :
    dist p q ≤ length (vsub p q) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  have hs := length_sq (vsub p q)
  have hn := length_nonneg (vsub p q)
  dsimp [sqNorm,vsub] at hs
  dsimp only [vsub] at hn ⊢
  constructor
  · nlinarith [sq_abs (p.1-q.1),abs_nonneg (p.1-q.1),sq_nonneg (p.2-q.2)]
  · nlinarith [sq_abs (p.2-q.2),abs_nonneg (p.2-q.2),sq_nonneg (p.1-q.1)]

/-- Finitely many closed actual III triangles contain the origin in their
union, since they contain generic points arbitrarily close to it.  Thus
the origin may lie on an internal edge or a center without invalidating
the carrier construction. -/
theorem origin_in_actual_inner_hull {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (hρ : ρ < 1/3) :
    ∃ f : C.Face,
      (0,0) ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val,i ∉ C.boundaryOwners := by
  classical
  let S : Set Point := ⋃ f : C.Face,
    {x | x ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val,i ∉ C.boundaryOwners}
  have hS : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro f
    by_cases hf : ∀ i ∈ f.val,i ∉ C.boundaryOwners
    · have he : {x : Point | x ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
          ∀ i ∈ f.val, i ∉ C.boundaryOwners} =
          convexHull ℝ (↑(f.val.image C.center) : Set Point) := by
        ext x
        constructor
        · intro h
          exact h.1
        · intro h
          exact ⟨h, fun i hi => hf i hi⟩
      rw [he]
      exact (f.val.image C.center).finite_toSet.isClosed_convexHull ℝ
    · simp [hf]
  have hzero : ((0,0) : Point) ∈ S := by
    by_contra hnot
    have hnhds : Sᶜ ∈ 𝓝 ((0,0) : Point) := hS.isOpen_compl.mem_nhds hnot
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hρ0 := C.cover.1
    have hsq : ρ^2 < 1 := by nlinarith
    let ε : ℝ := min δ (min ((1-ρ^2)/4) ((1-3*ρ)/2))
    have hε : 0 < ε := lt_min hδ (lt_min (by linarith) (by linarith))
    obtain ⟨q,hq,hg⟩ := generic_target_arbitrarily_close C.center C.centers_injective
      (0,0) hε
    have hqnorm : length q < ε := by
      have he : vsub q (0,0) = q := by ext <;> simp [vsub]
      simpa only [he] using hq
    have hεδ : ε ≤ δ := min_le_left _ _
    have hε1 : ε ≤ (1-ρ^2)/4 := (min_le_right _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (1-3*ρ)/2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨f,hqf,hinner⟩ := generic_target_in_inner_face C q
      (by linarith : 2*length q+ρ^2 < 1)
      (by linarith : length q+3*ρ < 1) hg
    have hqS : q ∈ S := Set.mem_iUnion.mpr ⟨f,hqf,hinner⟩
    have hdist : dist q ((0,0) : Point) < δ :=
      (point_dist_le_length q (0,0)).trans_lt (hq.trans_le hεδ)
    exact (hball hdist) hqS
  exact Set.mem_iUnion.mp hzero

/-- The full open central domain is carried by the finite closed union of
actual III faces.  Passing to the closure removes the generic-target
assumption without having to extend singleton or pair active sets by hand.
No center, owner, witness or radius is changed in this limiting step. -/
theorem target_in_actual_inner_hull {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (q : Point)
    (hsmall : 2 * length q + ρ ^ 2 < 1)
    (hcore : length q + 3 * ρ < 1) :
    ∃ f : C.Face,
      q ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val, i ∉ C.boundaryOwners := by
  classical
  let S : Set Point := ⋃ f : C.Face,
    {x | x ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val, i ∉ C.boundaryOwners}
  have hS : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro f
    by_cases hf : ∀ i ∈ f.val, i ∉ C.boundaryOwners
    · have he : {x : Point | x ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
          ∀ i ∈ f.val, i ∉ C.boundaryOwners} =
          convexHull ℝ (↑(f.val.image C.center) : Set Point) := by
        ext x
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, hf⟩
      rw [he]
      exact (f.val.image C.center).finite_toSet.isClosed_convexHull ℝ
    · simp [hf]
  have hqS : q ∈ S := by
    by_contra hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hS.isOpen_compl.mem_nhds hnot)
    let ε : ℝ := min δ
      (min ((1 - (2 * length q + ρ ^ 2)) / 4)
        ((1 - (length q + 3 * ρ)) / 2))
    have hε : 0 < ε :=
      lt_min hδ (lt_min (by linarith) (by linarith))
    obtain ⟨x, hx, hg⟩ := generic_target_arbitrarily_close
      C.center C.centers_injective q hε
    have hεδ : ε ≤ δ := min_le_left _ _
    have hε1 : ε ≤ (1 - (2 * length q + ρ ^ 2)) / 4 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ (1 - (length q + 3 * ρ)) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have htriangle : length x ≤ length (vsub x q) + length q := by
      simpa [vsub] using length_vsub_triangle x q (0, 0)
    obtain ⟨f, hxf, hinner⟩ := generic_target_in_inner_face C x
      (by linarith : 2 * length x + ρ ^ 2 < 1)
      (by linarith : length x + 3 * ρ < 1) hg
    have hxS : x ∈ S := Set.mem_iUnion.mpr ⟨f, hxf, hinner⟩
    have hdist : dist x q < δ :=
      (point_dist_le_length x q).trans_lt (hx.trans_le hεδ)
    exact (hball hdist) hxS
  exact Set.mem_iUnion.mp hqS

/-- A positive closed disk is contained in the union of the actual III
triangles. The origin may coincide with a center or lie on a shared diagonal. -/
theorem closed_core_carrier {budget : Nat} {ρ U : ℝ}
    (C : PreparedCover budget ρ) (hρU : ρ < U) (hU : U < 1 / 3)
    (q : Point) (hq : length q ≤ (1 - 3 * U) / 2) :
    ∃ f : C.Face,
      q ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point) ∧
      ∀ i ∈ f.val, i ∉ C.boundaryOwners := by
  have hρ0 := C.cover.1
  have hU0 : 0 < U := lt_of_le_of_lt hρ0 hρU
  have hρthird : ρ < 1 / 3 := hρU.trans hU
  have hρsq : ρ ^ 2 ≤ ρ / 3 := by nlinarith
  apply target_in_actual_inner_hull C q
  · nlinarith
  · linarith

theorem combination_of_hull {budget : Nat} {ρ : ℝ} (C : PreparedCover budget ρ)
    (f : C.Face) (q : Point)
    (hq : q ∈ convexHull ℝ (↑(f.val.image C.center) : Set Point)) :
    Nonempty (FaceCombination C f q) := by
  classical
  obtain ⟨w,hw,hw1,hqsum⟩ := Finset.mem_convexHull'.mp hq
  let a : Fin 3 → Point := fun i => C.center (f.labels i)
  have hainj : Function.Injective a := C.centers_injective.comp f.labels.injective
  have himage : f.val.image C.center = Finset.univ.image a := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      rcases (f.mem_iff_labels i).mp hi with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨f.labels i,f.labels_mem i,rfl⟩
  have hsum (g : Point → ℝ) : (∑ x ∈ f.val.image C.center,g x) =
      ∑ i : Fin 3,g (a i) := by
    rw [himage,Finset.sum_image]
    intro i _ j _ h
    exact hainj h
  have hx : (∑ x ∈ f.val.image C.center,w x*x.1) = q.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hqsum
  have hy : (∑ x ∈ f.val.image C.center,w x*x.2) = q.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hqsum
  refine ⟨⟨fun i => w (a i),?_,?_,?_,?_⟩⟩
  · intro i
    exact hw (a i) (Finset.mem_image.mpr ⟨f.labels i,f.labels_mem i,rfl⟩)
  · rw [← hsum w]
    exact hw1
  · rw [← hsum (fun x => w x*x.1)]
    exact hx
  · rw [← hsum (fun x => w x*x.2)]
    exact hy

/-- Actual origin-containing III face, with explicit barycentric weights,
and no extra origin-genericity premise on the original cover. -/
theorem origin_inner_face {budget : Nat} {ρ : ℝ}
    (C : PreparedCover budget ρ) (hρ : ρ < 1/3) :
    ∃ f : C.Face, Nonempty (FaceCombination C f (0,0)) ∧
      ∀ i ∈ f.val,i ∉ C.boundaryOwners := by
  obtain ⟨f,hf,hinner⟩ := origin_in_actual_inner_hull C hρ
  exact ⟨f,combination_of_hull C f (0,0) hf,hinner⟩

end AffineCarrier
end
end DiskCovering.Geometry.CentralPatch
