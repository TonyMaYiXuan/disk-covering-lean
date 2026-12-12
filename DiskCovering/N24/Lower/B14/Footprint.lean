module

public import DiskCovering.N24.Lower.B14.EarUnique
public import DiskCovering.Geometry.Radial.FiniteArcCapacity
public import DiskCovering.Geometry.Radial.RadialArcCapacity
public import DiskCovering.Geometry.Radial.BoundaryTurn

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Footprint
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Circle (CircularCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialArcCapacity DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryPathSpan DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def Covers (S : Finset (Fin D.B)) (p : Point) (r : ℝ) : Prop :=
  ∀ i∈S,∀ t∈Set.Icc (D.boundary.turns i.castSucc) (D.boundary.turns i.succ),
     length (vsub (boundaryPoint t) p)≤r

private theorem as_square {x p : Point} {r : ℝ} (h : length (vsub x p)≤r) : sqDist x p≤r^2 := by
  have z := (sq_le_sq₀ (length_nonneg _) ((length_nonneg _).trans h)).mpr h
  rwa [length_sq] at z

/-- Simultaneous packing of a finite subset of the original disjoint arcs.
Each switch and each arc carries the same physical owner throughout. -/
theorem pays {S : Finset (Fin D.B)} {p : Point} {r : ℝ} (hr : 0≤r) (hr1 : r<1)
    (h : Covers D S p r) : (∑ i∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤Real.arcsin r/Real.pi := by
  let lo (i : Fin D.B) := 2*Real.pi*D.boundary.turns i.castSucc
  let hi (i : Fin D.B) := 2*Real.pi*D.boundary.turns i.succ
  have twoPi : 0<2*Real.pi := by positivity
  have ord (i : Fin D.B) : lo i<hi i := mul_lt_mul_of_pos_left
    (D.boundary.turns_strict i.castSucc_lt_succ) twoPi
  have len (i : Fin D.B) : hi i-lo i=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) i := by
    dsimp [hi,lo,Energy.Analytic.RadialStrictVoronoiCover.arc]; ring
  have short (i : Fin D.B) : hi i-lo i≤Real.pi/3 := by
    have a := D.halfArc_lt_pi_div_six i
    dsimp [hi,lo,DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.halfArc,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc] at a ⊢
    linarith
  have d (i j : Fin D.B) (ij : i≠j) : DiskCovering.Geometry.Radial.BoundaryArcCapacity.CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j) := by
    intro u hu v hv
    have lift (k : Fin D.B) (x : ℝ) (hx : x∈Set.Ioo (lo k) (hi k)) :
        x/(2*Real.pi)∈Set.Ioo (D.boundary.turns k.castSucc) (D.boundary.turns k.succ) :=
      ⟨(lt_div_iff₀ twoPi).mpr (by simpa [lo,mul_comm] using hx.1),
       (div_lt_iff₀ twoPi).mpr (by simpa [hi,mul_comm] using hx.2)⟩
    simpa only [boundaryPoint_div_two_pi] using D.boundary.open_arcs_point_disjoint ij (lift i u hu) (lift j v hv)
  have pd {i : Fin D.B} (mem : i∈S) (u) (hu : u∈Set.Icc (D.boundary.turns i.castSucc) (D.boundary.turns i.succ)) :
      sqDist p (unitPoint (2*Real.pi*u))≤4*(r/2)^2 := by
    rw [unitPoint_two_pi_turn,sqDist_swap,show 4*(r/2)^2=r^2 by ring]
    exact as_square (h i mem u hu)
  have H := DiskCovering.Geometry.Radial.FiniteArcCapacity.sum_arc_lengths_le S lo hi (p:=p) (r:=r/2)
    (by linarith) (by linarith) (fun i _=>ord i) (fun i _=>short i)
    (fun i m=>pd m _ ⟨le_rfl,(D.boundary.turns_strict i.castSucc_lt_succ).le⟩)
    (fun i m=>pd m _ ⟨(D.boundary.turns_strict i.castSucc_lt_succ).le,le_rfl⟩)
    (fun i _ j _ ij=>d i j ij)
  simp_rw [len] at H
  rw [←Finset.mul_sum,show 2*(r/2)=r by ring] at H
  apply (le_div_iff₀ Real.pi_pos).mpr
  linarith only [H]

def run (i : Fin D.B) (k : ℕ) : Fin D.B := (finRotate D.B)^[k] i
def chunk (i : Fin D.B) (d : ℕ) := (Finset.range (d+1)).image (run D i)
def lift (i : Fin D.B) (k : ℕ) := D.boundary.turns i.castSucc+∑ z∈Finset.range k,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (run D i z)

theorem lift_step (i : Fin D.B) (k : ℕ) : lift D i (k+1)=lift D i k+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (run D i k) := by
  simp [lift,Finset.sum_range_succ,add_assoc]

private theorem lift_origin (i : Fin D.B) (k : ℕ) :
    ∃ a : ℤ,lift D i k=D.boundary.turns (run D i k).castSucc+(a:ℝ) := by
  induction k with
  | zero => exact ⟨0,by simp [lift,run]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    let j := run D i k
    let t := run D i (k+1)
    have ord : t.val=(j.val+1)%D.B := by
      change (((finRotate D.B)^[k+1]) i).val =
        ((((finRotate D.B)^[k]) i).val + 1) % D.B
      rw [Function.iterate_succ_apply',DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have aj : D.boundary.turns j.succ = D.boundary.turns j.castSucc+(Energy.Analytic.RadialStrictVoronoiCover.arc D) j := by
      change _=_+(_-_); ring
    by_cases last : j.val+1=D.B
    · have zj : j.succ=Fin.last D.B := Fin.ext last
      have zt : t.castSucc=0 := Fin.ext (by change t.val=0; rw [ord,last,Nat.mod_self])
      have p := D.boundary.period
      refine ⟨a+1,?_⟩
      rw [lift_step,ha]
      change D.boundary.turns j.castSucc+(a:ℝ)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) j=D.boundary.turns t.castSucc+_
      rw [zt,Int.cast_add,Int.cast_one]
      rw [zj,p] at aj
      change D.boundary.turns 0 + 1 = D.boundary.turns j.castSucc + (Energy.Analytic.RadialStrictVoronoiCover.arc D) j at aj
      linarith only [aj]
    · have eq : j.succ=t.castSucc := Fin.ext (by
        change j.val+1=t.val
        rw [ord,Nat.mod_eq_of_lt (by have hj := j.isLt; omega)])
      refine ⟨a,?_⟩
      rw [lift_step,ha]
      change D.boundary.turns j.castSucc+(a:ℝ)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) j=D.boundary.turns t.castSucc+_
      rw [eq] at aj; linarith

private theorem near_owner (hR : R≤comparisonRadius) {v : Fin D.m} {i : Fin D.B}
    (adj : VoronoiAdjacent D.center v (D.boundary.owner i)) {t : ℝ}
    (ht : t∈Set.Icc (D.boundary.turns i.castSucc) (D.boundary.turns i.succ)) :
    length (vsub (boundaryPoint t) (D.center v))≤3*comparisonRadius := by
  have owned := cell_distance_le D.covering (D.owns_closed_arc i t ht)
  change sqNorm (vsub (boundaryPoint t) (D.center (D.boundary.owner i))) ≤ D.rho ^ 2 at owned
  have a := length_le_of_sq_le D.radius_nonneg owned
  have b := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering adj
  have c := length_vsub_triangle (boundaryPoint t) (D.center (D.boundary.owner i)) (D.center v)
  rw [length_vsub_swap (D.center (D.boundary.owner i)) (D.center v)] at c
  linarith only [c,a,b,D.rho_lt.le.trans hR]

/-- Both end owners touch the same center. The whole intervening run of up
to five original arcs, even a skipped ear owner, lies in its single disk. -/
theorem block_cover_four_steps (hR : R≤comparisonRadius) (v : Fin D.m) (i : Fin D.B) (d : ℕ) (hd : d≤4)
    (ha : VoronoiAdjacent D.center v (D.boundary.owner i))
    (hb : VoronoiAdjacent D.center v (D.boundary.owner (run D i d))) :
    Covers D (chunk D i d) (D.center v) (3*comparisonRadius) := by
  let u := 3*comparisonRadius
  have H (k : ℕ) := lift_origin D i k
  have up (k : ℕ) : lift D i (k+1)=lift D i k+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (run D i k) := lift_step D i k
  have mono : Monotone (lift D i) := monotone_nat_of_le_succ (fun k=> by rw [up]; linarith [(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (run D i k)])
  have bd : lift D i (d+1)-lift D i 0 ≤ 1/2 := by
    have pc := Finset.sum_le_sum (s:=Finset.range (d+1)) (fun k _=>
      (Minimality.SupportPrices.actual_arc_domain D (D.rho_lt.le.trans hR) (run D i k)).2.trans
        Minimality.SupportPrices.coarse_arc_bound)
    have c : ((d+1:ℕ):ℝ)≤5 := by exact_mod_cast (show d+1≤5 by omega)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at pc
    simp only [lift,Finset.range_zero,Finset.sum_empty,add_zero,add_sub_cancel_left]
    norm_num [Minimality.SupportPrices.capQ] at pc c
    linarith only [pc,c]
  have last : sqDist (boundaryPoint (lift D i (d+1))) (D.center v)≤u^2 := by
    let t := run D i d
    obtain ⟨a,eq⟩ := H d
    have endpt : lift D i (d+1)=D.boundary.turns t.succ+(a:ℝ) := by
      rw [up,eq]
      dsimp only [Energy.Analytic.RadialStrictVoronoiCover.arc,t]; ring
    rw [endpt,boundaryPoint_int_shift]
    exact as_square (near_owner D hR hb ⟨(D.boundary.turns_strict t.castSucc_lt_succ).le,le_rfl⟩)
  have first : sqDist (boundaryPoint (lift D i 0)) (D.center v)≤u^2 := by
    simp only [lift,Finset.range_zero,Finset.sum_empty,add_zero]
    exact as_square (near_owner D hR ha ⟨le_rfl,(D.boundary.turns_strict i.castSucc_lt_succ).le⟩)
  intro l hl t ht
  obtain ⟨k,hk,ke⟩ := Finset.mem_image.mp hl
  subst l
  have dk : k≤d := by have := Finset.mem_range.mp hk; omega
  obtain ⟨a,eq⟩ := H k
  have sub : t+(a:ℝ)∈Set.Icc (lift D i 0) (lift D i (d+1)) := by
    have low := mono (Nat.zero_le k)
    have high := mono (Nat.succ_le_succ dk)
    rw [eq] at low
    rw [up,eq] at high
    dsimp only [Energy.Analytic.RadialStrictVoronoiCover.arc] at high
    constructor <;> linarith only [low,high,ht.1,ht.2]
  have cap := boundaryPoint_short_arc_cap sub.1 sub.2 bd
  have sq := DiskCovering.Geometry.Circle.CircularCap.distance_le (boundaryPoint_sqNorm _) (boundaryPoint_sqNorm _)
    (show u^2<1 by norm_num [u,comparisonRadius,comparisonQ]) first last cap
  rw [boundaryPoint_int_shift] at sq
  exact length_le_of_sq_le (by norm_num [u,comparisonRadius,comparisonQ] : 0≤u) sq

theorem block_cover (hR : R≤comparisonRadius) (v : Fin D.m) (i : Fin D.B) (d : ℕ) (hd : d≤3)
    (ha : VoronoiAdjacent D.center v (D.boundary.owner i))
    (hb : VoronoiAdjacent D.center v (D.boundary.owner (run D i d))) :
    Covers D (chunk D i d) (D.center v) (3*comparisonRadius) :=
  block_cover_four_steps D hR v i d (by omega) ha hb

end
end DiskCovering.N24.Lower.B14.Footprint
