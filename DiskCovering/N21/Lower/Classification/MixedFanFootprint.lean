module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusRoots
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusRoots
public import DiskCovering.N21.Lower.Classification.MixedAnnulusPrefix
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusPrefix
public import DiskCovering.N21.Lower.Classification.OuterFanFootprint
meta import DiskCovering.N21.Lower.Classification.OuterFanFootprint

@[expose] public section

/-!
The six-rod footprint of every actual fan, with the omitted cap owners
counted in the same original responsibility arcs.  The proof follows the
complete actual fan list in a real angular lift.  Every local jump is at
most three original arcs, so it cannot enter the long complementary arc
of the common physical 3ρ disk.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles Geometry.Wheel.PolarChordDistance Geometry.Wheel.RelativeBoundaryAngle
open Fin.NatCast
open scoped BigOperators
noncomputable section

namespace FanFootprint

/-- Reflection of the physical diagram when the extracted annulus runs
backwards in the original owner indexing. -/
def flip (p : Point) : Point := (p.1,-p.2)

theorem flip_sqDist (p q : Point) : sqDist (flip p) (flip q)=sqDist p q := by
  unfold flip sqDist
  ring

theorem boundaryPoint_neg (t : ℝ) : boundaryPoint (-t)=flip (boundaryPoint t) := by
  ext <;> simp [boundaryPoint,flip,mul_neg,Real.cos_neg,Real.sin_neg]

theorem boundaryPoint_add_congr {s t : ℝ}
    (h : boundaryPoint s=boundaryPoint t) (a : ℝ) :
    boundaryPoint (s+a)=boundaryPoint (t+a) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [boundaryPoint] at hx hy
  ext <;> simp only [boundaryPoint,mul_add,Real.cos_add,Real.sin_add] <;>
    rw [hx,hy]

/-- Sum along the actual path, followed by its last original owner arc. -/
def mass {α : Type*} (g : α→α→ℝ) (a : α→ℝ) : List α→ℝ
  | [] => 0
  | [x] => a x
  | x::y::xs => g x y+mass g a (y::xs)

theorem mass_sum {α : Type*} [DecidableEq α]
    (g : α→α→ℝ) (a : α→ℝ) (xs : List α) (hnd : xs.Nodup) :
    mass g a xs=(∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,g e.1 e.2)+
      (xs.getLast?.map a).getD 0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    cases xs with
    | nil => simp [mass]
    | cons y xs =>
      have hx : x∉y::xs := (List.nodup_cons.mp hnd).1
      have htail := (List.nodup_cons.mp hnd).2
      have hnot : (x,y)∉DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (y::xs) := by
        intro h
        exact hx (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem h).1
      rw [mass,DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges_cons_cons,Finset.sum_insert hnot,ih htail]
      simp [add_assoc]

end FanFootprint

namespace OuterCapGeometry

theorem block_card_cyclicStep {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14)
    (a b : Fin n) : (block a b).card=cyclicStep a b+1 := by
  have hg : ∀ n : ℕ,(n=12 ∨ n=13 ∨ n=14) →
      ∀ a b : Fin n,(block a b).card=cyclicStep a b+1 := by
    intro n hn
    rcases hn with rfl | rfl | rfl <;> native_decide
  exact hg n hn a b

end OuterCapGeometry

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

/-- The angular starting pin of an owner in the one selected direction. -/
def fanTurn (reversed : Bool) (o : Fin D.B) : ℝ :=
  if reversed then -D.boundary.turns o.succ else D.boundary.turns o.castSucc

def fanCenter (reversed : Bool) (v : Fin D.m) : Point :=
  if reversed then DiskCovering.N21.Lower.Classification.FanFootprint.flip (D.center v) else D.center v

/-- The complete original arc advance to the next surviving owner. -/
def fanGap (reversed : Bool) (a b : Fin D.B) : ℝ :=
  (if reversed then D.outerArc b a else D.outerArc a b)-(Energy.Analytic.RadialStrictVoronoiCover.arc D) b

def fanBlock (reversed : Bool) (a b : Fin D.B) : Finset (Fin D.B) :=
  if reversed then D.outerBlock b a else D.outerBlock a b

theorem fanGap_nonneg (r : Bool) (a b : Fin D.B) : 0≤D.fanGap r a b := by
  have hb : b∈D.fanBlock r a b := by
    cases r
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem a b
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.left_mem b a
  have hh : (Energy.Analytic.RadialStrictVoronoiCover.arc D) b≤∑o∈D.fanBlock r a b,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o :=
    Finset.single_le_sum (fun o _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le) hb
  cases r <;> simp only [fanGap,fanBlock,Bool.false_eq_true,
    ite_false,ite_true,outerArc] at hh ⊢ <;> linarith

theorem fanGap_lt_one (r : Bool) (a b : Fin D.B) : D.fanGap r a b<1 := by
  have ha := (D.outerArc_bounds a b).2
  have hb := (D.outerArc_bounds b a).2
  have hp := (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) b
  cases r <;> simp only [fanGap,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith

theorem fanGap_telescope (r : Bool) (a b : Fin D.B) :
    D.fanGap r a b=D.fanTurn r b-D.fanTurn r a+
      (if (if r then b.val≤a.val else a.val≤b.val) then 0 else 1) := by
  cases r <;> simp only [fanGap,fanTurn,Bool.false_eq_true,
    ite_false,ite_true] <;> rw [D.outerArc_telescope] <;> unfold Energy.Analytic.RadialStrictVoronoiCover.arc <;> ring

theorem fanGap_point (r : Bool) (a b : Fin D.B) :
    boundaryPoint (D.fanTurn r a+D.fanGap r a b)=boundaryPoint (D.fanTurn r b) := by
  rw [D.fanGap_telescope]
  have he : D.fanTurn r a+(D.fanTurn r b-D.fanTurn r a+
      (if (if r then b.val≤a.val else a.val≤b.val) then 0 else 1))=
      D.fanTurn r b+(if (if r then b.val≤a.val else a.val≤b.val) then 0 else 1) := by ring
  rw [he]
  split_ifs <;> simp [boundaryPoint_period_one]

theorem fanGap_le (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (r : Bool) (a b : Fin D.B) :
    D.fanGap r a b≤
      ((if r then DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep b a else DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep a b) : ℕ)*
        (boundaryArcCap : ℝ) := by
  have hb : b∈D.fanBlock r a b := by
    cases r
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem a b
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.left_mem b a
  have he : D.fanGap r a b=∑o∈(D.fanBlock r a b).erase b,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    rw [Finset.sum_erase_eq_sub hb]
    cases r <;> rfl
  have hc : (D.fanBlock r a b).card=
      (if r then DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep b a else DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep a b)+1 := by
    cases r
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.block_card_cyclicStep hB a b
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.block_card_cyclicStep hB b a
  rw [he]
  calc
    _ ≤ ∑_o∈(D.fanBlock r a b).erase b,(boundaryArcCap : ℝ) :=
      Finset.sum_le_sum (fun o _=>(D.arc_lt_cap hR o).le)
    _ = _ := by rw [Finset.sum_const,Finset.card_erase_of_mem hb,hc];simp

/-- Original adjacency alone suffices for the same physical three-rod
bound.  The actual common nearest point is kept as the middle witness. -/
theorem adjacent_anchor_near {v : Fin D.m} {o : Fin D.B}
    (hvo : VoronoiAdjacent D.center v (D.boundary.owner o)) {p : Point}
    (hp : sqDist p (D.center (D.boundary.owner o))≤D.rho^2) :
    sqDist (D.center v) p≤9*D.rho^2 := by
  obtain ⟨_,w,hvw,how⟩ := hvo
  have hvw' : sqDist (D.center v) w≤D.rho^2 := by
    rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
    exact cell_distance_le D.covering hvw
  have how' : sqDist (D.center (D.boundary.owner o)) w≤D.rho^2 := by
    rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
    exact cell_distance_le D.covering how
  have hvo' := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hvw' how'
  change sqNorm (vsub (D.center v) (D.center (D.boundary.owner o))) ≤ 4*D.rho^2 at hvo'
  have hl : length (vsub (D.center v) (D.center (D.boundary.owner o)))≤2*D.rho :=
    length_le_of_sq_le (by have := D.radius_nonneg;positivity) (by nlinarith)
  have hr : length (vsub (D.center (D.boundary.owner o)) p)≤D.rho :=
    length_le_of_sq_le D.radius_nonneg (by
      change sqDist (D.center (D.boundary.owner o)) p ≤ D.rho^2
      rwa [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap])
  have ht := length_vsub_triangle (D.center v) (D.center (D.boundary.owner o)) p
  have hb : length (vsub (D.center v) p)≤3*D.rho := by linarith
  have hs := pow_le_pow_left₀ (length_nonneg _) hb 2
  rw [length_sq] at hs
  change sqDist (D.center v) p ≤ (3*D.rho)^2 at hs
  nlinarith

theorem fan_anchor_near_both (r : Bool) {v : Fin D.m} {o : Fin D.B}
    (hvo : VoronoiAdjacent D.center v (D.boundary.owner o)) :
    sqDist (D.fanCenter r v) (boundaryPoint (D.fanTurn r o))≤9*D.rho^2 ∧
    sqDist (D.fanCenter r v) (boundaryPoint (D.fanTurn r o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o))≤9*D.rho^2 := by
  have hl := D.adjacent_anchor_near hvo (D.anchor_left_rod o)
  have hr := D.adjacent_anchor_near hvo (D.anchor_right_rod o)
  have hright : boundaryPoint (D.boundary.turns o.succ)=D.anchor (D.boundary.next o) :=
    D.boundary.switch_eq_next_start o
  cases r
  · simp only [fanCenter,fanTurn,Bool.false_eq_true,ite_false]
    have he : D.boundary.turns o.castSucc+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o=D.boundary.turns o.succ := by
      unfold Energy.Analytic.RadialStrictVoronoiCover.arc
      ring
    rw [he,hright]
    exact ⟨hl,hr⟩
  · simp only [fanCenter,fanTurn,ite_true]
    have he : -D.boundary.turns o.succ+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o=-D.boundary.turns o.castSucc := by
      unfold Energy.Analytic.RadialStrictVoronoiCover.arc
      ring
    rw [he,DiskCovering.N21.Lower.Classification.FanFootprint.boundaryPoint_neg,DiskCovering.N21.Lower.Classification.FanFootprint.boundaryPoint_neg,
      hright,DiskCovering.N21.Lower.Classification.FanFootprint.flip_sqDist,DiskCovering.N21.Lower.Classification.FanFootprint.flip_sqDist]
    exact ⟨hr,hl⟩

/-- The induction step which prevents a lifted fan from jumping across the
long complement of the common 3ρ footprint. -/
theorem footprint_lift_step (hR : R≤(upperRadius : ℝ))
    (p : Point) {t u v : ℝ}
    (hbase : sqDist p (boundaryPoint t)≤9*D.rho^2)
    (hnew : sqDist p (boundaryPoint v)≤9*D.rho^2)
    (hprior0 : 0≤u-t)
    (hprior : u-t≤Real.arcsin (3*D.rho)/Real.pi)
    (hdelta0 : 0≤v-u) (hdelta : v-u≤3*(boundaryArcCap : ℝ)) :
    v-t≤Real.arcsin (3*D.rho)/Real.pi := by
  have hb := D.six_rod_aperture hR
  have hw : Real.arcsin (3*D.rho)/Real.pi<(B14Outer.Data.C6 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using hb.2)
  have hroom : 2*(B14Outer.Data.C6 : ℝ)+3*(boundaryArcCap : ℝ)<1 := by
    norm_num [B14Outer.Data.C6,boundaryArcCap]
  have hspan : v-t<1-Real.arcsin (3*D.rho)/Real.pi := by linarith
  have hρ := D.rho_lt.trans_le hR
  have hr0 : 0≤3*D.rho/2 := by have := D.radius_nonneg;positivity
  have hrhalf : 3*D.rho/2<1/2 := by norm_num [upperRadius] at hρ;linarith
  have hc : (Real.arcsin (3*D.rho)/Real.pi)*Real.pi=Real.arcsin (3*D.rho) :=
    div_mul_cancel₀ _ Real.pi_ne_zero
  have hangle : 2*Real.pi*v-2*Real.pi*t<2*Real.pi-2*Real.arcsin (3*D.rho) := by
    have hh := mul_lt_mul_of_pos_left hspan (by positivity : 0<2*Real.pi)
    nlinarith
  have he : 2*(3*D.rho/2)=3*D.rho := by ring
  have h := Geometry.Radial.BoundaryArcCapacity.span_le_cap_of_lt_complement hr0 hrhalf
    (show 2*Real.pi*t≤2*Real.pi*v by nlinarith [Real.pi_pos])
    (by simpa only [he] using hangle)
    (show sqDist p (unitPoint (2*Real.pi*t))≤4*(3*D.rho/2)^2 by
      have hp : unitPoint (2*Real.pi*t) = boundaryPoint t := by
        simp [unitPoint, polarPoint, boundaryPoint]
      rw [hp]; nlinarith)
    (show sqDist p (unitPoint (2*Real.pi*v))≤4*(3*D.rho/2)^2 by
      have hp : unitPoint (2*Real.pi*v) = boundaryPoint v := by
        simp [unitPoint, polarPoint, boundaryPoint]
      rw [hp]; nlinarith)
  rw [he] at h
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith

/-- A complete physical owner list, with every original skipped arc
inside its local root advance, has one short lifted footprint. -/
theorem fan_list_footprint (hR : R≤(upperRadius : ℝ))
    (r : Bool) (v : Fin D.m) (xs : List (Fin D.B)) (hne : xs≠[])
    (hnear : ∀ o∈xs,VoronoiAdjacent D.center v (D.boundary.owner o))
    (hjump : ∀ a b,(a,b)∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs→
      D.fanGap r a b≤3*(boundaryArcCap : ℝ)) :
    DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) xs<(B14Outer.Data.C6 : ℝ) := by
  let b : ℝ := Real.arcsin (3*D.rho)/Real.pi
  have hb0 : 0≤b := div_nonneg (D.six_rod_aperture hR).1 Real.pi_pos.le
  have hb : b<(B14Outer.Data.C6 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using (D.six_rod_aperture hR).2)
  have aux : ∀ (ys : List (Fin D.B)) (a : Fin D.B) (u t : ℝ),
      sqDist (D.fanCenter r v) (boundaryPoint t)≤9*D.rho^2 →
      (∀ o∈a::ys,VoronoiAdjacent D.center v (D.boundary.owner o)) →
      (∀ x y,(x,y)∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (a::ys)→
        D.fanGap r x y≤3*(boundaryArcCap : ℝ)) →
      boundaryPoint u=boundaryPoint (D.fanTurn r a) →
      0≤u-t → u-t≤b →
      u-t+DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) (a::ys)≤b := by
    intro ys
    induction ys with
    | nil =>
        intro a u t hbase hn hg hpoint h0 hbound
        have hp := (D.fan_anchor_near_both r (hn a (by simp))).2
        have he := DiskCovering.N21.Lower.Classification.FanFootprint.boundaryPoint_add_congr hpoint ((Energy.Analytic.RadialStrictVoronoiCover.arc D) a)
        have hnew : sqDist (D.fanCenter r v) (boundaryPoint (u+(Energy.Analytic.RadialStrictVoronoiCover.arc D) a))≤9*D.rho^2 := by
          rw [he]
          exact hp
        have ha := (D.arc_lt_cap hR a).le
        have hcap0 : 0≤(boundaryArcCap : ℝ) := by norm_num [boundaryArcCap]
        have hh := D.footprint_lift_step hR (D.fanCenter r v) hbase hnew h0 hbound
          (show 0≤u+(Energy.Analytic.RadialStrictVoronoiCover.arc D) a-u by linarith [(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) a])
          (show u+(Energy.Analytic.RadialStrictVoronoiCover.arc D) a-u≤3*(boundaryArcCap : ℝ) by linarith)
        simpa only [DiskCovering.N21.Lower.Classification.FanFootprint.mass] using (show u-t+(Energy.Analytic.RadialStrictVoronoiCover.arc D) a≤b by dsimp [b] at *;linarith)
    | cons c ys ih =>
        intro a u t hbase hn hg hpoint h0 hbound
        have hmem : (a,c)∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges (a::c::ys) := by simp
        have hdelta := hg a c hmem
        have hnon := D.fanGap_nonneg r a c
        have he : boundaryPoint (u+D.fanGap r a c)=boundaryPoint (D.fanTurn r c) :=
          (DiskCovering.N21.Lower.Classification.FanFootprint.boundaryPoint_add_congr hpoint _).trans (D.fanGap_point r a c)
        have hnew := (D.fan_anchor_near_both r (hn c (by simp))).1
        have hnew' : sqDist (D.fanCenter r v) (boundaryPoint (u+D.fanGap r a c))≤9*D.rho^2 := by
          rw [he]
          exact hnew
        have hh := D.footprint_lift_step hR (D.fanCenter r v) hbase hnew' h0 hbound
          (show 0≤u+D.fanGap r a c-u by linarith)
          (show u+D.fanGap r a c-u≤3*(boundaryArcCap : ℝ) by linarith)
        have htail := ih c (u+D.fanGap r a c) t hbase
          (fun o ho=>hn o (List.mem_cons_of_mem a ho))
          (fun x y hxy=>hg x y (by rw [DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges_cons_cons];exact Finset.mem_insert_of_mem hxy))
          he (by linarith) hh
        simp only [DiskCovering.N21.Lower.Classification.FanFootprint.mass]
        linarith
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a ys =>
      have hp := (D.fan_anchor_near_both r (hnear a (by simp))).1
      have hh := aux ys a (D.fanTurn r a) (D.fanTurn r a) hp hnear hjump rfl
        (by simp) (by simpa using hb0)
      have hmass : DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) (a::ys) ≤ b := by simpa using hh
      exact hmass.trans_lt hb

/-- Two normalized nonnegative lifts shorter than one turn represent
the same point only when their advances agree. -/
theorem short_lift_unique {t d e : ℝ} (hd0 : 0≤d) (hd1 : d<1)
    (he0 : 0≤e) (he1 : e<1)
    (hp : boundaryPoint (t+d)=boundaryPoint (t+e)) : d=e := by
  rcases lt_trichotomy d e with hlt | he | hgt
  · exact False.elim (Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity.boundaryPoint_ne_of_lt_of_lt_one
      (by linarith : t+d<t+e) (by linarith : (t+e)-(t+d)<1) hp)
  · exact he
  · exact False.elim (Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity.boundaryPoint_ne_of_lt_of_lt_one
      (by linarith : t+e<t+d) (by linarith : (t+d)-(t+e)<1) hp.symm)

/-- The real sum of all physical root advances ends at the original
terminal pin.  The only omitted term is an explicitly integral winding. -/
theorem fan_gap_sum_point (r : Bool) (xs : List (Fin D.B))
    (hnd : xs.Nodup) {a b : Fin D.B}
    (hfirst : xs.head?=some a) (hlast : xs.getLast?=some b) :
    boundaryPoint (D.fanTurn r a+
      ∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,D.fanGap r e.1 e.2)=
        boundaryPoint (D.fanTurn r b) := by
  let wrap : Fin D.B×Fin D.B→ℤ := fun e=>
    if (if r then e.2.val≤e.1.val else e.1.val≤e.2.val) then 0 else 1
  have he (e : Fin D.B×Fin D.B) :
      D.fanGap r e.1 e.2=D.fanTurn r e.2-D.fanTurn r e.1+(wrap e : ℝ) := by
    rw [D.fanGap_telescope]
    unfold wrap
    split_ifs <;> simp
  have hsum : (∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,D.fanGap r e.1 e.2)=
      (∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,(D.fanTurn r e.2-D.fanTurn r e.1))+
        ((∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,wrap e : ℤ) : ℝ) := by
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp
  have hflux := DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.flux (D.fanTurn r) xs hnd
  rw [hfirst,hlast] at hflux
  simp only [Option.map_some,Option.getD_some] at hflux
  have hrev : (∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,(D.fanTurn r e.2-D.fanTurn r e.1))=
      D.fanTurn r b-D.fanTurn r a := by
    rw [Finset.sum_sub_distrib] at hflux ⊢
    linarith
  rw [hsum,hrev]
  have hx : D.fanTurn r a+(D.fanTurn r b-D.fanTurn r a+
      ((∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,wrap e : ℤ) : ℝ))=
      D.fanTurn r b+((∑ e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,wrap e : ℤ) : ℝ) := by ring
  rw [hx,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift]

/-- The entire lifted footprint is exactly the original inclusive owner
block.  No original cap owner is discarded from its arc measure. -/
theorem fan_mass_eq_original_block (r : Bool) (xs : List (Fin D.B))
    (hnd : xs.Nodup) {a b : Fin D.B}
    (hfirst : xs.head?=some a) (hlast : xs.getLast?=some b)
    (hsmall : DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) xs<1) :
    DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) xs=
      ∑o∈D.fanBlock r a b,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  let w := ∑e∈DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.edges xs,D.fanGap r e.1 e.2
  have hm := DiskCovering.N21.Lower.Classification.FanFootprint.mass_sum (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) xs hnd
  rw [hlast] at hm
  simp only [Option.map_some,Option.getD_some] at hm
  have hw0 : 0≤w := Finset.sum_nonneg (fun e _=>D.fanGap_nonneg r e.1 e.2)
  have hw1 : w<1 := by have hp:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) b;dsimp [w] at *;linarith
  have hp := D.fan_gap_sum_point r xs hnd hfirst hlast
  have hg := D.fanGap_point r a b
  have he : w=D.fanGap r a b :=
    short_lift_unique hw0 hw1 (D.fanGap_nonneg r a b) (D.fanGap_lt_one r a b)
      (hp.trans hg.symm)
  change DiskCovering.N21.Lower.Classification.FanFootprint.mass (D.fanGap r) (Energy.Analytic.RadialStrictVoronoiCover.arc D) xs=w+(Energy.Analytic.RadialStrictVoronoiCover.arc D) b at hm
  rw [hm,he]
  cases r <;> simp [fanGap,fanBlock,outerArc]

namespace ActualAngularCycle.AnnulusDirection

variable {D} {C : D.ActualAngularCycle}
    {hR : R≤(upperRadius : ℝ)} {hB : D.B=12 ∨ D.B=13 ∨ D.B=14}
    (A : C.AnnulusDirection hR hB)

/-- The exact original owner block traversed by one physical fan. -/
def originalFan (i : Fin C.cycle.length) : Finset (Fin D.B) :=
  D.fanBlock A.reversed (C.support (C.fanPrev i)).owner (C.support i).owner

theorem original_fan_footprint (i : Fin C.cycle.length) :
    (∑o∈A.originalFan i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C6 : ℝ) := by
  let F := C.actualOuterFan hR hB i
  have hfoot := D.fan_list_footprint hR A.reversed (C.cycle.vertex i)
    F.owners F.nonempty (fun o ho=>(F.neighbor_iff o).mp ho) (by
      intro a b hab
      have hab' : (a,b)∈C.fanEdges hR hB i := hab
      have hg := D.fanGap_le hR hB A.reversed a b
      rw [←A.edgeWeight_cyclicStep i a b hab'] at hg
      have hw := A.edgeWeight_le_three i hab'
      have hcap : 0≤(boundaryArcCap : ℝ) := by norm_num [boundaryArcCap]
      exact hg.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hcap))
  have hc : (B14Outer.Data.C6 : ℝ)<1 := by norm_num [B14Outer.Data.C6]
  have he := D.fan_mass_eq_original_block A.reversed F.owners F.nodup
    F.first F.last (hfoot.trans hc)
  rw [he] at hfoot
  exact hfoot

/-- The same original step count is the cyclic distance between the two
physical guards; a whole-turn fan was independently excluded by nodup. -/
theorem step_eq_cyclic_distance (i : Fin C.cycle.length) :
    A.step i=if A.reversed then
      DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep (C.support i).owner (C.support (C.fanPrev i)).owner
    else DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep (C.support (C.fanPrev i)).owner (C.support i).owner := by
  have hs := A.step_lt_total i
  have hg := A.guard_step i
  cases hr : A.reversed
  · simp only [hr,Bool.false_eq_true,ite_false] at hg ⊢
    apply (DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_small _ _ (A.step i) hs ?_).symm
    have hv := congrArg Fin.val hg
    simpa [Fin.add_def,Nat.mod_eq_of_lt hs,Nat.add_mod_mod] using hv.symm
  · simp only [hr,ite_true] at hg ⊢
    have he : (C.support (C.fanPrev i)).owner=(C.support i).owner+(↑(A.step i) : Fin D.B) := by
      rw [hg]
      abel
    apply (DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_small _ _ (A.step i) hs ?_).symm
    have hv := congrArg Fin.val he
    simpa [Fin.add_def,Nat.mod_eq_of_lt hs,Nat.add_mod_mod] using hv.symm

theorem originalFan_card (i : Fin C.cycle.length) :
    (A.originalFan i).card=A.step i+1 := by
  rw [A.step_eq_cyclic_distance]
  cases hr : A.reversed <;> simp only [originalFan,fanBlock,hr,
    Bool.false_eq_true,ite_false,ite_true] <;>
    exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.block_card_cyclicStep hB _ _

/-- Uniform original-owner step bound in all three surviving branches.
It is obtained from the complete actual fan and its six-rod footprint. -/
theorem step_bound (i : Fin C.cycle.length) : A.step i+10≤D.B := by
  have hh := D.six_rod_owner_count hR (A.originalFan i) (A.original_fan_footprint i)
  rw [A.originalFan_card] at hh
  omega

end ActualAngularCycle.AnnulusDirection

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
