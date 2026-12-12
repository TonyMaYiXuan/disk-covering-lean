module

public import DiskCovering.N28.Lower.B15.FanRuns
public import DiskCovering.N28.Lower.Minimality.ChainCut

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ShortCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (length sqNorm sqNorm_nonneg vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerJensen Minimality.OwnerChords15 Geometry.Wheel.PolarChordDistance Geometry.Radial.BoundaryCenterWinding
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

def center (h15 : C.count=15) (a : Fin 15) := d (C.owner (finCongr h15.symm a))
def θ (k : Bool) : ℝ := if k then 213/100 else 5/4
def lengthCap (k : Bool) : ℝ := if k then 3*upperRadius else 2*upperRadius
def steps (k : Bool) : Nat := if k then 5 else 3
def rest (k : Bool) : Nat := if k then 9 else 11

private theorem positions : ∀ (k : Bool) (a b : Fin 15),a≤b → steps k < b.val-a.val →
    steps k < 15-(b.val-a.val) → (chain a b).card≤rest k ∧ (chain a b)ᶜ.card≤rest k := by decide

private theorem lower (k : Bool) :
    2*lengthCap k < 2*(1-upperRadius)*Real.sin (θ k/2) := by
  cases k
  · have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤5/8)
    norm_num [lengthCap,θ,upperRadius,upperRadiusQ] at h ⊢
    linarith only [h]
  · have h := Minimality.ThreeFan.sine_at (a:=213/200) (v:=213/200)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Minimality.ThreeFan.L,lengthCap,θ,upperRadius,upperRadiusQ] at h ⊢
    linarith only [h]

/-- A true two-edge path between external owners reaches at most three
boundary steps in one direction. For a true three-edge path, the bound
is five. Both complementary center-angle chains are controlled. -/
theorem span (hc : NormalizedCover d upperRadius) (h15 : C.count=15) (k : Bool)
    (a b : Fin 15) (hab : a≤b) (close : sqDist (center h15 a) (center h15 b)≤4*(lengthCap k)^2) :
    b.val-a.val≤steps k ∨ 15-(b.val-a.val)≤steps k := by
  by_contra! bad
  let e := finCongr h15.symm
  let g := fun i : Fin (15) => edgeTurn C (e i)
  let p := fun i : Fin (15) => d (C.owner (e i))
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hpos (i) : 0 < length (p i) := (owner_bounds C hc hu hh (e i)).1
  obtain ⟨t,_,h0⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (hpos 0)
  let angle := fun i : Fin (15) => t + (2*Real.pi)*pref g i.val
  have hphase (i : Fin (15)) : p i=polarPoint (length (p i)) (angle i) := by
    induction i using Fin.induction with
    | zero => simpa [angle,pref] using h0
    | succ k ih =>
      have he : e k.succ=C.next (e k.castSucc) := by
        apply Fin.ext
        rw [C.next_val_of_lt _ (by change k.val+1<C.count; omega)]
        rfl
      have hed := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p k.succ) (hpos k.castSucc) ih
      have hturn : Geometry.Basic.SignedAngle.value (p k.castSucc) (p k.succ) = 2*Real.pi*g k.castSucc := by
        change Geometry.Basic.SignedAngle.value (d (C.owner (e k.castSucc))) (d (C.owner (e k.succ))) = _
        rw [he]
        dsimp [g,edgeTurn,Geometry.Basic.SignedAngle.turn]
        field_simp [Real.pi_ne_zero]
      rw [hturn] at hed
      calc
        p k.succ = polarPoint (length (p k.succ)) (angle k.castSucc+2*Real.pi*g k.castSucc) := hed
        _ = _ := by
          congr 1
          change _ = t + 2*Real.pi*pref g (k.castSucc.val+1)
          rw [step]; dsimp [angle]; ring
  let S := chain a b
  have caps := positions k a b hab bad.1 bad.2
  have stiff (j : Fin 15) : g j≤1812/25000 := by
    have h := (edge_domain C hc hu hh (e j)).2
    change g j ≤ Real.arcsin upperRadius/Real.pi at h
    have hs := DiskCovering.N28.Lower.Energy.Area.AnchorGaps.footprint_le_gapCap
    change 2*Real.arcsin upperRadius≤2*Real.pi*(1812/25000) at hs
    exact h.trans ((div_le_iff₀ Real.pi_pos).mpr (by linarith only [hs]))
  have cap (s : Finset (Fin 15)) (hs : s.card≤rest k) : ∑ j∈s,g j≤(rest k:ℝ)*(1812/25000) := by
    have t := Finset.sum_le_sum (s:=s) (fun j _ => stiff j)
    rw [Finset.sum_const,nsmul_eq_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by norm_num))
  have hw : (∑ j∈S,g j)+(∑ j∈Sᶜ,g j)=1 :=
    (Finset.sum_add_sum_compl S g).trans ((e.sum_comp (edgeTurn C)).trans (boundary_centers_turn_one C hc hh))
  let η := angle b-angle a
  have hd : η=(2*Real.pi)*(∑ j∈S,g j) := by
    rw [←interval_sum g a b hab]; dsimp [η,angle]; ring
  have angular (s : Finset (Fin 15)) (hs : 1-(rest k:ℝ)*(1812/25000)≤∑ j∈s,g j) :
      θ k≤2*Real.pi*(∑ j∈s,g j) := by
    have t := mul_le_mul_of_nonneg_left hs (by positivity : 0≤2*Real.pi)
    cases k <;> norm_num [rest,θ] at t ⊢ <;> linarith only [t,Real.pi_gt_d2]
  have u := cap S caps.1
  have v := cap Sᶜ caps.2
  have lower₁ := angular S (by linarith only [hw,v])
  have lower₂ := angular Sᶜ (by linarith only [hw,u])
  have arg : θ k≤η ∧ η≤2*Real.pi-θ k := by
    rw [hd]; refine ⟨lower₁,?_⟩
    nlinarith only [lower₂,congrArg (fun y : ℝ => 2*Real.pi*y) hw]
  have hsum (i) := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hc.covering (C.owner_boundary (e i))
  have far := sqDist_gt_of_radial_sum (hphase a) (hphase b) (eta:=η) rfl
    (show 0≤lengthCap k by cases k <;> norm_num [lengthCap,upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ] : 0≤1-upperRadius)
    (by simpa only [two_mul] using add_le_add (hsum a) (hsum b))
    (show 0≤θ k by cases k <;> norm_num [θ]) (show θ k≤Real.pi by cases k <;> dsimp [θ] <;> linarith [Real.pi_gt_three]) arg (lower k)
  exact (not_lt_of_ge close) far

private theorem edge {a b : Fin 28} (hn : NormalizedCover d upperRadius) (h : VoronoiAdjacent d a b) :
    sqDist (d a) (d b)≤(2*upperRadius)^2 := by
  obtain ⟨_,w,ha,hb⟩ := h
  have m := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
    (show sqDist (d a) w≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering ha)
    (show sqDist (d b) w≤upperRadius^2 by rw [sqDist_swap]; exact cell_distance_le hn.covering hb)
  linarith only [m]

theorem two (hn : NormalizedCover d upperRadius) (h15 : C.count=15) (a b : Fin 15) (le : a≤b)
    {p : Fin 28} (left : VoronoiAdjacent d (C.owner (finCongr h15.symm a)) p)
    (right : VoronoiAdjacent d p (C.owner (finCongr h15.symm b))) :
    b.val-a.val≤3 ∨ 15-(b.val-a.val)≤3 :=
  span hn h15 false a b le (Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (edge hn left) (edge hn right.symm))

theorem three (hn : NormalizedCover d upperRadius) (h15 : C.count=15) (a b : Fin 15) (le : a≤b)
    {p q : Fin 28} (left : VoronoiAdjacent d (C.owner (finCongr h15.symm a)) p)
    (mid : VoronoiAdjacent d p q) (right : VoronoiAdjacent d q (C.owner (finCongr h15.symm b))) :
    b.val-a.val≤5 ∨ 15-(b.val-a.val)≤5 := by
  let o := center h15 a
  let z := center h15 b
  let u := d p
  let v := d q
  have id : 3*(sqDist o u+sqDist u v+sqDist v z)-sqDist o z=
      sqNorm (vsub (vsub o u) (vsub u v))+
      sqNorm (vsub (vsub o u) (vsub v z))+sqNorm (vsub (vsub u v) (vsub v z)) := by
    dsimp [sqNorm,sqDist,vsub]; ring
  have uu : sqDist o u≤(2*upperRadius)^2 := edge hn left
  have uv : sqDist u v≤(2*upperRadius)^2 := edge hn mid
  have vz : sqDist v z≤(2*upperRadius)^2 := edge hn right
  apply span hn h15 true a b le
  change sqDist o z≤4*(3*upperRadius)^2
  nlinarith only [id,uu,uv,vz,sqNorm_nonneg (vsub (vsub o u) (vsub u v)),
    sqNorm_nonneg (vsub (vsub o u) (vsub v z)),sqNorm_nonneg (vsub (vsub u v) (vsub v z))]

end
end DiskCovering.N28.Lower.B15.ShortCaps
