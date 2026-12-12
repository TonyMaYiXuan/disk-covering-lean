module

public import DiskCovering.Geometry.Radial.RadialBoundaryCycle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

/-!
# Short paths on the actual boundary-owner cycle

A graph path is a path in the Voronoi graph of one actual cover.  Each
chosen endpoint belongs to its original responsibility arc.  Counting both
complementary arc intervals, together with the chord obstruction, bounds
the cyclic distance of the endpoint owners.  No order of a separate shell
cycle, planar annulus classification, or fixed disk count is assumed.

The finite endpoint argument takes the numerical caps as parameters.
-/
namespace DiskCovering.Geometry.Radial.BoundaryPathSpan
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

/-- Uniform successive-difference bounds telescope on every genuine finite
subinterval. The argument preserves both endpoints, including the seam. -/
theorem sequence_difference_bound {n : ℕ} (x : Fin (n+1) → ℝ) (D : ℝ)
    (hstep : ∀ i : Fin n, x i.succ-x i.castSucc ≤ D)
    (a b : Fin (n+1)) (hab : a.val ≤ b.val) :
    x b-x a ≤ ((b.val-a.val : ℕ) : ℝ)*D := by
  let X : ℕ → ℝ := fun k => if hk : k < n+1 then x ⟨k,hk⟩ else 0
  let f : ℕ → ℝ := fun k => X (a.val+k)
  have hlocal (k : ℕ) (hk : k ∈ Finset.range (b.val-a.val)) :
      f (k+1)-f k ≤ D := by
    have hk' := Finset.mem_range.mp hk
    have hidx : a.val+k < n := by omega
    have hidx0 : a.val+k < n+1 := by omega
    have hidx1 : a.val+(k+1) < n+1 := by omega
    have h := hstep ⟨a.val+k,hidx⟩
    simp only [f, X, dite_eq_left hidx0, dite_eq_left hidx1]
    convert h using 1; congr 2
  have hsum : (∑ k ∈ Finset.range (b.val-a.val), (f (k+1)-f k)) ≤
      ((b.val-a.val : ℕ) : ℝ)*D := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (b.val-a.val), D := Finset.sum_le_sum hlocal
      _ = _ := by simp
  have hf0 : f 0 = x a := by
    simp only [f, Nat.add_zero, X, dite_eq_left a.isLt]
  have hfb : f (b.val-a.val) = x b := by
    have he : a.val+(b.val-a.val) = b.val := by omega
    simp only [f, he, X, dite_eq_left b.isLt]
  rw [Finset.sum_range_sub,hf0,hfb] at hsum
  exact hsum

def endpoint {n : ℕ} (i : Fin n) (side : Fin 2) : Fin (n+1) :=
  ⟨i.val+side.val,by omega⟩

/-- The ordinary index difference and its complementary cyclic difference
are both retained. Neither is assumed to be the shorter geometric angle. -/
def cyclicSpan {n : ℕ} (i j : Fin n) : ℕ :=
  let d := (i.val-j.val)+(j.val-i.val)
  min d (n-d)

theorem cyclicSpan_comm {n : ℕ} (i j : Fin n) : cyclicSpan i j = cyclicSpan j i := by
  simp only [cyclicSpan,Nat.add_comm]

@[simp] theorem cyclicSpan_self {n : ℕ} (i : Fin n) : cyclicSpan i i = 0 := by
  simp [cyclicSpan]

/-- Choose one of the TWO genuine endpoints of each ordered owner arc.
If the owner span violates the proposed bound, the selected endpoints have
at most M responsibility gaps in either circular direction. -/
theorem balanced_endpoints {n M : ℕ} (hM : M+2 ≤ n) (hn : n ≤ 2*M)
    (i j : Fin n) (hij : i.val < j.val)
    (hbad : n-M-2 < cyclicSpan i j) :
    ∃ s t : Fin 2, (endpoint i s).val ≤ (endpoint j t).val ∧
      (endpoint j t).val-(endpoint i s).val ≤ M ∧
      n-((endpoint j t).val-(endpoint i s).val) ≤ M := by
  have hspan : cyclicSpan i j = min (j.val-i.val) (n-(j.val-i.val)) := by
    simp [cyclicSpan,Nat.sub_eq_zero_of_le hij.le]
  rw [hspan] at hbad
  have hmin : n-M-1 ≤ j.val-i.val ∧ n-M-1 ≤ n-(j.val-i.val) := by omega
  by_cases hlo : j.val-i.val < n-M
  · refine ⟨0,1,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega
  by_cases hhi : M < j.val-i.val
  · refine ⟨1,0,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega
  · refine ⟨0,0,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega


variable {n : ℕ} {c : Fin n → Point} {ρ : ℝ}

/-- The radius bound on an actual Voronoi edge uses one common cell point. -/
theorem edge_length (hc : covers n c ρ) {i j : Fin n}
    (hij : (siteGraph c).Adj i j) :
    length (vsub (c i) (c j)) ≤ 2*ρ := by
  obtain ⟨_hne,p,hpi,hpj⟩ := hij
  have hi : length (vsub p (c i)) ≤ ρ :=
    length_le_of_sq_le hc.1 (cell_distance_le hc hpi)
  have hj : length (vsub p (c j)) ≤ ρ :=
    length_le_of_sq_le hc.1 (cell_distance_le hc hpj)
  have htri := length_vsub_triangle (c i) p (c j)
  rw [length_vsub_swap (c i) p] at htri
  linarith

theorem walk_length (hc : covers n c ρ) {i j : Fin n}
    (p : (siteGraph c).Walk i j) :
    length (vsub (c i) (c j)) ≤ 2*ρ*(p.length : ℝ) := by
  induction p with
  | nil => simp [vsub,length,sqNorm]
  | @cons i j k hij p ih =>
    calc
      _ ≤ length (vsub (c i) (c j))+length (vsub (c j) (c k)) :=
        length_vsub_triangle _ _ _
      _ ≤ 2*ρ+2*ρ*(p.length : ℝ) := add_le_add (edge_length hc hij) ih
      _ = _ := by
        simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
        ring

namespace BoundaryCycle
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

variable (D : UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle c)

def phase (i : Fin (D.count+1)) : ℝ := 2*Real.pi*D.turns i

def anchor (i : Fin D.count) (side : Fin 2) : Point :=
  boundaryPoint (D.turns (endpoint i side))

theorem phase_period : phase D (Fin.last D.count)-phase D 0 = 2*Real.pi := by
  dsimp [phase]
  have hp := D.period
  have hp' : D.turns (Fin.last D.count) = D.turns 0+1 := by
    convert hp using 1
    congr 2
  rw [hp']
  ring

theorem phase_step {A : ℝ}
    (hstep : ∀ i : Fin D.count, D.turns i.succ-D.turns i.castSucc ≤ A)
    (i : Fin D.count) : phase D i.succ-phase D i.castSucc ≤ 2*Real.pi*A := by
  have h := mul_le_mul_of_nonneg_left (hstep i) (by positivity : 0 ≤ 2*Real.pi)
  dsimp [phase]
  nlinarith only [h]

theorem phase_difference {A : ℝ}
    (hstep : ∀ i : Fin D.count, D.turns i.succ-D.turns i.castSucc ≤ A)
    (a b : Fin (D.count+1)) (hab : a.val ≤ b.val) :
    phase D b-phase D a ≤ ((b.val-a.val : ℕ) : ℝ)*(2*Real.pi*A) :=
  sequence_difference_bound (phase D) _ (phase_step D hstep) a b hab

theorem phase_complement {A : ℝ}
    (hstep : ∀ i : Fin D.count, D.turns i.succ-D.turns i.castSucc ≤ A)
    (a b : Fin (D.count+1)) (hab : a.val ≤ b.val) :
    2*Real.pi-(phase D b-phase D a) ≤
      ((D.count-(b.val-a.val) : ℕ) : ℝ)*(2*Real.pi*A) := by
  have hleft := phase_difference D hstep 0 a (by simp)
  have hright := phase_difference D hstep b (Fin.last D.count) (by
    simp only [Fin.val_last]
    omega)
  simp only [Fin.val_zero,Nat.sub_zero,Fin.val_last] at hleft hright
  have hnat : D.count-b.val+a.val = D.count-(b.val-a.val) := by omega
  calc
    _ = (phase D (Fin.last D.count)-phase D b)+(phase D a-phase D 0) := by
      linarith [phase_period D]
    _ ≤ ((D.count-b.val : ℕ) : ℝ)*(2*Real.pi*A)+
        (a.val : ℝ)*(2*Real.pi*A) := add_le_add hright hleft
    _ = _ := by rw [←add_mul,←Nat.cast_add,hnat]

theorem anchor_length (hc : covers n c ρ) (i : Fin D.count) (side : Fin 2) :
    length (vsub (anchor D i side) (c (D.owner i))) ≤ ρ := by
  have hends := D.arc_endpoints i
  fin_cases side
  · apply length_le_of_sq_le hc.1
    apply cell_distance_le hc
    change VoronoiCell c (D.owner i)
      (boundaryPoint (D.turns (endpoint i ⟨0,by omega⟩)))
    rw [show endpoint i ⟨0,by omega⟩ = i.castSucc from
      Fin.ext (by simp [endpoint])]
    exact hends.1
  · apply length_le_of_sq_le hc.1
    apply cell_distance_le hc
    change VoronoiCell c (D.owner i)
      (boundaryPoint (D.turns (endpoint i ⟨1,by omega⟩)))
    rw [show endpoint i ⟨1,by omega⟩ = i.succ from
      Fin.ext (by simp [endpoint])]
    exact hends.2

theorem anchor_path_bound (hc : covers n c ρ) {U : ℝ} (hρ : ρ ≤ U)
    {i j : Fin D.count} {ℓ : ℕ}
    (p : (siteGraph c).Walk (D.owner i) (D.owner j)) (hlen : p.length ≤ ℓ)
    (s t : Fin 2) :
    length (vsub (anchor D i s) (anchor D j t)) ≤ 2*((ℓ : ℝ)+1)*U := by
  have ha := anchor_length D hc i s
  have hb := anchor_length D hc j t
  have hp := walk_length hc p
  have hlenR : (p.length : ℝ) ≤ ℓ := by exact_mod_cast hlen
  calc
    _ ≤ length (vsub (anchor D i s) (c (D.owner i)))+
        length (vsub (c (D.owner i)) (anchor D j t)) := length_vsub_triangle _ _ _
    _ ≤ ρ+(length (vsub (c (D.owner i)) (c (D.owner j)))+
        length (vsub (c (D.owner j)) (anchor D j t))) :=
      add_le_add ha (length_vsub_triangle _ _ _)
    _ ≤ ρ+(2*ρ*(p.length : ℝ)+ρ) := by
      apply add_le_add (le_refl _)
      apply add_le_add hp
      simpa only [length_vsub_swap (c (D.owner j)) (anchor D j t)] using hb
    _ = 2*((p.length : ℝ)+1)*ρ := by ring
    _ ≤ 2*((ℓ : ℝ)+1)*ρ := mul_le_mul_of_nonneg_right (by linarith) hc.1
    _ ≤ _ := mul_le_mul_of_nonneg_left hρ (by positivity)

/-- Two balanced genuine endpoint arcs cannot coexist with this short path.
Both geometric orientations of the chord are covered by the same sine bound. -/
theorem balanced_path_impossible (hc : covers n c ρ)
    {U A θ : ℝ} {ℓ M : ℕ} (hρ : ρ ≤ U) (hA : 0 ≤ A)
    (hstep : ∀ i : Fin D.count, D.turns i.succ-D.turns i.castSucc ≤ A)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hsin : ((ℓ : ℝ)+1)*U < Real.sin (θ/2))
    (hbudget : θ+(M : ℝ)*(2*Real.pi*A) < 2*Real.pi)
    {i j : Fin D.count}
    (p : (siteGraph c).Walk (D.owner i) (D.owner j)) (hlen : p.length ≤ ℓ)
    (s t : Fin 2) (hab : (endpoint i s).val ≤ (endpoint j t).val)
    (hfCount : (endpoint j t).val-(endpoint i s).val ≤ M)
    (hbCount : D.count-((endpoint j t).val-(endpoint i s).val) ≤ M) : False := by
  let a := endpoint i s
  let b := endpoint j t
  let G := phase D b-phase D a
  have hcap0 : 0 ≤ 2*Real.pi*A := by positivity
  have hf := phase_difference D hstep a b hab
  have hb := phase_complement D hstep a b hab
  have hfR : ((b.val-a.val : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hfCount
  have hbR : ((D.count-(b.val-a.val) : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hbCount
  have hfAngle : G ≤ (M : ℝ)*(2*Real.pi*A) :=
    hf.trans (mul_le_mul_of_nonneg_right hfR hcap0)
  have hbAngle : 2*Real.pi-G ≤ (M : ℝ)*(2*Real.pi*A) :=
    hb.trans (mul_le_mul_of_nonneg_right hbR hcap0)
  have hG : θ ≤ G ∧ G ≤ 2*Real.pi-θ := by constructor <;> linarith
  have hleft : anchor D i s = Wheel.PolarChordDistance.polarPoint 1 (phase D a) := by
    simp [anchor,phase,a,boundaryPoint,Wheel.PolarChordDistance.polarPoint]
  have hright : anchor D j t = Wheel.PolarChordDistance.polarPoint 1 (phase D b) := by
    simp [anchor,phase,b,boundaryPoint,Wheel.PolarChordDistance.polarPoint]
  let q := ((ℓ : ℝ)+1)*U
  have hU : 0 ≤ U := hc.1.trans hρ
  have hfar : 4*q^2 < sqDist (anchor D i s) (anchor D j t) := by
    apply Wheel.PolarChordDistance.sqDist_gt_of_radial_sum
      (R := 1) (S := 1) (H := 1) (eta := G) (angleMin := θ)
      hleft hright rfl (by dsimp [q]; positivity) (by norm_num) (by norm_num)
      hθ0 hθπ hG
    dsimp [q]
    nlinarith only [hsin]
  have hnear := anchor_path_bound D hc hρ p hlen s t
  have hsquare := mul_self_le_mul_self
    (length_nonneg (vsub (anchor D i s) (anchor D j t))) hnear
  have hlength : length (vsub (anchor D i s) (anchor D j t))^2 =
      sqDist (anchor D i s) (anchor D j t) := length_sq _
  dsimp [q] at hfar
  nlinarith only [hsquare,hlength,hfar]

/-- A uniform necessary condition on one original owner cycle.  The chosen
path need not be simple, and no relation to a second cyclic order is assumed. -/
theorem owner_path_span (hc : covers n c ρ)
    {U A θ : ℝ} {ℓ M : ℕ} (hρ : ρ ≤ U) (hA : 0 ≤ A)
    (hstep : ∀ i : Fin D.count, D.turns i.succ-D.turns i.castSucc ≤ A)
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hsin : ((ℓ : ℝ)+1)*U < Real.sin (θ/2))
    (hbudget : θ+(M : ℝ)*(2*Real.pi*A) < 2*Real.pi)
    (hM : M+2 ≤ D.count) (hn : D.count ≤ 2*M)
    {i j : Fin D.count}
    (p : (siteGraph c).Walk (D.owner i) (D.owner j)) (hlen : p.length ≤ ℓ) :
    cyclicSpan i j ≤ D.count-M-2 := by
  have ordered {i j : Fin D.count} (hij : i.val ≤ j.val)
      (p : (siteGraph c).Walk (D.owner i) (D.owner j)) (hlen : p.length ≤ ℓ) :
      cyclicSpan i j ≤ D.count-M-2 := by
    by_cases he : i=j
    · subst j; simp
    have hlt : i.val<j.val := by
      have hne : i.val≠j.val := fun h => he (Fin.ext h)
      omega
    by_contra hbad
    obtain ⟨s,t,hab,hf,hb⟩ := balanced_endpoints hM hn i j hlt (Nat.lt_of_not_ge hbad)
    exact balanced_path_impossible D hc hρ hA hstep hθ0 hθπ hsin hbudget
      p hlen s t hab hf hb
  by_cases hij : i.val ≤ j.val
  · exact ordered hij p hlen
  · rw [cyclicSpan_comm]
    exact ordered (le_of_not_ge hij) p.reverse (by simpa using hlen)

end BoundaryCycle
end
end DiskCovering.Geometry.Radial.BoundaryPathSpan
