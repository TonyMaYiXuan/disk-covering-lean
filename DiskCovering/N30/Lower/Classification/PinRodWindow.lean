module

public import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.PinRodWindow
open Root (radius radius_lt_upperRadius upperRadius)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.N30.Lower.Classification.OwnerWindows DiskCovering.N30.Lower.Classification.OwnerRealizations Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi

noncomputable section

variable {n b : Nat} (D : RadialStrictVoronoiCover n radius)
def steps (i j : Fin b) : Nat := (j.val+b-i.val)%b
def delta (i j : Fin b) : ℝ :=
  (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) j.val-(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) i.val+(if j < i then 1 else 0)
theorem short_gates (l : LengthBand) : (0 : ℚ)<l.cap ∧ l.cap<1/2 := by
  cases l <;> decide +kernel

theorem actual_window_upper (hb : D.B=b) (i j : Fin b) :
    delta D i j ≤ (steps i j : ℝ)*(maxTurn : ℝ) := by
  let u:=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary)
  have period : u b=u 0+1 := by
    have outside : D.boundary.count ≤ b := hb.le
    rw [show u b = 1 from (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside D.boundary) outside,
      show u 0 = 0 from (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero D.boundary)]
    norm_num
  have edge (t : Nat) (ht : t<b) : u (t+1)-u t≤(maxTurn : ℝ) := by
    let owner : Fin D.B := ⟨t,by omega⟩
    have h := actual_gap D (D.rho_lt.trans radius_lt_upperRadius) (D.boundary.next owner)
    have he : (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap D.boundary) owner=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next owner) := (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq D.boundary) owner
    rw [←he] at h
    change (if t+1<D.B then u (t+1) else 1)-u t<_ at h
    by_cases hn : t+1<D.B
    · exact (by simpa only [ite_eq_left hn] using h.le)
    · have outside : D.boundary.count ≤ t + 1 := Nat.le_of_not_lt hn
      rw [show u (t + 1) = 1 from (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside D.boundary) outside]
      simpa only [ite_eq_right hn] using h.le
  have hi:=i.isLt
  exact Geometry.FiniteComplex.FiniteRodArc.lift_forward_upper u b (maxTurn : ℝ) (by omega) period edge i.val j.val i.isLt j.isLt

theorem swap_delta {i j : Fin b} (h : i≠j) : delta D i j+delta D j i=1 := by
  rcases lt_or_gt_of_ne h with hi|hi
  · simp [delta,hi,not_lt_of_gt hi]; ring
  · simp [delta,hi,not_lt_of_gt hi]; ring

private theorem node_distance {u v : Node D} (h : Incident D u v ∨ Incident D v u) :
    length (vsub u.point v.point) ≤ D.rho := by
  have he : length (vsub u.point v.point)^2=sqDist u.point v.point := by rw [length_sq]; rfl
  have hb : sqDist u.point v.point≤D.rho^2 := by
    rcases h with h|h
    · exact h.bound
    · calc
        sqDist u.point v.point=sqDist v.point u.point := by dsimp [sqDist]; ring
        _ ≤ D.rho^2 := h.bound
  nlinarith only [he,hb,D.radius_nonneg,length_nonneg (vsub u.point v.point)]

/-- A path is made entirely of incidences in the given Voronoi diagram.
Its endpoints are original boundary switches. -/
def Joins (hb : D.B=b) (l : LengthBand) (i j : Fin b) : Prop :=
  ∃ p : Fin (l.steps+1)→Node D,p 0=.pin (i.cast hb.symm) ∧
    p (Fin.last l.steps)=.pin (j.cast hb.symm) ∧
    ∀ t : Fin l.steps,Incident D (p t.castSucc) (p t.succ) ∨ Incident D (p t.succ) (p t.castSucc)

theorem cap (hb : D.B=b) (l : LengthBand) (i j : Fin b) (p : Joins D hb l i j)
    (lo : 0≤delta D i j) (hi : delta D i j<1-(l.cap : ℝ)) : delta D i j<(l.cap : ℝ) := by
  obtain ⟨z,hz,ht,hrod⟩:=p
  let u:=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) i.val
  let v:=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) j.val + (if j < i then 1 else 0)
  have hd : v-u=delta D i j := by dsimp [delta,v,u]; ring
  have hu : boundaryPoint u=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) (z 0).point := by
    rw [hz]
    exact ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (i.cast hb.symm)).symm
  have hv : boundaryPoint v=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) (z (Fin.last l.steps)).point := by
    rw [ht]
    dsimp only [v]
    by_cases hj : j < i
    · rw [ite_eq_left hj,boundaryPoint_period_one]
      exact ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (j.cast hb.symm)).symm
    · rw [ite_eq_right hj,add_zero]
      exact ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (j.cast hb.symm)).symm
  have hdistance (a b : Point) : length (vsub ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) a) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) b))=
      length (vsub a b) := by
    have h := (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist D.boundary) a b
    have e (p q : Point) : length (vsub p q)^2=sqDist p q := by rw [length_sq]; rfl
    rw [←e,←e] at h
    nlinarith only [h,length_nonneg (vsub a b),length_nonneg (vsub ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) a) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) b))]
  have hlen : length (vsub (boundaryPoint u) (boundaryPoint v))≤l.steps*D.rho := by
    rw [hu,hv,hdistance]
    exact Geometry.FiniteComplex.FiniteRodArc.fin_rodPath_distance (fun t => (z t).point) D.rho (fun t => node_distance D (hrod t))
  have h0 : 0≤(l.cap : ℝ) := by exact_mod_cast (short_gates l).1.le
  have hhalf : (l.cap : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le.mpr (short_gates l).2.le : (l.cap : ℝ) ≤ ((1 / 2 : ℚ) : ℝ))
  rw [←hd] at lo hi ⊢
  exact Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length _ upperRadius _ D.rho u v h0 hhalf
    (D.rho_lt.trans radius_lt_upperRadius).le lo (by linarith) hi hlen (margin l)

def reverseLimit (l : LengthBand) : ℕ := match l with
  | .four => 12 | .six => 11 | .eight => 9

private theorem reverse_price (l : LengthBand) :
    (reverseLimit l : ℚ)*maxTurn<1-l.cap := by cases l <;> decide +kernel

theorem cyclic_count (i j : Fin b) (hne : i≠j) : steps i j+steps j i=b := by
  have ne : i.val≠j.val := fun e=>hne (Fin.ext e)
  have hi:=i.isLt
  have hj:=j.isLt
  have rule (u v : ℕ) (hu : u<b) (hv : v<b) (hlt : u<v) :
      (v+b-u)%b=v-u ∧ (u+b-v)%b=u+b-v := by
    have a : v+b-u=(v-u)+b := by omega
    rw [a,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : v-u<b),
      Nat.mod_eq_of_lt (by omega : u+b-v<b)]
    exact ⟨rfl,rfl⟩
  unfold steps
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨a,c⟩:=rule _ _ hi hj h
    rw [a,c];omega
  · obtain ⟨a,c⟩:=rule _ _ hj hi h
    rw [a,c];omega

/-- A short true incidence path leaves enough physical responsibilities on its complement. -/
theorem sixteen_span (hb : D.B=16) (l : LengthBand) (i j : Fin 16)
    (p : Joins D hb l i j) (short : delta D i j≤1/2) :
    steps i j ≤ (match l with | .four=>3 | .six=>4 | .eight=>6) := by
  by_cases eq : i=j
  · subst j
    have low:=i.isLt
    have zero : i.val+16-i.val=16 := by omega
    simp [steps,zero]
  have count:=cyclic_count i j eq
  have rev : reverseLimit l<steps j i := by
    by_contra! small
    have cost : (reverseLimit l : ℝ)*(maxTurn : ℝ)<1-(l.cap:ℝ) := by
      exact_mod_cast reverse_price l
    have nonneg : 0≤(maxTurn:ℝ) := by norm_num [maxTurn]
    have le : (steps j i:ℝ)≤(reverseLimit l:ℝ) := by exact_mod_cast small
    have rem:=(actual_window_upper D hb j i).trans_lt ((mul_le_mul_of_nonneg_right le nonneg).trans_lt cost)
    have sum:=swap_delta D eq
    have pos : 0<(l.cap:ℝ) := by exact_mod_cast (short_gates l).1
    have half : (l.cap : ℝ) < 1 / 2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        (Rat.cast_lt.mpr (short_gates l).2 : (l.cap : ℝ) < ((1 / 2 : ℚ) : ℝ))
    have bound:=cap D hb l i j p (by linarith only [pos,rem,sum]) (by linarith only [short,half])
    linarith only [bound,rem,sum]
  cases l <;> simp only [reverseLimit] at rev ⊢ <;> omega

end
end DiskCovering.N30.Lower.Classification.PinRodWindow
