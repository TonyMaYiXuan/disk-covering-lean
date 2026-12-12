module

public import DiskCovering.N29.Lower.B18.ChordData
public import DiskCovering.N29.Lower.B18.Star
public import DiskCovering.Geometry.Rod.AngularWitness

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow FaceSet PhysicalDiagram Rim ShellPatch cover_radius_pos positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Set Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

private theorem first_crossing {b : ℕ} (t : Fin (b+1) → ℝ) {u : ℝ}
    (hlo : t 0 < u) (hhi : u ≤ t (Fin.last b)) :
    ∃ i : Fin b, t i.castSucc < u ∧ u ≤ t i.succ := by
  let S := Finset.univ.filter (fun j : Fin (b+1) => u ≤ t j)
  have hn : S.Nonempty := ⟨Fin.last b,by simp [S,hhi]⟩
  let j := S.min' hn
  have hj : j ∈ S := Finset.min'_mem S hn
  have hju := (Finset.mem_filter.mp hj).2
  have hj0 : j.val ≠ 0 := by
    intro h
    have he : j = 0 := Fin.ext (by simpa using h)
    rw [he] at hju
    exact (not_le_of_gt hlo) hju
  let i : Fin b := ⟨j.val-1,by have := j.isLt; omega⟩
  have his : i.succ = j := Fin.ext (by dsimp [i]; omega)
  refine ⟨i,?_,by simpa only [his] using hju⟩
  by_contra! h
  have hm : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hmin : j ≤ i.castSucc := Finset.min'_le _ _ hm
  have hval : j.val ≤ i.val := hmin
  dsimp [i] at hval
  omega

/-- Radius in unit-disk coordinates, with the literal common offset of
the original nine-shell certificate removed. -/
def reduced (r : ℝ) (z : Point) := length z/r-(1/r-(q:ℝ))

theorem scaled_target {r : ℝ} (hr : 0<r)
    (hu : r≤(Root.cap : ℝ)) : (q:ℝ)<1/r := by
  apply (lt_div_iff₀ hr).mpr
  have h : (q:ℝ)*(Root.cap:ℝ)<1 := by norm_num [q,Root.cap]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num [q])).trans_lt h

theorem reduced_mem {n : ℕ} {d : Fin n→Point} {r : ℝ} (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (i : ↥(positiveOwners d)) :
    (q:ℝ)-1 ≤ reduced r (d i.val) ∧ reduced r (d i.val)≤(q:ℝ) := by
  have hr := cover_radius_pos L.covering
  have lo := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i.val (W.positive_touch i.property)
  have hi : length (d i.val)≤1 := by
    nlinarith [length_sq (d i.val),L.radial_wall i.val,sq_nonneg r,length_nonneg (d i.val)]
  have h := div_le_div_of_nonneg_right lo hr.le
  have hi' := div_le_div_of_nonneg_right hi hr.le
  have he : (1-r)/r=1/r-1 := by field_simp [hr.ne']
  rw [he] at h
  dsimp [reduced]; constructor <;> linarith

/-- Keeping radial differences while translating both radii downward
increases the footprint. The proof also permits an originally tangent
owner, for which the numerator below vanishes. -/
theorem shift_angle {R t e : ℝ} (hR : 0<R) (ht : 0<t) (he : 0≤e)
    (cover : (R-t)^2≤1) :
    beta (R+e) (t+e) ≤ beta R t := by
  let a := 1-(R-t)^2
  have ha : 0≤a := by dsimp [a]; linarith
  have prod : 2*R*t≤2*(R+e)*(t+e) := by
    nlinarith [mul_nonneg hR.le he,mul_nonneg ht.le he,sq_nonneg e]
  have h := div_le_div_of_nonneg_left ha (show 0<2*R*t by positivity) prod
  have ratio (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      (y^2+x^2-1)/(2*y*x)=1-(1-(x-y)^2)/(2*x*y) := by field_simp; ring
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  rw [div_mul_cancel₀ _ Real.pi_ne_zero,div_mul_cancel₀ _ Real.pi_ne_zero]
  apply Real.arccos_le_arccos
  simp only [one_pow]
  rw [ratio R t hR ht,ratio (R+e) (t+e) (by positivity) (by positivity)]
  have heq : R+e-(t+e)=R-t := by ring
  rw [heq]; linarith only [h]

theorem original_footprint_sum {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) :
    Real.pi ≤ ∑ i : ↥(positiveOwners d),beta q (reduced r (d i.val)) := by
  let Z := fun i : ↥(positiveOwners d) => d i.val
  have hr := cover_radius_pos L.covering
  have hsmall : r<1 := hu.trans_lt (by norm_num [Root.cap])
  have hl (i : ↥(positiveOwners d)) : 0<length (Z i) := by
    have hi := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i.val (W.positive_touch i.property)
    dsimp [Z]; linarith
  have cover (p : Point) (hp : sqNorm p=(1:ℝ)^2) : ∃ i,sqDist p (Z i)≤r^2 := by
    obtain ⟨u,hlo,hhi,hp'⟩ := Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.exists_boundary_turn_in_period
      (show sqNorm p=1 by simpa using hp) (D.turns 0).val
    obtain ⟨j,h₁,h₂⟩ := first_crossing (fun i => (D.turns i).val) hlo (by
      rw [D.arcs.closed_arcs.1]; exact hhi)
    have ho : D.owner j∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ j)
    have h := cell_distance_le L.covering (D.arcs.closed_arcs.cell_at j ⟨h₁.le,h₂⟩)
    exact ⟨⟨D.owner j,ho⟩,hp' ▸ h⟩
  have h := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths Z 1 r zero_lt_one hl cover
  have hs := mul_le_mul_of_nonneg_right h Real.pi_pos.le
  rw [one_mul,Finset.sum_mul] at hs
  apply hs.trans (Finset.sum_le_sum _)
  intro i _
  let t := reduced r (Z i)
  let e := 1/r-(q:ℝ)
  have hR := scaled_target hr hu
  have hv := reduced_mem L W i
  change (q:ℝ)-1≤t ∧ t≤q at hv
  have ht : 0<t := by norm_num [q] at hv; linarith [hv.1]
  have left : 0 ≤ 1 - ((q:ℝ) - t) := by linarith [hv.1]
  have right : 0 ≤ 1 + ((q:ℝ) - t) := by linarith [hv.2]
  have hb := shift_angle (R:=(q:ℝ)) (t:=t) (e:=e) (by norm_num [q]) ht (sub_nonneg.mpr hR.le)
    (by nlinarith only [mul_nonneg left right])
  apply le_trans (le_of_eq _) hb
  have hq : (q:ℝ)+e=1/r := by dsimp [e]; ring
  have htv : t+e=length (Z i)/r := by dsimp [t,e,reduced]; ring
  rw [hq,htv]
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  have heq : (length (Z i)^2+1^2-r^2)/(2*length (Z i)*1) =
      ((length (Z i)/r)^2+(1/r)^2-1)/(2*(length (Z i)/r)*(1/r)) := by
    field_simp [hr.ne',(hl i).ne']
  rw [heq]
  simp only [one_pow]

def increment {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (d : Fin n→Point) (P : ShellPatch O Q F) (i : Fin P.size) :=
  Geometry.Basic.SignedAngle.value (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))

def support {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (i : Fin P.size) : ↥O := ⟨P.supporter i,P.genuine_owner i⟩

/-- The real outside face is paid by its own real owner. -/
theorem face_step {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) {a b o : Fin n} (hoO : o∈positiveOwners d)
    (hface : ({a,b,o} : Finset (Fin n))∈D.labels.1) :
    Geometry.Basic.VectorAngle.angle (d a) (d b)≤2*Real.arcsin (1/(reduced r (d o)-1)) := by
  let v := reduced r (d (o))
  have hr := cover_radius_pos L.covering
  have hscale := scaled_target hr hu
  have hv := (reduced_mem L W (⟨o,hoO⟩)).1
  change (q:ℝ)-1≤v at hv
  have hv' : 2<v := by norm_num [q] at hv; linarith
  obtain ⟨w,_,hw⟩ := D.face_rods L.covering hface
  have ha := (hw (a) (by simp)).1
  have hb := (hw (b) (by simp)).1
  have ho := length_le_radius_of_sqDist_le hr.le (hw (o) (by simp)).1
  have htri := length_vsub_triangle (d (o)) w (0,0)
  rw [length_vsub_zero,length_vsub_zero] at htri
  have hle : v≤length (d (o))/r := by dsimp [v,reduced]; linarith
  have hlow : r*(v-1)≤length w := by
    have hh := (le_div_iff₀ hr).mp hle
    nlinarith only [ho,htri,hh]
  have hfar : r<length w := by nlinarith [mul_pos hr (sub_pos.mpr hv')]
  have hratio : r/length w≤1/(v-1) := by
    apply (div_le_div_iff₀ (hr.trans hfar) (by linarith)).mpr
    linarith
  exact (Geometry.Rod.AngularWitness.common_witness_angle hr.le hfar ha hb).trans
    (mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hratio) (by norm_num))

theorem edge_step {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
    (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (i : Fin P.size) :
    |increment d P i|≤2*Real.arcsin (1/(reduced r (d (P.supporter i))-1)) := by
  rw [increment,Geometry.Basic.SignedAngle.abs_value]
  exact face_step D L W hu (P.genuine_owner i) (P.outside i)

/-- Six distinct physical supporting owners can spend at most their
portion of the total eighteen-owner footprint deficits. -/
theorem six_face_angles {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card≤18)
    (tag : Fin 6 → ↥(positiveOwners d)) (distinct : Function.Injective tag)
    (δ : Fin 6→ℝ) (bound : ∀ j,δ j≤2*Real.arcsin (1/(reduced r (d (tag j).val)-1))) :
    (∑ j,δ j)+2*(chordHalf:ℝ)<2*Real.pi-1/100 := by
  let O := ↥(positiveOwners d)
  let z (i : O) := reduced r (d i.val)
  let rebate (i : O) := (arcCap:ℝ)-beta q (z i)
  have pay (i : O) := chargeTree.sound checked (t:=z i)
    (show Exact.Interval.Contains ⟨q-1,q⟩ (z i) by simpa [z,Exact.Interval.Contains] using reduced_mem L W i)
  have nonneg (i : O) : 0≤rebate i := sub_nonneg.mpr (pay i).1
  have sub : ∑ j,rebate (tag j) ≤ ∑ i : O,rebate i := by
    rw [← Finset.sum_image distinct.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonneg i)
  have total : (∑ i : O,rebate i) ≤ 18*(arcCap:ℝ)-Real.pi := by
    have h := original_footprint_sum D L W hu
    simp only [rebate,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_eq_mul,O]
    have hm := mul_le_mul_of_nonneg_right (show ((positiveOwners d).card:ℝ)≤18 by exact_mod_cast hb)
      (show 0≤(arcCap:ℝ) by norm_num [arcCap])
    linarith only [h,hm]
  have edges : (∑ j,δ j) ≤ ∑ j : Fin 6,((intercept:ℝ)+(coeff:ℝ)*rebate (tag j)) :=
    Finset.sum_le_sum (fun j _ => (bound j).trans (pay (tag j)).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at edges
  have hcoeff : 0≤(coeff:ℝ) := by norm_num [coeff]
  have last := mul_le_mul_of_nonneg_left (sub.trans total) hcoeff
  have margin : 2*(chordHalf:ℝ)+6*(intercept:ℝ)+(coeff:ℝ)*(18*arcCap-31415/10000)
      < 2*(31415/10000)-1/100 := by norm_num [chordHalf,arcCap,coeff,intercept]
  norm_num [coeff] at last edges margin
  linarith only [edges,last,margin,Real.pi_gt_d4]

theorem six_supporters {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
    (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card≤18) (edge : Fin 6→Fin P.size)
    (distinct : Function.Injective (fun j => support P (edge j))) :
    (∑ j, |increment d P (edge j)|) + 2*(chordHalf:ℝ) < 2*Real.pi-1/100 := by
  exact six_face_angles D L W hu hb (fun j => support P (edge j)) distinct
    (fun j => |increment d P (edge j)|) (fun j => edge_step D P L W hu _)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
