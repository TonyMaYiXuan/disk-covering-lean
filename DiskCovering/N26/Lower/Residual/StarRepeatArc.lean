module

public import DiskCovering.N26.Lower.Residual.StarSix

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.RepeatArc
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.Envelope Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Energy.Analytic.RadialEndpointCapacity
open scoped Classical BigOperators
noncomputable section

/-- Angular distance traversed inside the cone of a fixed original support is
removed once, irrespective of the positions of its two supporting edges.
The lift's integer seam jump retains the winding after this removal. -/
def clip (g a : ℝ) := max (-g) (min g a)
def outside (g a : ℝ) := a-clip g a

private theorem clip_range {g : ℝ} (h : 0≤g) (a : ℝ) : clip g a∈Set.Icc (-g) g :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem outside_mono (g : ℝ) : Monotone (outside g) := by
  intro a b ab
  unfold outside clip
  simp only [max_def,min_def]
  split_ifs <;> linarith

private theorem outside_range {g a : ℝ} (g0 : 0≤g) (gp : g≤Real.pi)
    (ha : |a|≤Real.pi) : outside g a∈Set.Icc (-Real.pi+g) (Real.pi-g) := by
  obtain ⟨a0,a1⟩ := abs_le.mp ha
  unfold outside clip
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem seam {p q O : Point} (hp : 0<length p) (hq : 0<length q) (hO : 0<length O) :
    ∃ k : ℤ,signedIncrement p q=signedIncrement O q-signedIncrement O p+(k:ℝ)*(2*Real.pi) := by
  have hp' := pointComplex_ne_zero_of_length_pos hp
  have hq' := pointComplex_ne_zero_of_length_pos hq
  have hO' := pointComplex_ne_zero_of_length_pos hO
  have e : ((signedIncrement p q-(signedIncrement O q-signedIncrement O p):ℝ):Real.Angle)=0 := by
    unfold signedIncrement
    rw [Real.Angle.coe_sub,Real.Angle.coe_sub,Complex.arg_div_coe_angle hq' hp',
      Complex.arg_div_coe_angle hq' hO',Complex.arg_div_coe_angle hp' hO']
    abel
  obtain ⟨k,hk⟩ := Real.Angle.coe_eq_zero_iff.mp e
  refine ⟨k,?_⟩
  rw [zsmul_eq_mul] at hk
  linarith only [hk]

private theorem once_le {a b δ g : ℝ} {k : ℤ} (g0 : 0≤g) (gp : g≤Real.pi)
    (aπ : |a|≤Real.pi) (bπ : |b|≤Real.pi)
    (eq : δ=b-a+(k:ℝ)*(2*Real.pi)) :
    outside g b-outside g a+(k:ℝ)*(2*Real.pi-2*g)≤|δ| := by
  rcases lt_trichotomy k 0 with neg|zero|pos
  · have hi : (k:ℝ)≤-1 := by exact_mod_cast (show k≤-1 by omega)
    have product := mul_le_mul_of_nonneg_right hi (by linarith : 0≤2*Real.pi-2*g)
    linarith only [(outside_range g0 gp aπ).1,(outside_range g0 gp bπ).2,abs_nonneg δ,product]
  · subst k
    simp only [Int.cast_zero,zero_mul,add_zero] at eq ⊢
    rcases le_total a b with ab|ba
    · have mono : clip g a≤clip g b := max_le_max_left _ (min_le_min_left _ ab)
      dsimp only [outside]; linarith only [eq,le_abs_self δ,mono]
    · linarith only [outside_mono g ba,abs_nonneg δ]
  · have hi : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    have product := mul_le_mul_of_nonneg_right hi (by linarith : 0≤2*g)
    dsimp only [outside]
    nlinarith only [eq,le_abs_self δ,(clip_range g0 a).2,(clip_range g0 b).1,product]

/-- Projecting away one actual disk's angular shadow gives an additive
bound on all parts of the ring carried by other sources. -/
theorem collapse {I : Type*} [Fintype I] [DecidableEq I] (next : Equiv.Perm I)
    (p : I → Point) (marked : I → Prop) [DecidablePred marked]
    (O : Point) (g : ℝ) (g0 : 0≤g) (gp : g≤Real.pi)
    (hO : 0<length O) (hpos : ∀ i,0<length (p i))
    (wind : 2*Real.pi≤∑ i,signedIncrement (p i) (p (next i)))
    (holds : ∀ i,marked i → signedIncrement (p i) (p (next i))=
      signedIncrement O (p (next i))-signedIncrement O (p i))
    (inside : ∀ i,marked i → |signedIncrement O (p i)|≤g ∧ |signedIncrement O (p (next i))|≤g) :
    2*Real.pi≤2*g+∑ i,if marked i then 0 else |signedIncrement (p i) (p (next i))| := by
  let a := fun i => signedIncrement O (p i)
  let δ := fun i => signedIncrement (p i) (p (next i))
  choose k step using fun i => seam (hpos i) (hpos (next i)) hO
  have cancel := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun i _ => step i)
  have rotate : (∑ i, signedIncrement O (p (next i)))=∑ i, signedIncrement O (p i) :=
    Equiv.sum_comp next a
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at cancel
  rw [rotate,sub_self,zero_add] at cancel
  have loops : (1:ℝ)≤∑ i,(k i:ℝ) := by
    have compare := wind.trans_eq cancel
    change 2*Real.pi≤(∑ i,(k i:ℝ))*(2*Real.pi) at compare
    by_contra! bad
    have lt := mul_lt_mul_of_pos_right bad (by positivity : 0<2*Real.pi)
    linarith only [compare,lt]
  have v (i : I) : outside g (a (next i))-outside g (a i)+(k i:ℝ)*(2*Real.pi-2*g)≤
      if marked i then 0 else |δ i| := by
    by_cases mark : marked i
    · obtain ⟨left,right⟩ := inside i mark
      have vanish {x : ℝ} (h : |x|≤g) : outside g x=0 := by
        obtain ⟨l,u⟩ := abs_le.mp h
        simp only [outside,clip,min_eq_right u,max_eq_right l,sub_self]
      have zero : (k i:ℝ)=0 := by
        have e : (k i:ℝ)*(2*Real.pi)=0 := by linarith only [holds i mark,step i]
        exact (mul_eq_zero.mp e).resolve_right (by positivity)
      simp only [ite_eq_left mark,zero,zero_mul,add_zero]
      rw [vanish right,vanish left]; norm_num
    · rw [ite_eq_right mark]
      exact once_le g0 gp (Complex.abs_arg_le_pi _) (Complex.abs_arg_le_pi _) (step i)
  have out := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => v i)
  have rotateOutside : (∑ i, outside g (a (next i)))=∑ i, outside g (a i) :=
    Equiv.sum_comp next (fun i => outside g (a i))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at out
  rw [rotateOutside,sub_self,zero_add] at out
  have lower := mul_le_mul_of_nonneg_right loops (by linarith : 0≤2*Real.pi-2*g)
  linarith only [lower,out]


variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def endpointTotal (i : Fin C.cycle.length) : ℝ :=
  angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i))

theorem shell_positive (i : Fin C.cycle.length) : 0<length (site C i) := by
  have lo := (original_shell_range C i).1
  change 126/100≤length (scaledSite D.center (C.cycle.vertex i)) at lo
  rw [scaled_length] at lo
  have e := (le_div_iff₀ workingUpper_pos).mp lo
  exact (by positivity : 0<(126/100:ℝ)*workingUpper).trans_le e

theorem physical_delta (i : Fin C.cycle.length) :
    signedIncrement (site C i) (site C (finRotate _ i))=(first C i+second C i)*(2*Real.pi) := by
  rw [adds, Geometry.Basic.SignedAngle.turn,div_mul_cancel₀ _ (by positivity : (2*Real.pi:ℝ)≠0)]
  exact (signed_value_eq_increment (shell_positive C i) (shell_positive C _)).symm

theorem endpoint_bound (i : Fin C.cycle.length) :
    |signedIncrement (site C i) (site C (finRotate _ i))|≤endpointTotal C i := by
  have e := physical_delta C i
  rw [first,second,Geometry.Basic.SignedAngle.turn,Geometry.Basic.SignedAngle.turn] at e
  field_simp [Real.pi_ne_zero] at e
  have delta : signedIncrement (site C i) (site C (finRotate _ i))=
      Geometry.Basic.SignedAngle.value (site C i) (witness C i)+Geometry.Basic.SignedAngle.value (witness C i) (site C (finRotate _ i)) := by
    linarith only [e]
  rw [delta]
  simpa only [Geometry.Basic.SignedAngle.abs_value,endpointTotal,angle_symm (site C i) (witness C i)] using
    (abs_add_le (Geometry.Basic.SignedAngle.value (site C i) (witness C i)) (Geometry.Basic.SignedAngle.value (witness C i) (site C (finRotate _ i))))

def ownerHalf (o : Fin D.B) : ℝ :=
  Real.arcsin (2*workingUpper/length (D.center (D.boundary.owner o)))

theorem marked_rods {o : Fin D.B} (i : Fin C.cycle.length) (label : ownerLabel C i=o)
    (second : Bool) : sqDist (site C (shellSlot C i second)) (D.center (D.boundary.owner o))≤(2*workingUpper)^2 := by
  obtain ⟨v,w⟩ := three_rods C i second
  rw [label] at w
  have va := length_le_radius_of_sqDist_le workingUpper_pos.le v
  have wb := length_le_radius_of_sqDist_le workingUpper_pos.le (sqDist_swap _ _ ▸ w)
  have sum := length_vsub_triangle (site C (shellSlot C i second)) (witness C i) (D.center (D.boundary.owner o))
  have bound : length (vsub (site C (shellSlot C i second)) (D.center (D.boundary.owner o)))≤2*workingUpper := by
    linarith only [sum,va,wb]
  have square := mul_self_le_mul_self (length_nonneg _) bound
  rw [←pow_two] at square
  have lengthEq : length (vsub (site C (shellSlot C i second)) (D.center (D.boundary.owner o)))^2 =
      sqDist (site C (shellSlot C i second)) (D.center (D.boundary.owner o)) := length_sq _
  rw [lengthEq] at square
  simpa only [pow_two] using square

theorem physical (o : Fin D.B) :
    2*Real.pi≤2*ownerHalf (D:=D) o+
      ∑ i,if ownerLabel C i=o then 0 else endpointTotal C i := by
  let c := D.center (D.boundary.owner o)
  have low := (original_owner_range (D:=D) o).1
  change 326/100≤length (scaledSite D.center (D.boundary.owner o)) at low
  rw [scaled_length] at low
  have scaled := (le_div_iff₀ workingUpper_pos).mp low
  have far : 2*workingUpper<length c :=
    (mul_lt_mul_of_pos_right (show (2:ℝ)<326/100 by norm_num) workingUpper_pos).trans_le scaled
  have pos : 0<length c := (mul_pos (by norm_num) workingUpper_pos).trans far
  have rad : (2*workingUpper)^2<sqNorm c := by
    rw [←length_sq]; nlinarith only [mul_self_lt_mul_self (by positivity : 0≤2*workingUpper) far]
  have range : 0≤ownerHalf (D:=D) o ∧ ownerHalf (D:=D) o≤Real.pi := by
    constructor
    · have := Real.arcsin_le_arcsin (div_nonneg (by positivity : 0≤2*workingUpper) pos.le)
      simpa only [Real.arcsin_zero,ownerHalf] using this
    · unfold ownerHalf
      linarith only [(Real.arcsin_mem_Icc (2*workingUpper/length c)).2,Real.pi_pos]
  have wind := mul_le_mul_of_nonneg_right (DiskCovering.N26.Lower.Residual.ShellTurns.winding C) (by positivity : 0≤2*Real.pi)
  rw [one_mul,Finset.sum_mul] at wind
  simp_rw [←physical_delta C] at wind
  have step (i : Fin C.cycle.length) (hi : ownerLabel C i=o) :=
    signedIncrement_common_disk rad (marked_rods C i hi false) (marked_rods C i hi true)
  have cone (i : Fin C.cycle.length) (hi : ownerLabel C i=o) (d : Bool) :
      |signedIncrement c (site C (shellSlot C i d))|≤ownerHalf (D:=D) o := by
    rw [abs_signedIncrement pos (shell_positive C _)]
    exact rod_angle_cap (by positivity) far (marked_rods C i hi d)
  have poly := collapse (finRotate _) (site C) (fun i => ownerLabel C i=o) c _ range.1 range.2
    pos (shell_positive C) wind step (fun i hi => ⟨cone i hi false,cone i hi true⟩)
  have each (i : Fin C.cycle.length) :
      (if ownerLabel C i=o then 0 else |signedIncrement (site C i) (site C (finRotate _ i))|) ≤
        (if ownerLabel C i=o then 0 else endpointTotal C i) := by
    by_cases h : ownerLabel C i=o
    · simp only [ite_eq_left h,le_refl]
    · simpa only [ite_eq_right h] using endpoint_bound C i
  exact poly.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => each i)))

/-- Both geometric sums price the same cycle. The interpolation remains
valid when the distinguished owner's two actual supports are nonadjacent. -/
theorem blended (o : Fin D.B) {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    2*Real.pi≤2*u*ownerHalf (D:=D) o+
      ∑ i,(if ownerLabel C i=o then 1-u else 1)*endpointTotal C i := by
  have a := mul_le_mul_of_nonneg_left (physical C o) hu.1
  have f := endpoint_winding C
  change 2*Real.pi≤∑ i,endpointTotal C i at f
  have b := mul_le_mul_of_nonneg_left f (sub_nonneg.mpr hu.2)
  have ep (i : Fin C.cycle.length) :
      (if ownerLabel C i=o then 1-u else 1)*endpointTotal C i=
        u*(if ownerLabel C i=o then 0 else endpointTotal C i)+(1-u)*endpointTotal C i := by
    split_ifs <;> ring
  simp_rw [ep]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  nlinarith only [a,b]

end
end DiskCovering.N26.Lower.Residual.Star.RepeatArc
