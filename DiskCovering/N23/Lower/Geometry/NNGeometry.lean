module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
public import DiskCovering.Geometry.Basic.SignedAngle

@[expose] public section

/-! Two successive edges sharing one physical outer owner.  Their three
points lie in the SAME radius-2r disk.  The joined endpoint chord is paid
by the sum of the two original edge phases; the original signed turns
telescope in the owner's common open half-plane. -/
namespace DiskCovering.N23.Lower.Geometry.NNGeometry
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def phase (r : ℝ) (p q : Point) : ℝ :=
  Real.arcsin (edgeLength p q/(2*r))/Real.pi

def mergedPhase (r : ℝ) (p q : Point) : ℝ := phase (2*r) p q

theorem phase_mem {r : ℝ} (hr : 0<r) (p q : Point) :
    phase r p q∈Set.Icc (0 : ℝ) (1/2) := by
  have hn : 0≤edgeLength p q/(2*r) := div_nonneg (length_nonneg _) (by positivity)
  have hs : 0≤Real.arcsin (edgeLength p q/(2*r)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hn
  refine ⟨div_nonneg hs Real.pi_pos.le,?_⟩
  apply (div_le_iff₀ Real.pi_pos).2
  have h:=Real.arcsin_le_pi_div_two (edgeLength p q/(2*r))
  change Real.arcsin (edgeLength p q/(2*r))≤(1/2 : ℝ)*Real.pi
  linarith

theorem phase_sine {r : ℝ} (hr : 0<r) {p q : Point}
    (hl : edgeLength p q≤2*r) :
    Real.sin (Real.pi*phase r p q)=edgeLength p q/(2*r) := by
  have h0 : 0≤edgeLength p q/(2*r) := div_nonneg (length_nonneg _) (by positivity)
  have h1 : edgeLength p q/(2*r)≤1 := (div_le_one (by positivity)).2 hl
  have he : Real.pi*phase r p q=Real.arcsin (edgeLength p q/(2*r)) := by
    unfold phase
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact Real.sin_arcsin (by linarith) h1

theorem phase_chord {r : ℝ} (hr : 0<r) {p q : Point}
    (hl : edgeLength p q≤2*r) :
    edgeLength p q=2*r*Real.sin (Real.pi*phase r p q) := by
  rw [phase_sine hr hl]
  field_simp [hr.ne']

theorem sine_pair {u v : ℝ} (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hv : v∈Set.Icc (0 : ℝ) (1/2)) :
    Real.sin (Real.pi*u)+Real.sin (Real.pi*v)≤
      2*Real.sin (Real.pi*((u+v)/2)) := by
  let a:=Real.pi*((u+v)/2)
  let b:=Real.pi*((u-v)/2)
  have hx : Real.pi*u=a+b := by dsimp [a,b];ring
  have hy : Real.pi*v=a-b := by dsimp [a,b];ring
  have hs : 0≤Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp [a];nlinarith [Real.pi_pos,hu.1,hv.1])
    (by dsimp [a];nlinarith [Real.pi_pos,hu.2,hv.2])
  have he : Real.sin (Real.pi*u)+Real.sin (Real.pi*v)=2*Real.sin a*Real.cos b := by
    rw [hx,hy,Real.sin_add,Real.sin_sub]
    ring
  rw [he]
  change 2*Real.sin a*Real.cos b≤2*Real.sin a
  have h:=mul_le_mul_of_nonneg_left (Real.cos_le_one b) (by positivity : 0≤2*Real.sin a)
  simpa only [mul_one] using h

/-- The same middle point appears in both original chords.  There is
no replacement of the pair by independently movable endpoint disks. -/
theorem merged_phase_le_average {r : ℝ} (hr : 0<r) {p s q : Point}
    (hps : edgeLength p s≤2*r) (hsq : edgeLength s q≤2*r) :
    mergedPhase r p q≤(phase r p s+phase r s q)/2 := by
  let u:=phase r p s
  let v:=phase r s q
  have hu:=phase_mem hr p s
  have hv:=phase_mem hr s q
  have hp:=phase_chord hr hps
  have hq:=phase_chord hr hsq
  have ht:=length_vsub_triangle p s q
  change edgeLength p q≤edgeLength p s+edgeLength s q at ht
  have hsin:=sine_pair hu hv
  have he : edgeLength p q≤4*r*Real.sin (Real.pi*((u+v)/2)) := by
    have hmul:=mul_le_mul_of_nonneg_left hsin (by positivity : 0≤2*r)
    dsimp only [u,v]
    nlinarith
  have hdiv : edgeLength p q/(4*r)≤Real.sin (Real.pi*((u+v)/2)) := by
    apply (div_le_iff₀ (by positivity : 0<4*r)).2
    nlinarith only [he]
  have ha:=Real.arcsin_le_arcsin hdiv
  have h0 : -(Real.pi/2)≤Real.pi*((u+v)/2) := by
    dsimp only [u,v]
    nlinarith [Real.pi_pos,hu.1,hv.1]
  have h1 : Real.pi*((u+v)/2)≤Real.pi/2 := by
    dsimp only [u,v]
    nlinarith [Real.pi_pos,hu.2,hv.2]
  rw [Real.arcsin_sin h0 h1] at ha
  change Real.arcsin (edgeLength p q/(2*(2*r)))/Real.pi≤(u+v)/2
  rw [show 2*(2*r)=4*r by ring]
  apply (div_le_iff₀ Real.pi_pos).2
  nlinarith only [ha]

/-- A chord in the one original owner's radius-2r disk.  The midpoint
lens, rather than two independent E bounds, gives Ecore(T/2). -/
theorem merged_view {r T : ℝ} (hr : 0<r) (hT : 3<T) {o p q : Point}
    (hp : sqDist o p≤(2*r)^2) (hq : sqDist o q≤(2*r)^2)
    (ho : r*T≤length o) :
    viewShare p q≤Ecore (T/2) (Real.pi*mergedPhase r p q) := by
  let δ:=mergedPhase r p q
  have hδ:=phase_mem (show 0<2*r by positivity) p q
  have hl:=edgeLength_le_of_common_disk (show 0≤2*r by positivity) hp hq
  have hs:=phase_sine (show 0<2*r by positivity) hl
  have hc : 0≤Real.cos (Real.pi*δ) := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp only [δ,mergedPhase];nlinarith [Real.pi_pos,hδ.1],
      by dsimp only [δ,mergedPhase];nlinarith [Real.pi_pos,hδ.2]⟩
  have hs0 : 0≤Real.sin (Real.pi*δ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp only [δ,mergedPhase];nlinarith [Real.pi_pos,hδ.1])
    (by dsimp only [δ,mergedPhase];nlinarith [Real.pi_pos,hδ.2])
  have hlen : edgeLength p q/2=2*r*Real.sin (Real.pi*δ) := by
    change Real.sin (Real.pi*δ)=edgeLength p q/(2*(2*r)) at hs
    have hh:=(eq_div_iff (show 2*(2*r)≠0 by positivity)).mp hs
    nlinarith
  have hlens:=midpoint_lens_square hp hq
  have hcircle:=Real.sin_sq_add_cos_sq (Real.pi*δ)
  have hdist : length (vsub o (edgeMidpoint p q))≤2*r*Real.cos (Real.pi*δ) := by
    have hsq:=length_sq (vsub o (edgeMidpoint p q))
    have hn:=length_nonneg (vsub o (edgeMidpoint p q))
    have hright : 0≤2*r*Real.cos (Real.pi*δ) := by positivity
    have hsquare : (length (vsub o (edgeMidpoint p q)))^2≤
        (2*r*Real.cos (Real.pi*δ))^2 := by
      rw [hlen] at hlens
      change (length (vsub o (edgeMidpoint p q)))^2=sqDist o (edgeMidpoint p q) at hsq
      nlinarith [congrArg (fun t : ℝ=>4*r^2*t) hcircle]
    exact nonneg_le_of_sq_le hn hright hsquare
  have hmid : r*(T-2*Real.cos (Real.pi*δ))≤length (edgeMidpoint p q) := by
    have hh:=length_lower_of_near ho hdist
    nlinarith only [hh]
  have hsc : Real.sin (Real.pi*δ)+Real.cos (Real.pi*δ)≤3/2 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi*δ)-Real.cos (Real.pi*δ))]
  have hfar : edgeLength p q/2<r*(T-2*Real.cos (Real.pi*δ)) := by
    rw [hlen]
    have hpos:=mul_pos hr (show 0<T-2*Real.cos (Real.pi*δ)-2*Real.sin (Real.pi*δ) by linarith)
    nlinarith only [hpos]
  have hang:=angle_le_of_midpoint_lower hfar hmid
  have hden : 0<T/2-Real.cos (Real.pi*δ) := by linarith [Real.cos_le_one (Real.pi*δ)]
  have he : (edgeLength p q/2)/(r*(T-2*Real.cos (Real.pi*δ)))=
      Real.sin (Real.pi*δ)/(T/2-Real.cos (Real.pi*δ)) := by
    rw [hlen]
    field_simp [hr.ne',hden.ne',show T-2*Real.cos (Real.pi*δ)≠0 by linarith]
  rw [he] at hang
  have h:=div_le_div_of_nonneg_right hang (by positivity : 0≤2*Real.pi)
  calc
    viewShare p q≤(2*Real.arctan
      (Real.sin (Real.pi*δ)/(T/2-Real.cos (Real.pi*δ))))/(2*Real.pi) := h
    _=Ecore (T/2) (Real.pi*δ) := by
      unfold Ecore
      field_simp [Real.pi_ne_zero]

theorem owner_dot_positive {r : ℝ} (hr : 0≤r) {o p : Point}
    (ho : r<length o) (hp : sqDist o p≤r^2) : 0<dot o p := by
  have hs : sqDist p o≤r^2 := by
    simpa only [sqDist_swap] using hp
  have h:=DiskCovering.Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr ho hs
  have he : dot p o=dot o p := by unfold dot;ring
  rwa [he] at h

/-- This equality is the essential distinction from summing unoriented
edge capacities: all three ORIGINAL points use one strict half-plane. -/
theorem two_turn_telescope {r : ℝ} (hr : 0≤r) {o p s q : Point}
    (ho : r<length o) (hp : sqDist o p≤r^2)
    (hs : sqDist o s≤r^2) (hq : sqDist o q≤r^2) :
    DiskCovering.Geometry.Basic.SignedAngle.turn p s+DiskCovering.Geometry.Basic.SignedAngle.turn s q=DiskCovering.Geometry.Basic.SignedAngle.turn p q :=
  DiskCovering.Geometry.Basic.SignedAngle.turn_add_of_halfPlane
    (owner_dot_positive hr ho hp) (owner_dot_positive hr ho hs)
    (owner_dot_positive hr ho hq)

theorem two_turn_bound {r T : ℝ} (hr : 0<r) (hT : 3<T) {o p s q : Point}
    (hp : sqDist o p≤(2*r)^2) (hs : sqDist o s≤(2*r)^2)
    (hq : sqDist o q≤(2*r)^2) (ho : r*T≤length o) :
    DiskCovering.Geometry.Basic.SignedAngle.turn p s+DiskCovering.Geometry.Basic.SignedAngle.turn s q≤
      Ecore (T/2) (Real.pi*mergedPhase r p q) := by
  have ho' : 2*r<length o := by nlinarith
  rw [two_turn_telescope (show 0≤2*r by positivity) ho' hp hs hq]
  have hv : DiskCovering.Geometry.Basic.SignedAngle.turn p q≤viewShare p q :=
    (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_turn p q)
  exact hv.trans (merged_view hr hT hp hq ho)

theorem net_two_turn_bound {r T η : ℝ} (hr : 0<r) (hT : 3<T) (hη : 0≤η)
    {o p s q : Point} (hp : sqDist o p≤(2*r)^2)
    (hs : sqDist o s≤(2*r)^2) (hq : sqDist o q≤(2*r)^2)
    (ho : r*T≤length o) (hps : edgeLength p s≤2*r) (hsq : edgeLength s q≤2*r) :
    DiskCovering.Geometry.Basic.SignedAngle.turn p s+DiskCovering.Geometry.Basic.SignedAngle.turn s q-η*(phase r p s+phase r s q)≤
      Ecore (T/2) (Real.pi*mergedPhase r p q)-2*η*mergedPhase r p q := by
  have hv:=two_turn_bound hr hT hp hs hq ho
  have hd:=merged_phase_le_average hr hps hsq
  have hm:=mul_le_mul_of_nonneg_left hd (show 0≤2*η by positivity)
  nlinarith only [hv,hm]

end
end DiskCovering.N23.Lower.Geometry.NNGeometry
