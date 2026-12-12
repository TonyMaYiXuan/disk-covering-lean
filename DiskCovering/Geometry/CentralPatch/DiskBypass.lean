module

public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Basic.CoverStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
A closed disk with a closed disk not containing its center removed is path
connected.  The explicit path first rotates about the excluded disk center
toward its leftmost point, decreasing distance to the target origin, then
uses a segment on the safe side.  No Jordan curve or generic-position path
perturbation is needed for the cut-branch replacement argument.
-/

namespace DiskCovering.Geometry.CentralPatch.DiskBypass
open DiskCovering.Geometry.Basic (Rotation blend blend_sqNorm length length_nonneg length_sq sqNorm vsub)

noncomputable section

def region (R r : ℝ) (c : Point) : Set Point :=
  {x | sqNorm x ≤ R^2 ∧ r^2 < sqDist x c}

def axisPoint (d s ε θ : ℝ) : Point :=
  (d+s*Real.cos θ,ε*s*Real.sin θ)

theorem axisPoint_distance (d s ε θ : ℝ) (hε : ε^2=1) :
    sqDist (axisPoint d s ε θ) (d,0)=s^2 := by
  have hc := Real.cos_sq_add_sin_sq θ
  unfold axisPoint sqDist
  nlinarith [congrArg (fun z : ℝ => s^2*z) hc,
    congrArg (fun z : ℝ => z*s^2*(Real.sin θ)^2) hε]

theorem axisPoint_norm (d s ε θ : ℝ) (hε : ε^2=1) :
    sqNorm (axisPoint d s ε θ)=d^2+s^2+2*d*s*Real.cos θ := by
  have hc := Real.cos_sq_add_sin_sq θ
  unfold axisPoint sqNorm
  nlinarith [congrArg (fun z : ℝ => s^2*z) hc,
    congrArg (fun z : ℝ => z*s^2*(Real.sin θ)^2) hε]

theorem axis_to_origin {R r d : ℝ} (hr : 0≤r) (hd : r<d)
    {x : Point} (hx : x∈region R r (d,0)) :
    JoinedIn (region R r (d,0)) x (0,0) := by
  let s := length (vsub x (d,0))
  have hs0 : 0≤s := length_nonneg _
  have hs2 : s^2=sqDist x (d,0) := length_sq _
  have hsr : r<s := by nlinarith [hx.2]
  have hsp : 0<s := lt_of_le_of_lt hr hsr
  let z := (x.1-d)/s
  have hz : -1≤z ∧ z≤1 := by
    have hxy : (x.1-d)^2+x.2^2=s^2 := by
      dsimp [sqDist] at hs2
      nlinarith
    have hb : -s≤x.1-d ∧ x.1-d≤s := by
      constructor <;> nlinarith [sq_nonneg x.2]
    exact ⟨(le_div_iff₀ hsp).2 (by linarith),
      (div_le_iff₀ hsp).2 (by linarith)⟩
  let φ := Real.arccos z
  let ε : ℝ := if 0≤x.2 then 1 else -1
  have hφ0 : 0≤φ := Real.arccos_nonneg _
  have hφπ : φ≤Real.pi := Real.arccos_le_pi _
  have hc : Real.cos φ=(x.1-d)/s := Real.cos_arccos hz.1 hz.2
  have hε : ε^2=1 := by dsimp [ε]; split_ifs <;> norm_num
  have hεx : ε*|x.2|=x.2 := by
    dsimp [ε]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hsine : s*Real.sin φ=|x.2| := by
    have hsinnonneg := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
    have hcircle := Real.sin_sq_add_cos_sq φ
    have hcos : s*Real.cos φ=x.1-d := by rw [hc]; field_simp [hsp.ne']
    have hxy : (x.1-d)^2+x.2^2=s^2 := by
      dsimp [sqDist] at hs2
      nlinarith
    have hscaled := congrArg (fun z : ℝ => s^2*z) hcircle
    have hcos2 := congrArg (fun y : ℝ => y^2) hcos
    have hsin2 : (s*Real.sin φ)^2=x.2^2 := by nlinarith [hscaled,hcos2]
    nlinarith [sq_abs x.2,abs_nonneg x.2,mul_nonneg hs0 hsinnonneg]
  have hstart : axisPoint d s ε φ=x := by
    apply Prod.ext
    · dsimp [axisPoint]
      rw [hc]
      field_simp [hsp.ne']
      ring
    · dsimp [axisPoint]
      rw [mul_assoc,hsine,hεx]
  let arc : ℝ → Point := fun t => axisPoint d s ε ((1-t)*φ+t*Real.pi)
  have harc0 : arc 0=x := by simpa [arc] using hstart
  have harc1 : arc 1=(d-s,0) := by simp [arc,axisPoint,sub_eq_add_neg]
  have harcMem : ∀ t∈Set.Icc (0 : ℝ) 1, arc t∈region R r (d,0) := by
    intro t ht
    have hθlo : φ≤(1-t)*φ+t*Real.pi := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hφπ)]
    have hθhi : (1-t)*φ+t*Real.pi≤Real.pi := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hφπ)]
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hφ0 hθhi hθlo
    have hmul := mul_le_mul_of_nonneg_left hcos
      (show 0≤2*d*s by have hd0 : 0<d := lt_of_le_of_lt hr hd; positivity)
    constructor
    · change sqNorm (axisPoint d s ε ((1-t)*φ+t*Real.pi))≤R^2
      rw [axisPoint_norm _ _ _ _ hε]
      have hxn := axisPoint_norm d s ε φ hε
      rw [hstart] at hxn
      linarith [hx.1]
    · change r^2<sqDist (axisPoint d s ε ((1-t)*φ+t*Real.pi)) (d,0)
      rw [axisPoint_distance _ _ _ _ hε]
      simpa only [← hs2] using hx.2
  have hArc : JoinedIn (region R r (d,0)) x (d-s,0) := by
    apply JoinedIn.ofLine (f := arc) (by dsimp [arc,axisPoint]; fun_prop) harc0 harc1
    rintro y ⟨t,ht,rfl⟩
    exact harcMem t ht
  have hleft := harcMem 1 (by norm_num)
  rw [harc1] at hleft
  let line : ℝ → Point := fun t => ((1-t)*(d-s),0)
  have hLine : JoinedIn (region R r (d,0)) (d-s,0) (0,0) := by
    apply JoinedIn.ofLine (f := line) (by dsimp [line]; fun_prop) (by simp [line]) (by simp [line])
    rintro y ⟨t,ht,rfl⟩
    have ht0 : 0≤t := ht.1
    have ht1 : t≤1 := ht.2
    constructor
    · have he : line t=blend (1-t) (d-s,0) (0,0) := by
        ext <;> simp [line,blend]
      rw [he,blend_sqNorm]
      have hm := mul_le_mul_of_nonneg_left hleft.1 (sub_nonneg.mpr ht1)
      have hp : 0≤(1-t)*t*sqDist (d-s,0) (0,0) := by
        have hd0 : 0≤sqDist (d-s,0) (0,0) := by unfold sqDist; positivity
        positivity
      have hR := mul_nonneg ht0 (sq_nonneg R)
      norm_num [sqNorm] at *
      nlinarith
    · have hsafe : r<d-(1-t)*(d-s) := by
        by_cases he : t=1
        · subst t
          simpa using hd
        · have htpos : 0<1-t := by have htt : t<1 := lt_of_le_of_ne ht1 he; linarith
          have hp := mul_pos htpos (sub_pos.mpr hsr)
          have hn := mul_nonneg ht0 (sub_pos.mpr hd).le
          nlinarith
      dsimp [line,sqDist]
      nlinarith
  exact hArc.trans hLine

theorem to_origin {R r : ℝ} {c x : Point}
    (hr : 0≤r) (hc : r<length c) (hx : x∈region R r c) :
    JoinedIn (region R r c) x (0,0) := by
  have hc0 : 0<sqNorm c := by nlinarith [length_sq c]
  let q := Basic.Rotation.align c hc0
  have haxis : q.apply c=(length c,0) := Basic.Rotation.align_axis c hc0
  have hmem : q.apply x∈region R r (length c,0) := by
    constructor
    · simpa [q.sqNorm_apply] using hx.1
    · rw [← haxis,q.sqDist_apply]
      exact hx.2
  have hj := axis_to_origin hr hc hmem
  have hm := hj.map (f := q.inverse.apply) (by fun_prop [Basic.Rotation.apply])
  have hsub : q.inverse.apply '' region R r (length c,0) ⊆ region R r c := by
    rintro z ⟨y,hy,rfl⟩
    constructor
    · simpa only [q.inverse.sqNorm_apply] using hy.1
    · have he : q.inverse.apply (length c,0)=c := by
        rw [← haxis,q.inverse_apply]
      rw [← he,q.inverse.sqDist_apply]
      exact hy.2
  have hfinal := hm.mono hsub
  rw [q.inverse_apply] at hfinal
  simpa [Basic.Rotation.apply] using hfinal

theorem path_connected {R r : ℝ} {c : Point} (hr : 0≤r) (hc : r<length c) :
    IsPathConnected (region R r c) := by
  refine ⟨(0,0),?_,?_⟩
  · constructor
    · simpa [sqNorm] using sq_nonneg R
    · have hsq := length_sq c
      have hn := length_nonneg c
      dsimp [sqDist,sqNorm] at *
      nlinarith
  · intro x hx
    exact (to_origin hr hc hx).symm


end
end DiskCovering.Geometry.CentralPatch.DiskBypass
