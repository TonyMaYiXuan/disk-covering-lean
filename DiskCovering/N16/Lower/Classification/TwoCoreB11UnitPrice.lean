module

public import DiskCovering.N16.Lower.Classification.PriceGPhysical
public import DiskCovering.N16.Lower.Classification.TwoCoreFanPrice
public import DiskCovering.N16.Lower.Classification.TwoCoreSupportCapacity
public import DiskCovering.N16.Lower.Classification.TwoCoreNodes

@[expose] public section

/-! Net turn prices for consecutive B11 supports sharing unit anchors. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length vsub)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles InnerProductGeometry

noncomputable section

private theorem b11_circle_complex (u : ℝ) :
    pointComplex (circlePoint u) = Complex.exp ((u : ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext
  · simp [pointComplex,circlePoint,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  · simp [pointComplex,circlePoint,Complex.cos_ofReal_im,Complex.sin_ofReal_im,
      Complex.sin_ofReal_re]

private theorem b11_circle_signed_increment (θ φ : ℝ) (h : |φ-θ| < Real.pi) :
    signedIncrement (circlePoint θ) (circlePoint φ) = φ-θ := by
  unfold signedIncrement
  rw [b11_circle_complex,b11_circle_complex,← Complex.exp_sub]
  have he : (φ : ℂ)*Complex.I - (θ : ℂ)*Complex.I = ((φ-θ : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

private theorem b11_anchor_endpoint_price (ρ : ℝ) (s : TwoCoreInput ρ)
    (a : Fin s.B) (x : Point) (θ : ℝ)
    (hrod : length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s a))) ≤ ρ)
    (hx : length (vsub x (s.centers (twoCoreBoundaryOwner ρ s a))) ≤ 2*ρ)
    (hx0 : x ≠ (0,0)) :
    |Complex.arg (pointComplex x / pointComplex (circlePoint θ))| <
      Real.pi*(5766/10000-(12/5)*twoCoreArc ρ s a) := by
  obtain ⟨span,_,_,hprice,hangle⟩ := twoCore_owner_footprint_price ρ s a x hx
  have hq : pointComplex (circlePoint θ) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [pointComplex_circle_norm]
    norm_num
  rw [← Complex.angle_eq_abs_arg (pointComplex_ne_zero hx0) hq]
  have htri := angle_le_angle_add_angle (pointComplex x)
    (pointComplex (s.centers (twoCoreBoundaryOwner ρ s a))) (pointComplex (circlePoint θ))
  rw [angle_comm (pointComplex (s.centers (twoCoreBoundaryOwner ρ s a)))
    (pointComplex (circlePoint θ))] at htri
  have hqcone := hangle θ hrod
  simp only [twoCoreBoundaryOwner] at htri
  nlinarith only [htri,hprice,hqcone]

private theorem b11_common_anchor_price (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin s.B) (x y z : Fin 16) (u v : Fin s.faces.length) (θ : ℝ)
    (ha : a.val ∈ faceVertices (s.faces.get u))
    (hb : b.val ∈ faceVertices (s.faces.get v))
    (hx : x.val ∈ faceVertices (s.faces.get u))
    (hy : y.val ∈ faceVertices (s.faces.get u))
    (hz : z.val ∈ faceVertices (s.faces.get v))
    (hqa : length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s a))) ≤ ρ)
    (hqb : length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s b))) ≤ ρ) :
    |signedIncrement (s.centers x) (s.centers y) +
        signedIncrement (s.centers y) (s.centers z)| <
      2*Real.pi*(5766/10000-(6/5)*(twoCoreArc ρ s a+twoCoreArc ρ s b)) := by
  let q := pointComplex (circlePoint θ)
  have hq : q ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [pointComplex_circle_norm]
    norm_num
  have hx0 := twoCore_face_site_nonzero ρ s a x u ha hx
  have hy0 := twoCore_face_site_nonzero ρ s a y u ha hy
  have hz0 := twoCore_face_site_nonzero ρ s b z v hb hz
  have hw (i : Fin s.B) (f : Fin s.faces.length) (p : Fin 16)
      (hi : i.val ∈ faceVertices (s.faces.get f)) (hp : p.val ∈ faceVertices (s.faces.get f))
      (hqi : length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s i))) ≤ ρ)
      (hp0 : s.centers p ≠ (0,0)) :
      |Complex.arg (pointComplex (s.centers p) / q)| < 2*Real.pi/5 :=
    commonAnchor_arg ρ θ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) hp0
      (anchor_three_rods ρ _ _ _ _ hqi (s.witness_rods f _ hi) (s.witness_rods f p hp))
  have hxw := hw a u x ha hx hqa hx0
  have hyw := hw a u y ha hy hqa hy0
  have hzw := hw b v z hb hz hqb hz0
  have hp := b11_anchor_endpoint_price ρ s a (s.centers x) θ hqa
    (twoCore_face_pair_distance ρ s x (twoCoreBoundaryOwner ρ s a) u hx ha) hx0
  have hr := b11_anchor_endpoint_price ρ s b (s.centers z) θ hqb
    (twoCore_face_pair_distance ρ s z (twoCoreBoundaryOwner ρ s b) v hz hb) hz0
  have hxy := signedIncrement_eq_arg_sub (pointComplex_ne_zero hx0)
    (pointComplex_ne_zero hy0) hq hxw hyw
  have hyz := signedIncrement_eq_arg_sub (pointComplex_ne_zero hy0)
    (pointComplex_ne_zero hz0) hq hyw hzw
  unfold signedIncrement
  rw [hxy,hyz,show
    Complex.arg (pointComplex (s.centers y)/q)-Complex.arg (pointComplex (s.centers x)/q)+
      (Complex.arg (pointComplex (s.centers z)/q)-Complex.arg (pointComplex (s.centers y)/q)) =
    Complex.arg (pointComplex (s.centers z)/q)-Complex.arg (pointComplex (s.centers x)/q) by ring]
  nlinarith only [hp,hr,abs_sub (Complex.arg (pointComplex (s.centers z)/q))
    (Complex.arg (pointComplex (s.centers x)/q))]

private theorem b11_shared_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin s.B) (hab : next a = b ∨ next b = a) :
    ∃ θ : ℝ,
      length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s a))) ≤ ρ ∧
      length (vsub (circlePoint θ) (s.centers (twoCoreBoundaryOwner ρ s b))) ≤ ρ := by
  rcases hab with hab | hab
  · refine ⟨s.boundary.angle ⟨b.val,by omega⟩,?_,s.boundary.left_rod b⟩
    have hq := (twoCore_next_anchor ρ s a).trans
      (congrArg (fun k : Fin s.B => circlePoint (s.boundary.angle ⟨k.val,by omega⟩)) hab)
    rw [← hq]
    exact s.boundary.right_rod a
  · refine ⟨s.boundary.angle ⟨a.val,by omega⟩,s.boundary.left_rod a,?_⟩
    have hq := (twoCore_next_anchor ρ s b).trans
      (congrArg (fun k : Fin s.B => circlePoint (s.boundary.angle ⟨k.val,by omega⟩)) hab)
    rw [← hq]
    exact s.boundary.right_rod b

theorem TwoCoreSupportedCycle.B11_two_guard_price {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (i : Fin 5)
    (hadj : next (c.guardIndex i) = c.guardIndex (next i) ∨
      next (c.guardIndex (next i)) = c.guardIndex i) :
    |signedIncrement (c.cycle.point i) (c.cycle.point (next i)) +
        signedIncrement (c.cycle.point (next i)) (c.cycle.point (next (next i)))| <
      2*Real.pi*(5766/10000-(6/5)*(twoCoreArc ρ s (c.guardIndex i) +
        twoCoreArc ρ s (c.guardIndex (next i)))) := by
  obtain ⟨θ,ha,hb⟩ := b11_shared_anchor ρ s _ _ hadj
  simp only [c.point_eq]
  apply b11_common_anchor_price ρ s (c.guardIndex i) (c.guardIndex (next i))
    _ _ _ (c.face i) (c.face (next i)) θ _ _ _ _ _ ha hb
  all_goals
    rw [c.face_eq]
    simp [TwoCoreSupportedCycle.guardIndex]

private theorem b11_circle_nonzero (θ : ℝ) : pointComplex (circlePoint θ) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [pointComplex_circle_norm]
  norm_num

/-- A middle guard supplies both endpoints of its responsibility arc.
Using the argument window of each shared anchor separately gives a single
signed increment along that arc, also at the cyclic seam. -/
private theorem b11_three_guard_detour (ρ : ℝ) (s : TwoCoreInput ρ)
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (i : Fin 5)
    (θ φ : ℝ)
    (hθ : length (vsub (circlePoint θ)
      (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex i)))) ≤ ρ)
    (hθ' : length (vsub (circlePoint θ)
      (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex (next i))))) ≤ ρ)
    (_hφ : length (vsub (circlePoint φ)
      (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex (next i))))) ≤ ρ)
    (hφ' : length (vsub (circlePoint φ)
      (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex (next (next i)))))) ≤ ρ)
    (hgap : |φ-θ| = 2*Real.pi*twoCoreArc ρ s (c.guardIndex (next i))) :
    let inc := fun j => signedIncrement (c.cycle.point j) (c.cycle.point (next j))
    |inc i + inc (next i) + inc (next (next i))| <
      2*Real.pi*(5766/10000-(6/5)*(twoCoreArc ρ s (c.guardIndex i) +
        twoCoreArc ρ s (c.guardIndex (next (next i)))) +
        twoCoreArc ρ s (c.guardIndex (next i))) := by
  let j := next i
  let k := next j
  let a := c.guardIndex i
  let b := c.guardIndex j
  let d := c.guardIndex k
  let p := twoCoreInnerSite ρ s 5 hn
  let x := fun t => pointComplex (s.centers (p t))
  let q := pointComplex (circlePoint θ)
  let r := pointComplex (circlePoint φ)
  have hg (t : Fin 5) : (c.guardIndex t).val ∈ faceVertices (s.faces.get (c.face t)) := by
    rw [c.face_eq]
    simp [TwoCoreSupportedCycle.guardIndex]
  have hleft (t : Fin 5) : (p t).val ∈ faceVertices (s.faces.get (c.face t)) := by
    rw [c.face_eq]
    simp [p]
  have hright (t : Fin 5) : (p (next t)).val ∈ faceVertices (s.faces.get (c.face t)) := by
    rw [c.face_eq]
    simp [p]
  have hp (t : Fin 5) : s.centers (p t) ≠ (0,0) := by
    simpa only [c.point_eq] using c.cycle.point_nonzero t
  have hx (t : Fin 5) : x t ≠ 0 := pointComplex_ne_zero (hp t)
  have hq := b11_circle_nonzero θ
  have hr := b11_circle_nonzero φ
  have hwin (t v : Fin 5) (ψ : ℝ)
      (hrod : length (vsub (circlePoint ψ)
        (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex t)))) ≤ ρ)
      (hv : (p v).val ∈ faceVertices (s.faces.get (c.face t))) :
      |Complex.arg (x v / pointComplex (circlePoint ψ))| < 2*Real.pi/5 :=
    commonAnchor_arg ρ ψ _ s.radius_nonneg (twoCore_radius_le_sharp ρ s) (hp v)
      (anchor_three_rods ρ _ _ _ _ hrod (s.witness_rods _ _ (hg t)) (s.witness_rods _ _ hv))
  have hprice (t v : Fin 5) (ψ : ℝ)
      (hrod : length (vsub (circlePoint ψ)
        (s.centers (twoCoreBoundaryOwner ρ s (c.guardIndex t)))) ≤ ρ)
      (hv : (p v).val ∈ faceVertices (s.faces.get (c.face t))) :
      |Complex.arg (x v / pointComplex (circlePoint ψ))| <
        Real.pi*(5766/10000-(12/5)*twoCoreArc ρ s (c.guardIndex t)) :=
    b11_anchor_endpoint_price ρ s (c.guardIndex t) _ ψ hrod
      (twoCore_face_pair_distance ρ s _ _ _ hv (hg t)) (hp v)
  have hδ : |φ-θ| < 2*Real.pi/5 := by
    rw [hgap]
    have hb := (twoCoreArc_bounds ρ s b).2
    change twoCoreArc ρ s (c.guardIndex (next i)) ≤ 9974/100000 at hb
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*Real.pi by positivity)
    linarith only [hb',Real.pi_pos]
  have harg : Complex.arg (r/q) = φ-θ := b11_circle_signed_increment θ φ
    (hδ.trans (by linarith [Real.pi_pos]))
  have hrw : |Complex.arg (r/q)| < 2*Real.pi/5 := by rwa [harg]
  have hi := signedIncrement_eq_arg_sub (hx i) (hx j) hq
    (hwin i i θ hθ (hleft i)) (hwin i j θ hθ (hright i))
  have hj := signedIncrement_eq_arg_sub (hx j) (hx k) hq
    (hwin j j θ hθ' (hleft j)) (hwin j k θ hθ' (hright j))
  have hk := signedIncrement_eq_arg_sub (hx k) (hx (next k)) hr
    (hwin k k φ hφ' (hleft k)) (hwin k (next k) φ hφ' (hright k))
  have hchange := signedIncrement_eq_arg_sub hr (hx k) hq hrw
    (hwin j k θ hθ' (hright j))
  have hnet : Complex.arg (x j/x i) + Complex.arg (x k/x j) +
      Complex.arg (x (next k)/x k) =
      Complex.arg (x (next k)/r) - Complex.arg (x i/q) + (φ-θ) := by
    rw [hi,hj,hk]
    linarith [harg,hchange]
  have hα := hprice i i θ hθ (hleft i)
  have hβ := hprice k (next k) φ hφ' (hright k)
  dsimp only
  simp only [c.point_eq]
  change |Complex.arg (x j/x i) + Complex.arg (x k/x j) +
    Complex.arg (x (next k)/x k)| < _
  rw [hnet]
  have ht := abs_add_le (Complex.arg (x (next k)/r) - Complex.arg (x i/q)) (φ-θ)
  have ht' := abs_sub (Complex.arg (x (next k)/r)) (Complex.arg (x i/q))
  change |Complex.arg (x i/q)| < Real.pi*(5766/10000-(12/5)*twoCoreArc ρ s a) at hα
  change |Complex.arg (x (next k)/r)| <
    Real.pi*(5766/10000-(12/5)*twoCoreArc ρ s d) at hβ
  change _ < 2*Real.pi*(5766/10000-(6/5)*(twoCoreArc ρ s a+twoCoreArc ρ s d) +
    twoCoreArc ρ s b)
  rw [hgap] at ht
  change _ ≤ _ + 2*Real.pi*twoCoreArc ρ s b at ht
  nlinarith only [ht,ht',hα,hβ]

theorem TwoCoreSupportedCycle.B11_three_guard_price {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (i : Fin 5)
    (hi : next (c.guardIndex i) = c.guardIndex (next i) ∨
      next (c.guardIndex (next i)) = c.guardIndex i)
    (hj : next (c.guardIndex (next i)) = c.guardIndex (next (next i)) ∨
      next (c.guardIndex (next (next i))) = c.guardIndex (next i)) :
    let inc := fun j => signedIncrement (c.cycle.point j) (c.cycle.point (next j))
    |inc i + inc (next i) + inc (next (next i))| <
      2*Real.pi*(5766/10000-(6/5)*(twoCoreArc ρ s (c.guardIndex i) +
        twoCoreArc ρ s (c.guardIndex (next (next i)))) +
        twoCoreArc ρ s (c.guardIndex (next i))) := by
  let a := c.guardIndex i
  let b := c.guardIndex (next i)
  let d := c.guardIndex (next (next i))
  let θ := s.boundary.angle ⟨b.val,by omega⟩
  let φ := s.boundary.angle ⟨b.val+1,by omega⟩
  have hab := s.boundary.left_rod b
  have hbb := s.boundary.right_rod b
  have hgap : φ-θ = 2*Real.pi*twoCoreArc ρ s b := by
    dsimp [φ,θ,twoCoreArc]
    field_simp
  have hgap0 : 0 ≤ φ-θ := by
    rw [hgap]
    exact mul_nonneg (by positivity) (twoCoreArc_bounds ρ s b).1
  have hne : a ≠ d := by
    intro he
    exact (show ∀ t : Fin 5, t ≠ next (next t) by decide +kernel)
      i (c.guardIndex_injective he)
  have hnext_inj : Function.Injective (next : Fin s.B → Fin s.B) := by
    intro u v huv
    apply (finRotate s.B).injective
    apply Fin.ext
    simpa only [finRotate_val,next] using congrArg Fin.val huv
  have hleft (u v : Fin s.B) (huv : next u = v) :
      length (vsub (circlePoint (s.boundary.angle ⟨v.val,by omega⟩))
        (s.centers (twoCoreBoundaryOwner ρ s u))) ≤ ρ := by
    have hq := (twoCore_next_anchor ρ s u).trans
      (congrArg (fun t : Fin s.B => circlePoint (s.boundary.angle ⟨t.val,by omega⟩)) huv)
    rw [← hq]
    exact s.boundary.right_rod u
  have hright (u v : Fin s.B) (huv : next u = v) :
      length (vsub (circlePoint (s.boundary.angle ⟨u.val+1,by omega⟩))
        (s.centers (twoCoreBoundaryOwner ρ s v))) ≤ ρ := by
    have hq := (twoCore_next_anchor ρ s u).trans
      (congrArg (fun t : Fin s.B => circlePoint (s.boundary.angle ⟨t.val,by omega⟩)) huv)
    rw [hq]
    exact s.boundary.left_rod v
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · apply b11_three_guard_detour ρ s c i θ φ
      (hleft a b hi) hab hbb (hright b d hj)
    exact (abs_of_nonneg hgap0).trans hgap
  · exact False.elim (hne (hnext_inj (hi.trans hj.symm)))
  · exact False.elim (hne (hi.symm.trans hj))
  · apply b11_three_guard_detour ρ s c i φ θ
      (hright b a hi) hbb hab (hleft d b hj)
    rw [show θ-φ = -(φ-θ) by ring, abs_neg, abs_of_nonneg hgap0]
    exact hgap

end
end DiskCovering.N16.Lower.Classification
