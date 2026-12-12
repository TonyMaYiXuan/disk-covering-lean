module

public import DiskCovering.N30.Lower.Classification.MinimumStress
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.MinimumWeights
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification.FaceStressModel DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress Filter
open scoped BigOperators Topology Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

abbrev Anchor (s : State D) := ↥(Finset.univ.image s.q)
def anchor (s : State D) (i : Fin D.B) : Anchor s :=
  ⟨s.q i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Each site and each original face has two independent coordinates. The switches
at the same point share one angle. The remaining real coordinate varies the radius. -/
abbrev Coord (s : State D) := Option ((((Fin D.m ⊕ D.Face) × Bool)) ⊕ Anchor s)
abbrev Param (s : State D) := Coord s → ℝ

def rotatePoint (a : ℝ) (p : Point) : Point :=
  (Real.cos a*p.1 - Real.sin a*p.2, Real.sin a*p.1 + Real.cos a*p.2)

private theorem rotate_norm (a : ℝ) (p : Point) : sqNorm (rotatePoint a p) = sqNorm p := by
  unfold rotatePoint sqNorm
  nlinarith only [congrArg (fun z : ℝ => z*p.1^2) (Real.sin_sq_add_cos_sq a),
    congrArg (fun z : ℝ => z*p.2^2) (Real.sin_sq_add_cos_sq a)]

def chart (s : State D) (x : Param s) : State D where
  Q := s.Q + x none
  c i := ((s.c i).1 + x (some (.inl (.inl i,false))), (s.c i).2 + x (some (.inl (.inl i,true))))
  w f := ((s.w f).1 + x (some (.inl (.inr f,false))), (s.w f).2 + x (some (.inl (.inr f,true))))
  q i := vsmul (1 + x none / s.Q) (rotatePoint (x (some (.inr (anchor s i)))) (s.q i))

@[simp] theorem chart_zero (s : State D) : chart s 0 = s := by
  cases s
  simp [chart,vsmul,rotatePoint]

private theorem chart_circle (s : State D) (h : WeakAdmissible D s) (x : Param s) (i : Fin D.B) :
    sqNorm ((chart s x).q i) = (chart s x).Q^2 := by
  change sqNorm (vsmul _ _) = (s.Q+x none)^2
  rw [sqNorm_scale,rotate_norm,h.2.1 i]
  field_simp [(zero_lt_one.trans h.1).ne']

private theorem equal_of_zero_wedge (s : State D) (h : WeakAdmissible D s)
    (hr : ∀ l, s.row l ≤ 0) (i : Fin D.B) (hz : cross (s.q i) (s.q (D.boundary.next i)) = 0) :
    s.q i = s.q (D.boundary.next i) := by
  let p := s.q i
  let q := s.q (D.boundary.next i)
  let c := s.c (D.boundary.owner (D.boundary.next i))
  have hp : sqNorm p = s.Q^2 := h.2.1 _
  have hq : sqNorm q = s.Q^2 := h.2.1 _
  have hc : cross p q = 0 := hz
  have e : dot p q ^ 2 + cross p q ^ 2 = sqNorm p * sqNorm q := by unfold dot cross sqNorm; ring
  rw [hc,hp,hq] at e
  have he : dot p q ^ 2 = (s.Q^2)^2 := by nlinarith only [e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · apply (DiskCovering.Geometry.Radial.RadialCapCore.sqDist_eq_zero_iff p q).mp
    change sqDist p q = 0
    rw [sqDist_eq,hp,hq,he]
    ring
  · have h1 : sqDist p c ≤ 1 := sub_nonpos.mp (hr (.inr (i,true)))
    have h2 : sqDist q c ≤ 1 := sub_nonpos.mp (hr (.inr (D.boundary.next i,false)))
    have hdist : sqDist p q ≤ 4 := by
      dsimp [sqDist] at h1 h2 ⊢
      nlinarith only [h1,h2,sq_nonneg (p.1+q.1-2*c.1),sq_nonneg (p.2+q.2-2*c.2)]
    rw [sqDist_eq,hp,hq,he] at hdist
    have hl := mul_pos (sub_pos.mpr h.1) (show 0 < s.Q+1 by linarith [h.1])
    nlinarith only [hdist,hl]

/-- Equal switches remain coincident throughout the chart. Every other consecutive
pair has a strictly positive determinant which persists on one common neighborhood. -/
private theorem admissible_line (s : State D) (h : WeakAdmissible D s) (hr : ∀ l, s.row l ≤ 0)
    (u : Param s) : ∀ᶠ t in 𝓝[>] (0 : ℝ), WeakAdmissible D (chart s (t • u)) := by
  let f := fun t : ℝ => chart s (t • u)
  have h0 : f 0 = s := by simp [f]
  have cont (i : Fin D.B) : ContinuousAt (fun t => cross ((f t).q i) ((f t).q (D.boundary.next i))) 0 := by
    dsimp [f,chart,vsmul,rotatePoint,cross]
    fun_prop
  have pos (i : Fin D.B) (hi : 0 < cross (s.q i) (s.q (D.boundary.next i))) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < cross ((f t).q i) ((f t).q (D.boundary.next i)) :=
    (cont i).eventually (lt_mem_nhds (by simpa [h0] using hi))
  have nonneg (i : Fin D.B) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ cross ((f t).q i) ((f t).q (D.boundary.next i)) := by
    rcases lt_or_eq_of_le (h.2.2.1 i) with hp | hz
    · exact (pos i hp).mono fun _ ht => ht.le
    · have he := equal_of_zero_wedge s h hr i hz.symm
      have ha : anchor s i = anchor s (D.boundary.next i) := Subtype.ext he
      exact Filter.Eventually.of_forall fun t => by
        dsimp [f,chart]
        rw [ha,he]
        unfold cross
        nlinarith only
  obtain ⟨i,hi⟩ := h.2.2.2
  have contQ : ContinuousAt (fun t => (f t).Q) 0 := by dsimp [f,chart]; fun_prop
  have q := contQ.eventually (lt_mem_nhds (show 1 < (f 0).Q by rw [h0]; exact h.1))
  have hne := Filter.eventually_all.mpr nonneg
  filter_upwards [q.filter_mono nhdsWithin_le_nhds,hne.filter_mono nhdsWithin_le_nhds,
    (pos i hi).filter_mono nhdsWithin_le_nhds] with t hq hn hp
  exact ⟨hq,chart_circle s h _,hn,⟨i,hp⟩⟩

section Coordinates
variable {κ : Type*} [Fintype κ]

def basisVector (j : κ) : κ → ℝ := fun i => if i=j then 1 else 0
def coefficients (L : StrongDual ℝ (κ → ℝ)) : κ → ℝ := fun j => L (basisVector j)
def along (u : κ → ℝ) : StrongDual ℝ (κ → ℝ) :=
  ∑ i, u i • ContinuousLinearMap.proj (R := ℝ) i

private theorem expand (u : κ → ℝ) : ∑ i, u i • basisVector i = u := by
  classical
  ext j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisVector,mul_ite]

private theorem apply_coefficients (v L : StrongDual ℝ (κ → ℝ)) :
    v (coefficients L) = L (coefficients v) := by
  calc
    _ = v (∑ i, coefficients L i • basisVector i) := congrArg v (expand _).symm
    _ = L (∑ i, coefficients v i • basisVector i) := by
      simp only [map_sum,map_smul,coefficients,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := congrArg L (expand _)

private theorem coefficients_along (u : κ → ℝ) : coefficients (along u) = u := by
  classical
  ext j
  simp [coefficients,along,_root_.sum_apply,_root_.smul_apply,
    basisVector,smul_eq_mul,mul_ite]

end Coordinates

def rowMap (s : State D) (l : Leg D) (x : Param s) : ℝ := (chart s x).row l

def gradient (s : State D) (l : Leg D) : Param s :=
  coefficients (fderiv ℝ (rowMap s l) 0)

def objective (s : State D) : Param s := coefficients (ContinuousLinearMap.proj (R := ℝ) none)

private theorem row_diff (s : State D) (l : Leg D) : DifferentiableAt ℝ (rowMap s l) 0 := by
  change DifferentiableAt ℝ (fun x : Param s => (chart s x).row l) 0
  rcases l with ⟨f,j⟩ | ⟨i,b⟩
  · simp only [FaceStressModel.State.row, chart, sqDist]
    fun_prop
  · cases b <;> simp only [FaceStressModel.State.row, chart, sqDist, vsmul, rotatePoint] <;> fun_prop

private theorem line_diff {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    HasDerivAt (fun t : ℝ => t • u) u 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u

private theorem line_row (s : State D) (l : Leg D) (v : StrongDual ℝ (Param s)) :
    HasDerivAt (fun t : ℝ => rowMap s l (t • coefficients v)) (v (gradient s l)) 0 := by
  rw [gradient,apply_coefficients]
  exact (row_diff s l).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_diff _) (by simp)

private theorem line_gain (s : State D) (v : StrongDual ℝ (Param s)) :
    HasDerivAt (fun t : ℝ => (chart s (t • coefficients v)).Q) (v (objective s)) 0 := by
  rw [objective,apply_coefficients]
  change HasDerivAt (fun t : ℝ => s.Q + t * coefficients v none) (coefficients v none) 0
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (coefficients v none)).const_add s.Q

def inward (s : State D) : Param s
  | none => -s.Q
  | some (.inl (.inl i,false)) => -(s.c i).1
  | some (.inl (.inl i,true)) => -(s.c i).2
  | some (.inl (.inr f,false)) => -(s.w f).1
  | some (.inl (.inr f,true)) => -(s.w f).2
  | some (.inr _) => 0

private theorem shrink_gain (s : State D) : along (inward s) (objective s) = -s.Q := by
  rw [objective,apply_coefficients,coefficients_along]
  rfl

private theorem shrink_row (s : State D) (h : WeakAdmissible D s) (l : Leg D) (hl : s.row l = 0) :
    along (inward s) (gradient s l) = -2 := by
  have hline := line_row s l (along (inward s))
  rw [coefficients_along] at hline
  have hscaled (t : ℝ) : rowMap s l (t • inward s) = (1-t)^2*(s.row l+1)-1 := by
    have hs : 1 + t * -s.Q / s.Q = 1-t := by
      field_simp [(zero_lt_one.trans h.1).ne']; ring
    let z := chart s (t • inward s)
    have cp (i : Fin D.m) : z.c i = vsmul (1-t) (s.c i) := by
      apply Prod.ext <;> dsimp [z,chart,inward,vsmul,Pi.smul_apply,smul_eq_mul] <;> ring
    have wp (f : D.Face) : z.w f = vsmul (1-t) (s.w f) := by
      apply Prod.ext <;> dsimp [z,chart,inward,vsmul,Pi.smul_apply,smul_eq_mul] <;> ring
    have qp (i : Fin D.B) : z.q i = vsmul (1-t) (s.q i) := by
      change vsmul (1 + t * -s.Q / s.Q) (rotatePoint (t * 0) (s.q i)) = _
      rw [hs]
      simp [rotatePoint]
    rcases l with ⟨f,j⟩ | ⟨i,b⟩
    · change sqDist (z.w f) (z.c j.val)-1 = (1-t)^2*(sqDist (s.w f) (s.c j.val)-1+1)-1
      rw [cp,wp,sqDist_scale]
      ring
    · cases b <;>
        change sqDist (z.q i) (z.c _)-1 = (1-t)^2*(sqDist (s.q i) (s.c _)-1+1)-1 <;>
        rw [qp,cp,sqDist_scale] <;> ring
  have he : (fun t : ℝ => rowMap s l (t • inward s)) = fun t : ℝ => (1-t)^2-1 := by
    funext t
    simp [hscaled,hl]
  rw [he] at hline
  have hd := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2).sub_const 1
  apply hline.unique
  convert hd using 1; norm_num

/-- Original incidences carry weight only when their true length is one. The
balance is the derivative of the physical inverse-radius objective in every
independent site, face, and (possibly coincident) switch coordinate. -/
theorem physical_weights {ρ : ℝ} (M : StrictModel ρ) :
    let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
    ∃ w : {l : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val // s.row l = 0} → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i • gradient s i.val) = objective s ∧ ∑ i, w i = s.Q/2 := by
  classical
  let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
  let D := (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val
  let active := {l : Leg D // s.row l = 0}
  have ha := DiskCovering.N30.Lower.Classification.MinimumStress.admissible M
  have hr := DiskCovering.N30.Lower.Classification.MinimumStress.rods M
  have hn (v : StrongDual ℝ (Param s)) (hp : 0 < v (objective s))
      (hb : ∀ i : active, v (gradient s i.val) < 0) : False := by
    let f := fun t : ℝ => chart s (t • coefficients v)
    have hz : f 0 = s := by simp [f]
    have hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ l : Leg D, (f t).row l ≤ 0) → (f t).Q ≤ (f 0).Q := by
      filter_upwards [admissible_line s ha hr (coefficients v)] with t ht
      rw [hz]
      exact DiskCovering.N30.Lower.Classification.MinimumStress.no_gain M (f t) ht
    apply no_ascent_of_local_max (fun t => (f t).Q) (fun l t => (f t).row l)
      (v (objective s)) (fun l => v (gradient s l)) (line_gain s v) (fun l => line_row s l v)
      (by intro l; rw [hz]; exact hr l) hmax hp
    intro l ht
    rw [hz] at ht
    exact hb ⟨l,ht⟩
  obtain ⟨w,hp,hb,hm⟩ := normalized_multipliers (objective s)
    (fun i : active => gradient s i.val) hn (along (inward s))
    (fun i => shrink_row s ha i.val i.property)
  exact ⟨w,hp,hb,by simpa [shrink_gain] using hm⟩

/-- The first endpoint of a leg is the independent face point or its original switch. -/
def tip (s : State D) : Leg D → Point
  | .inl ⟨f,_⟩ => s.w f
  | .inr (i,_) => s.q i

def site : Leg D → Fin D.m
  | .inl ⟨_,j⟩ => j.val
  | .inr (i,false) => D.boundary.owner i
  | .inr (i,true) => D.boundary.owner (D.boundary.next i)

def siteVelocity (s : State D) (u : Param s) (i : Fin D.m) : Point :=
  (u (some (.inl (.inl i,false))),u (some (.inl (.inl i,true))))

def faceVelocity (s : State D) (u : Param s) (f : D.Face) : Point :=
  (u (some (.inl (.inr f,false))),u (some (.inl (.inr f,true))))

def tipVelocity (s : State D) (u : Param s) : Leg D → Point
  | .inl ⟨f,_⟩ => faceVelocity s u f
  | .inr (i,_) =>
    let a := u (some (.inr (anchor s i)))
    let b := u none / s.Q
    (b*(s.q i).1-a*(s.q i).2,b*(s.q i).2+a*(s.q i).1)

/-- Pointwise derivative, including both the angular and the radial switch motion. -/
def rodVelocity (s : State D) (u : Param s) (l : Leg D) : ℝ :=
  2*dot (vsub (tip s l) (s.c (site l))) (vsub (tipVelocity s u l) (siteVelocity s u (site l)))

private theorem scalar_line (a : ℝ) : HasDerivAt (fun t : ℝ => t*a) a 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const a

private theorem site_diff (s : State D) (u : Param s) (i : Fin D.m) :
    HasDerivAt (fun t : ℝ => ((chart s (t • u)).c i).1) (siteVelocity s u i).1 0 ∧
    HasDerivAt (fun t : ℝ => ((chart s (t • u)).c i).2) (siteVelocity s u i).2 0 :=
  ⟨(scalar_line _).const_add _,(scalar_line _).const_add _⟩

private theorem tip_diff (s : State D) (u : Param s) (l : Leg D) :
    HasDerivAt (fun t : ℝ => (tip (chart s (t • u)) l).1) (tipVelocity s u l).1 0 ∧
    HasDerivAt (fun t : ℝ => (tip (chart s (t • u)) l).2) (tipVelocity s u l).2 0 := by
  rcases l with ⟨f,j⟩ | ⟨i,k⟩
  · exact ⟨(scalar_line _).const_add _,(scalar_line _).const_add _⟩
  · let a := u (some (.inr (anchor s i)))
    let p := s.q i
    have hc : HasDerivAt (fun t : ℝ => Real.cos (t*a)) 0 0 := by
      simpa using (scalar_line a).cos
    have hs : HasDerivAt (fun t : ℝ => Real.sin (t*a)) a 0 := by
      simpa using (scalar_line a).sin
    have hr := ((scalar_line (u none)).div_const s.Q).const_add 1
    constructor
    · change HasDerivAt (fun t : ℝ =>
          (1 + t * u none / s.Q) * (Real.cos (t * a) * p.1 - Real.sin (t * a) * p.2))
          (u none / s.Q * p.1 - a * p.2) 0
      simpa [sub_eq_add_neg] using
        hr.fun_mul ((hc.mul_const p.1).fun_sub (hs.mul_const p.2))
    · change HasDerivAt (fun t : ℝ =>
          (1 + t * u none / s.Q) * (Real.sin (t * a) * p.1 + Real.cos (t * a) * p.2))
          (u none / s.Q * p.2 + a * p.1) 0
      simpa using
        hr.fun_mul ((hs.mul_const p.1).fun_add (hc.mul_const p.2))

private theorem row_formula (s : State D) (l : Leg D) :
    s.row l = sqDist (tip s l) (s.c (site l))-1 := by
  rcases l with ⟨f,j⟩ | ⟨i,k⟩
  · rfl
  · cases k <;> rfl

theorem derivative_eq_rodVelocity (s : State D) (l : Leg D) (u : Param s) :
    along u (gradient s l) = rodVelocity s u l := by
  have h := line_row s l (along u)
  rw [coefficients_along] at h
  obtain ⟨hx,hy⟩ := site_diff s u (site l)
  obtain ⟨hu,hv⟩ := tip_diff s u l
  have hd := (((hu.sub hx).pow 2).add ((hv.sub hy).pow 2)).sub_const 1
  apply h.unique
  convert hd using 1
  · funext t
    exact row_formula _ _
  · simp [rodVelocity,dot,vsub]; ring

/-- The masses extend by zero to every original rod. Pairing with an arbitrary
physical velocity gives stationarity without differentiation in the conclusion. -/
theorem force_balance {ρ : ℝ} (M : StrictModel ρ) :
    let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
    ∃ w : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val → ℝ, (∀ l, 0 ≤ w l) ∧
      (∀ l, s.row l ≠ 0 → w l = 0) ∧ (∑ l, w l) = s.Q/2 ∧
      ∀ u : Param s, ∑ l, w l * rodVelocity s u l = u none := by
  classical
  let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
  let L := Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val
  let active := {l : L // s.row l = 0}
  obtain ⟨w,hp,hb,hm⟩ := physical_weights M
  let W := fun l : L => if h : s.row l = 0 then w ⟨l,h⟩ else 0
  have extend_sum (g : L → ℝ) :
      ∑ l, W l*g l = ∑ l : active, w l*g l.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l : L => s.row l = 0) (fun l => W l*g l)]
    have hzero : (∑ l : {l : L // ¬s.row l = 0}, W l.val*g l.val) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [W,i.property]
    rw [hzero,add_zero]
    exact Finset.sum_congr rfl fun i _ => by simp [W,i.property]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro l
    by_cases h : s.row l = 0
    · simpa [W,h] using hp ⟨l,h⟩
    · simp [W,h]
  · intro l hl
    change s.row l ≠ 0 at hl
    exact dite_eq_right hl
  · calc
      _ = ∑ l : active, w l := by simpa only [mul_one] using extend_sum (fun _ => 1)
      _ = _ := hm
  · intro u
    rw [extend_sum]
    have hh := congrArg (along u) hb
    simp only [map_sum,map_smul,smul_eq_mul,derivative_eq_rodVelocity] at hh
    rw [objective,apply_coefficients (along u),coefficients_along] at hh
    exact hh

end
end DiskCovering.N30.Lower.Classification.MinimumWeights
