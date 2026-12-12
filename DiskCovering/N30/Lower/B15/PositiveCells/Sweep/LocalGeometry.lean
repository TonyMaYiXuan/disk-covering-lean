module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.PhysicalEmbedding

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (blend dot sqNorm sqNorm_nonneg vadd vsmul vsub)
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ι : Type*} (D : Drawing ι)

/-- At a physical free vertex some incident positive ray has nonnegative
projection on every chosen normal. A plane balance at a single original
site or a single independently tagged face suffices. -/
def Bracket (k : ℕ) : Prop :=
  ∀ η : Point,∃ e : ι,
    (D.lo e=k ∧ 0≤dot η (vsub (D.point (D.hi e)) (D.point k))) ∨
    (D.hi e=k ∧ 0≤dot η (vsub (D.point (D.lo e)) (D.point k)))

theorem free_of_bracket (k : ℕ) (h : Bracket D k) : Free D k := by
  have non (e : ι) : 0<D.y (D.hi e)-D.y (D.lo e):=sub_pos.mpr (D.heights (D.ordered e))
  have diff (e : ι) : (D.y (D.hi e)-D.y (D.lo e))*D.slope e=D.x (D.hi e)-D.x (D.lo e) := by
    rw [Drawing.slope]; exact mul_div_cancel₀ _ (non e).ne'
  constructor
  · obtain ⟨e,⟨hl,hd⟩|⟨hh,_⟩⟩:=h (0,-1)
    · have ny:=D.heights (D.ordered e)
      rw [hl] at ny
      change 0≤0*(_-_)+(-1)*(D.y (D.hi e)-D.y k) at hd
      linarith
    · exact ⟨e,hh⟩
  · obtain ⟨e,⟨hl,_⟩|⟨hh,hd⟩⟩:=h (0,1)
    · exact ⟨e,hl⟩
    · have ny:=D.heights (D.ordered e)
      rw [hh] at ny
      change 0≤0*(_-_)+1*(D.y (D.lo e)-D.y k) at hd
      linarith
  · intro b hd hu
    obtain ⟨e,⟨hl,sgn⟩|⟨hh,sgn⟩⟩:=h (1,-b)
    · have hm:=mul_lt_mul_of_pos_left (hu e hl) (non e)
      rw [diff e] at hm
      rw [←hl] at sgn
      change 0≤1*(D.x (D.hi e)-D.x (D.lo e))+ -b*(D.y (D.hi e)-D.y (D.lo e)) at sgn
      linarith only [hm,sgn]
    · have hm:=mul_lt_mul_of_pos_left (hd e hh) (non e)
      rw [diff e] at hm
      rw [←hh] at sgn
      change 0≤1*(D.x (D.lo e)-D.x (D.hi e))+ -b*(D.y (D.lo e)-D.y (D.hi e)) at sgn
      linarith only [hm,sgn]

private theorem disk_blend (a b : Point) (t A : ℝ) (h0 : 0≤t) (h1 : t≤1)
    (ha : sqNorm a≤A) (hb : sqNorm b≤A) : sqNorm (blend a b t)≤A := by
  have id : sqNorm (blend a b t)=(1-t)*sqNorm a+t*sqNorm b-t*(1-t)*sqDist a b := by
    dsimp [blend,vsmul,vadd,sqNorm,sqDist]; ring
  have nd : 0≤sqDist a b := sqNorm_nonneg (vsub a b)
  nlinarith only [id,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hb h0,mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) nd]

theorem slice_disk (e : ι) (k : ℕ) (lo : D.lo e≤k) (hi : k≤D.hi e) (A : ℝ)
    (bounds : ∀ f,sqNorm (D.point (D.lo f))≤A ∧ sqNorm (D.point (D.hi f))≤A) :
    sqNorm (D.atHeight e (D.y k),D.y k)≤A := by
  let a:=D.point (D.lo e)
  let b:=D.point (D.hi e)
  let t:=(D.y k-a.2)/(b.2-a.2)
  have hpos : 0<b.2-a.2:=sub_pos.mpr (D.heights (D.ordered e))
  have h0:=D.heights.monotone lo
  have h1:=D.heights.monotone hi
  have m : blend a b t=(D.atHeight e (D.y k),D.y k) := by
    change blend a b t=(a.1+(D.y k-a.2)*((b.1-a.1)/(b.2-a.2)),D.y k)
    apply Prod.ext <;> dsimp only [blend,vadd,vsmul,t] <;> field_simp [hpos.ne'] <;> ring
  rw [←m]
  exact disk_blend a b t A (div_nonneg (sub_nonneg.mpr h0) hpos.le)
    ((div_le_one hpos).mpr (by change D.y k-D.y (D.lo e)≤D.y (D.hi e)-D.y (D.lo e);linarith)) (bounds e).1 (bounds e).2

/-- On the left half of the circular boundary, the tangent points below
every member of a horizontal slice. This includes off-axis circle points
whose radial forces themselves are nonzero. -/
theorem left_of_circle (k : ℕ) (A : ℝ) (on : sqNorm (D.point k)=A) (side : D.x k<0)
    (bounds : ∀ e,sqNorm (D.point (D.lo e))≤A ∧ sqNorm (D.point (D.hi e))≤A) : Left D k := by
  have touch (z : Point) (hz : sqNorm z≤A) : dot (D.point k) (vsub z (D.point k))≤0 := by
    have he : 2*dot (D.point k) (vsub z (D.point k))=sqNorm z-sqNorm (D.point k)-sqDist z (D.point k) := by
      dsimp [dot,vsub,sqNorm,sqDist]; ring
    have nd : 0≤sqDist z (D.point k):=sqNorm_nonneg (vsub _ _)
    linarith only [he,on,hz,nd]
  constructor
  · intro e lo hi
    have hb:=slice_disk D e k lo.le hi.le A bounds
    dsimp only [sqNorm] at on hb
    by_contra! neg
    nlinarith only [hb,on,mul_pos (sub_pos.mpr neg) (by linarith : 0< -(D.x k+D.atHeight e (D.y k)))]
  · intro e f he hf
    have d (g : ι):=sub_pos.mpr (D.heights (D.ordered g))
    have diff (g : ι) : D.x (D.hi g)-D.x (D.lo g)=(D.y (D.hi g)-D.y (D.lo g))*D.slope g := by
      rw [Drawing.slope]; exact (mul_div_cancel₀ _ (d g).ne').symm
    have inc := touch _ (bounds e).1
    have out := touch _ (bounds f).2
    have ie : 0≤(D.y (D.hi e)-D.y (D.lo e))*(D.x k*D.slope e+D.y k) := by
      change D.x k*(D.x (D.lo e)-D.x k)+D.y k*(D.y (D.lo e)-D.y k)≤0 at inc
      rw [←he] at inc ⊢
      nlinarith only [inc,congrArg (fun v : ℝ=>D.x (D.hi e)*v) (diff e)]
    have of' : (D.y (D.hi f)-D.y (D.lo f))*(D.x k*D.slope f+D.y k)≤0 := by
      change D.x k*(D.x (D.hi f)-D.x k)+D.y k*(D.y (D.hi f)-D.y k)≤0 at out
      rw [←hf] at out ⊢
      nlinarith only [out,congrArg (fun v : ℝ=>D.x (D.lo f)*v) (diff f)]
    have h1:=(mul_nonneg_iff_of_pos_left (d e)).mp ie
    have h2 : D.x k*D.slope f+D.y k≤0:=le_of_not_gt fun h=>not_lt_of_ge of' (mul_pos (d f) h)
    by_contra! neg
    have hf':=mul_lt_mul_of_neg_left neg side
    linarith

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
