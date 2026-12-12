module

public import DiskCovering.N30.Lower.B15.PositiveCells.PinSweep

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqNorm vadd vsmul)
open scoped BigOperators Classical
noncomputable section

def InRodCone (U V E : Point) : Prop :=
  ∃ a b : ℝ,0≤a ∧ 0≤b ∧ E=vadd (vsmul a U) (vsmul b V)

private theorem unit_length {p : Point} (hp : sqNorm p=1) : length p=1 := by
  have h:=length_sq p
  rw [hp] at h
  nlinarith only [h,length_nonneg p]

private theorem cone_price {U V E n : Point} {p : ℝ} (hU : sqNorm U=1) (hV : sqNorm V=1)
    (hE : sqNorm E=1) (h : InRodCone U V E) (hn : 0≤p)
    (hA : dot n U=p) (hB : dot n V=p) : p≤dot n E := by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  have hsq : sqNorm (vadd (vsmul a U) (vsmul b V)) =
      a^2*sqNorm U+b^2*sqNorm V+2*a*b*dot U V := by dsimp [sqNorm,vadd,vsmul,dot]; ring
  have hproj : dot n (vadd (vsmul a U) (vsmul b V))=a*dot n U+b*dot n V := by dsimp [dot,vadd,vsmul]; ring
  have huv:=dot_le_length_mul U V
  rw [unit_length hU,unit_length hV,one_mul] at huv
  rw [hU,hV,hE] at hsq
  have hab : 1≤a+b := by
    by_contra! h
    nlinarith only [hsq,mul_le_mul_of_nonneg_left huv (by positivity : 0≤2*a*b),
      mul_pos (sub_pos.mpr h) (by linarith : 0<1+(a+b))]
  rw [hproj,hA,hB]
  linarith only [mul_le_mul_of_nonneg_right hab hn]

def normal (z : ℝ) : Point := (-Real.sin z,Real.cos z)

private theorem chord_work {N : ℕ} (E : Fin N → Point) (Q θ : ℝ)
    (hx : ∑ e,(E e).1=Q*Real.cos (2*θ)-Q) (hy : ∑ e,(E e).2=Q*Real.sin (2*θ)) (z : ℝ) :
    ∑ e,dot (normal z) (E e)=2*Q*Real.sin θ*Real.cos (θ-z) := by
  change (∑ e,(-Real.sin z*(E e).1+Real.cos z*(E e).2))=_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx,hy]
  have h : -Real.sin z*(Q*Real.cos (2*θ)-Q)+Real.cos z*(Q*Real.sin (2*θ)) =
      Q*(Real.sin (2*θ-z)+Real.sin z) := by rw [Real.sin_sub]; ring
  rw [h,Real.sin_add_sin,show (2*θ-z+z)/2=θ by ring,show (2*θ-z-z)/2=θ-z by ring]
  ring

/-- A finite chain in the cone of its two actual end rods admits a chord
comparison using only its vector sum. The sign of their determinant selects
the orientation of the same cone. No list of lifted rod angles is needed. -/
theorem cone_projection_axis {m : ℕ} {Q θ u v : ℝ} (hQ : 0<Q) (hθ : 0<θ) (hθ' : θ≤Real.pi/2)
    (hu : 0<u) (hu' : u<Real.pi/2) (hv : 0<v) (hv' : v<Real.pi/2) (E : Fin (2*m) → Point)
    (he : ∀ e,sqNorm (E e)=1)
    (hx : ∑ e,(E e).1=Q*Real.cos (2*θ)-Q) (hy : ∑ e,(E e).2=Q*Real.sin (2*θ))
    (turn : 0≤cross (Real.cos (2*θ+v),Real.sin (2*θ+v)) (-Real.cos u,Real.sin u))
    (window : ∀ e,InRodCone (-Real.cos u,Real.sin u) (Real.cos (2*θ+v),Real.sin (2*θ+v)) (E e)) :
    θ+(u+v)/2≤Real.pi/2 ∧ Q*Real.sin θ≤m ∧
      (m:ℝ)*Real.sin (θ+(u+v)/2)≤Q*Real.sin θ ∧
      ∃ n : Point,sqNorm n=1 ∧ ∀e,Real.sin θ≤dot n (E e) := by
  let w:=θ+(u+v)/2
  let k:=θ+(v-u)/2
  let U : Point:=(-Real.cos u,Real.sin u)
  let V : Point:=(Real.cos (2*θ+v),Real.sin (2*θ+v))
  have hw0 : 0<w := by dsimp only [w]; linarith
  have hwp : w<Real.pi := by dsimp only [w]; linarith
  have hs:=Real.sin_pos_of_pos_of_lt_pi hw0 hwp
  have ht : 0≤Real.sin (2*w) := by
    rw [show 2*w=(2*θ+v)+u by dsimp [w]; ring,Real.sin_add]
    dsimp only [cross] at turn
    linarith
  rw [Real.sin_two_mul] at ht
  have hw : w≤Real.pi/2 := by
    by_contra! high
    have neg:=Real.cos_neg_of_pi_div_two_lt_of_lt high (by linarith [Real.pi_pos])
    nlinarith only [ht,mul_neg_of_pos_of_neg hs neg]
  have hU : sqNorm U=1 := by simp [sqNorm,U]
  have hV : sqNorm V=1 := Real.cos_sq_add_sin_sq _
  have hL : dot (normal k) U=Real.sin w := by
    rw [show w=k+u by dsimp [k,w]; ring,Real.sin_add]
    dsimp [U,normal,dot]
    ring
  have hR : dot (normal k) V=Real.sin w := by
    rw [show w=(2*θ+v)-k by dsimp [k,w]; ring,Real.sin_sub]
    dsimp [V,normal,dot]
    ring
  have hsum := Finset.sum_le_sum (s:=Finset.univ)
    (fun e _ => cone_price hU hV (he e) (window e) hs.le hL hR)
  have hproj:=chord_work E Q θ hx hy k
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,hproj] at hsum
  have hsin:=Real.sin_nonneg_of_mem_Icc ⟨hθ.le,by linarith [Real.pi_pos]⟩
  have hbound:=mul_le_mul_of_nonneg_left (Real.cos_le_one (θ-k)) (by positivity : 0≤2*Q*Real.sin θ)
  have hnorm : sqNorm (normal θ)=1 := by simp [sqNorm,normal]
  have all (e : Fin (2*m)) : dot (normal θ) (E e)≤1 := by
    simpa [unit_length hnorm,unit_length (he e)] using dot_le_length_mul (normal θ) (E e)
  have chord:=Finset.sum_le_sum (s:=Finset.univ) (fun e _ => all e)
  rw [chord_work E Q θ hx hy θ,sub_self,Real.cos_zero,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] at chord
  have up : Real.sin θ≤Real.sin w:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hθ,Real.pi_pos]) hw (by dsimp only [w];linarith only [hu,hv])
  refine ⟨hw,by linarith only [chord],by linarith only [hsum,hbound],normal k,?_,fun e=>?_⟩
  · simp [sqNorm,normal]
  · exact up.trans (cone_price hU hV (he e) (window e) hs.le hL hR)

theorem cone_projection {m : ℕ} {Q θ u v : ℝ} (hQ : 0<Q) (hθ : 0<θ) (hθ' : θ≤Real.pi/2)
    (hu : 0<u) (hu' : u<Real.pi/2) (hv : 0<v) (hv' : v<Real.pi/2) (E : Fin (2*m) → Point)
    (he : ∀ e,sqNorm (E e)=1)
    (hx : ∑ e,(E e).1=Q*Real.cos (2*θ)-Q) (hy : ∑ e,(E e).2=Q*Real.sin (2*θ))
    (turn : 0≤cross (Real.cos (2*θ+v),Real.sin (2*θ+v)) (-Real.cos u,Real.sin u))
    (window : ∀ e,InRodCone (-Real.cos u,Real.sin u) (Real.cos (2*θ+v),Real.sin (2*θ+v)) (E e)) :
    θ+(u+v)/2≤Real.pi/2 ∧ Q*Real.sin θ≤m ∧
      (m:ℝ)*Real.sin (θ+(u+v)/2)≤Q*Real.sin θ := by
  obtain ⟨one,two,three,_⟩:=cone_projection_axis hQ hθ hθ' hu hu' hv hv' E he hx hy turn window
  exact ⟨one,two,three⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells
