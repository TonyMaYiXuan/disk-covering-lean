module

public import DiskCovering.N29.Lower.B16.Ear.QuietWallet
public import DiskCovering.N29.Lower.B16.Ear.QuietEnvelope

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed advance rimRow side η)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def lower (flux L δ χ ψ h η p l r : ℝ) :=
  let t:=η-h*(l+r)/2
  flux-apexCap L t-(p-t)*δ+h*(l-r)*(χ-ψ)/2-
    (if l=r then 0 else skewAllowance (L^2) h)

theorem signed {a b χ ψ ω δ h η p l r A flux L : ℝ}
    (abω : a+b+ω=Real.pi) (χψδ : χ+ψ+δ=Real.pi)
    (rangeA : a∈Set.Icc 0 Real.pi) (rangeB : b∈Set.Icc 0 Real.pi) (dp : 0<L) (hp : 0≤h)
    (roles : l=0 ∨ l=1) (roles' : r=0 ∨ r=1)
    (cap : ∀ t,A+L^2/2*(Real.sin ((a-b)/2))^2+t*ω≤apexCap L t) :
    lower flux L δ χ ψ h η p l r ≤ flux-(A+η*ω)-h*(l*(a-χ)+r*(b-ψ))-(p-η)*δ := by
  let s:=(a-b)/2;let t:=η-h*(l+r)/2
  have term:=cap t
  have pa:=local_price (h:=h) (η:=η) (p:=p) (e₀:=l) (e₁:=r) (A:=A) (flux:=flux) abω χψδ
  rw [pa];dsimp only [lower]
  have diff : |s|≤Real.pi/2 := abs_le.mpr ⟨by dsimp [s];linarith only [rangeA.1,rangeB.2],
    by dsimp [s];linarith only [rangeB.1,rangeA.2]⟩
  have ss : (Real.sin |s|)^2=(Real.sin s)^2:=by
    by_cases non : 0≤s
    · rw [abs_of_nonneg non]
    · rw [abs_of_neg (lt_of_not_ge non),Real.sin_neg,neg_sq]
  have corr:=allowance (sq_pos_of_pos dp) hp (abs_nonneg s) diff
  rw [ss] at corr
  by_cases same : l=r
  · simp only [ite_eq_left same];dsimp only [s,t] at term corr ⊢;subst r
    nlinarith only [term,mul_nonneg (sq_nonneg L) (sq_nonneg (Real.sin ((a-b)/2)))]
  · simp only [ite_eq_right same]
    have order : h*(l-r)*s≤h*|s|:=by
      rcases roles with rfl|rfl <;> rcases roles' with rfl|rfl <;> norm_num at same
      · nlinarith only [mul_le_mul_of_nonneg_left (neg_le_abs s) hp]
      · nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self s) hp]
    dsimp only [s,t] at corr term order ⊢;nlinarith only [corr,term,order]

def SignedReadings (R : Compressed D hb i) (P : ShellPatch (positiveOwners d) Q D.labels.1) (T : Orientation D.labels) : Prop :=
  ∀ (j : Fin 15) (h p₀ : ℝ),0≤h →
    let x:=z D hb i j;let y:=z D hb i (j+1);let δ:=advance D hb i j
    let f:=rimRow D hb i R.w j;let U:=quiet hb i P
    lower (cross x y/2) (length (vsub x y)) δ (left R j (0,0)) (right R j (0,0)) h η p₀ (weight U j) (weight U (j+1)) ≤
      cross x y/2-(area T d f+(η:ℝ)*innerAngle d f)-h*correction R P j-(p₀-η)*δ

theorem original_signed (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    SignedReadings R P T := by
  intro j h p₀ hp
  obtain ⟨a,b,bill⟩:=measured (R:=R) M coarse cap one T pos j
  obtain ⟨_,dp,_,_,_,_,_,_,_⟩:=side M coarse cap one R T pos j
  have binary (j : Fin 15) : weight (quiet hb i P) j=0 ∨ weight (quiet hb i P) j=1:=by
    unfold weight;split <;> simp
  exact signed a b (angle_mem_Icc _ _) (angle_mem_Icc _ _) dp hp (binary j) (binary (j+1)) bill
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
