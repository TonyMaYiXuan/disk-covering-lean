module

public import DiskCovering.N29.Lower.Candidate.FlowRootPhysicalModes
public import DiskCovering.Energy.Analytic.BernsteinCosine
meta import DiskCovering.N29.Lower.Candidate.FlowRootPhysicalModes
meta import DiskCovering.Energy.Analytic.BernsteinCosine

@[expose] public section

/-! The rounding debits and all three sources of modal error have a shared
real interpretation. At most 10⁻¹⁰ is charged per nonconstant mode. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open DiskCovering.N29.Lower.Candidate.FlowVariance Exact.Interval
open scoped BigOperators

def partsRows : Array DiskCovering.N29.Lower.Candidate.FlowBlock.Parts := DiskCovering.N29.Lower.Candidate.FlowBlock.groupedIntegerRows.map fun p =>
  (DiskCovering.N29.Lower.Candidate.FlowBlock.groupedParts p.1 p.2).getD default
def parts (m : Active) := partsRows.getD m.succ.val default
def amplitude (m : Active) : ℚ := (groupedNumerator m.succ:ℚ)/(denom:ℚ)
def roundedU (m : Active) : ℚ := ((parts m).u:ℚ)/10^15
def roundedV (m : Active) : ℚ := ((parts m).v:ℚ)/10^15
def debit (m : Active) : ℚ := ((parts m).debit:ℚ)/10^28
def allowance : ℚ := 1/10^10
def scalarQ (m : Active) (a : Nat) : ℚ :=
  (((parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) a):ℚ)/10^28

def Ubox (m : Active) := scaleBounds (Polar.phaseBounds (phaseRow m) false) (-amplitude m)
def Vbox (m : Active) := scaleBounds (Polar.phaseBounds (phaseRow m) true) (amplitude m)
def uerr (m : Active) := absUpper (subBounds (Ubox m) (pointBounds (roundedU m)))
def verr (m : Active) := absUpper (subBounds (Vbox m) (pointBounds (roundedV m)))
def charge (m : Active) : ℚ :=
  |amplitude m| * (absUpper (Polar.phaseBounds (phaseRow m) false)*(Polar.epsWord (span m) 0+Polar.eps)+
    absUpper (Polar.phaseBounds (phaseRow m) true)*(Polar.epsWord (span m) 1+Polar.eps)+
    Polar.epsWord (span m) 2+2*Polar.eps)

deriving instance DecidableEq for DiskCovering.N29.Lower.Candidate.FlowBlock.Parts

def RoundChecks : Prop :=
  (∀ s : Polar.Span, 0 ≤ Polar.epsWord s 0+Polar.eps ∧ 0 ≤ Polar.epsWord s 1+Polar.eps) ∧
  (∀ (s : Polar.Span) (b : Bool) (k : Fin 43), k.val/7+k.val%7 ≤ 6 →
    |Polar.lowerPolar s b k.val| ≤ 4) ∧
  ∀ m : Active,
    (DiskCovering.N29.Lower.Candidate.FlowBlock.groupedParts (groupKey m.succ) (groupedNumerator m.succ) = some (parts m)) ∧
    (parts m).row=(span m).val ∧ (parts m).code0=Polar.code (sign m 0) ∧
    (parts m).code1=Polar.code (sign m 1) ∧
    (|roundedU m|+|roundedV m|)/Polar.scale+4*(uerr m+verr m)+charge m ≤ debit m+allowance
instance : Decidable RoundChecks := by
  unfold RoundChecks
  refine @instDecidableAnd _ _ (Nat.decidableForallFin _) ?_
  exact @instDecidableAnd _ _ (Nat.decidableForallFin _) (Nat.decidableForallFin _)
theorem actual_rounded : decide RoundChecks=true := by native_decide

noncomputable section

private theorem cast_integer_ratio (n d : Int) :
    (((n:ℚ)/(d:ℚ):ℚ):ℝ)=(n:ℝ)/(d:ℝ) := by
  simp only [Rat.cast_div, Rat.cast_intCast]

private theorem amp_cast (m : Active) : (amplitude m:ℝ)=groupedCoefficient m.succ :=
  cast_integer_ratio (groupedNumerator m.succ) denom

private theorem scaled_integer_scalar (u v d p q : Int) :
    (((u*p+v*q-d:ℤ):ℚ)/10^28:ℚ) = ((u:ℚ)/10^15)*((p:ℚ)/10^13) +
      ((v:ℚ)/10^15)*((q:ℚ)/10^13)-(d:ℚ)/10^28 := by
  push_cast
  ring

set_option maxRecDepth 4096 in
private theorem rational_scalar (m : Active) (a : Nat) :
    (scalarQ m a:ℝ) = (roundedU m:ℝ)*(Polar.table (span m) false a:ℝ)+
      (roundedV m:ℝ)*(Polar.table (span m) true a:ℝ)-(debit m:ℝ) := by
  have hr := ((of_decide_eq_true actual_rounded : RoundChecks).2.2 m).2.1
  simp only [scalarQ, FlowBlock.Parts.scalar, Polar.table, roundedU, roundedV, debit,
    Polar.scale, hr, ite_true, ite_eq_right (by decide : false ≠ true), Nat.add_zero]
  have h := congrArg ((↑) : ℚ → ℝ) (scaled_integer_scalar (parts m).u (parts m).v
    (parts m).debit ((DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]).getD (2*(43*(span m).val+a)) 0)
    ((DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]).getD (2*(43*(span m).val+a)+1) 0))
  simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul] using h
private theorem productError {q u c t du : ℝ} (h : |q-u|≤du) (hp : |c|≤4)
    (ht : |c-t|≤1/(Polar.scale:ℝ)) :
    |u*t-q*c| ≤ |u|/(Polar.scale:ℝ)+4*du := by
  calc
    _ = |u*(t-c)+(u-q)*c| := by congr 1; ring
    _ ≤ |u*(t-c)|+|(u-q)*c| := abs_add_le _ _
    _ = |u| * |c-t|+|u-q| * |c| := by rw [abs_mul,abs_sub_comm t c,abs_mul]
    _ ≤ |u| * (1/(Polar.scale:ℝ))+du*4 := add_le_add
      (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
      (mul_le_mul (by simpa only [abs_sub_comm] using h) hp (abs_nonneg _) ((abs_nonneg _).trans h))
    _ = _ := by ring

def shape (m : Active) (t : Fin 6 → Anchor) : Polar.Pattern := sign m ∘ t
def realPolar (m : Active) (b : Bool) (t : Fin 6 → Anchor) :=
  Energy.Simplex.QuarticSimplex.polar (fun i : Anchor => (Polar.signed (sign m i):ℝ))
    (Polar.low b (Polar.radiusQ (span m):ℝ)) t

private theorem polar_comp {ι κ : Type} {d : Nat} (z : κ → ℝ) (c : Fin (d+1) → ℝ)
    (f : ι → κ) (t : Fin d → ι) :
    Energy.Simplex.QuarticSimplex.polar (z ∘ f) c t = Energy.Simplex.QuarticSimplex.polar z c (f ∘ t) := rfl

private theorem polar_real (m : Active) (b : Bool) (t : Fin 6 → Anchor) :
    realPolar m b t = (Polar.lowerPolar (span m) b (Polar.address (shape m t)):ℝ) :=
  (polar_comp (fun a => (Polar.signed a:ℝ)) _ (sign m) t).trans (Polar.polar_eq _ _ _)

/-- Pointwise lower envelope before averaging. The scalar comes from the same
integer routine as the seven matrices. No matrix from another colex slot occurs. -/
theorem pattern_lower (m : Active) (t : Fin 6 → Anchor) :
    (scalarQ m (Polar.address (shape m t)):ℝ)-(allowance:ℝ) ≤
      (-(amplitude m:ℝ)*Real.cos (center m))*realPolar m false t+
      ((amplitude m:ℝ)*Real.sin (center m))*realPolar m true t-(charge m:ℝ) := by
  have h := Polar.phases_real (phaseRow m)
  have uc : Contains (Ubox m) (-(amplitude m:ℝ)*Real.cos (center m)) := by
    simpa [Ubox,center,mul_comm] using scaleBounds_contains h.2 (-amplitude m)
  have vc : Contains (Vbox m) ((amplitude m:ℝ)*Real.sin (center m)) := by
    simpa [Vbox,center,mul_comm] using scaleBounds_contains h.1 (amplitude m)
  have eu := absUpper_sound (subBounds_contains uc (pointBounds_contains (roundedU m)))
  have ev := absUpper_sound (subBounds_contains vc (pointBounds_contains (roundedV m)))
  let a := Polar.address (shape m t)
  have hp := Polar.address_valid (shape m t)
  have lim (b : Bool) : |realPolar m b t| ≤ 4 := by
    rw [polar_real]
    exact_mod_cast ((of_decide_eq_true actual_rounded : RoundChecks).2.1 (span m) b ⟨a,hp.1⟩ hp.2)
  have pol (b : Bool) : |realPolar m b t - (Polar.table (span m) b a:ℝ)| ≤ 1/(Polar.scale:ℝ) := by
    rw [polar_real]
    simpa only [Polar.polar_eq] using Polar.signedPolars (span m) b (shape m t)
  have x := productError eu (lim false) (pol false)
  have y := productError ev (lim true) (pol true)
  have hh := ((of_decide_eq_true actual_rounded : RoundChecks).2.2 m).2.2.2.2
  have budget : (|(roundedU m:ℝ)|+|(roundedV m:ℝ)|)/(Polar.scale:ℝ)+4*((uerr m:ℝ)+(verr m:ℝ))+
      (charge m:ℝ) ≤ (debit m:ℝ)+(allowance:ℝ) := by
    have hr := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hr
    exact hr
  rw [rational_scalar]
  change |(roundedU m:ℝ)*(Polar.table (span m) false a:ℝ) - _| ≤
    |(roundedU m:ℝ)|/(Polar.scale:ℝ)+4*(uerr m:ℝ) at x
  change |(roundedV m:ℝ)*(Polar.table (span m) true a:ℝ) - _| ≤
    |(roundedV m:ℝ)|/(Polar.scale:ℝ)+4*(verr m:ℝ) at y
  rw [add_div] at budget
  linarith only [budget,(abs_le.mp x).2,(abs_le.mp y).2]

theorem mode_scalar_lower (m : Active) (base : ℝ) (g : V) (hs : ∑ j,g j=1)
    (hg : ∀ j, g j≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap) :
    Energy.Simplex.QuarticSimplex.average (DiskCovering.N29.Lower.Candidate.FlowBlock.bary g)
      (fun t : Fin 6 → Anchor => (scalarQ m (Polar.address (shape m t)):ℝ)-(allowance:ℝ)) ≤
        -groupedCoefficient m.succ*Real.cos
          (Energy.Analytic.CosinePolynomial.phase (fun i => (freq m i:ℝ)) (lifted base g)) := by
  have x := DiskCovering.N29.Lower.Candidate.FlowBlock.physical_to_simplex hg hs
  have havg := Energy.Simplex.QuarticSimplex.average_mono (DiskCovering.N29.Lower.Candidate.FlowBlock.bary g) x.1 _ _ (pattern_lower m)
  simp only [Energy.Simplex.QuarticSimplex.average_sub, Energy.Simplex.QuarticSimplex.average_add,
    Energy.Simplex.QuarticSimplex.average_smul, Energy.Simplex.QuarticSimplex.average_const _ x.2] at havg
  have pol (b : Bool) : Energy.Simplex.QuarticSimplex.average (DiskCovering.N29.Lower.Candidate.FlowBlock.bary g) (realPolar m b) =
      Polar.lowEval (span m) b (displacement m g) :=
    Energy.Simplex.QuarticSimplex.polar_representation _ _ x.2 _
  rw [pol,pol] at havg
  have w := whole_mode_error m base g hs hg
  have bound := mul_le_mul_of_nonneg_left w (abs_nonneg (amplitude m:ℝ))
  have phase := Polar.phases_real (phaseRow m)
  have h1 := absUpper_sound phase.2
  have h2 := absUpper_sound phase.1
  have hpos := (of_decide_eq_true actual_rounded : RoundChecks).1 (span m)
  have hc : (0:ℝ) ≤ (Polar.epsWord (span m) 0:ℝ)+(Polar.eps:ℝ) := by exact_mod_cast hpos.1
  have hs' : (0:ℝ) ≤ (Polar.epsWord (span m) 1:ℝ)+(Polar.eps:ℝ) := by exact_mod_cast hpos.2
  have hcharge : |(amplitude m:ℝ)| * (|Real.cos (center m)| * ((Polar.epsWord (span m) 0:ℝ)+(Polar.eps:ℝ))+
    |Real.sin (center m)| * ((Polar.epsWord (span m) 1:ℝ)+(Polar.eps:ℝ))+
    (Polar.epsWord (span m) 2:ℝ)+2*(Polar.eps:ℝ)) ≤ (charge m:ℝ) := by
    unfold charge; push_cast
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_right h2 hs'))
      le_rfl) le_rfl
  have err := bound.trans hcharge
  rw [← abs_mul] at err
  rw [Energy.Simplex.QuarticSimplex.average_sub, Energy.Simplex.QuarticSimplex.average_const _ x.2, ← amp_cast]
  linear_combination havg + (abs_le.mp err).2

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
