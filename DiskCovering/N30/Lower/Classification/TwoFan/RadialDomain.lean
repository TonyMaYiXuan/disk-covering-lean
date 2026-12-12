module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialCost
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialCost

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

/-- Role zero means nine distinct outside sites. Role r+1 identifies
the two edges at positions r and r+1 modulo nine. -/
def repeated (role : Fin 10) : Fin 9 := Fin.ofNat 9 (role.val-1)
def next (i : Fin 9) : Fin 9 := Fin.ofNat 9 (i.val+1)
def group (role : Fin 10) (i : Fin 9) : Fin 9 :=
  if role ≠ 0 ∧ i = next (repeated role) then repeated role else i
def active (role : Fin 10) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => i = group role i)
def gapCap (role : Fin 10) (i : Fin 9) : ℚ :=
  if role ≠ 0 ∧ i = repeated role then 283/500 else cap
def radiusBound (role : Fin 10) : ℚ := if role=0 then shiftRadius else 635/2000
def signValue (role : Fin 10) (b : Bool) : ℚ :=
  if b then -radiusBound role else radiusBound role
def phaseCenter (role : Fin 10) (i j : Fin 9) : ℚ :=
  (∑ k ∈ arc i j, gapCap role k) - radiusBound role
def required (role : Fin 10) : ℚ := Energy.Analytic.GapSimplex.piLower -
    (if role=0 then 10 else 11)*apertureCap

def gapVertex (role : Fin 10) (i k : Fin 9) : ℚ :=
  gapCap role i - if k=i then 2*radiusBound role else 0

theorem radial_domain (role : Fin 10) (g : Fin 9 → ℝ)
    (hu : ∀ i, g i ≤ (gapCap role i : ℝ)) (hs : ∑ i, g i = 2*Real.pi) :
    ∃ x : Fin 9 → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      (∀ i j : Fin 9, i ≤ j → anglePrefix g j-anglePrefix g i =
        (phaseCenter role i j : ℝ) + ∑ k, x k*(signValue role (member i j k) : ℝ)) ∧
      ∀ i, Energy.Analytic.QuadraticSimplex.average x
        (fun k l => ((gapVertex role i k : ℝ)*(gapVertex role i l : ℝ)-0.0004)) ≤ (g i)^2 := by
  let s : ℝ := 2*(radiusBound role : ℝ)
  let extra : ℝ := 2*Real.pi - ((∑ i, (gapCap role i : ℝ))-s)
  have hss : ∀ m, 0 < 2*radiusBound m ∧
      (∑ i, gapCap m i)-2*radiusBound m ≤ 2*Energy.Analytic.GapSimplex.piLower ∧
      2*Energy.Analytic.GapSimplex.piUpper-((∑ i, gapCap m i)-2*radiusBound m) ≤ 2/10000 := by native_decide
  have hspos : 0 < s := by
    have h := (Rat.cast_pos (K := ℝ)).mpr (hss role).1
    push_cast at h
    exact h
  have h1 : (∑ i, (gapCap role i:ℝ))-s ≤ 2*(Energy.Analytic.GapSimplex.piLower:ℝ) := by
    dsimp [s]; exact_mod_cast (hss role).2.1
  have h2 : 2*(Energy.Analytic.GapSimplex.piUpper:ℝ)-((∑ i, (gapCap role i:ℝ))-s) ≤ 0.0002 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hss role).2.2
    push_cast at h
    norm_num at h ⊢
    exact h
  have hex : 0 ≤ extra ∧ extra ≤ 0.0002 := by
    dsimp [extra]; constructor <;> linarith [Energy.Analytic.GapSimplex.pi_bounds.1,Energy.Analytic.GapSimplex.pi_bounds.2]
  let g' (i : Fin 9) := g i - if i=8 then extra else 0
  let x (i : Fin 9) := ((gapCap role i:ℝ)-g' i)/s
  have hx (i : Fin 9) : 0 ≤ x i := by
    apply div_nonneg _ hspos.le
    by_cases h : i = 8 <;> simp [g',h] <;> linarith [hu i,hu 8,hex.1]
  have hsum : ∑ i, x i = 1 := by
    simp only [x,← Finset.sum_div,Finset.sum_sub_distrib,g',Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,hs]
    apply (div_eq_iff hspos.ne').2
    dsimp [extra]
    ring
  have hg' (i : Fin 9) : g' i = (gapCap role i:ℝ)-s*x i := by
    dsimp [x]
    field_simp [hspos.ne']
   ; ring
  refine ⟨x,hx,hsum,?_,?_⟩
  · intro i j hij
    have mask (k : Fin 9) : x k*(signValue role (member i j k):ℝ) =
        x k*(radiusBound role:ℝ) - (if k ∈ arc i j then s*x k else 0) := by
      by_cases h : k ∈ arc i j <;> simp [signValue,member,h,s]; ring
    have loss (k : Fin 9) (hk : k ∈ arc i j) : g k = (gapCap role k : ℝ)-s*x k := by
      have h := (Finset.mem_filter.mp hk).2.2
      have hn : k ≠ 8 := by intro he; subst k; have := j.isLt; change 8 < j.val at h; omega
      simpa [g',hn] using hg' k
    rw [angle_segment g i j hij, Finset.sum_congr rfl loss,Finset.sum_sub_distrib,
      Finset.sum_congr rfl (fun k _ => mask k),Finset.sum_sub_distrib,← Finset.sum_mul,
      hsum,one_mul,← Finset.sum_filter]
    simp [phaseCenter]
  · intro i
    let b := fun k => (gapVertex role i k : ℝ)
    have hv (k : Fin 9) : x k * b k =
        x k*(gapCap role i : ℝ) - (if k=i then s*x k else 0) := by
      by_cases h : k=i <;> simp [b,gapVertex,h,s]; ring
    have hb : ∑ k, x k*b k = g' i := by
      rw [Finset.sum_congr rfl (fun k _ => hv k),Finset.sum_sub_distrib,← Finset.sum_mul,hsum,hg']
      simp
    have hbound : ∀ r i k, -1 ≤ gapVertex r i k := by native_decide
    have hglo : -1 ≤ g' i := by
      rw [← hb]
      calc
        -1 = ∑ k, x k*(-1) := by rw [← Finset.sum_mul,hsum]; ring
        _ ≤ _ := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
          (by simpa only [Rat.cast_neg, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (hbound role i k) : (-1:ℝ) ≤ b k) (hx k))
    change Energy.Analytic.QuadraticSimplex.average x (fun k l => b k*b l + (-0.0004)) ≤ _
    rw [Energy.Analytic.QuadraticSimplex.average_add, Energy.Analytic.QuadraticSimplex.average_const x hsum,
      Energy.Analytic.QuadraticSimplex.average_separated, hb]
    by_cases hi : i=8
    · have he : g i = g' i+extra := by simp [g',hi]
      rw [he]
      nlinarith [mul_nonneg (show 0 ≤ g' i+1 by linarith) hex.1, sq_nonneg extra, hex.2]
    · simp [g',hi]; nlinarith

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
