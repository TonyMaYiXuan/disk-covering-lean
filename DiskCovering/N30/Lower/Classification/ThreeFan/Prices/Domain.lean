module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Network

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open TwoFan.Prices
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

structure Box where
  role : Fin 10
  mask : Fin 512
  deriving DecidableEq

def low (B : Box) (i : Fin 9) : ℚ := if B.role=0 ∧ B.mask.val.testBit i.val then 3/25 else 0
def high (B : Box) (i : Fin 9) : ℚ :=
  if B.role=0 then if B.mask.val.testBit i.val then TwoFan.Prices.Radial.apertureCap else 3/25
  else TwoFan.Prices.Radial.usableCap B.role i

def gapCap (B : Box) (i : Fin 9) : ℚ :=
  if B.role≠0 ∧ i=TwoFan.Prices.Radial.repeated B.role then 573/1000
  else 397/500-(103/100)*(low B i^2+low B (TwoFan.Prices.Radial.next i)^2)
def radiusBound (B : Box) : ℚ := ((∑ i,gapCap B i)-628318/100000)/2
def signValue (B : Box) (b : Bool) : ℚ := if b then -radiusBound B else radiusBound B
def phaseCenter (B : Box) (i j : Fin 9) : ℚ := (∑ k∈arc i j,gapCap B k)-radiusBound B
def gapVertex (B : Box) (i k : Fin 9) : ℚ := gapCap B i - (if k=i then 2*radiusBound B else 0)
def required (r : Fin 10) : ℚ := Energy.Analytic.GapSimplex.piLower-(if r=0 then 8 else 9)*TwoFan.Prices.Radial.apertureCap

def Geometry (B : Box) : Prop := 0<2*radiusBound B ∧
    (∑ i,gapCap B i)-2*radiusBound B≤2*Energy.Analytic.GapSimplex.piLower ∧
    2*Energy.Analytic.GapSimplex.piUpper-((∑ i,gapCap B i)-2*radiusBound B)≤2/10000 ∧
    ∀ i k,-1≤gapVertex B i k
instance (B : Box) : Decidable (Geometry B) := by unfold Geometry;infer_instance

theorem radial_domain (role : Box) (hss : Geometry role) (g : Fin 9 → ℝ)
    (hu : ∀ i, g i ≤ (gapCap role i : ℝ)) (hs : ∑ i, g i = 2*Real.pi) :
    ∃ x : Fin 9 → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i = 1) ∧
      (∀ i j : Fin 9, i ≤ j → anglePrefix g j-anglePrefix g i =
        (phaseCenter role i j : ℝ) + ∑ k, x k*(signValue role (member i j k) : ℝ)) ∧
      ∀ i, Energy.Analytic.QuadraticSimplex.average x
        (fun k l => ((gapVertex role i k : ℝ)*(gapVertex role i l : ℝ)-0.0004)) ≤ (g i)^2 := by
  let s : ℝ := 2*(radiusBound role : ℝ)
  let extra : ℝ := 2*Real.pi - ((∑ i, (gapCap role i : ℝ))-s)
  have hspos : 0 < s := by
    have h : (0 : ℝ) < ((2*radiusBound role : ℚ) : ℝ) := Rat.cast_pos.mpr hss.1
    push_cast at h
    exact h
  have h1 : (∑ i, (gapCap role i:ℝ))-s ≤ 2*(Energy.Analytic.GapSimplex.piLower:ℝ) := by
    dsimp [s]; exact_mod_cast hss.2.1
  have h2 : 2*(Energy.Analytic.GapSimplex.piUpper:ℝ)-((∑ i, (gapCap role i:ℝ))-s) ≤ 0.0002 := by
    have h : ((2*Energy.Analytic.GapSimplex.piUpper - ((∑ i, gapCap role i)-2*radiusBound role) : ℚ) : ℝ)
        ≤ ((2/10000 : ℚ) : ℝ) := Rat.cast_le.mpr hss.2.2.1
    push_cast at h
    norm_num [s] at h ⊢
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
    field_simp [hspos.ne']; ring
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
    have hbound (k : Fin 9) : (-1 : ℝ) ≤ b k := by
      have h : ((-1 : ℚ) : ℝ) ≤ (gapVertex role i k : ℝ) := Rat.cast_le.mpr (hss.2.2.2 i k)
      push_cast at h
      exact h
    have hglo : -1 ≤ g' i := by
      rw [← hb]
      calc
        -1 = ∑ k, x k*(-1) := by rw [← Finset.sum_mul,hsum]; ring
        _ ≤ _ := Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
          (hbound k) (hx k))
    change Energy.Analytic.QuadraticSimplex.average x (fun k l => b k*b l + (-0.0004)) ≤ _
    rw [Energy.Analytic.QuadraticSimplex.average_add, Energy.Analytic.QuadraticSimplex.average_const x hsum,
      Energy.Analytic.QuadraticSimplex.average_separated, hb]
    by_cases hi : i=8
    · have he : g i = g' i+extra := by simp [g',hi]
      rw [he]
      nlinarith [mul_nonneg (show 0 ≤ g' i+1 by linarith) hex.1, sq_nonneg extra, hex.2]
    · simp [g',hi]; nlinarith

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
