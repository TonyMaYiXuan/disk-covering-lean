module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Energy.Simplex.QuarticSimplexSubdivision

@[expose] public section

/-! An edge split replaces one endpoint by its midpoint in each child.
The checker propagates exact rational coefficients. A leaf may use either
entrywise positivity or a common violated coordinate of the cap. -/
namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision

open scoped BigOperators
open Exact.Certificate.FiniteTable

abbrev I := Fin 16
abbrev Mat := FiniteMatrix ℚ 16 16

def cap : ℚ := 46 / 100
def outside : ℚ := cap + 1 / 10^20

def mix {K : Type*} [Field K] (a b : I) (f : I → K) (i : I) : K :=
  if i = b then (f a + f b)/2 else f i

def childVert (a b : I) (v : Mat) : Mat :=
  materialize fun i k => mix a b (fun j => v.get j k) i

def childMat (a b : I) (m : Mat) : Mat :=
  materialize fun i j => mix a b (fun l => mix a b (fun h => m.get h l) i) j

def basis : Mat := materialize fun i k => if i = k then 1 else 0

inductive Tree
  | positive
  | cut (coord : I)
  | split (a b : I) (left right : Tree)
  deriving Repr

def check : Tree → Mat → Mat → Bool
  | .positive, m, _ => decide (∀ i j, 1 ≤ m.get i j)
  | .cut k, _, v => decide (∀ i, outside ≤ v.get i k)
  | .split a b t u, m, v => decide (a ≠ b) &&
      check t (childMat a b m) (childVert a b v) &&
      check u (childMat b a m) (childVert b a v)

noncomputable def weight (x f : I → ℝ) : ℝ := ∑ i, x i * f i

noncomputable def quadratic (m : Mat) (x : I → ℝ) : ℝ :=
  weight x fun i => weight x fun j => (m.get i j : ℝ)

private theorem weight_mix (a b : I) (x f : I → ℝ) :
    weight x (mix a b f) = weight (Energy.Simplex.QuarticSimplex.midpointMap a b x) f := by
  have hc (i : I) : mix a b f i = f i + (if i=b then (f a-f b)/2 else 0) := by
    by_cases hi : i = b
    · simp [mix, hi]
      ring
    · simp [mix, hi]
  simp only [weight,hc,Energy.Simplex.QuarticSimplex.midpointMap,mul_add,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

private theorem weight_commute (a b i : I) (x : I → ℝ) (f : I → I → ℝ) :
    weight x (fun j => mix a b (fun u => f u j) i) =
    mix a b (fun u => weight x (f u)) i := by
  by_cases h : i = b
  · simp only [mix,h,ite_true,weight,mul_div_assoc',mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  · simp [mix,h]

private theorem cast_mix (a b i : I) (f : I → ℚ) :
    ((mix a b f i : ℚ) : ℝ) = mix a b (fun j => (f j : ℝ)) i := by
  by_cases h : i=b <;> simp [mix,h]

private theorem child_value (a b : I) (m : Mat) (x : I → ℝ) :
    quadratic (childMat a b m) x = quadratic m (Energy.Simplex.QuarticSimplex.midpointMap a b x) := by
  simp only [quadratic,childMat,materialize_get,cast_mix,weight_mix]
  simp_rw [weight_commute]
  exact weight_mix _ _ _ _

private theorem child_coord (a b k : I) (v : Mat) (x : I → ℝ) :
    weight x (fun i => ((childVert a b v).get i k : ℝ)) =
    weight (Energy.Simplex.QuarticSimplex.midpointMap a b x) (fun i => (v.get i k : ℝ)) := by
  simp only [childVert,materialize_get,cast_mix,weight_mix]

private theorem weighted_lower (x f : I → ℝ) {c : ℝ} (h₀ : ∀ i, 0 ≤ x i)
    (h₁ : ∑ i, x i = 1) (hf : ∀ i, c ≤ f i) : c ≤ weight x f := by
  calc
    c = (∑ i, x i)*c := by rw [h₁,one_mul]
    _ = ∑ i, x i*c := Finset.sum_mul _ _ _
    _ ≤ weight x f := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (h₀ i)

def Feasible (v : Mat) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ k, weight x (fun i => (v.get i k : ℝ)) ≤ (cap : ℝ)

theorem sound (t : Tree) (m v : Mat) (ok : check t m v = true)
    (x : I → ℝ) (hx : Feasible v x) : 1 ≤ quadratic m x := by
  induction t generalizing m v x with
  | positive =>
    unfold check at ok
    have h : ∀ i j, 1 ≤ m.get i j := of_decide_eq_true ok
    apply weighted_lower x _ hx.1 hx.2.1
    intro i
    apply weighted_lower x _ hx.1 hx.2.1
    intro j
    exact_mod_cast h i j
  | cut k =>
    unfold check at ok
    have h : ∀ i, outside ≤ v.get i k := of_decide_eq_true ok
    have h' := weighted_lower x (fun i => (v.get i k : ℝ)) (c := (outside : ℝ)) hx.1 hx.2.1
      (fun i => by exact_mod_cast h i)
    have hbad : (cap : ℝ) < (outside : ℝ) := by norm_num [cap,outside]
    exact (not_lt_of_ge (h'.trans (hx.2.2 k)) hbad).elim
  | split a b l r il ir =>
    unfold check at ok
    obtain ⟨hpair,hr⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hab,hl⟩ := Bool.and_eq_true_iff.mp hpair
    have hd : a ≠ b := of_decide_eq_true hab
    have useChild (i j : I) (hij : i ≠ j) (hside : x j ≤ x i)
        (next : ∀ y, Feasible (childVert i j v) y → 1 ≤ quadratic (childMat i j m) y) :
        1 ≤ quadratic m x := by
      obtain ⟨y,hy,hs,he⟩ := Energy.Simplex.QuarticSimplex.midpointMap_cover i j hij x hx.1 hx.2.1 hside
      have hp := next y ⟨hy,hs,fun k => by rw [child_coord,he]; exact hx.2.2 k⟩
      rwa [child_value,he] at hp
    rcases le_total (x b) (x a) with h | h
    · exact useChild a b hd h (fun y hy => il _ _ hl y hy)
    · exact useChild b a hd.symm h (fun y hy => ir _ _ hr y hy)

theorem on_simplex (t : Tree) (m : Mat) (ok : check t m basis = true)
    (x : I → ℝ) (hn : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) (hc : ∀ i, x i ≤ (cap : ℝ)) :
    1 ≤ quadratic m x := by
  apply sound t m basis ok x
  refine ⟨hn,hs,fun k => ?_⟩
  simpa only [weight,basis,materialize_get,apply_ite,Rat.cast_one,Rat.cast_zero,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hc k

def readTree : Nat → Exact.Certificate.CompactData.Reader Tree
  | 0 => fun _ => none
  | fuel+1 => fun c => do
    let (tag,c) ← Exact.Certificate.CompactData.readNat c
    if tag=0 then return (.positive,c)
    if tag≠2 then none else
      let (i,c) ← Exact.Certificate.CompactData.readNat c
      let (j,c) ← Exact.Certificate.CompactData.readNat c
      if hi : i<16 then
        if hj : j<16 then
          let (left,c) ← readTree fuel c
          let (right,c) ← readTree fuel c
          return (.split ⟨i,hi⟩ ⟨j,hj⟩ left right,c)
        else none
      else none

end DiskCovering.N28.Lower.B16.K10.Core.TenCore.Subdivision
