module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.Polar
open scoped BigOperators
open Set
noncomputable section
variable {m d : ℕ}

def probability (x : Fin m→ℝ) (s : Fin d→Fin m) := ∏ i,x (s i)
def average (x : Fin m→ℝ) (f : (Fin d→Fin m)→ℝ) := ∑ s,probability x s*f s

theorem expectation_mul (x : Fin m→ℝ) (f : Fin d→Fin m→ℝ) :
    average x (fun s=>∏ i,f i (s i))=∏ i,∑ j,x j*f i j := by
  rw [Fintype.prod_sum]
  simp only [average,probability,Finset.prod_mul_distrib]

theorem constant (x : Fin m→ℝ) (sum : ∑ i,x i=1) (k : ℝ) :
    average (d:=d) x (fun _=>k)=k := by
  have h:=expectation_mul x (fun (_ : Fin d) (_ : Fin m)=>(1:ℝ))
  simp only [Finset.prod_const_one,mul_one,sum] at h
  simp only [average,←Finset.sum_mul,show (∑ s : Fin d→Fin m,probability x s)=1 from by simpa [average] using h,one_mul]

theorem mono (x : Fin m→ℝ) (positive : ∀ i,0≤x i) {f g : (Fin d→Fin m)→ℝ}
    (le : ∀ s,f s≤g s) : average x f≤average x g :=
  Finset.sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (le s) (Finset.prod_nonneg (fun i _=>positive (s i))))

theorem sum_average {ι : Type*} (x : Fin m→ℝ) (T : Finset ι) (f : ι→(Fin d→Fin m)→ℝ) :
    average x (fun s=>∑ i∈T,f i s)=∑ i∈T,average x (f i) := by
  simp only [average,Finset.mul_sum]
  exact Finset.sum_comm

theorem scale (x : Fin m→ℝ) (a : ℝ) (f : (Fin d→Fin m)→ℝ) :
    average x (fun s=>a*f s)=a*average x f := by
  unfold average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _=>by ring)

def monomial (S : Finset (Fin d)) (v : Fin m→ℝ) (s : Fin d→Fin m) :=
  ∏ i,if i∈S then v (s i) else 1

theorem monomial_mean (x v : Fin m→ℝ) (sum : ∑ i,x i=1) (S : Finset (Fin d)) :
    average x (monomial S v)=(∑ j,x j*v j)^S.card := by
  let f (i : Fin d) (j : Fin m):=if i∈S then v j else 1
  have atIndex (i : Fin d) : (∑ j,x j*f i j)=if i∈S then ∑ j,x j*v j else 1 := by
    by_cases hi:i∈S <;> simp [f,hi,sum]
  change average x (fun s=>∏ i,f i (s i))=_
  rw [expectation_mul];simp_rw [atIndex]
  simp

def elementary (k : ℕ) (v : Fin m→ℝ) (s : Fin d→Fin m) :=
  ∑ S∈(Finset.univ : Finset (Fin d)).powersetCard k,monomial S v s

theorem elementary_mean (x v : Fin m→ℝ) (sum : ∑ i,x i=1) (k : ℕ) :
    average (d:=d) x (elementary k v)=((d.choose k:ℕ):ℝ)*(∑ j,x j*v j)^k := by
  unfold elementary
  rw [sum_average]
  have equal {S : Finset (Fin d)} (h : S∈Finset.univ.powersetCard k) :
      average x (monomial S v)=(∑ j,x j*v j)^k := by rw [monomial_mean x v sum,(Finset.mem_powersetCard.mp h).2]
  rw [Finset.sum_congr rfl (fun S h=>equal h),Finset.sum_const,Finset.card_powersetCard]
  simp

def coefficient (center : ℝ) (k : ℕ) :=
  iteratedDeriv k Real.cos center / (Nat.factorial k:ℝ)

def polynomial (d : ℕ) (center z : ℝ) :=
  ∑ k∈Finset.range (d+1),coefficient center k*z^k

def polarized (center : ℝ) (v : Fin m→ℝ) (s : Fin d→Fin m) :=
  ∑ k∈Finset.range (d+1),coefficient center k/(d.choose k:ℝ)*elementary k v s

theorem polar_identity (x v : Fin m→ℝ) (sum : ∑ i,x i=1) (center : ℝ) :
    average (d:=d) x (polarized center v)=polynomial d center (∑ j,x j*v j) := by
  unfold polarized polynomial
  rw [sum_average]
  apply Finset.sum_congr rfl;intro k hk
  have pos : 0<(d.choose k:ℝ):=by exact_mod_cast Nat.choose_pos (by have :=Finset.mem_range.mp hk;omega)
  rw [scale,elementary_mean x v sum]
  field_simp [pos.ne']

theorem taylor_upper (d : ℕ) (center z : ℝ) :
    Real.cos (center+z) ≤ polynomial d center z+|z|^(d+1)/((d+1).factorial:ℝ) := by
  by_cases zero:z=0
  · subst z
    have identity : polynomial d center 0=Real.cos center := by
      unfold polynomial
      rw [Finset.sum_eq_single 0]
      · simp [coefficient]
      · intro k hk ne;simp [zero_pow ne]
      · simp
    simp [identity]
  have ne : center≠center+z:=by intro h;apply zero;linarith
  obtain ⟨ξ,_,h⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (f:=Real.cos) (n:=d) ne Real.contDiff_cos.contDiffOn
  have calcPoly : taylorWithinEval Real.cos d (uIcc center (center+z)) center (center+z)=polynomial d center z := by
    rw [taylor_within_apply,polynomial]
    apply Finset.sum_congr rfl;intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ne) Real.contDiff_cos.contDiffAt left_mem_uIcc]
    simp [coefficient,smul_eq_mul]; ring
  rw [calcPoly,add_sub_cancel_left] at h
  have hn:=Real.abs_iteratedDeriv_cos_le_one (d+1) ξ
  have H:=congrArg abs h
  simp only [abs_div,abs_mul,abs_pow,Nat.abs_cast] at H
  have bd:=mul_le_mul_of_nonneg_right hn (pow_nonneg (abs_nonneg z) (d+1))
  have bound : |Real.cos (center+z)-polynomial d center z|≤|z|^(d+1)/((d+1).factorial:ℝ) := by
    rw [H]; apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [mul_comm] using bd
  linarith only [(abs_le.mp bound).2]

theorem mean_upper (x v : Fin m→ℝ) (positive : ∀ i,0≤x i) (sum : ∑ i,x i=1)
    (center radius : ℝ) (_hRad : 0≤radius) (bound : ∀ i,|v i|≤radius) :
    Real.cos (center+∑ j,x j*v j) ≤
      average (d:=d) x (polarized center v)+radius^(d+1)/((d+1).factorial:ℝ) := by
  rw [polar_identity x v sum]
  apply (taylor_upper d center _).trans
  apply add_le_add_right;apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    |∑ j,x j*v j| ≤ ∑ j,|x j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j,x j*|v j| := Finset.sum_congr rfl (fun j _=>by rw [abs_mul,abs_of_nonneg (positive j)])
    _ ≤ ∑ j,x j*radius := Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (bound j) (positive j))
    _ = radius := by rw [←Finset.sum_mul,sum,one_mul]

end
end DiskCovering.N24.Lower.B15.Stride.Polar
