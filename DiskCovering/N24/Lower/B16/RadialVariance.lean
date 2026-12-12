module

public import DiskCovering.N24.Lower.B16.RadialTensor
meta import DiskCovering.N24.Lower.B16.RadialTensor

@[expose] public section

namespace DiskCovering.N24.Lower.B16.RadialVariance
open DiskCovering.N24.Lower.Exact.SparseTrivariate

abbrev Poly := List Term
private def H : Poly := [⟨1,1,0,0⟩]
private def S : Poly := [⟨1,0,1,0⟩]
private def T : Poly := [⟨1,0,0,1⟩]
private def U := add (constant 1) (mul H S)
private def V := add (constant 1) (mul (mul H S) T)
private def Q := pow (add (constant 1) H) 2
private def uv := mul U V
private def mid := sub (mul (constant 4) uv) (mul (constant 9) (pow (sub U V) 2))
private def side (X : Poly) := mul (sub (pow X 2) (constant 1)) (sub (pow Q 2) (pow X 2))
private def coefA := add (mul (add Q (pow U 2)) (add Q (pow V 2))) (mul (pow (add Q (constant 1)) 2) uv)
private def N := sub (mul (mul (constant 2) coefA) mid) (mul uv (pow (add (mul (constant 4) Q) mid) 2))
private def B := sub (pow N 2) (mul (mul (constant 4) (pow mid 2)) (mul (side U) (side V)))

private def dropFactor (a b : ℕ) (p : Poly) : Poly :=
  p.map (fun x=>⟨x.coeff,x.i-a,x.j-b,x.k⟩)

private def divideLast (p : Poly) : Poly :=
  p.foldr (fun x ts=>add ((List.range x.k).map (fun k=>⟨-x.coeff,x.i,x.j,k⟩)) ts) []

private def N₀ := dropFactor 2 1 N
private def P := divideLast (divideLast (dropFactor 4 2 B))

private theorem factor_sign : equalCheck N (mul (mul (pow H 2) S) N₀)=true := by native_decide
private theorem factor_square : equalCheck B
    (mul (mul (mul (pow H 4) (pow S 2)) (pow (sub (constant 1) T) 2)) P)=true := by native_decide

private theorem sign_tensor : DiskCovering.N24.Lower.B16.RadialTensor.check N₀ 6 5 5=true := by native_decide
private theorem square_tensor : DiskCovering.N24.Lower.B16.RadialTensor.check P 10 10 80=true := by native_decide

section Formulas
variable {K : Type*} [CommRing K]

def middle (u v : K) := 4*u*v-9*(u-v)^2
def radicand (q u : K) := (u^2-1)*(q^2-u^2)
def A (q u v : K) := (q+u^2)*(q+v^2)+(q+1)^2*u*v
def signPoly (q u v : K) := 2*A q u v*middle u v-u*v*(4*q+middle u v)^2
def squarePoly (q u v : K) :=
  (signPoly q u v)^2-4*(middle u v)^2*radicand q u*radicand q v
end Formulas

private theorem sign_value (h s t : ℝ) :
    eval N h s t=signPoly ((1+h)^2) (1+h*s) (1+h*s*t) := by
  simp [N,coefA,mid,U,V,Q,H,S,T,uv,signPoly,A,middle,eval_add,eval_sub,eval_mul,eval_pow,
    eval_constant,eval,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]; ring

private theorem square_value (h s t : ℝ) :
    eval B h s t=squarePoly ((1+h)^2) (1+h*s) (1+h*s*t) := by
  rw [B,eval_sub,eval_pow,sign_value]
  simp [squarePoly,mid,U,V,Q,H,S,T,side,uv,middle,radicand,eval_add,eval_sub,eval_mul,eval_pow,
    eval_constant,eval,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]; ring

/-- Entire tensor, including boundary points h=0, s=0 and t=1. The checked
factorization removes their forced zero factors before testing positivity. -/
theorem whole_box {h s t : ℝ} (hh : h∈Set.Icc (0:ℝ) (2/7))
    (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) :
    0≤signPoly ((1+h)^2) (1+h*s) (1+h*s*t) ∧
    0≤squarePoly ((1+h)^2) (1+h*s) (1+h*s*t) := by
  have Hbox : (7/2)*h∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have pos₁:=DiskCovering.N24.Lower.B16.RadialTensor.sound _ _ _ _ sign_tensor Hbox hs ht
  have pos₂:=DiskCovering.N24.Lower.B16.RadialTensor.sound _ _ _ _ square_tensor Hbox hs ht
  rw [show (2/7:ℝ)*(7/2*h)=h by ring] at pos₁ pos₂
  have E₁:=equalCheck_sound factor_sign h s t
  have E₂:=equalCheck_sound factor_square h s t
  simp only [eval_mul,eval_pow,eval_sub,eval_constant] at E₁ E₂
  have eh : eval H h s t=h := by simp [H,eval,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]
  have es : eval S h s t=s := by simp [S,eval,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]
  have et : eval T h s t=t := by simp [T,eval,DiskCovering.N24.Lower.Exact.SparseTrivariate.Term.eval]
  rw [eh,es,sign_value] at E₁
  rw [eh,es,et,square_value] at E₂
  constructor
  · rw [E₁];exact mul_nonneg (mul_nonneg (sq_nonneg _) hs.1) pos₁
  · rw [E₂];exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hh.1 _) (sq_nonneg _)) (sq_nonneg _)) pos₂

/-- Reparametrize two ordered actual lengths. Equal lengths and the lower radial
endpoint can both be handled without dividing by a zero parameter. -/
theorem ordered {h u v : ℝ} (hh : 0<h) (hu : h≤2/7) (low : 1≤v) (order : v≤u) (high : u≤1+h) :
    0≤signPoly ((1+h)^2) u v ∧ 0≤squarePoly ((1+h)^2) u v := by
  by_cases eq : u=1
  · have ev : v=1 := le_antisymm (order.trans_eq eq) low
    rw [eq,ev]
    simpa using whole_box (h:=h) (s:=0) (t:=0) ⟨hh.le,hu⟩ (by norm_num) (by norm_num)
  · have uh : 0<u-1 := by have := low.trans order;exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm eq))
    let s:=(u-1)/h
    let t:=(v-1)/(u-1)
    have sb : s∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg uh.le hh.le,
      (div_le_one hh).mpr (by linarith only [high])⟩
    have tb : t∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr low) uh.le,
      (div_le_one uh).mpr (by linarith only [order])⟩
    have a : 1+h*s=u := by dsimp [s]; field_simp [hh.ne'];ring
    have b : 1+h*s*t=v := by dsimp [s,t];field_simp [hh.ne',uh.ne'];ring
    simpa only [a,b] using whole_box (h:=h) ⟨hh.le,hu⟩ sb tb

end DiskCovering.N24.Lower.B16.RadialVariance
