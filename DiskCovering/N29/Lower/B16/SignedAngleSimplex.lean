module

public import DiskCovering.N29.Lower.B16.SignedAngleBounds
public import DiskCovering.N29.Lower.Residual.Twelve.AnglePrice
meta import DiskCovering.N29.Lower.B16.SignedAngleBounds
meta import DiskCovering.N29.Lower.Residual.Twelve.AnglePrice

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSigned.Chords
open DiskCovering.N29.Lower.Classification Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Simplex.QuarticSimplex
open Residual.Twelve.Receiver.BridgeLeaf.Angles (Kind degree count)
open scoped BigOperators Classical
noncomputable section

def polarQ (k : Chart) (m : Fin 15) (b : Fin (degree k.k)→Bool) : ℚ :=
  ∑ j : Fin (degree k.k+1),coefficient k m j.val/(Nat.choose (degree k.k) j.val:ℚ)*
    ∑ s∈(Finset.univ : Finset (Fin (degree k.k))).powersetCard j.val,∏ t∈s,K9.Classification.SixteenNinePlain.signQ (b t)

private theorem finite_polar : ∀ k m,∀ b : Fin (degree k.k)→Bool,
    price k m (count b)=polarQ k m b := by native_decide

private theorem price_polar (k : Chart) (m : Fin 15) {X : Type*} (v : X→Bool) (t : Fin (degree k.k)→X) :
    (price k m (count (v∘t)):ℝ)=polar (fun i => K9.Classification.SixteenNinePlain.signR (v i))
      (fun j : Fin (degree k.k+1) => (coefficient k m j.val:ℝ)) t := by
  have eq := congrArg (fun a : ℚ => (a:ℝ)) (finite_polar k m (v∘t))
  have sr (b : Bool) : (K9.Classification.SixteenNinePlain.signQ b:ℝ)=K9.Classification.SixteenNinePlain.signR b := by cases b <;> simp [K9.Classification.SixteenNinePlain.signQ,K9.Classification.SixteenNinePlain.signR]
  simpa [polarQ,polar,monomial,Function.comp_def,sr] using eq

private theorem truncate (k : Chart) (m : Fin 15) (x : ℝ) :
    (∑ j : Fin (degree k.k+1),(coefficient k m j.val:ℝ)*x^j.val)=polynomial k m x := by
  have missing : ∀ k m,∀ j : Fin 5,degree k.k<j.val → coefficient k m j.val=0 := by native_decide
  rcases k with ⟨i,c⟩
  cases i with
  | gram =>
    change (∑ j : Fin 3,(coefficient ⟨.gram,c⟩ m j.val:ℝ)*x^j.val)=_
    have a : coefficient ⟨.gram,c⟩ m 3=0 := missing ⟨.gram,c⟩ m 3 (by change 2<3; decide)
    have b : coefficient ⟨.gram,c⟩ m 4=0 := missing ⟨.gram,c⟩ m 4 (by change 2<4; decide)
    simp [polynomial,Fin.sum_univ_succ,a,b]
  | cubic =>
    change (∑ j : Fin 4,(coefficient ⟨.cubic,c⟩ m j.val:ℝ)*x^j.val)=_
    have a : coefficient ⟨.cubic,c⟩ m 4=0 := missing ⟨.cubic,c⟩ m 4 (by change 3<4; decide)
    simp [polynomial,Fin.sum_univ_succ,a]
  | quartic => rfl

theorem simplex_price (k : Chart) (m : Fin 15) (v : (Fin 16)→Bool) {y : (Fin 16)→ℝ}
    (lo : ∀ i,0≤y i) (one : ∑ i,y i=1) :
    average y (fun t : Fin (degree k.k)→Fin 16 => (price k m (count (v∘t)):ℝ))≤
      1-Real.cos (center k m+∑ i,y i*(K9.Classification.SixteenNinePlain.H*K9.Classification.SixteenNinePlain.signR (v i))) := by
  let s := fun i => K9.Classification.SixteenNinePlain.signR (v i)
  have small (i) : |s i|≤1 := by cases e : v i <;> norm_num [s,e,K9.Classification.SixteenNinePlain.signR]
  have z := phase_abs_le y s lo one 1 small
  have value : (∑ i,y i*(K9.Classification.SixteenNinePlain.H*K9.Classification.SixteenNinePlain.signR (v i)))=K9.Classification.SixteenNinePlain.H*∑ i,y i*s i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [s];ring
  rw [value]
  simp_rw [price_polar k m v]
  rw [polar_representation _ _ one,truncate]
  exact certified k m z

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSigned.Chords
