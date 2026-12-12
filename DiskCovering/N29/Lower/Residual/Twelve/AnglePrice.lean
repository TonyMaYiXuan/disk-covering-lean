module

public import DiskCovering.N29.Lower.Residual.Twelve.AngleBounds
public import DiskCovering.N29.Lower.Residual.Twelve.Bank
meta import DiskCovering.N29.Lower.Residual.Twelve.AngleBounds
meta import DiskCovering.N29.Lower.Residual.Twelve.Bank

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles
open DiskCovering.N29.Lower.Residual.Receiver (ordered_phases priceAt)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Simplex.QuarticSimplex
open scoped BigOperators Classical
noncomputable section

def count {D : ℕ} (v : Fin D→Bool) : ℕ := ∑ i,(v i).toNat
def polarQ (k : Kind) (m : Fin 16) (b : Fin (degree k)→Bool) : ℚ :=
  ∑ j : Fin (degree k+1),coefficient k m j.val/(Nat.choose (degree k) j.val:ℚ)*
    ∑ s∈(Finset.univ : Finset (Fin (degree k))).powersetCard j.val,∏ t∈s,Bridge.Receiver.BridgeLeaf.Ring.signQ (b t)

private theorem finite_polar : ∀ k m,∀ b : Fin (degree k)→Bool,
    price k m (count b)=polarQ k m b := by native_decide

private theorem price_polar (k : Kind) (m : Fin 16) {X : Type*} (v : X→Bool) (t : Fin (degree k)→X) :
    (price k m (count (v∘t)):ℝ)=polar (fun i => Bridge.Receiver.BridgeLeaf.Ring.signR (v i))
      (fun j : Fin (degree k+1) => (coefficient k m j.val:ℝ)) t := by
  have eq := congrArg (fun a : ℚ => (a:ℝ)) (finite_polar k m (v∘t))
  have sr (b : Bool) : (Bridge.Receiver.BridgeLeaf.Ring.signQ b:ℝ)=Bridge.Receiver.BridgeLeaf.Ring.signR b := by cases b <;> simp [Bridge.Receiver.BridgeLeaf.Ring.signQ,Bridge.Receiver.BridgeLeaf.Ring.signR]
  simpa [polarQ,polar,monomial,Function.comp_def,sr] using eq

private theorem truncate (k : Kind) (m : Fin 16) (x : ℝ) :
    (∑ j : Fin (degree k+1),(coefficient k m j.val:ℝ)*x^j.val)=polynomial k m x := by
  have missing : ∀ k m,∀ j : Fin 5,degree k<j.val → coefficient k m j.val=0 := by native_decide
  cases k with
  | gram =>
    change (∑ j : Fin 3,(coefficient .gram m j.val:ℝ)*x^j.val)=_
    have a : coefficient .gram m 3=0 := missing .gram m 3 (by decide)
    have b : coefficient .gram m 4=0 := missing .gram m 4 (by decide)
    simp [polynomial,Fin.sum_univ_succ,a,b]
  | cubic =>
    change (∑ j : Fin 4,(coefficient .cubic m j.val:ℝ)*x^j.val)=_
    have a : coefficient .cubic m 4=0 := missing .cubic m 4 (by decide)
    simp [polynomial,Fin.sum_univ_succ,a]
  | quartic => rfl

theorem simplex_price_offset (k : Kind) (m : Fin 16) (v : Anchor→Bool) {y : Anchor→ℝ}
    (lo : ∀ i,0≤y i) (one : ∑ i,y i=1) (off : ℚ)
    (minor : ∀ z : ℝ,|z|≤1 → polynomial k m z+(off:ℝ)≤1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m+Bridge.Receiver.BridgeLeaf.Ring.H*z)) :
    average y (fun t : Fin (degree k)→Anchor => (price k m (count (v∘t)):ℝ))+(off:ℝ)≤
      1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m+∑ i,y i*(Bridge.Receiver.BridgeLeaf.Ring.H*Bridge.Receiver.BridgeLeaf.Ring.signR (v i))) := by
  let s := fun i => Bridge.Receiver.BridgeLeaf.Ring.signR (v i)
  have small (i) : |s i|≤1 := by cases e : v i <;> norm_num [s,e,Bridge.Receiver.BridgeLeaf.Ring.signR]
  have z := phase_abs_le y s lo one 1 small
  have value : (∑ i,y i*(Bridge.Receiver.BridgeLeaf.Ring.H*Bridge.Receiver.BridgeLeaf.Ring.signR (v i)))=Bridge.Receiver.BridgeLeaf.Ring.H*∑ i,y i*s i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [s];ring
  rw [value]
  simp_rw [price_polar k m v]
  rw [polar_representation _ _ one,truncate]
  exact minor _ z

theorem simplex_price (k : Kind) (m : Fin 16) (v : Anchor→Bool) {y : Anchor→ℝ}
    (lo : ∀ i,0≤y i) (one : ∑ i,y i=1) :
    average y (fun t : Fin (degree k)→Anchor => (price k m (count (v∘t)):ℝ))≤
      1-Real.cos (Bridge.Receiver.BridgeLeaf.Ring.center m+∑ i,y i*(Bridge.Receiver.BridgeLeaf.Ring.H*Bridge.Receiver.BridgeLeaf.Ring.signR (v i))) := by
  simpa only [Rat.cast_zero,add_zero] using simplex_price_offset k m v lo one 0 (fun z hz=>by simpa only [Rat.cast_zero,add_zero] using certified k m hz)

abbrev Tuple (k : Kind) := Fin (degree k)→Anchor
def termQ (k : Kind) (w : Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (t : Tuple k) :=
  ∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,2*(w p:ℚ)*price k (Bridge.Receiver.BridgeLeaf.Ring.mode p) (count (Bridge.Receiver.BridgeLeaf.Ring.mask p∘t))

/-- A signed family may add a quadratic Gram correction in its own
two-entry index space. Its averaged form is tested at the same physical
simplex coordinate before being canceled. -/
theorem total (k : Kind) (w : Bridge.Receiver.BridgeLeaf.Ring.Pair→ℤ) (bound : ℚ) (corr : Tuple k→ℚ)
    (non : ∀ p,0≤w p) (upper : ∀ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=0)
    (coeff : ∀ t,bound+1+corr t≤termQ k w t)
    (positive : ∀ y : Anchor→ℝ,(∀ i,0≤y i) → (∑ i,y i)=1 → 0≤average y (fun t => (corr t:ℝ)))
    {g : Anchor→ℝ} (q : Anchor→Point) (ord : OrderedAnchors q g) :
    (bound:ℝ)<∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(w p:ℝ)*sqDist (q p.1) (q p.2) := by
  obtain ⟨base,h⟩ := ordered_phases ord
  obtain ⟨y,hy,ys,dist⟩ := Bridge.Receiver.BridgeLeaf.Ring.circle_coordinates ord.degree_one
    (fun i => ⟨ord.nonnegative i,ord.capped i⟩) q h
  let priceAt (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (t : Tuple k) : ℝ := 2*(w p:ℝ)*(price k (Bridge.Receiver.BridgeLeaf.Ring.mode p) (count (Bridge.Receiver.BridgeLeaf.Ring.mask p∘t)):ℝ)
  have each (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) : average y (priceAt p)≤(w p:ℝ)*sqDist (q p.1) (q p.2) := by
    dsimp only [priceAt];rw [average_smul]
    by_cases lt : p.1<p.2
    · rw [dist p lt]
      have wp : (0:ℝ)≤w p := by exact_mod_cast non p
      have lower := mul_le_mul_of_nonneg_left (simplex_price k (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p) hy ys)
        (show (0:ℝ)≤2*(w p:ℝ) by linarith only [wp])
      linarith only [lower]
    · simp [upper p lt]
  have lower (t : Tuple k) : ((bound:ℝ)+1)+(corr t:ℝ)≤∑ p,priceAt p t := by
    have h := (Rat.cast_le (K:=ℝ)).2 (coeff t)
    simpa only [priceAt,termQ,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,Rat.cast_intCast,Rat.cast_one,Rat.cast_ofNat] using h
  have integral := average_mono y hy _ _ lower
  rw [average_add,average_const y ys,average_sum] at integral
  linarith only [integral,positive y hy ys,Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p)]

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles
