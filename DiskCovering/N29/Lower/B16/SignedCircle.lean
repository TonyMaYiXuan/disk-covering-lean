module

public import DiskCovering.N29.Lower.B16.SignedAngleSimplex


@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSigned
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Simplex.QuarticSimplex Residual.Twelve.Receiver.BridgeLeaf.Angles
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps (prefixSum)
open scoped BigOperators Classical
noncomputable section

def project (k : Kind) (t : Fin (degree k)→Fin 16) : _root_.Sym (Fin 16) (degree k) := _root_.Sym.ofVector ⟨List.ofFn t,by simp⟩

def channel (k : Kind) (cosine : Bool) (w : ℚ) : Chords.Chart :=
  ⟨k,if cosine then (if 0≤w then 0 else 1) else (if 0≤w then 2 else 3)⟩
def term (k : Kind) (cosine : Bool) (w : ℚ) (m : Fin 15) (b : ℕ) :=
  let c := channel k cosine w
  |w| *(Chords.base c+Chords.price c m b)
def wave (cosine : Bool) (x : ℝ) := if cosine then 1-Real.cos x else Real.sin x

private theorem phase_id (k : Kind) (cosine : Bool) (w : ℚ) (x : ℝ) :
    let c := channel k cosine w
    (|w|:ℝ)*((Chords.base c:ℝ)+1-Real.cos (x+Chords.offset c))=(w:ℝ)*wave cosine x := by
  by_cases sign : 0≤w
  · have h : (0:ℝ)≤w := by exact_mod_cast sign
    cases cosine <;> simp [channel,sign,Chords.base,Chords.offset,wave,Real.cos_add,neg_div,abs_of_nonneg h]
  · have h : (w:ℝ)<0 := by exact_mod_cast lt_of_not_ge sign
    cases cosine <;> simp [channel,sign,Chords.base,Chords.offset,wave,Real.cos_add,neg_div,abs_of_neg h]; ring

private theorem scalar (k : Kind) (cosine : Bool) (w : ℚ) (m : Fin 15) (v : (Fin 16)→Bool)
    {y : (Fin 16)→ℝ} (hy : ∀ j,0≤y j) (ys : ∑ j,y j=1) :
    average y (fun t : (Fin (degree k)→Fin 16) => (term k cosine w m (count (v∘t)):ℝ))≤
      (w:ℝ)*wave cosine (K9.Classification.SixteenNinePlain.center m+∑ j,y j*(K9.Classification.SixteenNinePlain.H*K9.Classification.SixteenNinePlain.signR (v j))) := by
  let c := channel k cosine w
  have h := Chords.simplex_price c m v hy ys
  rw [←phase_id k cosine w]
  dsimp only [term]
  push_cast
  rw [average_smul,average_add,average_const y ys]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have eq : Chords.center c m+∑ j,y j*(K9.Classification.SixteenNinePlain.H*K9.Classification.SixteenNinePlain.signR (v j))=
      (K9.Classification.SixteenNinePlain.center m+∑ j,y j*(K9.Classification.SixteenNinePlain.H*K9.Classification.SixteenNinePlain.signR (v j)))+Chords.offset c := by unfold Chords.center;ring
  rw [eq] at h
  exact (add_le_add_right h (Chords.base c:ℝ)).trans_eq (add_sub_assoc _ _ _).symm

def combination (k : Kind) (w : K9.Classification.SixteenNinePlain.Pair→ℚ×ℚ) (p : K9.Classification.SixteenNinePlain.Pair) (b : ℕ) :=
  term k true (w p).1 (K9.Classification.SixteenNinePlain.mode p) b+term k false (w p).2 (K9.Classification.SixteenNinePlain.mode p) b

def coefficient (k : Kind) (w : K9.Classification.SixteenNinePlain.Pair→ℚ×ℚ) (t : _root_.Sym (Fin 16) (degree k)) :=
  ∑ p : K9.Classification.SixteenNinePlain.Pair,combination k w p ((t.val.map fun j => (K9.Classification.SixteenNinePlain.mask p j).toNat).sum)
def terminalValue (w : K9.Classification.SixteenNinePlain.Pair→ℚ×ℚ) (q : (Fin 16)→Point) :=
  ∑ p : K9.Classification.SixteenNinePlain.Pair,(((w p).1:ℝ)/2*sqDist (q p.1) (q p.2)+((w p).2:ℝ)*cross (q p.1) (q p.2))

theorem price (k : Kind) (w : K9.Classification.SixteenNinePlain.Pair→ℚ×ℚ) (threshold : ℚ)
    (triangle : ∀ p : K9.Classification.SixteenNinePlain.Pair,¬p.1<p.2 → w p=(0,0))
    (coef : ∀ t,threshold≤coefficient k w t) {q : (Fin 16)→Point} {g : (Fin 16)→ℝ} (ord : K9.Classification.SixteenNinePlain.Ordered q g) :
    (threshold:ℝ)≤terminalValue w q := by
  obtain ⟨base,angles⟩ := K9.Classification.SixteenNinePlain.ordered_phases ord
  obtain ⟨y,hy,ys,ph⟩ := K9.Classification.SixteenNinePlain.circle_phases ord.degree_one (fun j => ⟨ord.nonnegative j,ord.capped j⟩)
  let cost (p : K9.Classification.SixteenNinePlain.Pair) (t : (Fin (degree k)→Fin 16)) : ℝ := combination k w p (count (K9.Classification.SixteenNinePlain.mask p∘t))
  have each (p : K9.Classification.SixteenNinePlain.Pair) : average y (cost p)≤
      ((w p).1:ℝ)/2*sqDist (q p.1) (q p.2)+((w p).2:ℝ)*cross (q p.1) (q p.2) := by
    by_cases lt : p.1<p.2
    · have a := scalar k true (w p).1 (K9.Classification.SixteenNinePlain.mode p) (K9.Classification.SixteenNinePlain.mask p) hy ys
      have b := scalar k false (w p).2 (K9.Classification.SixteenNinePlain.mode p) (K9.Classification.SixteenNinePlain.mask p) hy ys
      rw [ph p lt] at a b
      let i := base+prefixSum g p.1.val
      let j := base+prefixSum g p.2.val
      have sub : prefixSum g p.2.val-prefixSum g p.1.val=j-i := by dsimp [i,j];ring
      have c : 2*wave true (j-i)=sqDist (q p.1) (q p.2) := by
        rw [angles,angles]
        change 2*(1-Real.cos (j-i))=(Real.cos i-Real.cos j)^2+(Real.sin i-Real.sin j)^2
        rw [Real.cos_sub];nlinarith only [Real.sin_sq_add_cos_sq i,Real.sin_sq_add_cos_sq j]
      have s : wave false (j-i)=cross (q p.1) (q p.2) := by
        rw [angles,angles];change Real.sin (j-i)=Real.cos i*Real.sin j-Real.sin i*Real.cos j
        rw [Real.sin_sub];ring
      rw [sub] at a b
      dsimp only [cost,combination];push_cast;rw [average_add,←c,←s]
      linarith only [a,b]
    · simp [cost,combination,term,triangle p lt,DiskCovering.Energy.Simplex.QuarticSimplex.average_const y ys]
  have lower (t : (Fin (degree k)→Fin 16)) : (threshold:ℝ)≤∑ p,cost p t := by
    have h := coef (project k t)
    have ht (p : K9.Classification.SixteenNinePlain.Pair) : (((project k t).val.map fun j => (K9.Classification.SixteenNinePlain.mask p j).toNat).sum)=count (K9.Classification.SixteenNinePlain.mask p∘t) := by
      simp [project,count,_root_.Sym.ofVector,Multiset.map_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    simp only [coefficient,ht] at h
    dsimp only [cost];exact_mod_cast h
  have integral := average_mono y hy _ _ lower
  rw [average_const y ys,average_sum] at integral
  exact integral.trans (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p))

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSigned
