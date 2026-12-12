module

public import DiskCovering.N29.Lower.Residual.Bridge.SignedAngleSimplex
public import DiskCovering.N29.Lower.Residual.Bridge.SignedRods

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Residual.Receiver (offset ordered_phases)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Simplex.QuarticSimplex Twelve.Receiver.BridgeLeaf.Angles
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps (prefixSum)
open scoped BigOperators Classical
noncomputable section

def channel (k : Kind) (cosine : Bool) (w : ℚ) : Chords.Chart :=
  ⟨k,if cosine then (if 0≤w then 0 else 1) else (if 0≤w then 2 else 3)⟩
def term (k : Kind) (cosine : Bool) (w : ℚ) (m : Fin 16) (b : ℕ) :=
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

private theorem scalar (k : Kind) (cosine : Bool) (w : ℚ) (m : Fin 16) (v : Anchor→Bool)
    {y : Anchor→ℝ} (hy : ∀ j,0≤y j) (ys : ∑ j,y j=1) :
    average y (fun t : Tuple k => (term k cosine w m (count (v∘t)):ℝ))≤
      (w:ℝ)*wave cosine (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.center m+∑ j,y j*(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.signR (v j))) := by
  let c := channel k cosine w
  have h := Chords.simplex_price c m v hy ys
  rw [←phase_id k cosine w]
  dsimp only [term]
  push_cast
  rw [average_smul,average_add,average_const y ys]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have eq : Chords.center c m+∑ j,y j*(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.signR (v j))=
      (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.center m+∑ j,y j*(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.H*DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.signR (v j)))+Chords.offset c := by unfold Chords.center;ring
  rw [eq] at h
  exact (add_le_add_right h (Chords.base c:ℝ)).trans_eq (add_sub_assoc _ _ _).symm

def combination (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) (b : ℕ) :=
  term k true (w p).1 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p) b+term k false (w p).2 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p) b

def coefficient (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (t : _root_.Sym Anchor (Twelve.Receiver.BridgeLeaf.Angles.degree k)) :=
  ∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,combination k w p ((t.val.map fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p j).toNat).sum)
def terminalValue (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (q : Anchor→Point) :=
  ∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,(((w p).1:ℝ)/2*sqDist (q p.1) (q p.2)+((w p).2:ℝ)*cross (q p.1) (q p.2))

theorem price (k : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) (threshold : ℚ)
    (triangle : ∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=(0,0))
    (coef : ∀ t,threshold≤coefficient k w t) {q : Anchor→Point} {g : Anchor→ℝ} (ord : OrderedAnchors q g) :
    (threshold:ℝ)≤terminalValue w q := by
  obtain ⟨base,angles⟩ := ordered_phases ord
  obtain ⟨y,hy,ys,ph⟩ := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.circle_phases ord.degree_one (fun j => ⟨ord.nonnegative j,ord.capped j⟩)
  let cost (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) (t : Tuple k) : ℝ := combination k w p (count (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p∘t))
  have each (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) : average y (cost p)≤
      ((w p).1:ℝ)/2*sqDist (q p.1) (q p.2)+((w p).2:ℝ)*cross (q p.1) (q p.2) := by
    by_cases lt : p.1<p.2
    · have a := scalar k true (w p).1 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p) hy ys
      have b := scalar k false (w p).2 (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mode p) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p) hy ys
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
  have lower (t : Tuple k) : (threshold:ℝ)≤∑ p,cost p t := by
    have h := coef (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.project k t)
    have ht (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) : (((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.project k t).val.map fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p j).toNat).sum)=count (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.mask p∘t) := by
      simp [DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.project,count,_root_.Sym.ofVector,Multiset.map_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    simp only [coefficient,ht] at h
    dsimp only [cost];exact_mod_cast h
  have integral := average_mono y hy _ _ lower
  rw [average_const y ys,average_sum] at integral
  exact integral.trans (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p))

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
