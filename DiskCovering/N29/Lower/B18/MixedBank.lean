module

public import DiskCovering.N29.Lower.B18.MixedBankData
public import DiskCovering.N29.Lower.B18.MixedAngles
public import DiskCovering.N29.Lower.B18.EarBankGeometry
public import DiskCovering.N29.Lower.B18.PortCost
meta import DiskCovering.N29.Lower.B18.MixedBankData
meta import DiskCovering.N29.Lower.B18.MixedAngles
meta import DiskCovering.N29.Lower.B18.EarBankGeometry
meta import DiskCovering.N29.Lower.B18.PortCost
meta import DiskCovering.N29.Lower.B18.PortQuartic
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.Energy.Analytic.QuarticIntegerPolar

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph Exact.Interval
open scoped BigOperators

def maskOf (v : ℕ) := Finset.univ.filter fun j : Fin 9 => v.testBit j.val
def repeatMask (t : Fin 648) := maskOf (layouts.get t).repeats
def ear (t : Fin 648) := maskOf (layouts.get t).ears
def fan (t : Fin 648) := (layouts.get t).fan

theorem slots : ∀ t : Fin 648,(∀ j∈repeatMask t,slot j 1∉repeatMask t) ∧ (Size (repeatMask t)=7 ∨ Size (repeatMask t)=8) := by native_decide
section
open scoped Classical

def support (t : Fin 648) : Mask := ⟨repeatMask t,(slots t).1⟩
abbrev m (t : Fin 648) := Size (repeatMask t)
instance portNumber (t : Fin 648) : NeZero (m t) := ⟨by have : m t=7 ∨ m t=8 := (slots t).2; omega⟩
abbrev Rod (t : Fin 648) := Fin (rods (support t))
abbrev Port (t : Fin 648) := Fin (m t)
def faces (t : Fin 648) := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels (ear t) 0 (fan t).val
def originalEdges (t : Fin 648) := edges (support t) (faces t)
def terminalPair (t : Fin 648) (p : Fin 36) : Node×Node :=
  let first : Port t := sourceIndex (portData.get p).1
  let second : Port t := sourceIndex (portData.get p).2
  (term (support t) first,term (support t) second)

def source (t : Fin 648) := prices.get (layouts.get t).template
def weight (t : Fin 648) (e : Rod t) : ℚ :=
  ((source t).weights.getD ((layouts.get t).rodIndex.getD e.val 0) 0 : ℚ)/(source t).weights.sum
def κ (t : Fin 648) (i : Port t) : ℚ :=
  ((source t).angles.getD ((layouts.get t).gapIndex.getD i.val 0) 0:ℚ)/100000000
def lam (t : Fin 648) : ℚ := ((source t).lam:ℚ)/100000000
def double (t : Fin 648) (i : Port t) := mode (repeatMask t) i
def upper (t : Fin 648) (i : Port t) : ℚ :=
  let cs := if double t i then (source t).doubleCaps else (source t).singleCaps
  (cs.getD ((layouts.get t).ownerIndex.getD i.val 0) 0:ℚ)/100000000+eps
abbrev fixed (t : Fin 648) := 51+2*(repeatMask t).card
def fixedBill (t : Fin 648) := ∑ j : Fin (fixed t),weight t (Fin.castAdd (m t) j)
def last (t : Fin 648) (i : Port t) := weight t (Fin.natAdd (fixed t) i)
def price (t : Fin 648) := fixedBill t+(∑ i,upper t i)-lam t*(3141592/1000000-((18-m t:ℕ):ℚ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)
def charge (t : Fin 648) (i : Port t) := κ t i+κ t ((finRotate (m t)).symm i)
def localMax (t : Fin 648) (i : Port t) := maxHalf (double t i)+maxHalf (double t (finRotate (m t) i))
def padRat {M : ℕ} (f : Fin M→ℚ) (i : Fin 9) : ℚ := if h : i.val<M then f ⟨i.val,h⟩ else 0
def C (t : Fin 648) := padRat (localMax t)
def K (t : Fin 648) := padRat (κ t)
def H (t : Fin 648) := ((∑ i,C t i)-6283185/1000000)/2
def maxChord (t : Fin 648) (p : Fin 36) := ∑ i∈mask p,C t i

def initial (t : Fin 648) : Blend.Bank.Elimination :=
  let net := graph (originalEdges t) (weight t)
  ⟨Vector.ofFn (fun i => Vector.ofFn (fun j => Energy.Graph.BoundaryGramResponse.laplacian net i j)),⟨#[]⟩⟩
def pivot (E : Blend.Bank.Elimination) (i : Node) : Blend.Bank.Elimination :=
  let q := (E.square.get i).get i
  let col := Vector.ofFn (fun j : Node => (E.square.get j).get i/q)
  ⟨Vector.ofFn (fun j => Vector.ofFn (fun k => (E.square.get j).get k-q*col.get j*col.get k)),
    ⟨E.gram.factors.push ⟨q,col.toArray⟩⟩⟩
def elimination (t : Fin 648) := ((List.finRange 40).take (31+(repeatMask t).card)).foldl pivot (initial t)
def cond (t : Fin 648) (E : Blend.Bank.Elimination) (p : Fin 36) :=
  if (portData.get p).2.val<m t then -((E.square.get (terminalPair t p).1).get (terminalPair t p).2) else 0
def gram (t : Fin 648) (E : Blend.Bank.Elimination) := Energy.Graph.BoundaryGramResponse.check
    (graph (originalEdges t) (weight t)) (graph (terminalPair t) (cond t E)) E.gram

@[no_expose] def initialFast (t : Fin 648) : Blend.Bank.Elimination :=
  ⟨DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.laplacianVec (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.buildGraphVec (originalEdges t) (weight t)), ⟨#[]⟩⟩

@[csimp] theorem initial_eq_fast : initial = initialFast := by
  funext t
  unfold initial initialFast
  dsimp only
  have hsq : Vector.ofFn (fun i => Vector.ofFn (fun j =>
      Energy.Graph.BoundaryGramResponse.laplacian (graph (originalEdges t) (weight t)) i j)) =
      DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.laplacianVec (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.buildGraphVec (originalEdges t) (weight t)) := by
    apply Vector.ext; intro i hi
    apply Vector.ext; intro j hj
    have hve : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (a : ℕ) (ha : a < n),
        (Vector.ofFn f)[a] = f ⟨a, ha⟩ := by
      intro n α f a ha; simp
    have hget : ∀ (v : Vector (Vector ℚ 40) 40) (a b : Fin 40),
        (v[a.val])[b.val] = (v.get a).get b := fun _ _ _ => rfl
    rw [hve _ i hi, hve _ j hj, hget _ ⟨i, hi⟩ ⟨j, hj⟩]
    exact (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.laplacianVec_eq (originalEdges t) (weight t) ⟨i, hi⟩ ⟨j, hj⟩).symm
  exact congrArg (fun sq => ({ square := sq, gram := ⟨#[]⟩ } : Blend.Bank.Elimination)) hsq

@[no_expose] def gramFast (t : Fin 648) (E : Blend.Bank.Elimination) : Bool :=
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.gramCheckFast (originalEdges t) (weight t) (terminalPair t) (cond t E) E.gram

@[csimp] theorem gram_eq_fast : gram = gramFast := by
  funext t E
  unfold gram gramFast
  exact (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.gramCheckFast_eq (originalEdges t) (weight t) (terminalPair t) (cond t E) E.gram).symm

@[no_expose] def eliminationFast (t : Fin 648) : Blend.Bank.Elimination :=
  ((List.finRange 40).take (31 + (repeatMask t).card)).foldl pivot (initialFast t)

@[csimp] theorem elimination_eq_fast : elimination = eliminationFast := by
  funext t
  unfold elimination eliminationFast
  rw [initial_eq_fast]

def blank (t : Fin 648) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  ⟨H t,maxChord t,(fun p => 2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*cond t E p),fun _ => Vector.replicate 5 0,fun _ => Vector.replicate 5 0,-10000000000000⟩
def filled (t : Fin 648) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  let base := blank t E
  let sc := Vector.ofFn (fun p => Vector.ofFn (fun k => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample base p k))
  let en := Vector.ofFn (fun p => Vector.ofFn (fun k => ⌊base.amp p*((sc.get p).get k:ℚ)⌋))
  {base with scalarTicks:=sc.get,energyTicks:=en.get}
def correction (t : Fin 648) (word : Fin 4→Fin 9) :=
  (∑ i,K t i*C t i)-(2*H t+eps)/4*(∑ j,K t (word j))-price t
def angular (t : Fin 648) (A : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) := decide
  (6283186/1000000 < ∑ i,C t i ∧ DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks A ∧
  ∀ w : Fin 4→Fin 9,(∀ j,(w j).val<m t) → (1:ℤ)≤(∑ p,DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p w)+⌊correction t w*10000000⌋)

@[no_expose] def filledFast (t : Fin 648) (E : Blend.Bank.Elimination) : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank :=
  let base := blank t E
  let radPow : Vector ℚ 5 := Vector.ofFn fun k : Fin 5 => base.radius ^ k.val / (Nat.choose 4 k.val : ℚ)
  let rows : Vector (Vector ℤ 5 × Vector ℤ 5) 36 := Vector.ofFn fun p : Fin 36 =>
    let cb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox base p
    let sb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox base p
    let err := Energy.Analytic.QuarticCosineInterval.errorUpper cb sb base.radius
    let pboxes : Vector Bounds 5 := Vector.ofFn fun k : Fin 5 =>
      Energy.Analytic.QuarticCosineInterval.polynomialBox cb sb base.radius k
    let sc : Vector ℤ 5 := Vector.ofFn fun cnt : Fin 5 =>
      let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
        (radPow.get k * ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi
      ⌊(1 - ph - err - eps) * 10000000⌋
    let en : Vector ℤ 5 := Vector.ofFn fun cnt : Fin 5 => ⌊base.amp p * (sc.get cnt : ℚ)⌋
    (sc, en)
  { base with scalarTicks := fun p => (rows.get p).1, energyTicks := fun p => (rows.get p).2 }

private theorem filled_hsc (t : Fin 648) (E : Blend.Bank.Elimination) (p : Fin 36) (cnt : Fin 5) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (blank t E) p cnt =
    ⌊(1 - (∑ k : Fin 5, (scaleBounds ((Vector.ofFn fun k : Fin 5 =>
        Energy.Analytic.QuarticCosineInterval.polynomialBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p)
          (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p) (blank t E).radius k).get k)
      (((Vector.ofFn fun k : Fin 5 => (blank t E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
        ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi) -
      Energy.Analytic.QuarticCosineInterval.errorUpper (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p)
        (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p) (blank t E).radius - eps) * 10000000⌋ := by
  have hvec : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n), (Vector.ofFn f).get i = f i := by
    intro n α f i
    simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
    apply congrArg f; exact Fin.ext rfl
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4
  have hpolar :
      (∑ k : Fin 5, (scaleBounds (Energy.Analytic.QuarticCosineInterval.polynomialBox
        (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p) (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p) (blank t E).radius k)
        ((blank t E).radius ^ k.val *
          ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (decide (j.val < cnt.val))) k : ℤ) : ℚ) /
          (Nat.choose 4 k.val : ℚ))).hi) =
      ∑ k : Fin 5, (scaleBounds ((Vector.ofFn fun k : Fin 5 =>
          Energy.Analytic.QuarticCosineInterval.polynomialBox (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p)
            (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p) (blank t E).radius k).get k)
        (((Vector.ofFn fun k : Fin 5 => (blank t E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k) *
          ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (decide (j.val < cnt.val))) k : ℤ) : ℚ))).hi := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hvec, hvec]
    congr 2; ring
  rw [hpolar]

section
attribute [local irreducible] DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.polarHi
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox Energy.Analytic.QuarticCosineInterval.errorUpper blank

@[csimp] theorem filled_eq_fast : filled = filledFast := by
  funext t E
  unfold filled filledFast
  dsimp only
  have hvec : ∀ {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n), (Vector.ofFn f).get i = f i := by
    intro n α f i
    simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
    apply congrArg f; exact Fin.ext rfl
  have hsc := filled_hsc t E
  have h1 :
      (Vector.ofFn fun p => Vector.ofFn fun k => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (blank t E) p k).get =
      fun p => (Vector.ofFn fun p : Fin 36 =>
        let cb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p
        let sb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p
        let err := Energy.Analytic.QuarticCosineInterval.errorUpper cb sb (blank t E).radius
        let pboxes := Vector.ofFn fun k : Fin 5 =>
          Energy.Analytic.QuarticCosineInterval.polynomialBox cb sb (blank t E).radius k
        let sc := Vector.ofFn fun cnt : Fin 5 =>
          let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
            ((Vector.ofFn fun k : Fin 5 => (blank t E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k *
              ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi
          ⌊(1 - ph - err - eps) * 10000000⌋
        let en := Vector.ofFn fun cnt : Fin 5 => ⌊(blank t E).amp p * (sc.get cnt : ℚ)⌋
        (sc, en)).get p |>.1 := by
    funext p
    rw [hvec, hvec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]
    exact hsc p ⟨i, hi⟩
  have h2 :
      (Vector.ofFn fun p => Vector.ofFn fun k =>
        ⌊(blank t E).amp p * ((Vector.ofFn fun p => Vector.ofFn fun k =>
          DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.sample (blank t E) p k).get p |>.get k : ℚ)⌋).get =
      fun p => (Vector.ofFn fun p : Fin 36 =>
        let cb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.cosBox (blank t E) p
        let sb := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sinBox (blank t E) p
        let err := Energy.Analytic.QuarticCosineInterval.errorUpper cb sb (blank t E).radius
        let pboxes := Vector.ofFn fun k : Fin 5 =>
          Energy.Analytic.QuarticCosineInterval.polynomialBox cb sb (blank t E).radius k
        let sc := Vector.ofFn fun cnt : Fin 5 =>
          let ph := ∑ k : Fin 5, (scaleBounds (pboxes.get k)
            ((Vector.ofFn fun k : Fin 5 => (blank t E).radius ^ k.val / (Nat.choose 4 k.val : ℚ)).get k *
              ((Energy.Analytic.QuarticSimplex.integerElementary (fun j => DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.sign (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.canon4 cnt j)) k : ℤ) : ℚ))).hi
          ⌊(1 - ph - err - eps) * 10000000⌋
        let en := Vector.ofFn fun cnt : Fin 5 => ⌊(blank t E).amp p * (sc.get cnt : ℚ)⌋
        (sc, en)).get p |>.2 := by
    funext p
    rw [hvec, hvec]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn, hvec]
    rw [hsc p ⟨i, hi⟩]
    simp only [hvec]
  exact congrArg₂ (fun s e => { blank t E with scalarTicks := s, energyTicks := e }) h1 h2
end

@[no_expose] def angularFast (t : Fin 648) (A : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank) : Bool :=
  if !(decide (6283186 / 1000000 < ∑ i, C t i)) then false
  else if !(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A) then false
  else
    let baseRat := (∑ i, K t i * C t i) - price t
    let kRat : Fin 9 → ℚ := fun u => (2 * H t + eps) / 4 * K t u
    Lower.NativeKernel.Simplex.checkPortQuarticSym (m t)
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.quarticEntries A)
      (Lower.Classification.NativeBridge.ofRat (baseRat * 10000000))
      (Array.ofFn fun u : Fin 9 => Lower.Classification.NativeBridge.ofRat (kRat u * 10000000))

@[csimp] theorem angular_eq_fast : angular = angularFast := by
  funext t A
  apply Bool.eq_iff_iff.mpr
  unfold angular angularFast
  rw [decide_eq_true_eq]
  have hm : m t ≤ 9 := by have h78 : m t = 7 ∨ m t = 8 := (slots t).2; omega
  have hcorr : ∀ w : Fin 4 → Fin 9,
      ((∑ i, K t i * C t i) - price t - ∑ h : Fin 4, (2 * H t + eps) / 4 * K t (w h)) = correction t w := by
    intro w; unfold correction; rw [← Finset.mul_sum]; ring
  have hsym := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.checkPortQuarticSym_iff A (m t) hm
    ((∑ i, K t i * C t i) - price t)
    (fun u => (2 * H t + eps) / 4 * K t u)
  simp_rw [hcorr] at hsym
  by_cases h1 : 6283186 / 1000000 < ∑ i, C t i
  · have h1d : decide (6283186 / 1000000 < ∑ i, C t i) = true := decide_eq_true h1
    rw [h1d]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, true_and]
    by_cases h2 : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks A
    · have h2d : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A = true := by
        unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool; exact decide_eq_true h2
      rw [h2d]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, true_and]
      exact hsym.symm
    · have h2d : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool A = false := by
        unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.checksBool; exact decide_eq_false h2
      rw [h2d]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
      intro hall; exact h2 hall.1
  · have h1d : decide (6283186 / 1000000 < ∑ i, C t i) = false := decide_eq_false h1
    rw [h1d]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
    intro hall; exact h1 hall.1

end

private def layoutKeys : List (Finset (Fin 9) × Fin 5 × Finset (Fin 9)) :=
  (List.finRange 648).map fun t => (ear t, fan t, repeatMask t)

private def repeatCandidates : List (Finset (Fin 9)) :=
  (List.finRange 9).map (fun i => {i}) ++
    (List.finRange 9).flatMap fun i =>
      ((List.finRange 9).filter fun j => i < j).map fun j => {i,j}

private theorem repeatCandidates_mem {R : Finset (Fin 9)} (positive : 0 < R.card)
    (small : R.card ≤ 2) : R ∈ repeatCandidates := by
  rcases show R.card = 1 ∨ R.card = 2 by omega with one | two
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · obtain ⟨i, j, ne, rfl⟩ := Finset.card_eq_two.mp two
    apply List.mem_append_right
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true lt⟩, rfl⟩⟩
    · exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true gt⟩,
          Finset.pair_comm _ _⟩⟩

private def addressCheck (B : Finset (Fin 9)) : Bool :=
  !(decide (B.card ≤ 1) && decide (0 ∈ live B)) ||
    (List.finRange 5).all fun k =>
      !decide (3 ≤ k.val) ||
        repeatCandidates.all fun R =>
          !(decide (∀ i∈R, slot i 1∉R)) ||
            decide ((B, k, R) ∈ layoutKeys)

private theorem addressCheck_true : ∀ B : Finset (Fin 9), addressCheck B = true := by native_decide

theorem addresses : ∀ B : Finset (Fin 9),B.card≤1 → 0∈live B → ∀ k : Fin 5,3≤k.val →
    ∀ R : Finset (Fin 9),0<R.card → R.card≤2 → (∀ i∈R,slot i 1∉R) →
      ∃ t : Fin 648,ear t=B ∧ fan t=k ∧ repeatMask t=R := by
  intro B small liveAt k large R positive fits separated
  have check := addressCheck_true B
  simp only [addressCheck, decide_eq_true small, decide_eq_true liveAt, Bool.and_self,
    Bool.not_true, Bool.false_or] at check
  have candidates := List.all_eq_true.mp check k (List.mem_finRange k)
  simp only [decide_eq_true large, Bool.not_true, Bool.false_or] at candidates
  have found := List.all_eq_true.mp candidates R (repeatCandidates_mem positive fits)
  simp only [decide_eq_true separated, Bool.not_true, Bool.false_or] at found
  obtain ⟨t, _, key⟩ := List.mem_map.mp (of_decide_eq_true found)
  simpa only [Prod.mk.injEq] using (show ∃ t : Fin 648,
    (ear t, fan t, repeatMask t) = (B, k, R) from ⟨t, key⟩)
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
