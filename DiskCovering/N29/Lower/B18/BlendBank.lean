module

public import DiskCovering.N29.Lower.B18.BlendQuintic
public import DiskCovering.N29.Lower.B18.BlendGeometry
public import DiskCovering.N29.Lower.B18.PortExit
meta import DiskCovering.N29.Lower.B18.BlendQuintic
meta import DiskCovering.N29.Lower.B18.PortExit

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
open Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval DiskCovering.Energy Energy.Graph
open scoped BigOperators

/-- The original table uses strictly positive integer weights, 10⁻⁶
displaced complex coordinates, and 10⁻⁸ prices and upper amounts. -/
structure Row where
  rods : Vector ℕ 60
  realPart : Vector ℤ 9
  imagPart : Vector ℤ 9
  turnPrice : Vector ℕ 9
  lam : ℕ
  caps : Vector ℕ 9
  deriving Repr

theorem vector_at {n : ℕ} {α : Type*} (f : Fin n→α) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  exact Vector.getElem_ofFn i.isLt

def total (r : Row) : ℕ := r.rods.toArray.sum
def weight (r : Row) (e : Fin 60) : ℚ := (r.rods.get e:ℚ)/total r
def a (r : Row) (i : Fin 9) : ℚ := (r.realPart.get i:ℚ)/1000000
def b (r : Row) (i : Fin 9) : ℚ := (r.imagPart.get i:ℚ)/1000000
def κ (r : Row) (i : Fin 9) : ℚ := (r.turnPrice.get i:ℚ)/100000000
def angleWeight (r : Row) : ℚ := (r.lam:ℚ)/100000000
def ownerCap (r : Row) (i : Fin 9) : ℚ := (r.caps.get i:ℚ)/100000000+1/100000
def ceiling (r : Row) := fixedCost (weight r)+(∑ i,ownerCap r i)-angleWeight r*(3141592/1000000-9*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap)
def centers := edgesFor (labelFor 4)
def tips (p : Fin 36) := (tip (portData.get p).1,tip (portData.get p).2)

abbrev Square := Vector (Vector ℚ 40) 40
structure Elimination where
  square : Square
  gram : Energy.Graph.BoundaryGramResponse.Certificate

def initialFor (es : Fin 60→Node×Node) (r : Row) : Elimination :=
  let net := graph es (weight r)
  ⟨Vector.ofFn (fun i => Vector.ofFn (fun j => Energy.Graph.BoundaryGramResponse.laplacian net i j)),⟨#[]⟩⟩

def pivot (E : Elimination) (j : Fin 31) : Elimination :=
  let k : Fin 40 := ⟨j.val,by omega⟩
  let q := (E.square.get k).get k
  let col := Vector.ofFn (fun i : Fin 40 => (E.square.get i).get k/q)
  let rest := Vector.ofFn (fun i : Fin 40 => Vector.ofFn (fun l : Fin 40 =>
    (E.square.get i).get l-q*col.get i*col.get l))
  ⟨rest,⟨E.gram.factors.push ⟨q,col.toArray⟩⟩⟩

def eliminateFor (es : Fin 60→Node×Node) (r : Row) : Elimination := (List.finRange 31).foldl pivot (initialFor es r)
abbrev eliminate := eliminateFor centers

def conductance (E : Elimination) (p : Fin 36) : ℚ := -((E.square.get (tips p).1).get (tips p).2)
def gramFor (es : Fin 60→Node×Node) (r : Row) (E : Elimination) := Energy.Graph.BoundaryGramResponse.check
  (graph es (weight r)) (graph tips (conductance E)) E.gram &&
  decide (∀ p,0≤conductance E p)
abbrev gramCheck := gramFor centers

def harmonic (r : Row) (E : Elimination) (p : Fin 36) : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.Harmonic :=
  let (i,j) := portData.get p
  let g := conductance E p
  ⟨g*((a r i)^2+(b r i)^2+(a r j)^2+(b r j)^2),
    -2*g*(a r i*a r j+b r i*b r j),2*g*(a r i*b r j-b r i*a r j)⟩

def scale : ℕ := 100000000
def count (v : Fin 5→Bool) : Fin 6 :=
  ⟨(Finset.univ.filter (fun j => v j=true)).card,
   Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by decide))⟩
def canonical (h : Fin 6) (j : Fin 5) : Bool := decide (j.val<h.val)
theorem symmetric : ∀ v : Fin 5→Bool,∀ k : Fin 6,DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.elem v k=DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.elem (canonical (count v)) k := by native_decide

def samples (r : Row) (E : Elimination) : Vector (Vector ℤ 6) 36 := Vector.ofFn (fun p =>
  Vector.ofFn (fun h => ⌊DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle (harmonic r E p) p (canonical h)*(scale:ℚ)⌋))
def chordTicks (samples : Vector (Vector ℤ 6) 36) (p : Fin 36) (t : Fin 5→Fin 9) :=
  (samples.get p).get (count (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p ∘ t))

def adjustment (r : Row) (t : Fin 5→Fin 9) : ℚ :=
  (∑ i,κ r i*gapCap)-(surplusApprox+eps)/5*(∑ h,κ r (t h))-ceiling r

def rowTicks (r : Row) (sample : Vector (Vector ℤ 6) 36) (t : Fin 5→Fin 9) : ℤ :=
  (∑ p,chordTicks sample p t)+⌊adjustment r t*(scale:ℚ)⌋

noncomputable section
theorem oracle_symm (h : DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.Harmonic) (p : Fin 36) (v : Fin 5→Bool) :
    DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle h p v=DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle h p (canonical (count v)) := by
  unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle
  simp_rw [symmetric v]

theorem sample_le (r : Row) (E : Elimination) (p : Fin 36) (t : Fin 5→Fin 9) :
    (chordTicks (samples r E) p t:ℝ)/(scale:ℝ)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle (harmonic r E p) p (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p ∘ t):ℝ) := by
  rw [oracle_symm _ _ (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p ∘ t)]
  let q := DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.oracle (harmonic r E p) p (canonical (count (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.flag p ∘ t)))
  have m : (⌊q*(scale:ℚ)⌋:ℚ)/(scale:ℚ)≤q := (div_le_iff₀ (by norm_num [scale])).mpr (Int.floor_le _)
  simp only [chordTicks,samples,vector_at]
  exact_mod_cast m

theorem gram_sound (r : Row) (E : Elimination) (h : gramCheck r E=true) (z : Node→Point) :
    weightedEnergy tips (fun p => (conductance E p:ℝ)) z≤weightedEnergy centers (fun e => (weight r e:ℝ)) z := by
  simpa only [graph_cast,networkEnergy_edgeNetwork] using
    Energy.Graph.BoundaryGramResponse.check_sound _ _ _ (Bool.and_eq_true_iff.mp h).1 z

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
