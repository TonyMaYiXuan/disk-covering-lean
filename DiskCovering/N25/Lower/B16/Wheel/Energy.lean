module

public import DiskCovering.N25.Lower.B16.Wheel.Products
public import DiskCovering.N25.Lower.B15.K9.Exterior.HarmonicPositive
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.Energy.Graph.SparseGramData

@[expose] public section

/-! Every ordered anchor pair occurs once. A cell with identically zero
minorant needs only the sign of its actual harmonic coefficient. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Energy

open B15.DoubleFan B15.K9.Exterior.NineExterior Exact.Certificate.CompactData
open scoped BigOperators

abbrev Triple := Fin 25 × Fin 25 × Fin 25

structure Header where
  word : Array Nat
  ears : Array Nat
  choices : Array (Nat × Nat)
  faces : Array Triple
  deriving Inhabited, DecidableEq

def Header.free (h : Header) : Nat := 25+h.faces.size
def Header.rodCount (h : Header) : Nat := 32+3*h.faces.size

def anchor (h : Header) (i : Fin 16) : Fin (16+h.free) := Fin.castAdd _ i

def site (h : Header) (i : Fin 25) : Fin (16+h.free) :=
  ⟨16+i.val,by dsimp only [Header.free]; have := i.isLt; omega⟩

def star (h : Header) (i : Fin h.faces.size) : Fin (16+h.free) :=
  ⟨41+i.val,by dsimp only [Header.free]; have := i.isLt; omega⟩

def first (i : Nat) : Fin 25 := ⟨i%16,by omega⟩

def leg (f : Triple) (k : Nat) : Fin 25 :=
  if k%3=0 then f.1 else if k%3=1 then f.2.1 else f.2.2

def rods (h : Header) (e : Fin h.rodCount) : Fin (16+h.free) × Fin (16+h.free) :=
  if a : e.val<16 then (anchor h ⟨e.val,a⟩,site h (first e.val))
  else if b : e.val<32 then (anchor h ⟨e.val-16,by omega⟩,site h (first (e.val-16+1)))
  else
    let f : Fin h.faces.size := ⟨(e.val-32)/3,by have n:=e.isLt; dsimp only [Header.rodCount] at n; omega⟩
    (star h f,site h (leg h.faces[f] (e.val-32)))

def pairs : Array (Fin 16 × Fin 16) :=
  ((List.finRange 16).flatMap (fun i => ((List.finRange 16).filter fun j => decide (i<j)).map
    (fun j => (i,j)))).toArray

def pair (k : Fin 120) : Fin 16 × Fin 16 := pairs.getD k.val (0,0)

abbrev Term := B15.DoubleFan.PhaseGram.Term

structure Model where
  header : Header
  weights : Array Nat
  windows : Array Int
  samples : Array PhasePair
  cuts : List (Array ℚ × List Term)
  last : List Term

def Model.window (r : Model) : DiskCovering.N25.Lower.B16.Wheel.Products.Windows := fun i j =>
  ((r.windows.getD (16*i.val+j.val) 0 : Int) : ℚ)/10^7

def Model.phase (r : Model) (k : Fin 120) : PhasePair := r.samples.getD k.val default

def Model.tree (r : Model) : DiskCovering.N25.Lower.B16.Wheel.Products.Tree :=
  r.cuts.foldr (fun t more => .split (fun i => t.1.getD i.val 0) (.leaf t.2) more) (.leaf r.last)

def Model.weight (r : Model) (i : Fin r.header.rodCount) : ℚ :=
  (r.weights.getD i.val 0 : ℚ) / (r.weights.toList.sum : ℚ)

def Model.certificate (r : Model) :
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate 16 r.header.free r.header.rodCount 120 :=
  DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.propose (rods r.header) r.weight pair
    (DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder 25 r.header.free)

def inactive (p : PhasePair) (w : ℚ) : Bool :=
  decide (p.base=0 ∧ p.slope=0 ∧ p.quadratic=0 ∧ 0≤w)

def bounded (D : DiskCovering.N25.Lower.B16.Wheel.Products.Windows) (p : PhasePair) (w : ℚ) (i j : Fin 16) : Bool :=
  inactive p w || (pairCheck p w && decide (p.lower≤ -(D j i) ∧ D i j≤p.upper))

def Model.energyCheck (r : Model) : Bool :=
  let c := r.certificate
  DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c &&
    (Finset.univ.checkAll (fun k : Fin 120 =>
      bounded r.window (r.phase k) (c.coefficients k) (pair k).1 (pair k).2) &&
      Products.Tree.check (Exact.Certificate.FiniteTable.materialize (DiskCovering.N25.Lower.B16.Wheel.Products.matrix pair r.phase)).get
        (DiskCovering.N25.Lower.B16.Wheel.Products.initial r.window) 289 r.tree)

private theorem bounded_sound (D : DiskCovering.N25.Lower.B16.Wheel.Products.Windows) (p : PhasePair) (w : ℚ) (i j : Fin 16)
    (hc : bounded D p w i j=true) (u : Fin 16→ℝ) (dom : DiskCovering.N25.Lower.B16.Wheel.Products.Domain D u) :
    p.eval (u j-u i)≤(w:ℝ)*(2*(1-Real.cos (2*Real.pi*(u j-u i)))) := by
  rcases Bool.or_eq_true_iff.mp hc with trivial | active
  · obtain ⟨b,s,q,pos⟩ := (of_decide_eq_true trivial : p.base=0 ∧ p.slope=0 ∧ p.quadratic=0 ∧ 0≤w)
    simp only [B15.DoubleFan.PhasePair.eval,b,s,q,Rat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (by exact_mod_cast pos) (by linarith [Real.cos_le_one (2*Real.pi*(u j-u i))])
  · have h := Bool.and_eq_true_iff.mp active
    obtain ⟨l,b⟩ := (of_decide_eq_true h.2 : p.lower≤ -(D j i) ∧ D i j≤p.upper)
    have lR : (p.lower:ℝ)≤ -(D j i:ℝ) := by exact_mod_cast l
    have bR : (D i j:ℝ)≤(p.upper:ℝ) := by exact_mod_cast b
    exact pair_sound p w h.1 ⟨by linarith only [lR,dom.2 j i],(dom.2 i j).trans bR⟩

/-- One physical embedding supplies its sixteen circle points, all positive
priced original rods and the windows on these same phases. -/
theorem lower (r : Model) (checked : r.energyCheck=true) (u : Fin 16→ℝ)
    (z : Fin (16+r.header.free)→Point) (t : ℝ)
    (anchors : ∀ i,z (anchor r.header i)=DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u i))
    (domain : DiskCovering.N25.Lower.B16.Wheel.Products.Domain r.window u)
    (original : ∀ j,0<r.weight j → sqDist (z (rods r.header j).1) (z (rods r.header j).2)≤t) :
    (DiskCovering.N25.Lower.B16.Wheel.Products.floorSquared:ℝ)≤t := by
  have hc := Bool.and_eq_true_iff.mp checked
  have rest := Bool.and_eq_true_iff.mp hc.2
  have tree := rest.2
  simp only [Exact.Certificate.FiniteTable.materialize_get] at tree
  have total := harmonic_positive_rods r.certificate hc.1 (fun i => 2*Real.pi*u i) z t anchors original
  have hpairs : r.certificate.pairs = pair := by
    simp only [Model.certificate, DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.propose, DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.fromResponse]
  rw [hpairs] at total
  apply (DiskCovering.N25.Lower.B16.Wheel.Products.matrix_lower pair r.phase r.window u r.tree tree domain).trans
  apply le_trans _ total
  change (∑ j, _) ≤ ∑ j, (r.certificate.coefficients j:ℝ)*
    sqDist (DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u (pair j).1))
      (DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (u (pair j).2))
  apply Finset.sum_le_sum
  intro j _
  rw [DiskCovering.Energy.Graph.BoundaryResponse.circle_chord]
  exact bounded_sound _ _ _ _ _ ((Finset.checkAll_eq_true _ _).mp rest.1 j (Finset.mem_univ _)) u domain

end DiskCovering.N25.Lower.B16.Wheel.Energy
