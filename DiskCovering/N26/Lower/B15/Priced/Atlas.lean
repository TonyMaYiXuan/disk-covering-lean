module

public import DiskCovering.N26.Lower.B15.Priced.Phase

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Macro.Residual.B15Macro Macro.Residual.B15Macro.Paths Exact.Certificate.CompactStream
open scoped BigOperators

@[noinline] def closed (w : List Nat) (roads : List Road) : Array (Array Int) :=
  DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom 15 scale (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn
    (fun i j : Pin => tighten ⟨w,0,[]⟩ i j roads))

structure Chart where
  word : List Nat
  roads : List Road
  matrix : Array (Array Int)
  computed : matrix=closed word roads

def Chart.pattern (c : Chart) : Pattern := ⟨c.word,0,[]⟩
def Chart.entry (c : Chart) (i j : Pin) : ℚ :=
  (DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet scale c.matrix i j : ℚ)/10^11
def Chart.lower (c : Chart) (i : Pin) : ℚ := 7/15-(∑ j,c.entry i j)/15
def Chart.upper (c : Chart) (i : Pin) : ℚ := 7/15+(∑ j,c.entry j i)/15

theorem Chart.entry_eq (c : Chart) (i j : Pin) : c.entry i j=bounds c.pattern c.roads i j := by
  unfold Chart.entry
  rw [c.computed]
  rfl

def readChart : Reader Chart := fun src => do
  let (word,src) ← readList readNat src
  let (roads,src) ← readList readRoad src
  return (⟨word,roads,closed word roads,rfl⟩,src)

def Chart.valid (c : Chart) : Bool :=
  decide (c.word.sum=15 ∧ (c.word.length=9 ∨ c.word.length=10)) && c.roads.all (validRoad c.pattern)

def atlas (blob : Payload) := (parse blob (readList readChart)).getD []
def atlasChecked (blob : Payload) : Bool :=
  match parse blob (readList readChart) with
  | none => false
  | some rows => rows.all Chart.valid

noncomputable section
/-- All pair intervals and reference intervals use one common placement of the fifteen switches. -/
theorem chart_bounds {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (c : Chart) (T : Realization D c.pattern) (cap : R≤workingUpper) :
    ∃ θ : Pin → ℝ, (∀ i,pinPoint T i=DiskCovering.N26.Lower.Candidate.unitAt (θ i)) ∧
      (∀ i j, θ j/(2*Real.pi)-θ i/(2*Real.pi)≤(c.entry i j:ℝ)) ∧
      ∀ i, (c.lower i:ℝ)≤θ i/(2*Real.pi)-reference θ ∧
        θ i/(2*Real.pi)-reference θ≤(c.upper i:ℝ) := by
  obtain ⟨θ,h,pts⟩ := Macro.Residual.B15Macro.Angles.ordered T cap
  refine ⟨θ,pts,?_,?_⟩
  · simpa only [Chart.entry_eq] using pair T cap θ h pts c.roads
  · simpa only [Chart.lower,Chart.upper,Chart.entry_eq,centerLow,centerHigh] using centered T cap θ h pts c.roads

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
