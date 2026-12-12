module

public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor
public import DiskCovering.N30.Lower.B17.Leaves.SparseSchur

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff
open Geometry.Basic (cross length sqNorm)

open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur

abbrev Edge := ℕ×ℕ
abbrev Triangle := ℕ×ℕ×ℕ

def node (v : ℕ) : Fin 88 := Fin.ofNat 88 (if v < 17 then 71 + v else 87 - v)
def U : ℚ := 218039432/10^9
def maximum : ℚ := 12990381057/10^10

def cycle (p : ℚ) (walk : List ℕ) : Terms 88 :=
  (walk.zip (walk.tail++walk.take 1)).map (fun e=>(p/2,.cross (node e.1) (node e.2)))

def faceCycle (p : ℚ) (f : Triangle) := cycle p [f.1,f.2.1,f.2.2]
def objective := cycle 1 (List.range 17)

structure Source where
  witnessStart : ℕ
  faces : List Triangle
  outer : List ℕ
  subtractFaces : Bool
  capacity : ℕ
  deriving Inhabited

def Source.edges (s : Source) : List Edge :=
  ((List.range 17).flatMap (fun i=>[(i,17+i),(i,17+(i+1)%17)])) ++
    s.faces.zipIdx.flatMap (fun (f,i)=>[(s.witnessStart+i,f.1),(s.witnessStart+i,f.2.1),(s.witnessStart+i,f.2.2)])

def Source.area (s : Source) : Terms 88 :=
  cycle 1 s.outer ++ (if s.subtractFaces then s.faces.flatMap (faceCycle (-1)) else [])

structure Price where
  rods : List ℕ
  pins : List ℤ
  area : ℕ
  deriving Inhabited

def Price.rows (p : Price) (s : Source) : List (Row 88) :=
  ((s.edges.zip p.rods).map (fun (e,w)=>rodRow (node e.1) (node e.2) ((w:ℚ)/1024) 1)) ++
  (p.pins.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^32))) ++
    [⟨s.area,(p.area:ℚ)/2^32,0,(s.capacity:ℚ)*maximum,false⟩]

def accepts (s : Source) (p : Price) : Bool :=
  let rows := p.rows s
  decide (p.rods.length=s.edges.length ∧ p.pins.length=17) &&
    ((Classification.UnifiedKernels.HermitianBudget.signs rows && decide (Classification.UnifiedKernels.HermitianBudget.fee U rows < DiskCovering.N30.Lower.B17.FourDeep.anchorFloor)) &&
      DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check (Classification.UnifiedKernels.HermitianBudget.charged rows ++ Classification.UnifiedKernels.HermitianBudget.scale (-1) objective))

theorem accepts_eq_budget (s : Source) (p : Price) :
    accepts s p = (decide (p.rods.length=s.edges.length ∧ p.pins.length=17) &&
      Classification.UnifiedKernels.HermitianBudget.check U DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (p.rows s) objective) := by
  unfold accepts Classification.UnifiedKernels.HermitianBudget.check
  dsimp only
  rw [DiskCovering.N30.Lower.B17.Leaves.SparseSchur.check_eq]

def receipts (prices : Array Price) : List ℕ→List Source→Bool
  | [],[] => true
  | i::is,s::ss => (prices[i]?.any (accepts s)) && receipts prices is ss
  | _,_ => false

theorem lookup {prices : Array Price} {ids : List ℕ} {sources : List Source} (ok : receipts prices ids sources=true)
    {s : Source} (mem : s∈sources) : ∃p,accepts s p=true := by
  induction ids generalizing sources with
  | nil =>
    cases sources <;> simp_all [receipts]
  | cons i is ih =>
    cases sources with
    | nil => simp at mem
    | cons head tail =>
      have h:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with e|e
      · subst s
        cases atIdx : prices[i]? with
        | none => simp [atIdx] at h
        | some p => exact ⟨p,by simpa only [atIdx,Option.any_some] using h.1⟩
      · exact ih h.2 e

noncomputable section

/-- One common realization may use the same actual point in several vertex roles.
Only the face-complement budget and the oriented switch polygon refer to global sums. -/
structure Mount (s : Source) where
  point : Fin 88→Point
  rods : ∀e∈s.edges,sqDist (point (node e.1)) (point (node e.2))≤(U:ℝ)^2
  pins : ∀ i : ℕ,i<17 → sqNorm (point (node i))=1
  area : eval point s.area≤((s.capacity:ℝ)*(maximum:ℝ))*(U:ℝ)^2
  floor : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤eval point objective

theorem eliminates {s : Source} (p : Price) (h : accepts s p=true) (M : Mount s) : False := by
  rw [accepts_eq_budget] at h
  obtain ⟨lengths,positive⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨_,pins⟩:=of_decide_eq_true lengths
  apply Classification.UnifiedKernels.HermitianBudget.sound U DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (p.rows s) objective positive M.point _ M.floor
  intro r mem
  rw [Price.rows] at mem
  rcases List.mem_append.mp mem with upper|singleton
  · rcases List.mem_append.mp upper with rod|pin
    · obtain ⟨⟨e,w⟩,hit,rfl⟩:=List.mem_map.mp rod
      have bound:=M.rods e (List.of_mem_zip hit).1
      simp [Classification.UnifiedKernels.HermitianBudget.Realizes,Classification.UnifiedKernels.HermitianBudget.rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,bound]
    · obtain ⟨⟨d,i⟩,hit,rfl⟩:=List.mem_map.mp pin
      apply pin_at_unit
      exact M.pins i (by simpa only [←pins] using (List.mem_zipIdx' hit).1)
  · have eq:=List.mem_singleton.mp singleton
    subst r
    simpa [Classification.UnifiedKernels.HermitianBudget.Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using M.area

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff
