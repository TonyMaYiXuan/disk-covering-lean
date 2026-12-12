module

public import DiskCovering.N24.Lower.B16.OriginalRodLabels
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

namespace DiskCovering.N24.Lower.B16.StressRodWindows
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B16.OriginalRodLabels DiskCovering.N24.Lower.B16.PathExclusion DiskCovering.N24.Lower.Exact.Kernels
open DiskCovering.N24.Lower.Exact.Kernels.RodWindows

abbrev Visit := DiskCovering.N24.Lower.B16.OriginalRodLabels.V × List DiskCovering.N24.Lower.B16.OriginalRodLabels.V
def neighbors (es : List (V×V)) (v : V) : List V :=
  es.filterMap (fun p => if p.1=v then some p.2 else if p.2=v then some p.1 else none)

/-- The reverse walk stored at a newly reached vertex contains that vertex
and omits its starting pin. An already named endpoint keeps its first walk. -/
def expand (es : List (V×V)) (seen frontier : List Visit) : List Visit :=
  frontier.foldl (fun acc visit =>
    (neighbors es visit.1).foldl (fun ls w =>
      if (seen++ls).any (fun record => record.1==w) then ls
      else (w,w::visit.2)::ls) acc) []

def breadth (es : List (V×V)) : ℕ → List Visit → List Visit → List Visit
  | 0,seen,_ => seen
  | k+1,seen,layer =>
    let next := expand es seen layer
    breadth es k (seen++next) next

def walks (es : List (V×V)) : List Path :=
  (List.finRange 16).flatMap (fun i =>
    let first : Visit := (pin i,[])
    let seen := breadth es 8 [first] [first]
    (List.finRange 16).filterMap (fun j => do
      if ¬ i<j then none else
        let a ← seen.find? (fun r => r.1==pin j)
        if h : a.2.length<9 then
          return ⟨⟨i,j,⟨a.2.length,h⟩⟩,a.2.reverse⟩
        else none))

def asPort (v : V) : Port := ⟨(v.val-24)%16,by omega⟩
def wrap (i j : Port) : ℤ := if j < i then unit else 0

def bounded (m : Table) (a : DiskCovering.N24.Lower.B16.StressPacket.Axis) : Bool :=
  let i:=asPort a.span.left
  let j:=asPort a.span.right
  decide (a.span.left=pin i ∧ a.span.right=pin j ∧ i≠j ∧
    a.bounds.lo*(unit:ℚ)≤(-(read m j i)+wrap i j:ℤ) ∧
    ((read m i j)+wrap i j:ℤ)≤a.bounds.hi*(unit:ℚ))

def plain : Table := rounds ([] : List (Pair 16)) 0 base
def refined (ps : List Path) := rounds (ps.map PathExclusion.Path.cap) 1 base

/-- Empty and universal-window rows do not need graph searches. Eight original
forms require one round of short-walk disjunctions between the two closures. -/
def check (r : DiskCovering.N24.Lower.B16.StressPacket.Row) : Bool :=
  if r.axes.isEmpty then true else if r.axes.all (bounded plain) then true else
    let ps:=walks (rodList r)
    ps.all (PathExclusion.Path.check (rodList r)) && r.axes.all (bounded (refined ps))

noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)

private theorem chain (es : List (V×V)) (z : V → Point)
    (hr : ∀ e∈es,length (vsub (z e.1) (z e.2))≤(comparisonQ:ℝ))
    (i j : V) (w : List V) (hw : walkCheck es i w j=true) :
    Chain z (comparisonQ:ℝ) i w j := by
  induction w generalizing i with
  | nil =>
    change i = j
    exact of_decide_eq_true hw
  | cons k ks ih =>
    obtain ⟨he,hl⟩ := Bool.and_eq_true_iff.mp hw
    refine ⟨?_,ih k hl⟩
    rcases of_decide_eq_true he with h|h
    · exact hr _ h
    · rw [length_vsub_swap];exact hr _ h

private theorem alternative {es : List (V×V)} (t : Port → ℝ) (z : V → Point)
    (order : ∀ i j,i<j → t j-t i∈Set.Icc (0:ℝ) 1)
    (pins : ∀ k,z (pin k)=boundaryPoint (t k))
    (rods : ∀ e∈es,length (vsub (z e.1) (z e.2))≤(comparisonQ:ℝ))
    (p : Path) (hc : p.check es=true) :
    Alternative (fun i => (unit:ℝ)*t i) p.cap := by
  obtain ⟨fine,hwalk⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hij,hk,hn⟩ := of_decide_eq_true fine
  have H := chain_length z (comparisonQ:ℝ) _ _ p.walk (chain es z rods _ _ _ hwalk)
  rw [pins,pins,hn] at H
  change length (vsub (boundaryPoint (t p.cap.i))
    (boundaryPoint (t p.cap.j)))≤_ at H
  rw [length_vsub_swap] at H
  rcases chord_alternative hk (order _ _ hij) H with a|a
  · left;dsimp [turnCap] at a;push_cast at a;norm_num [unit] at a ⊢;linarith
  · right;dsimp [turnCap] at a;push_cast at a ⊢;norm_num [unit] at a ⊢;linarith

theorem bounds_at (r : DiskCovering.N24.Lower.B16.StressPacket.Row) (t : Port → ℝ) (z : V → Point)
    (order : ∀ i j,i<j → t j-t i∈Set.Icc (0:ℝ) 1)
    (pins : ∀ k,z (pin k)=boundaryPoint (t k))
    (rods : ∀ e∈rodList r,length (vsub (z e.1) (z e.2))≤(comparisonQ:ℝ))
    (baseOk : Bounds (fun i => (unit:ℝ)*t i) base) (hc : check r=true) :
    ∃ m : Table, Bounds (fun i => (unit:ℝ)*t i) m ∧ ∀ a∈r.axes,bounded m a=true := by
  by_cases e : r.axes.isEmpty=true
  · refine ⟨base,baseOk,?_⟩
    have nil : r.axes=[] := List.isEmpty_iff.mp e
    simp [nil]
  by_cases simple : r.axes.all (bounded plain)=true
  · exact ⟨plain,rounds_sound [] 0 base baseOk (by simp),List.all_eq_true.mp simple⟩
  simp only [check, Bool.eq_false_iff.mpr e, Bool.eq_false_iff.mpr simple, Bool.false_eq_true,
    ite_false, Bool.and_eq_true] at hc
  refine ⟨_,rounds_sound _ 1 base baseOk ?_,List.all_eq_true.mp hc.2⟩
  intro q h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact alternative t z order pins rods p (List.all_eq_true.mp hc.1 p hp)

theorem bounds (r : DiskCovering.N24.Lower.B16.StressPacket.Row) (X : Match D hb (rodList r))
    (hu : D.rho≤comparisonRadius) (hg : (rodList r).all legal=true) (hc : check r=true) :
    ∃ m : Table, Bounds (fun i => (unit:ℝ)*switchTurn D hb i) m ∧
      ∀ a∈r.axes,bounded m a=true :=
  bounds_at r (switchTurn D hb) X.place (switch_order D hb) X.at_pin
    (fun e he => by
      have h := X.physical_rod hg e he
      change sqNorm (vsub (X.place e.1) (X.place e.2)) ≤ D.rho^2 at h
      exact (length_le_of_sq_le D.radius_nonneg h).trans hu)
    (switch_base D hb hu) hc

theorem projected_at (t : Port → ℝ) (z : V → Point)
    (pins : ∀ k,z (pin k)=boundaryPoint (t k)) {m : Table}
    (hm : Bounds (fun i => (unit:ℝ)*t i) m) (a : DiskCovering.N24.Lower.B16.StressPacket.Axis)
    (hr : a.check=true) (h : bounded m a=true) :
    (a.span.lower:ℝ)≤DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.projection z a.span := by
  let i:=asPort a.span.left
  let j:=asPort a.span.right
  obtain ⟨hl,hj,_,low,high⟩ := of_decide_eq_true h
  change a.span.left=pin i at hl
  change a.span.right=pin j at hj
  obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hx,hy,hb'⟩ := of_decide_eq_true hc
  let d : ℝ := if j < i then 1 else 0
  let v := t j+d
  have hi := hm i j
  have hji := hm j i
  have hh₀ : (a.bounds.lo:ℝ)*(unit:ℝ)≤-(read m j i:ℝ)+(wrap i j:ℝ) := by exact_mod_cast low
  have hh₁ : (read m i j:ℝ)+(wrap i j:ℝ)≤(a.bounds.hi:ℝ)*(unit:ℝ) := by exact_mod_cast high
  have interval : v-t i∈Set.Icc (a.bounds.lo:ℝ) a.bounds.hi := by
    by_cases seam : j < i <;> dsimp [v,d] <;> simp [wrap,seam,unit] at hi hji hh₀ hh₁ ⊢ <;>
      constructor <;> linarith
  have circle : boundaryPoint v=boundaryPoint (t j) := by
    by_cases seam : j < i <;> simp [v,d,seam,boundaryPoint_period_one]
  have H := DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.on_boundary a.bounds ht interval
  rw [circle] at H
  simpa only [DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.projection,hl,hj,pins,hx,hy,hb'] using H

theorem projected {es : List (V×V)} (X : Match D hb es) {m : Table}
    (hm : Bounds (fun i => (unit:ℝ)*switchTurn D hb i) m) (a : DiskCovering.N24.Lower.B16.StressPacket.Axis)
    (hr : a.check=true) (h : bounded m a=true) :
    (a.span.lower:ℝ)≤DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.projection X.place a.span :=
  projected_at (switchTurn D hb) X.place X.at_pin hm a hr h

end
end DiskCovering.N24.Lower.B16.StressRodWindows
