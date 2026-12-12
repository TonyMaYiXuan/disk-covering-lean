module

public import DiskCovering.N24.Lower.B16.PhaseGrid
public import DiskCovering.N24.Lower.B15.Rings.Phase.Domain

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseGrid
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.N24.Lower.B15.Rings.Phase.PhaseDomain Exact.Certificate.CompactStream DiskCovering.Exact.Interval.AffineBound DiskCovering.N24.Lower.Exact.AffineReplay
open scoped BigOperators

export B16.PhaseGrid (Span bands bands_cover)

structure AxisGrid where
  vec : Array ℚ
  low : ℚ
  high : ℚ
  lowMedian : ℚ
  highMedian : ℚ
  pieces : List Span
structure Grid where
  word : List ℕ
  index : ℕ
  first : AxisGrid
  second : AxisGrid
  third : AxisGrid

def baseCell : Cell := ⟨[],0,[],#[],true,0,#[],#[]⟩
def linear (a : AxisGrid) (reverse : Bool) (i : Axis) : ℚ :=
  if reverse then -a.vec.getD i.val 0 else a.vec.getD i.val 0

def projectionDual (a : AxisGrid) (reverse : Bool) : PriceCode 14 36 :=
  .explicit (fun j =>
    let median := if reverse then a.highMedian else a.lowMedian
    let v := (∑ i : Axis, if j.val / 2 ≤ i.val then linear a reverse i else 0)-median
    if 30≤j.val then 0 else if j.val%2=0 then max 0 v else max 0 (-v))

def sidePaid (a : AxisGrid) (reverse : Bool) :=
  let g := fun i => DiskCovering.Exact.Interval.pointBounds (linear a reverse i)
  DiskCovering.Exact.Interval.AffineBound.value (sys baseCell) (propose (sys baseCell) g (projectionDual a reverse))
def AxisGrid.check (a : AxisGrid) :=
  bands a.low a.high a.pieces &&
    decide (a.vec.size=14 ∧ a.low≤sidePaid a false ∧ -a.high≤sidePaid a true)

noncomputable def projection (a : AxisGrid) (x : Axis → ℝ) := DiskCovering.Exact.Interval.AffineBound.dot (fun i => (a.vec.getD i.val 0:ℝ)) x

theorem projection_mem (a : AxisGrid) (h : a.check=true) (x : Axis → ℝ)
    (hx : (sys baseCell).Holds x) : ∃ s∈a.pieces, projection a x∈Set.Icc (s.1:ℝ) (s.2:ℝ) := by
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,l,u⟩ := of_decide_eq_true hp
  have H (b : Bool) := propose_sound (sys baseCell) (fun i => DiskCovering.Exact.Interval.pointBounds (linear a b i))
    (projectionDual a b) (fun i => (linear a b i:ℝ)) x (fun i => DiskCovering.Exact.Interval.pointBounds_contains _) hx
  have low := H false
  have high := H true
  change (sidePaid a false:ℝ) ≤ projection a x at low
  have neg : DiskCovering.Exact.Interval.AffineBound.dot (fun i => (linear a true i:ℝ)) x = -(projection a x) := by
    simp [linear,projection,DiskCovering.Exact.Interval.AffineBound.dot,Finset.sum_neg_distrib,neg_mul]
  change (sidePaid a true:ℝ) ≤ _ at high
  rw [neg] at high
  apply bands_cover hb
  refine ⟨(by exact_mod_cast l : (a.low:ℝ)≤sidePaid a false).trans low,?_⟩
  have hu : -(a.high:ℝ)≤sidePaid a true := by exact_mod_cast u
  linarith

def «matches» (g : Grid) (s t u : Span) (c : Cell) :=
  decide (c.word=g.word ∧ c.source=g.index ∧
    channel c 0=⟨g.first.vec,s.1,s.2⟩ ∧ channel c 1=⟨g.second.vec,t.1,t.2⟩ ∧ channel c 2=⟨g.third.vec,u.1,u.2⟩)

def check (g : Grid) (rows : List Cell) := ((g.first.check && g.second.check) && g.third.check) &&
  g.first.pieces.all (fun s => g.second.pieces.all (fun t => g.third.pieces.all (fun u=>rows.any («matches» g s t u))))

theorem cover (g : Grid) (rows : List Cell) (h : check g rows=true) (x : Axis → ℝ)
    (hx : (sys baseCell).Holds x) :
    ∃ c∈rows,c.word=g.word ∧ c.source=g.index ∧ Projected c x := by
  obtain ⟨ab,lookup⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s,hs,ps⟩ := projection_mem g.first (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ab).1).1 x hx
  obtain ⟨t,ht,pt⟩ := projection_mem g.second (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ab).1).2 x hx
  obtain ⟨u,hu,pu⟩ := projection_mem g.third (Bool.and_eq_true_iff.mp ab).2 x hx
  obtain ⟨c,hc,hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lookup s hs) t ht) u hu)
  obtain ⟨word,source,left,right,last⟩ := of_decide_eq_true hk
  refine ⟨c,hc,word,source,?_⟩
  intro i
  fin_cases i
  · simpa only [left,projection,Set.mem_Icc] using ps
  · simpa only [right,projection,Set.mem_Icc] using pt
  · simpa only [last,projection,Set.mem_Icc] using pu

def readSpan : Reader Span := fun c => do
  let (a,c) ← B16.StressPacket.readRat c
  let (b,c) ← B16.StressPacket.readRat c
  return ((a,b),c)
def readAxisGrid : Reader AxisGrid := fun c => do
  let (v,c) ← readMany B16.StressPacket.readRat 14 c
  let (a,c) ← B16.StressPacket.readRat c
  let (b,c) ← B16.StressPacket.readRat c
  let (l,c) ← B16.StressPacket.readRat c
  let (h,c) ← B16.StressPacket.readRat c
  let (p,c) ← readList readSpan c
  return (⟨v.toArray,a,b,l,h,p⟩,c)
def readGrid : Reader Grid := fun c => do
  let (w,c) ← readMany readNat 8 c
  let (j,c) ← readNat c
  let (v,c) ← readAxisGrid c
  let (t,c) ← readAxisGrid c
  let (u,c) ← readAxisGrid c
  return (⟨w,j,v,t,u⟩,c)

end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseGrid
