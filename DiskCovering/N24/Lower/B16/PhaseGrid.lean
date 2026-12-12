module

public import DiskCovering.N24.Lower.B16.PhaseDomain

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseGrid
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseDomain Exact.Certificate.CompactStream DiskCovering.Exact.Interval.AffineBound DiskCovering.N24.Lower.Exact.AffineReplay
open scoped BigOperators

abbrev Span := ℚ × ℚ

def bands : ℚ → ℚ → List Span → Bool
  | _,_,[] => false
  | l,u,s::ss => decide (s.1=l ∧ s.1≤s.2 ∧ s.2≤u) &&
      (if ss.isEmpty then decide (s.2=u) else bands s.2 u ss)

theorem bands_cover {ss : List Span} {l u : ℚ} (h : bands l u ss=true)
    {t : ℝ} (ht : t∈Set.Icc (l:ℝ) (u:ℝ)) :
    ∃ s∈ss,t∈Set.Icc (s.1:ℝ) (s.2:ℝ) := by
  induction ss generalizing l with
  | nil => simp [bands] at h
  | cons s ss ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lft,_,_⟩ := of_decide_eq_true a
    by_cases mid : t≤(s.2:ℝ)
    · exact ⟨s,List.mem_cons_self ..,by simpa [lft] using ht.1,mid⟩
    · cases ss with
      | nil =>
        have last : s.2=u := of_decide_eq_true (by simpa using b : decide (s.2=u)=true)
        exact False.elim (mid (by simpa [last] using ht.2))
      | cons a as =>
        obtain ⟨v,hv,hit⟩ := ih (by simpa using b) ⟨(lt_of_not_ge mid).le,ht.2⟩
        exact ⟨v,List.mem_cons_of_mem _ hv,hit⟩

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

def baseCell : Cell := ⟨[],0,[],#[],true,0,#[],#[]⟩
def linear (a : AxisGrid) (reverse : Bool) (i : Axis) : ℚ :=
  if reverse then -a.vec.getD i.val 0 else a.vec.getD i.val 0

def projectionDual (a : AxisGrid) (reverse : Bool) : PriceCode 15 36 :=
  .explicit (fun j =>
    let median := if reverse then a.highMedian else a.lowMedian
    let v := (∑ i : Axis, if j.val / 2 ≤ i.val then linear a reverse i else 0) - median
    if 32≤j.val then 0 else if j.val%2=0 then max 0 v else max 0 (-v))

def sidePaid (a : AxisGrid) (reverse : Bool) :=
  let g := fun i => DiskCovering.Exact.Interval.pointBounds (linear a reverse i)
  DiskCovering.Exact.Interval.AffineBound.value (sys baseCell) (propose (sys baseCell) g (projectionDual a reverse))
def AxisGrid.check (a : AxisGrid) :=
  bands a.low a.high a.pieces &&
    decide (a.vec.size=15 ∧ a.low≤sidePaid a false ∧ -a.high≤sidePaid a true)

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

def «matches» (g : Grid) (s t : Span) (c : Cell) :=
  decide (c.word=g.word ∧ c.source=g.index ∧
    channel c 0=⟨g.first.vec,s.1,s.2⟩ ∧ channel c 1=⟨g.second.vec,t.1,t.2⟩)

def check (g : Grid) (rows : List Cell) := (g.first.check && g.second.check) &&
  g.first.pieces.all (fun s => g.second.pieces.all (fun t => rows.any («matches» g s t)))

theorem cover (g : Grid) (rows : List Cell) (h : check g rows=true) (x : Axis → ℝ)
    (hx : (sys baseCell).Holds x) :
    ∃ c∈rows,c.word=g.word ∧ c.source=g.index ∧ Projected c x := by
  obtain ⟨ab,lookup⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s,hs,ps⟩ := projection_mem g.first (Bool.and_eq_true_iff.mp ab).1 x hx
  obtain ⟨t,ht,pt⟩ := projection_mem g.second (Bool.and_eq_true_iff.mp ab).2 x hx
  obtain ⟨c,hc,hk⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp lookup s hs) t ht)
  obtain ⟨word,source,left,right⟩ := of_decide_eq_true hk
  refine ⟨c,hc,word,source,?_⟩
  intro i
  fin_cases i
  · simpa only [left, projection, Set.mem_Icc] using ps
  · simpa only [right, projection, Set.mem_Icc] using pt

theorem cover_original {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (g : Grid) (rows : List Cell) (h : check g rows=true) :
    ∃ c∈rows,c.word=g.word ∧ c.source=g.index ∧ Projected c (x D hb) := by
  apply cover g rows h
  apply physical_system D hb baseCell hu
  intro k
  simp [baseCell,channel,DiskCovering.Exact.Interval.AffineBound.dot]

def readSpan : Reader Span := fun c => do
  let (a,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (b,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  return ((a,b),c)
def readAxisGrid : Reader AxisGrid := fun c => do
  let (v,c) ← readMany DiskCovering.N24.Lower.B16.StressPacket.readRat 15 c
  let (a,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (b,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (l,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (h,c) ← DiskCovering.N24.Lower.B16.StressPacket.readRat c
  let (p,c) ← readList readSpan c
  return (⟨v.toArray,a,b,l,h,p⟩,c)
def readGrid : Reader Grid := fun c => do
  let (w,c) ← readMany readNat 7 c
  let (j,c) ← readNat c
  let (v,c) ← readAxisGrid c
  let (t,c) ← readAxisGrid c
  return (⟨w,j,v,t⟩,c)

end DiskCovering.N24.Lower.B16.PhaseGrid
