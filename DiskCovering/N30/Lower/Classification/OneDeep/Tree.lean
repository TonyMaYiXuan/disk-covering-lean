module

public import DiskCovering.N30.Lower.Classification.ProtectedCore

public import DiskCovering.N30.Lower.Classification.TenDisk.Checker

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification.TenDisk
open scoped BigOperators Classical

def hull (a b : DiskCovering.N30.Lower.Classification.TenDisk.Box) : DiskCovering.N30.Lower.Classification.TenDisk.Box :=
  ⟨⟨min a.x.lo b.x.lo,max a.x.hi b.x.hi⟩,⟨min a.y.lo b.y.lo,max a.y.hi b.y.hi⟩⟩

theorem in_hull (a b : DiskCovering.N30.Lower.Classification.TenDisk.Box) {p : Point} (h : a.Mem p ∨ b.Mem p) : (hull a b).Mem p := by
  simp only [TenDisk.Box.Mem,TenDisk.Span.Mem,hull,Int.cast_min,Int.cast_max]
  rcases h with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩ | ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  · exact ⟨⟨(min_le_left _ _).trans hx0,hx1.trans (le_max_left _ _)⟩,
      ⟨(min_le_left _ _).trans hy0,hy1.trans (le_max_left _ _)⟩⟩
  · exact ⟨⟨(min_le_right _ _).trans hx0,hx1.trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans hy0,hy1.trans (le_max_right _ _)⟩⟩

inductive Tree where
  | leaf (bounds : DiskCovering.N30.Lower.Classification.TenDisk.Box) (p : Probe)
  | join (bounds : DiskCovering.N30.Lower.Classification.TenDisk.Box) (quantity : Nat) (left right : Tree)

def Tree.box : Tree → DiskCovering.N30.Lower.Classification.TenDisk.Box
  | .leaf b _ | .join b _ _ _ => b

def Tree.total : Tree → Nat
  | .leaf _ p => p.weight
  | .join _ n _ _ => n

def Tree.rows : Tree → List Probe
  | .leaf _ p => [p]
  | .join _ _ l r => l.rows ++ r.rows

def makeNode (l r : Tree) : Tree := .join (hull l.box r.box) (l.total+r.total) l r

def maxSquareGap (a b : Span) : Int := (max (a.hi-b.lo) (b.hi-a.lo))^2

def insideBudget (a b : DiskCovering.N30.Lower.Classification.TenDisk.Box) : Bool :=
  decide (maxSquareGap a.x b.x + maxSquareGap a.y b.y ≤ 10000^2)

def upper (b : DiskCovering.N30.Lower.Classification.TenDisk.Box) : Tree → Nat
  | .leaf v p => if 10000^2 < distanceFloor v b then 0 else p.weight
  | .join v n l r => if 10000^2 < distanceFloor v b then 0
      else if insideBudget v b then n else upper b l+upper b r

theorem score_append (u : ℝ) (p : Point) (xs ys : List Probe) :
    score u p (xs++ys) = score u p xs+score u p ys := by
  induction xs with
  | nil => simp [score]
  | cons h xs ih => simp only [List.cons_append,score,ih,Nat.add_assoc]

structure Sound (s : Span) (t : Tree) : Prop where
  encloses : ∀ p ∈ t.rows, ∀ u : ℝ, s.Mem u → t.box.Mem (p.point u)
  count : t.total = mass t.rows
  bounds : ∀ (b : DiskCovering.N30.Lower.Classification.TenDisk.Box) (c : Point) (u : ℝ), b.Mem c → s.Mem u →
    score u c t.rows ≤ upper b t

theorem score_zero {s : Span} {ps : List Probe} {b v : DiskCovering.N30.Lower.Classification.TenDisk.Box}
    (hen : ∀ p ∈ ps, ∀ u : ℝ, s.Mem u → v.Mem (p.point u))
    {c : Point} {u : ℝ} (hc : b.Mem c) (hu : s.Mem u)
    (hfar : 10000^2 < distanceFloor v b) : score u c ps=0 := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    have hf : (10000:ℝ)^2 < (distanceFloor v b : ℝ) := by exact_mod_cast hfar
    have hd := distanceFloor_le (hen p List.mem_cons_self u hu) hc
    simp only [score,ite_eq_right (hf.trans_le hd).not_ge,zero_add]
    exact ih (fun x hx => hen x (List.mem_cons_of_mem _ hx))

theorem leaf_sound (s : Span) (p : Probe) : Sound s (.leaf (p.enclosure s) p) := by
  have henc : ∀ v ∈ [p], ∀ u : ℝ, s.Mem u → (p.enclosure s).Mem (v.point u) := by
    intro v hv u hu
    have heq : v = p := List.mem_singleton.mp hv
    subst v
    exact p.mem hu
  refine ⟨henc,by simp [Tree.total,Tree.rows,mass],?_⟩
  intro b c u hc hu
  dsimp only [upper,Tree.rows]
  split
  next hfar => exact (score_zero henc hc hu hfar).le
  next => simpa [mass] using score_le_mass u c [p]

theorem join_sound {s : Span} {l r : Tree} (hl : Sound s l) (hr : Sound s r) :
    Sound s (makeNode l r) := by
  have he : ∀ p ∈ l.rows++r.rows, ∀ u : ℝ, s.Mem u → (hull l.box r.box).Mem (p.point u) := by
    intro p hp u hu
    exact in_hull _ _ ((List.mem_append.mp hp).imp (fun h => hl.encloses p h u hu)
      (fun h => hr.encloses p h u hu))
  have hh : l.total+r.total=mass (l.rows++r.rows) := by simp [hl.count,hr.count,mass]
  refine ⟨he,hh,?_⟩
  intro b c u hc hu
  dsimp only [makeNode,upper,Tree.rows]
  split
  next hfar => exact (score_zero he hc hu hfar).le
  next =>
    split
    next => exact (score_le_mass _ _ _).trans hh.ge
    next => rw [score_append]; exact Nat.add_le_add (hl.bounds b c u hc hu) (hr.bounds b c u hc hu)

def build (s : Span) (row : Nat → Probe) : (height start : Nat) → Tree
  | 0,i => .leaf ((row i).enclosure s) (row i)
  | h+1,i => makeNode (build s row h i) (build s row h (i+2^h))

theorem build_sound (s : Span) (row : Nat → Probe) (height i : Nat) :
    Sound s (build s row height i) := by
  induction height generalizing i with
  | zero => exact leaf_sound _ _
  | succ h ih => exact join_sound (ih i) (ih (i+2^h))

def world : DiskCovering.N30.Lower.Classification.TenDisk.Box := ⟨⟨-46000,46000⟩,⟨-46000,46000⟩⟩

theorem world_mem {p : Point} (h : sqNorm p ≤ 45863^2) : world.Mem p := by
  dsimp [world,TenDisk.Box.Mem,TenDisk.Span.Mem]
  unfold sqNorm at h
  norm_num
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]

def check (forest : List Tree) (threshold : Int) (limit : Nat) : Nat → DiskCovering.N30.Lower.Classification.TenDisk.Box → Bool
  | fuel,b =>
    if normCeiling b < threshold^2 then true
    else if (forest.map (upper b)).sum ≤ limit then true
    else match fuel with
      | 0 => false
      | n+1 => check forest threshold limit n b.left && check forest threshold limit n b.right

def rows (f : List Tree) : List Probe := f.flatMap Tree.rows

theorem score_upper {s : Span} {f : List Tree} (hf : ∀ t∈f, Sound s t) (b : DiskCovering.N30.Lower.Classification.TenDisk.Box)
    (c : Point) (u : ℝ) (hc : b.Mem c) (hu : s.Mem u) :
    score u c (rows f) ≤ (f.map (upper b)).sum := by
  induction f with
  | nil => simp [rows,score]
  | cons t ts ih =>
    simp only [rows,List.flatMap_cons,score_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add ((hf t List.mem_cons_self).bounds b c u hc hu)
      (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

theorem check_sound {s : Span} {f : List Tree} (hf : ∀ t∈f, Sound s t)
    {threshold : Int} {limit : Nat} (fuel : Nat) {b : DiskCovering.N30.Lower.Classification.TenDisk.Box}
    {c : Point} {u : ℝ} (hc : b.Mem c) (hu : s.Mem u) (h : (threshold:ℝ)^2 ≤ sqNorm c)
    (hcheck : check f threshold limit fuel b=true) : score u c (rows f) ≤ limit := by
  have hs (v : DiskCovering.N30.Lower.Classification.TenDisk.Box) (hv : v.Mem c) : ¬ normCeiling v < threshold^2 := by
    exact not_lt.mpr (by exact_mod_cast h.trans (norm_le_ceiling hv))
  induction fuel generalizing b with
  | zero =>
    exact (score_upper hf b c u hc hu).trans (by simpa [check,hs b hc] using hcheck)
  | succ n ih =>
    simp only [check,ite_eq_right (hs b hc)] at hcheck
    split at hcheck
    next hle => exact (score_upper hf b c u hc hu).trans hle
    next =>
      rcases TenDisk.Box.split hc with hleft | hright
      · exact ih hleft (Bool.and_eq_true_iff.mp hcheck).1
      · exact ih hright (Bool.and_eq_true_iff.mp hcheck).2

end DiskCovering.N30.Lower.Classification.OneDeep
