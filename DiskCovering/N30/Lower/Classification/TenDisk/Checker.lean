module

public import DiskCovering.N30.Lower.NativeKernel
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Basic.Normalization
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TenDisk
open Geometry.Basic (sqNorm)
open scoped BigOperators Classical

export DiskCovering.N30.Lower.NativeKernel.TenDisk (Span Box singleton gap magnitude distanceFloor normCeiling
  Span.lower Span.upper Box.splitX Box.left Box.right)

def _root_.DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.Mem (a : Span) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x ∧ x ≤ (a.hi:ℝ)
def _root_.DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.translate (a : Span) (v : Int) : Span := ⟨v+a.lo,v+a.hi⟩

theorem gap_le {a b : Span} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    ((gap a b : Int):ℝ) ≤ |x-y| := by
  simp only [gap,Int.cast_max,Int.cast_zero,Int.cast_sub]
  exact max_le (abs_nonneg _) (max_le
    ((sub_le_sub hx.1 hy.2).trans (le_abs_self _))
    ((sub_le_sub hy.1 hx.2).trans ((le_abs_self (y-x)).trans_eq (abs_sub_comm y x))))

theorem abs_le_magnitude {a : Span} {x : ℝ} (hx : a.Mem x) :
    |x| ≤ ((magnitude a : Int):ℝ) := by
  simp only [magnitude,← abs_eq_max_neg,Int.cast_max,Int.cast_abs]
  apply abs_le.mpr
  constructor
  · have hh := le_max_left |(a.lo:ℝ)| |(a.hi:ℝ)|
    linarith only [hx.1,neg_abs_le (a.lo:ℝ),hh]
  · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

def _root_.DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem (b : Box) (p : Point) : Prop := b.x.Mem p.1 ∧ b.y.Mem p.2

def zeroBox : Box := ⟨singleton 0,singleton 0⟩

theorem distanceFloor_le {a b : Box} {p q : Point} (hp : a.Mem p) (hq : b.Mem q) :
    ((distanceFloor a b : Int):ℝ) ≤ sqDist p q := by
  have aux {s t : Span} {u v : ℝ} (hu : s.Mem u) (hv : t.Mem v) :
      ((gap s t : Int):ℝ)^2 ≤ (u-v)^2 := by
    have hn : 0 ≤ ((gap s t : Int):ℝ) := by exact_mod_cast (le_max_left 0 _ : 0 ≤ gap s t)
    simpa only [sq_abs] using pow_le_pow_left₀ hn (gap_le hu hv) 2
  simpa only [distanceFloor,Int.cast_add,Int.cast_pow,sqDist] using
    add_le_add (aux hp.1 hq.1) (aux hp.2 hq.2)

theorem norm_le_ceiling {a : Box} {p : Point} (hp : a.Mem p) :
    sqNorm p ≤ ((normCeiling a : Int):ℝ) := by
  have aux {s : Span} {u : ℝ} (hu : s.Mem u) : u^2 ≤ ((magnitude s:Int):ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) (abs_le_magnitude hu) 2
  simpa only [normCeiling,Int.cast_add,Int.cast_pow,sqNorm] using add_le_add (aux hp.1) (aux hp.2)

structure Probe where
  x : Int
  y : Int
  moving : Bool
  weight : Nat

def Probe.point (p : Probe) (shift : ℝ) : Point :=
  (p.x + if p.moving then shift else 0, p.y)
def Probe.enclosure (p : Probe) (s : Span) : Box :=
  ⟨if p.moving then s.translate p.x else singleton p.x, singleton p.y⟩

theorem Probe.mem (p : Probe) {s : Span} {shift : ℝ} (h : s.Mem shift) :
    (p.enclosure s).Mem (p.point shift) := by
  cases p with
  | mk x y m wt =>
    cases m <;> simp [enclosure,point,DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.translate,singleton,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem,DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.Mem] at h ⊢; exact h

def mass (ps : List Probe) : Nat := (ps.map Probe.weight).sum

noncomputable def score (shift : ℝ) (c : Point) : List Probe → Nat
  | [] => 0
  | p::ps => (if sqDist (p.point shift) c ≤ 10000^2 then p.weight else 0) + score shift c ps

def keep (s : Span) (b : Box) (p : Probe) : Bool :=
  decide (distanceFloor (p.enclosure s) b ≤ 10000^2)

theorem score_filter {s : Span} {b : Box} {u : ℝ} {c : Point}
    (hu : s.Mem u) (hc : b.Mem c) (ps : List Probe) :
    score u c (ps.filter (keep s b)) = score u c ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : keep s b p = true
    · simp [h,score,ih]
    · have he : ¬ sqDist (p.point u) c ≤ 10000^2 := by
        intro hp
        apply h
        apply decide_eq_true
        exact_mod_cast (distanceFloor_le (p.mem hu) hc).trans hp
      simp [h,score,ih,he]

theorem score_le_mass (u : ℝ) (c : Point) (ps : List Probe) :
    score u c ps ≤ mass ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (if _ then _ else _) + _ ≤ p.weight + mass ps
    split <;> omega

inductive Mode where | every | small | large

def Mode.Allows : Mode → Point → Prop
  | .every, _ => True
  | .small, c => sqNorm c ≤ 15790^2
  | .large, c => 15790^2 ≤ sqNorm c

def Mode.skip : Mode → Box → Bool
  | .every, _ => false
  | .small, b => decide (15790^2 < distanceFloor b zeroBox)
  | .large, b => decide (normCeiling b < 15790^2)

theorem skip_false {m : Mode} {b : Box} {p : Point}
    (hp : b.Mem p) (hm : m.Allows p) : m.skip b = false := by
  cases m with
  | every => rfl
  | small =>
    have h0 : zeroBox.Mem (0,0) := by norm_num [zeroBox,singleton,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem,DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.Mem]
    have hd := distanceFloor_le hp h0
    simp only [sqDist,sub_zero] at hd
    have hle : distanceFloor b zeroBox ≤ 15790^2 := by exact_mod_cast hd.trans hm
    exact decide_eq_false_iff_not.mpr (not_lt.mpr hle)
  | large =>
    have hle : (15790:Int)^2 ≤ normCeiling b := by exact_mod_cast hm.trans (norm_le_ceiling hp)
    exact decide_eq_false_iff_not.mpr (not_lt.mpr hle)

theorem _root_.DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.split {s : Span} {u : ℝ} (h : s.Mem u) : s.lower.Mem u ∨ s.upper.Mem u := by
  rcases le_total u (s.lower.hi:ℝ) with hh | hh
  · exact .inl ⟨h.1,hh⟩
  · exact .inr ⟨hh,h.2⟩

theorem _root_.DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.split {b : Box} {p : Point} (h : b.Mem p) : b.left.Mem p ∨ b.right.Mem p := by
  cases hX : b.splitX
  · rcases DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.split h.2 with hl | hr
    · exact .inl (by simpa only [Box.left,hX,Bool.false_eq_true,ite_false,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem] using And.intro h.1 hl)
    · exact .inr (by simpa only [Box.right,hX,Bool.false_eq_true,ite_false,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem] using And.intro h.1 hr)
  · rcases DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.split h.1 with hl | hr
    · exact .inl (by simpa only [Box.left,hX,ite_true,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem] using And.intro hl h.2)
    · exact .inr (by simpa only [Box.right,hX,ite_true,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem] using And.intro hr h.2)

def accept (m : Mode) (s : Span) (limit : Nat) : Nat → Box → List Probe → Bool
  | 0, b, ps => m.skip b || decide (mass (ps.filter (keep s b)) ≤ limit)
  | fuel+1, b, ps =>
    if m.skip b then true else
      let qs := ps.filter (keep s b)
      if mass qs ≤ limit then true else
        accept m s limit fuel b.left qs && accept m s limit fuel b.right qs

theorem accept_sound {m : Mode} {s : Span} {limit : Nat} (fuel : Nat)
    {b : Box} {ps : List Probe} {c : Point} {u : ℝ} (h : accept m s limit fuel b ps = true)
    (hc : b.Mem c) (hu : s.Mem u) (hm : m.Allows c) : score u c ps ≤ limit := by
  induction fuel generalizing b ps with
  | zero =>
    have hf := skip_false hc hm
    simp only [accept,hf,Bool.false_or,decide_eq_true_eq] at h
    rw [←score_filter hu hc ps]
    exact (score_le_mass _ _ _).trans h
  | succ n ih =>
    have hf := skip_false hc hm
    simp only [accept,hf,Bool.false_eq_true,ite_false] at h
    rw [←score_filter hu hc ps]
    split at h
    next hmassa => exact (score_le_mass _ _ _).trans hmassa
    next hmassa =>
      have hh := Bool.and_eq_true_iff.mp h
      rcases DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.split hc with hl | hr
      · exact ih hh.1 hl
      · exact ih hh.2 hr

def world : Box := ⟨⟨-36000,36000⟩,⟨-36000,36000⟩⟩

theorem world_mem {p : Point} (hp : sqNorm p ≤ 25800^2) : world.Mem p := by
  dsimp [world,DiskCovering.N30.Lower.NativeKernel.TenDisk.Box.Mem,DiskCovering.N30.Lower.NativeKernel.TenDisk.Span.Mem]
  unfold sqNorm at hp
  norm_num
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg p.2]

export DiskCovering.N30.Lower.NativeKernel.TenDisk (Span.Mem Span.translate Box.Mem Span.split Box.split)

end DiskCovering.N30.Lower.Classification.TenDisk
