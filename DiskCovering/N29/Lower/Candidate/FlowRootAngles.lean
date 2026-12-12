module

public import DiskCovering.N29.Lower.Candidate.FlowRootResponse
public import DiskCovering.Energy.Graph.ClosedTurnGaps
public import DiskCovering.Energy.Analytic.CosineCurvature
meta import DiskCovering.N29.Lower.Candidate.FlowRootResponse
meta import DiskCovering.Energy.Graph.ClosedTurnGaps
meta import DiskCovering.Energy.Analytic.CosineCurvature

@[expose] public section

/-! Whole-interval cosine bounds in the 106 actual rotated reference frames.
Normalized turn gaps may lie on any boundary of the original physical domain. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open DiskCovering.N29.Lower.Candidate.FlowRootData DiskCovering.N29.Lower.Candidate.FlowVariance Exact.Interval
open scoped BigOperators

def capQ : ℚ := 71150021/10^9
def angleScale : ℚ := 10^12
def ranges := rangePayload.decode.getD #[]
def frames := framePayload.decode.getD #[]
def lengths := lengthPayload.decode.getD #[]

def reference (e : Edge) : Anchor := ⟨(frames.getD (2*e.val) 0).toNat%17,by omega⟩
def rotation (e : Edge) : Fin 16 := ⟨(frames.getD (2*e.val+1) 0).toNat%16,by omega⟩
def frameIndex (e : Edge) (q : Fin 4) : Fin 64 := ⟨(rotation e).val+16*q.val,by
  have hr := (rotation e).isLt
  omega⟩
def gapCount (i j : Anchor) : Anchor := j-i
def lowerTurn (k : Anchor) : ℚ := max 0 (1-(17-(k.val:ℚ))*capQ)
def upperTurn (k : Anchor) : ℚ := min 1 (k.val*capQ)
def offTurn (t : Fin 64) : ℚ := t.val/64
def cosineBox (k : Anchor) (t : Fin 64) : Bounds :=
  let ix := 2*(k.val*64+t.val)
  ⟨(ranges.getD ix 0:ℚ)/angleScale,(ranges.getD (ix+1) 0:ℚ)/angleScale⟩
def lengthCap (e : Edge) : ℚ := (lengths.getD e.val 0:ℚ)/angleScale

def tile (lo hi b : ℚ) (n : Int) : Bool :=
  let l := max 0 (lo-n)
  let u := min 1 (hi-n)
  if l ≤ u then Energy.Analytic.CosineCurvature.check l u b else true

def whole (lo hi b : ℚ) : Bool :=
  decide (-1 ≤ lo ∧ hi ≤ 2) && tile lo hi b (-1) && tile lo hi b 0 && tile lo hi b 1
def rangeCheck (k : Anchor) (t : Fin 64) : Bool :=
  let lo := lowerTurn k-offTurn t
  let hi := upperTurn k-offTurn t
  let b := cosineBox k t
  whole lo hi b.lo && whole (lo+1/2) (hi+1/2) (-b.hi)

theorem ranges_checked : (∀ k t,rangeCheck k t=true) ∧
    (frames.size=212 ∧ ranges.size=2*17*64 ∧ lengths.size=106) ∧
    (∀ e, ((reference e).val:Int)=frames.getD (2*e.val) 0 ∧
      ((rotation e).val:Int)=frames.getD (2*e.val+1) 0) := by native_decide

private theorem tile_lower {lo hi b : ℚ} {n : Int} (h : tile lo hi b n=true)
    {x : ℝ} (hx : (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ)) (hn : (n:ℝ) ≤ x ∧ x ≤ (n:ℝ)+1) :
    (b:ℝ) ≤ Real.cos (2*Real.pi*x) := by
  have low : (max 0 (lo-n) : ℚ) ≤ min 1 (hi-n) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact max_le (le_min (by norm_num) (by linarith [hx.2,hn.1]))
      (le_min (by linarith [hx.1,hn.2]) (by linarith [hx.1,hx.2]))
  have hc : Energy.Analytic.CosineCurvature.check (max 0 (lo-n)) (min 1 (hi-n)) b = true := by
    simpa [tile,low] using h
  have ht : ((max 0 (lo-n):ℚ):ℝ) ≤ x-(n:ℝ) ∧ x-(n:ℝ) ≤ ((min 1 (hi-n):ℚ):ℝ) := by
    push_cast
    exact ⟨max_le (by linarith [hn.1]) (by linarith [hx.1]),
      le_min (by linarith [hn.2]) (by linarith [hx.2])⟩
  have v := Energy.Analytic.CosineCurvature.check_sound _ _ _ hc ht
  rwa [show 2*Real.pi*(x-(n:ℝ))=2*Real.pi*x-n*(2*Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi] at v

private theorem whole_lower {lo hi b : ℚ} (h : whole lo hi b=true) {x : ℝ}
    (hx : (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ)) : (b:ℝ) ≤ Real.cos (2*Real.pi*x) := by
  simp only [whole,Bool.and_eq_true,decide_eq_true_eq] at h
  have lo' : (-1:ℝ) ≤ lo := by exact_mod_cast h.1.1.1.1
  have hi' : (hi:ℝ) ≤ 2 := by exact_mod_cast h.1.1.1.2
  by_cases hn : x ≤ 0
  · apply tile_lower h.1.1.2 hx
    constructor <;> norm_num <;> linarith [hx.1]
  · by_cases ho : x ≤ 1
    · apply tile_lower h.1.2 hx
      constructor <;> norm_num <;> linarith
    · apply tile_lower h.2 hx
      constructor <;> norm_num <;> linarith [hx.2]

theorem cosine_enclosure (k : Anchor) (t : Fin 64) (x : ℝ)
    (hx : (lowerTurn k:ℝ) ≤ x ∧ x ≤ (upperTurn k:ℝ)) :
    Contains (cosineBox k t) (Real.cos (2*Real.pi*(x-(offTurn t:ℝ)))) := by
  have h := Bool.and_eq_true_iff.mp (ranges_checked.1 k t)
  have h0 : (((lowerTurn k-offTurn t):ℚ):ℝ) ≤ x-(offTurn t:ℝ) ∧
      x-(offTurn t:ℝ) ≤ (((upperTurn k-offTurn t):ℚ):ℝ) := by push_cast; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h1 : (((lowerTurn k-offTurn t+1/2):ℚ):ℝ) ≤ (x-(offTurn t:ℝ))+1/2 ∧
      (x-(offTurn t:ℝ))+1/2 ≤ (((upperTurn k-offTurn t+1/2):ℚ):ℝ) := by
    push_cast; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have v := whole_lower h.2 h1
  rw [show 2*Real.pi*(x-(offTurn t:ℝ)+1/2)=2*Real.pi*(x-(offTurn t:ℝ))+Real.pi by ring,
    Real.cos_add_pi] at v
  exact ⟨whole_lower h.1 h0,by push_cast at v; linarith⟩

def withinArc (a b j : Anchor) : Bool :=
  if a ≤ b then decide (a ≤ j ∧ j < b) else decide (a ≤ j ∨ j < b)

private theorem counts : ∀ a b : Anchor,
    (∑ j : Anchor, if withinArc a b j then (1:Nat) else 0) = (gapCount a b).val ∧
    (∑ j : Anchor, if withinArc a b j then (0:Nat) else 1) = 17-(gapCount a b).val := by
  native_decide

noncomputable def arcTurns (g : Anchor → ℝ) (a b : Anchor) : ℝ :=
  ∑ j, if withinArc a b j then g j else 0

theorem arc_turn_bounds (g : Anchor → ℝ) (hs : ∑ j, g j=1)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ (capQ:ℝ)) (a b : Anchor) :
    (lowerTurn (gapCount a b):ℝ) ≤ arcTurns g a b ∧
      arcTurns g a b ≤ (upperTurn (gapCount a b):ℝ) := by
  let B : ℝ := ∑ j, if withinArc a b j then 0 else g j
  have hsum : arcTurns g a b+B=1 := by
    rw [← hs]; dsimp [arcTurns,B]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; split <;> simp_all
  have a0 : 0 ≤ arcTurns g a b := Finset.sum_nonneg fun j _ => by
    split <;> simp_all []
  have b0 : 0 ≤ B := Finset.sum_nonneg fun j _ => by split <;> simp_all []
  have nc (q : Anchor) : (q.val:ℝ) ≤ 17 := by exact_mod_cast q.isLt.le
  have ha : arcTurns g a b ≤ ((gapCount a b).val:ℝ)*(capQ:ℝ) := by
    calc
      _ ≤ ∑ j : Anchor, ((if withinArc a b j then 1 else 0 : Nat):ℝ)*(capQ:ℝ) := by
        apply Finset.sum_le_sum; intro j _; split <;> simp_all []
      _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,(counts a b).1]
  have hb : B ≤ (17-((gapCount a b).val:ℝ))*(capQ:ℝ) := by
    calc
      _ ≤ ∑ j : Anchor, ((if withinArc a b j then 0 else 1 : Nat):ℝ)*(capQ:ℝ) := by
        apply Finset.sum_le_sum; intro j _; split <;> simp_all []
      _ = _ := by
        rw [← Finset.sum_mul,← Nat.cast_sum,(counts a b).2,Nat.cast_sub (by omega)]
        norm_num
  simp only [lowerTurn,upperTurn,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,
    Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast]
  push_cast
  exact ⟨max_le a0 (by linarith),le_min (by linarith) ha⟩

noncomputable def lifted (base : ℝ) (g : Anchor → ℝ) (i : Anchor) : ℝ :=
  base+2*Real.pi*Energy.Graph.Exact.ClosedTurnGaps.prefixSum g i.val

private theorem arc_prefix (g : Anchor → ℝ) (hs : ∑ j, g j=1) (a b : Anchor) :
    arcTurns g a b =
      Energy.Graph.Exact.ClosedTurnGaps.prefixSum g b.val-Energy.Graph.Exact.ClosedTurnGaps.prefixSum g a.val+
      if a ≤ b then 0 else 1 := by
  have he (j : Anchor) : (if withinArc a b j then g j else 0) =
      (if j.val<b.val then g j else 0)-(if j.val<a.val then g j else 0)+
      (if a ≤ b then 0 else g j) := by
    simp only [withinArc, Fin.le_def, Fin.lt_def]
    by_cases h : a.val ≤ b.val <;> simp only [h, ite_true, ite_false, decide_eq_true_eq] <;>
      split_ifs <;> first | omega | ring
  unfold arcTurns Energy.Graph.Exact.ClosedTurnGaps.prefixSum
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  split_ifs <;> simp_all

theorem projection_angle (g : Anchor → ℝ) (hs : ∑ j, g j=1)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ (capQ:ℝ)) (base : ℝ) (e : Edge) (q : Fin 4) (j : Anchor) :
    Contains (cosineBox (gapCount (reference e) j) (frameIndex e q))
      (Real.cos (lifted base g j-lifted base g (reference e)-2*Real.pi*(offTurn (frameIndex e q):ℝ))) := by
  have h := cosine_enclosure _ (frameIndex e q) _ (arc_turn_bounds g hs hg (reference e) j)
  rw [arc_prefix g hs] at h
  by_cases eq : reference e ≤ j
  · simp only [eq,ite_true,add_zero] at h
    convert h using 2; dsimp [lifted]; ring
  · simp only [eq,ite_false] at h
    have id : 2*Real.pi*(Energy.Graph.Exact.ClosedTurnGaps.prefixSum g j.val-Energy.Graph.Exact.ClosedTurnGaps.prefixSum g (reference e).val+
        1-(offTurn (frameIndex e q):ℝ)) =
        (lifted base g j-lifted base g (reference e)-2*Real.pi*(offTurn (frameIndex e q):ℝ))+2*Real.pi := by
      dsimp [lifted]; ring
    simpa only [id,Real.cos_add_two_pi] using h

end DiskCovering.N29.Lower.Candidate.FlowRoot
