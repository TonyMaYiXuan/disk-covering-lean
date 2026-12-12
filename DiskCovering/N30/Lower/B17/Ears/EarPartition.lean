module

public import DiskCovering.N30.Lower.B17.Ears.EarRays

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarPartition
open DiskCovering.N30.Lower.B17.Ears.EarGaps DiskCovering.N30.Lower.B17.Ears.EarRays DiskCovering.N30.Lower.B17.Ears.EarTangent DiskCovering.N30.Lower.B17.Ears.EarBox Exact.Interval

def cap : ℚ := 69967/10^6
def target : ℚ := 67167/20000

def tighter (p : Angles) : Angles :=
  let l : Bounds := ⟨max p.l.lo (p.t.lo-p.h.hi-cap),min p.l.hi (min (p.t.hi-p.h.lo) p.h.hi)⟩
  let h : Bounds := ⟨max p.h.lo (max (p.t.lo-l.hi-cap) l.lo),min p.h.hi (p.t.hi-l.lo)⟩
  ⟨p.t,l,h⟩

theorem tighter_sound (p : Angles) (S : State) (mem : p.has S) : (tighter p).has S := by
  obtain ⟨t,l,h⟩:=mem
  have L0:=l.1
  have L1:=l.2
  have H0:=h.1
  have H1:=h.2
  have T0:=t.1
  have T1:=t.2
  have lnew : (max p.l.lo (p.t.lo-p.h.hi-cap):ℚ)≤S.l := by
    rw [Rat.cast_max,Rat.cast_sub,Rat.cast_sub];apply max_le L0
    exact (by norm_num [cap] at *;linarith only [T0,H1,S.total,S.mRange.2])
  have lhi : S.l≤(min p.l.hi (min (p.t.hi-p.h.lo) p.h.hi):ℚ) := by
    rw [Rat.cast_min,Rat.cast_min,Rat.cast_sub]
    exact le_min L1 (le_min (by linarith only [T1,H0,S.total,S.mRange.1]) (S.sorted.trans H1))
  have hcap : (cap : ℝ) = 69967 / 10 ^ 6 := by norm_num [cap]
  refine ⟨t,⟨lnew,lhi⟩,?_,?_⟩
  · simp only [tighter,Rat.cast_max,Rat.cast_min,Rat.cast_sub]
    refine max_le H0 (max_le ?_ (by push_cast at lnew; exact lnew.trans S.sorted))
    push_cast at lhi
    linarith only [T0,lhi,S.total,S.mRange.2,hcap]
  · simp only [tighter,Rat.cast_max,Rat.cast_min,Rat.cast_sub]
    push_cast at lnew
    exact le_min H1 (by linarith only [T1,lnew,S.mRange.1,S.total])

structure Fee where
  left : Row
  middle : Row
  right : Row
  rest : Row
  deriving DecidableEq,Repr

def Fee.valid (f : Fee) := f.left.check && f.middle.check && f.right.check && f.rest.check

def Fee.base (f : Fee) := f.left.intercept+f.middle.intercept+f.right.intercept+14*f.rest.intercept+f.rest.slope

def Fee.total (f : Fee) (p : Angles) :=
  addBounds (addBounds (addBounds (pointBounds f.base) (scaleBounds p.t (f.middle.slope-f.rest.slope)))
    (scaleBounds p.l (f.left.slope-f.middle.slope))) (scaleBounds p.h (f.right.slope-f.middle.slope))

def Fee.pays (f : Fee) (p : Angles) := decide (2*target<(f.total p).lo)

theorem Fee.sound (f : Fee) (p : Angles) (S : State) (mem : p.has S) (valid : f.valid=true)
    (paid : f.pays p=true) : (target:ℝ)<S.objective := by
  simp only [Fee.valid,Bool.and_eq_true_iff] at valid
  obtain ⟨⟨⟨l,m⟩,r⟩,v⟩:=valid
  have L:=f.left.sound l (by simpa only [show (10:ℝ)^6=1000000 by norm_num] using S.lRange)
  have M:=f.middle.sound m (by simpa only [show (10:ℝ)^6=1000000 by norm_num] using S.mRange)
  have R:=f.right.sound r (by simpa only [show (10:ℝ)^6=1000000 by norm_num] using S.hRange)
  have V:=S.residual f.rest v
  change _≤tariff S.l at L
  change _≤tariff S.m at M
  change _≤tariff S.h at R
  have enclosure:=addBounds_contains (addBounds_contains (addBounds_contains (pointBounds_contains f.base)
    (scaleBounds_contains mem.1 (f.middle.slope-f.rest.slope)))
    (scaleBounds_contains mem.2.1 (f.left.slope-f.middle.slope)))
    (scaleBounds_contains mem.2.2 (f.right.slope-f.middle.slope))
  have positive : 2*(target:ℝ)<((f.total p).lo:ℝ):=by exact_mod_cast of_decide_eq_true paid
  have bound:=enclosure.1
  change ((f.total p).lo:ℝ)≤_ at bound
  dsimp only [Fee.base] at bound
  push_cast at bound
  have mm:=congrArg (fun a : ℝ=>(f.middle.slope:ℝ)*a) S.total
  nlinarith only [V,L,M,R,positive,bound,mm]

inductive Tree where
  | fee (i : Nat)
  | lens (i : Nat)
  | cut (axis : Nat) (at' : ℚ) (l r : Tree)
  deriving Inhabited

def child (p : Angles) (a : Nat) (at' : ℚ) (high : Bool) : Angles :=
  let cut (b : Bounds) := if high then ⟨at',b.hi⟩ else ⟨b.lo,at'⟩
  if a=0 then { p with t:=cut p.t } else if a=1 then { p with l:=cut p.l } else { p with h:=cut p.h }

theorem child_hits (p : Angles) (S : State) (h : p.has S) (a : Nat) (k : ℚ) :
    (child p a k false).has S ∨ (child p a k true).has S := by
  by_cases t : a=0
  · rcases le_total S.t (k:ℝ) with low|high
    · left; simp [child,t,EarRays.Angles.has,Contains,h.1.1,low,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]
    · right; simp [child,t,EarRays.Angles.has,Contains,high,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2]
  · by_cases l : a=1
    · rcases le_total S.l (k:ℝ) with low|high
      · left; simp [child,l,EarRays.Angles.has,Contains,h.1.1,h.1.2,h.2.1.1,low,h.2.2.1,h.2.2.2]
      · right; simp [child,l,EarRays.Angles.has,Contains,h.1.1,h.1.2,high,h.2.1.2,h.2.2.1,h.2.2.2]
    · rcases le_total S.h (k:ℝ) with low|high
      · left; simp [child,t,l,EarRays.Angles.has,Contains,h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1,low]
      · right; simp [child,t,l,EarRays.Angles.has,Contains,h.1.1,h.1.2,h.2.1.1,h.2.1.2,high,h.2.2.2]

def origin : Angles := ⟨⟨0,143634/10^6⟩,⟨0,cap⟩,⟨0,cap⟩⟩
theorem at_origin (S : State) : origin.has S :=
  ⟨⟨by show ((0:ℚ):ℝ)≤S.t; rw [Rat.cast_zero]; linarith only [S.total,S.lRange.1,S.mRange.1,S.hRange.1],
      by simpa only [origin,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using S.tRange⟩,
    by simpa only [origin,Contains,cap,Rat.cast_zero,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using S.lRange,
    by simpa only [origin,Contains,cap,Rat.cast_zero,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using S.hRange⟩

def run (f : Nat→Fee) (z : Nat→Lens) (p : Angles) : Tree → Bool
  | .fee i => (f i).pays (tighter p)
  | .lens i => (z i).covers (tighter p)
  | .cut a k l r => run f z (child (tighter p) a k false) l && run f z (child (tighter p) a k true) r

theorem sound (f : Nat→Fee) (z : Nat→Lens) (fa : ∀i,(f i).valid=true) (za : ∀i,(z i).check=true)
    (S : State) (tree : Tree) {p : Angles} (h : p.has S) (ok : run f z p tree=true) : (target:ℝ)<S.objective := by
  induction tree generalizing p with
  | fee i => exact (f i).sound _ S (tighter_sound _ _ h) (fa i) ok
  | lens i => exact ((z i).excluded _ S (tighter_sound _ _ h) ok (za i)).elim
  | cut a k l r ih jh =>
    obtain ⟨x,y⟩:=Bool.and_eq_true_iff.mp ok
    rcases child_hits _ S (tighter_sound _ _ h) a k with lo|hi
    · exact ih lo x
    · exact jh hi y

end DiskCovering.N30.Lower.B17.Ears.EarPartition
