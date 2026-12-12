module

public import DiskCovering.N30.Lower.B18.K10.Ears.ArcPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChord

structure Bounds where
  lo : ℚ
  hi : ℚ
  fee : ℚ
  deriving Inhabited
inductive Tree where
  | terminal (b : Bounds)
  | node (b : Bounds) (left right : Tree)
  deriving Inhabited
def top : Tree→Bounds
  | .terminal b | .node b _ _=>b
def hull (a b : Bounds) : Bounds:=⟨min a.lo b.lo,max a.hi b.hi,max a.fee b.fee⟩
def make (l r : Tree):Tree:=.node (hull (top l) (top r)) l r
def build : Nat→ℚ→ℚ→Tree
  | 0,l,r=>.terminal ⟨bottomSq l,topSq r,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice.top l r⟩
  | k+1,l,r=>let m:=(l+r)/2;make (build k l m) (build k m r)

def paid (b : Bounds) (l r a : ℚ) := decide (r<b.lo ∨ b.hi<l ∨ b.fee≤a)
def query (l r a : ℚ) : Tree→Bool
  | .terminal b=>paid b l r a
  | .node b s t=>paid b l r a || (query l r a s && query l r a t)

/-- All 8,192 intervals use the same squared half-chord and the same two possible
apex prices. The immutable tree may be shared by every radial cell. -/
def bank:=build 13 0 1.571
attribute [irreducible] bank
def accepted (l r a : ℚ):=query l r a bank || DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice.check l r a 18 0 1.571

noncomputable section
structure Fits (b : Bounds) (x y : ℝ) : Prop where
  low : (b.lo:ℝ)≤x
  high : x≤(b.hi:ℝ)
  charge : y≤(b.fee:ℝ)
inductive Located (x y : ℝ) : Tree→Prop
  | terminal {b : Bounds} (loc : Fits b x y) : Located x y (.terminal b)
  | left {s t : Tree} (loc : Located x y s) : Located x y (make s t)
  | right {s t : Tree} (loc : Located x y t) : Located x y (make s t)

theorem bounds {x y : ℝ} {t : Tree} (path : Located x y t) : Fits (top t) x y:=by
  induction path with
  | terminal h=>exact h
  | left p ih=>
    refine ⟨?_,?_,?_⟩ <;> simp only [make,top,hull,Rat.cast_min,Rat.cast_max]
    · exact (min_le_left _ _).trans ih.low
    · exact ih.high.trans (le_max_left _ _)
    · exact ih.charge.trans (le_max_left _ _)
  | right p ih=>
    refine ⟨?_,?_,?_⟩ <;> simp only [make,top,hull,Rat.cast_min,Rat.cast_max]
    · exact (min_le_right _ _).trans ih.low
    · exact ih.high.trans (le_max_right _ _)
    · exact ih.charge.trans (le_max_right _ _)

theorem leaf {x y : ℝ} {b : Bounds} {l r a : ℚ} (fit : Fits b x y)
    (lo:(l:ℝ)≤x) (hi:x≤(r:ℝ)) (h:paid b l r a=true) : y≤(a:ℝ):=by
  rcases of_decide_eq_true h with no|no|ok
  · exact ((not_lt_of_ge (fit.low.trans hi)) (Rat.cast_lt.mpr no)).elim
  · exact ((not_lt_of_ge (lo.trans fit.high)) (Rat.cast_lt.mpr no)).elim
  · exact fit.charge.trans (Rat.cast_le.mpr ok)

theorem chosen {x y : ℝ} {t : Tree} (path : Located x y t) (l r a : ℚ)
    (lo:(l:ℝ)≤x) (hi:x≤(r:ℝ)) (ok:query l r a t=true):y≤(a:ℝ):=by
  induction path with
  | terminal p=>exact leaf p lo hi ok
  | @left s t p ih=>
    rcases Bool.or_eq_true_iff.mp ok with topPaid|sub
    · exact leaf (bounds (Located.left (t:=t) p)) lo hi topPaid
    · exact ih (Bool.and_eq_true_iff.mp sub).1
  | @right s t p ih=>
    rcases Bool.or_eq_true_iff.mp ok with topPaid|sub
    · exact leaf (bounds (Located.right (s:=s) p)) lo hi topPaid
    · exact ih (Bool.and_eq_true_iff.mp sub).2

theorem cover (d : ℝ) (d0:0≤d) (d1:d≤1) (k : Nat) (l u : ℚ) (l0 : 0≤l)
    (low:(l:ℝ)≤Real.arcsin d) (high:Real.arcsin d≤(u:ℝ)) :
    Located (d^2) (chordCapacity (price:ℝ) d) (build k l u):=by
  induction k generalizing l u with
  | zero=>
    have sin:=Real.sin_arcsin (by linarith only [d0] : -1≤d) d1
    have z:=angles (Real.arcsin_nonneg.mpr d0) (Real.arcsin_le_pi_div_two _) l0 low high
    rw [sin] at z
    apply Located.terminal
    refine ⟨z.1,z.2,?_⟩
    rw [endpoints d (price:ℝ) d0 d1]
    exact inside low high
  | succ k ih=>
    let m:=(l+u)/2
    have ord:l≤u:=Rat.cast_le.mp (low.trans high)
    rcases le_total (Real.arcsin d) (m:ℝ) with below|above
    · exact Located.left (ih l m l0 low below)
    · exact Located.right (ih m u (by dsimp [m];linarith only [ord,l0]) above high)

theorem sound (l r a : ℚ) (ok:accepted l r a=true) (d : ℝ) (d0:0≤d) (d1:d≤1)
    (low:(l:ℝ)≤d^2) (high:d^2≤(r:ℝ)) : chordCapacity (price:ℝ) d≤(a:ℝ):=by
  have p0:((0:ℚ):ℝ)≤Real.arcsin d:=by simpa using Real.arcsin_nonneg.mpr d0
  have p1:Real.arcsin d≤((1.571:ℚ):ℝ):=by push_cast;linarith only [Real.arcsin_le_pi_div_two d,Real.pi_lt_d6]
  rcases Bool.or_eq_true_iff.mp ok with fast|exactPay
  · have loc:=cover d d0 d1 13 0 1.571 (by decide) p0 p1
    unfold bank at fast
    exact chosen loc l r a low high fast
  · exact DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice.sound l r a 18 0 1.571 exactPay d d0 d1 low high (by decide) p0 p1

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas
