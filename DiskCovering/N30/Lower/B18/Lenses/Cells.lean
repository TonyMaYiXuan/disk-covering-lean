module

public import DiskCovering.N30.Lower.B18.Lenses.Facing
public import DiskCovering.N30.Lower.B18.Lenses.Windows
public import DiskCovering.N30.Lower.B18.Lenses.Pair.Quotes
meta import DiskCovering.N30.Lower.B18.Lenses.Pair.Quotes
meta import DiskCovering.N30.Lower.B18.Lenses.Facing
meta import DiskCovering.N30.Lower.B18.Lenses.Windows

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensCells
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens Pair.B18Actual.PairLens Exact.Root.IntegerDifferenceClosure

structure End where
  pin : Fin 18
  turns : Int
structure Lens where
  first : End
  last : End
  site : Nat
  legs : Nat
structure Motif where
  left : Lens
  right : Lens
  cost : Nat
structure Box where
  low : Int
  high : Int
  bottom : Int
  top : Int
abbrev Matrix := Array (Array Int)

def upper (M : Matrix) (a b : End) := matrixGet DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensWindows.scale M a.pin b.pin+(b.turns-a.turns)*1000000
def lower (M : Matrix) (a b : End) := -upper M b a
def root (M : Matrix) (w : Motif) : Box :=
  ⟨lower M w.left.first w.left.last,upper M w.left.first w.left.last,
   lower M w.right.first w.right.last,upper M w.right.first w.right.last⟩

def bottom (M : Matrix) (w : Motif) (b : Box) :=
  let l:=lower M
  let a:=w.left.first;let s:=w.left.last;let c:=w.right.first;let f:=w.right.last
  max (max (2*l a c-b.high+b.bottom) (2*l a f-b.high-b.top))
      (max (2*l s c+b.low+b.bottom) (2*l s f+b.low-b.top))

def top (M : Matrix) (w : Motif) (b : Box) :=
  let r:=upper M
  let a:=w.left.first;let s:=w.left.last;let c:=w.right.first;let f:=w.right.last
  min (min (2*r a c-b.low+b.top) (2*r a f-b.low-b.bottom))
      (min (2*r s c+b.high+b.top) (2*r s f+b.high-b.bottom))

theorem quoteCount : motherQuotes.length=52:=by native_decide
def quote (i : Fin 52) := motherQuotes.get (i.cast quoteCount.symm)
theorem quoted (i : Fin 52) : (quote i).check=true:=
  List.all_eq_true.mp all_quotes _ (List.get_mem _ _)

inductive Tree where
  | empty
  | pay (left right : Fin 52) (wrap : Int)
  | offer (left right : Ready) (wrap : Int)
  | cutL (tick : Int) (small large : Tree)
  | cutR (tick : Int) (small large : Tree)

def leafQuotes (M : Matrix) (w : Motif) (b : Box) (l r : Quote) (n : Int) :=
  decide (l.probe.radius=w.left.legs*upperRadiusQ ∧ r.probe.radius=w.right.legs*upperRadiusQ ∧
    (w.cost:ℚ)*upperRadiusQ<l.probe.lower+r.probe.lower ∧
    2000000*l.aperture≤b.low ∧ b.high≤500000 ∧ 2000000*r.aperture≤b.bottom ∧ b.top≤500000 ∧
    4000000*l.direction≤(bottom M w b:ℚ)-2000000*n ∧ 4000000*r.direction≤(bottom M w b:ℚ)-2000000*n ∧
    4000000*l.direction≤2000000*(n+1:ℤ)-(top M w b:ℚ) ∧ 4000000*r.direction≤2000000*(n+1:ℤ)-(top M w b:ℚ))

def Tree.check (M : Matrix) (w : Motif) : Tree → Box → Bool
  | .empty,b=>decide (top M w b<bottom M w b)
  | .pay l r n,b=>leafQuotes M w b (quote l) (quote r) n
  | .offer l r n,b=>leafQuotes M w b l.value r.value n
  | .cutL k l r,b=>l.check M w {b with high:=k} && r.check M w {b with low:=k}
  | .cutR k l r,b=>l.check M w {b with top:=k} && r.check M w {b with bottom:=k}

noncomputable section

def time (x : Fin 18→ℝ) (e : End) := 1000000*(x e.pin+e.turns)
def width (clock : End→ℝ) (l : Lens) := clock l.last-clock l.first
def mid (clock : End→ℝ) (l : Lens) := (clock l.last+clock l.first)/2000000
def half (clock : End→ℝ) (l : Lens) := width clock l/2000000

structure Fits (b : Box) (x y : ℝ) : Prop where
  lo : b.low≤x
  hi : x≤b.high
  lower : b.bottom≤y
  upper : y≤b.top

def Bounds (M : Matrix) (clock : End→ℝ) := ∀a b, clock b-clock a≤(upper M a b:ℝ)

private theorem bounds_lower {M : Matrix} {clock : End→ℝ} (h : Bounds M clock) (a b : End) :
    (lower M a b:ℝ)≤clock b-clock a := by
  dsimp [lower];push_cast;linarith only [h b a]

theorem root_fits {M : Matrix} {clock : End→ℝ} (h : Bounds M clock) (w : Motif) :
    Fits (root M w) (width clock w.left) (width clock w.right) :=
  ⟨bounds_lower h _ _,h _ _,bounds_lower h _ _,h _ _⟩

private theorem middle {M : Matrix} {clock : End→ℝ} (h : Bounds M clock) (w : Motif) (b : Box)
    (s : Fits b (width clock w.left) (width clock w.right)) :
    (bottom M w b:ℝ)≤2000000*(mid clock w.right-mid clock w.left) ∧
    2000000*(mid clock w.right-mid clock w.left)≤(top M w b:ℝ) := by
  obtain ⟨ll,lh,rl,rh⟩:=s
  dsimp [width] at ll lh rl rh
  dsimp only [bottom,top,mid]
  push_cast
  constructor
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · linarith only [bounds_lower h w.left.first w.right.first,lh,rl]
    · linarith only [bounds_lower h w.left.first w.right.last,lh,rh]
    · linarith only [bounds_lower h w.left.last w.right.first,ll,rl]
    · linarith only [bounds_lower h w.left.last w.right.last,ll,rh]
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith only [h w.left.first w.right.first,ll,rh]
    · linarith only [h w.left.first w.right.last,ll,rl]
    · linarith only [h w.left.last w.right.first,lh,rh]
    · linarith only [h w.left.last w.right.last,lh,rl]

structure Realized (clock : End→ℝ) (w : Motif) where
  z : Point
  v : Point
  left : At z (mid clock w.left) (half clock w.left) ((w.left.legs:ℝ)*upperRadius)
  right : At v (mid clock w.right) (half clock w.right) ((w.right.legs:ℝ)*upperRadius)
  distance : length (vsub v z)≤(w.cost:ℝ)*upperRadius

private theorem pay_sound {M : Matrix} {clock : End→ℝ} (valid : Bounds M clock) (w : Motif) (R : Realized clock w)
    (b : Box) (on : Fits b (width clock w.left) (width clock w.right)) (lq rq : Quote)
    (lok : lq.check=true) (rok : rq.check=true) (n : Int) (passed : leafQuotes M w b lq rq n=true) : False := by
  obtain ⟨l,r,paid,ll,lh,rl,rh,dl,dr,el,er⟩:=of_decide_eq_true passed
  have eqL : (lq.probe.radius:ℝ)=(w.left.legs:ℝ)*upperRadius:=by unfold upperRadius; exact_mod_cast l
  have eqR : (rq.probe.radius:ℝ)=(w.right.legs:ℝ)*upperRadius:=by unfold upperRadius; exact_mod_cast r
  have range:=middle valid w b on
  have v1 : (2000000:ℝ)*lq.aperture≤b.low:=by exact_mod_cast ll
  have v2 : (b.high:ℝ)≤500000:=by exact_mod_cast lh
  have v3 : (2000000:ℝ)*rq.aperture≤b.bottom:=by exact_mod_cast rl
  have v4 : (b.top:ℝ)≤500000:=by exact_mod_cast rh
  have p1 : (4000000:ℝ)*lq.direction≤(bottom M w b:ℝ)-2000000*n:=by exact_mod_cast dl
  have p2 : (4000000:ℝ)*rq.direction≤(bottom M w b:ℝ)-2000000*n:=by exact_mod_cast dr
  have p3 : (4000000:ℝ)*lq.direction≤2000000*((n:ℝ)+1)-(top M w b:ℝ):=by exact_mod_cast el
  have p4 : (4000000:ℝ)*rq.direction≤2000000*((n:ℝ)+1)-(top M w b:ℝ):=by exact_mod_cast er
  refine facing_wrapped lq rq lok rok R.z R.v _ _ _ _
    (eqL.symm ▸ R.left) (eqR.symm ▸ R.right) ?_ ?_ ?_ ?_ n ?_ ?_ ?_ ?_ _ R.distance ?_
  · dsimp only [half];linarith only [v1,on.lo]
  · dsimp only [half];linarith only [v2,on.hi]
  · dsimp only [half];linarith only [v3,on.lower]
  · dsimp only [half];linarith only [v4,on.upper]
  · linarith only [p1,range.1]
  · linarith only [p2,range.1]
  · linarith only [p3,range.2]
  · linarith only [p4,range.2]
  · unfold upperRadius; exact_mod_cast paid

theorem tree_sound {M : Matrix} {clock : End→ℝ} (valid : Bounds M clock) (w : Motif) (R : Realized clock w)
    (tree : Tree) (b : Box) (on : Fits b (width clock w.left) (width clock w.right))
    (passed : tree.check M w b=true) : False := by
  induction tree generalizing b with
  | empty=>
    have bad : top M w b<bottom M w b:=of_decide_eq_true passed
    have cut : (top M w b:ℝ)<(bottom M w b:ℝ):=by exact_mod_cast bad
    have midrange:=middle valid w b on
    linarith only [cut,midrange.1,midrange.2]
  | pay i j n=>exact pay_sound valid w R b on (quote i) (quote j) (quoted i) (quoted j) n passed
  | offer l r n=>exact pay_sound valid w R b on l.value r.value l.paid r.paid n passed
  | cutL k l r ihl ihr=>
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp passed
    rcases le_total (width clock w.left) (k:ℝ) with s|s
    · exact ihl {b with high:=k} ⟨on.lo,s,on.lower,on.upper⟩ a
    · exact ihr {b with low:=k} ⟨s,on.hi,on.lower,on.upper⟩ c
  | cutR k l r ihl ihr=>
    obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp passed
    rcases le_total (width clock w.right) (k:ℝ) with s|s
    · exact ihl {b with top:=k} ⟨on.lo,on.hi,on.lower,s⟩ a
    · exact ihr {b with bottom:=k} ⟨on.lo,on.hi,s,on.upper⟩ c

end
end DiskCovering.N30.Lower.B18.Lenses.B18Actual.LensCells
