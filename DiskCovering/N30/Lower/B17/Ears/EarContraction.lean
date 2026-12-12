module

public import DiskCovering.N30.Lower.B17.Ears.EarBox

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.EarContraction
open Root (radius)
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.N30.Lower.B17.Ears.EarBox DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Exact.Interval

structure Domain where
  left : Box
  right : Box
  a : Box
  b : Box
  radius : ℚ
  sine : ℚ
  wall : ℚ
  deriving DecidableEq, Repr

/-- An ear with common middle owner and witness in the same local frame. -/
structure Realizes (D : Domain) (o w : Point) where
  left : Point
  right : Point
  a : Point
  b : Point
  leftIn : Has D.left left
  rightIn : Has D.right right
  aIn : Has D.a a
  bIn : Has D.b b
  aRod : sqDist o a≤(D.radius:ℝ)^2
  bRod : sqDist o b≤(D.radius:ℝ)^2
  wRod : sqDist o w≤(D.radius:ℝ)^2
  radial : sqNorm o≤(D.wall:ℝ)^2
  wall_nonneg : 0≤D.wall
  minimum : D.radius<D.sine → ((D.sine-D.radius:ℚ):ℝ)^2≤sqDist o w
  leftRod : sqDist a w≠0 → sqDist o (DiskCovering.N30.Lower.B17.Ears.EarMirror.image a w left)≤(D.radius:ℝ)^2
  rightRod : sqDist b w≠0 → sqDist o (DiskCovering.N30.Lower.B17.Ears.EarMirror.image b w right)≤(D.radius:ℝ)^2

def reflected (w a q : Box) : List Box := if 0<(den a w).lo then [image a w q] else []

def centers (D : Domain) (w : Box) :=
  [D.a,D.b,w] ++ reflected w D.a D.left ++ reflected w D.b D.right

def owner (D : Domain) : Box := ⟨⟨-D.wall,D.wall⟩,⟨-D.wall,D.wall⟩⟩

theorem initial {D : Domain} {o w : Point} (H : Realizes D o w) : Has (owner D) o := by
  have nn : (0:ℝ)≤D.wall:=by exact_mod_cast H.wall_nonneg
  have co (u v : ℝ) (h : u^2+v^2≤(D.wall:ℝ)^2) : Contains ⟨-D.wall,D.wall⟩ u := by
    have au : |u|≤(D.wall:ℝ):=by
      apply (sq_le_sq₀ (abs_nonneg u) nn).mp
      rw [sq_abs]
      nlinarith only [h,sq_nonneg v]
    simpa only [Contains,Rat.cast_neg] using abs_le.mp au
  exact ⟨co o.1 o.2 H.radial,co o.2 o.1 (by simpa only [sqNorm,add_comm] using H.radial)⟩

theorem reflected_sound {w a z : Box} {q p s o : Point} {r : ℚ} (hw : Has w q)
    (ha : Has a p) (hz : Has z s) (rod : sqDist p q≠0 → sqDist o (DiskCovering.N30.Lower.B17.Ears.EarMirror.image p q s)≤(r:ℝ)^2) :
    ∀ b∈reflected w a z,∃ v,Has b v ∧ sqDist o v≤(r:ℝ)^2 := by
  intro b mem
  unfold reflected at mem
  split at mem
  next pos =>
    simp only [List.mem_singleton] at mem
    subst b
    have lo : (0:ℝ)<(den a w).lo:=by exact_mod_cast pos
    exact ⟨_,image_sound ha hw hz pos,rod (ne_of_gt (lo.trans_le (den_sound ha hw).1))⟩
  next => simp at mem

theorem centers_sound {D : Domain} {o w : Point} (H : Realizes D o w) {b : Box} (hw : Has b w) :
    ∀ c∈centers D b,∃ q,Has c q ∧ sqDist o q≤(D.radius:ℝ)^2 := by
  intro c mem
  simp only [centers,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rfl|rfl|rfl)|h)|h
  · exact ⟨H.a,H.aIn,H.aRod⟩
  · exact ⟨H.b,H.bIn,H.bRod⟩
  · exact ⟨w,hw,H.wRod⟩
  · exact reflected_sound hw H.aIn H.leftIn H.leftRod _ h
  · exact reflected_sound hw H.bIn H.rightIn H.rightRod _ h

def paid (D : Domain) (w : Box) : Bool :=
  let o:=DiskCovering.N30.Lower.B17.Ears.EarBox.repeat D.radius (centers D w) (owner D) 3
  decide (empty o ∨ (D.radius<D.sine ∧ farthest o w<(D.sine-D.radius)^2))

theorem paid_sound {D : Domain} {o w : Point} (H : Realizes D o w) {b : Box}
    (hw : Has b w) (ok : paid D b=true) : False := by
  let p:=DiskCovering.N30.Lower.B17.Ears.EarBox.repeat D.radius (centers D b) (owner D) 3
  have hp : Has p o:=repeat_sound (centers_sound H hw) (initial H) 3
  change decide (empty p ∨ (D.radius<D.sine ∧ farthest p b<(D.sine-D.radius)^2))=true at ok
  rcases of_decide_eq_true ok with no|⟨high,gap⟩
  · exact occupied hp no
  · have comp : (farthest p b:ℝ)<((D.sine-D.radius:ℚ):ℝ)^2:=by exact_mod_cast gap
    exact (not_lt_of_ge (H.minimum high)) ((farthest_sound hp hw).trans_lt comp)

def halves (b : Bounds) : Bounds × Bounds :=
  let mid:=(b.lo+b.hi)/2
  (⟨b.lo,mid⟩,⟨mid,b.hi⟩)

def splitBox (b : Box) : Box × Box :=
  if b.y.hi-b.y.lo≤b.x.hi-b.x.lo then
    (⟨(halves b.x).1,b.y⟩,⟨(halves b.x).2,b.y⟩)
  else (⟨b.x,(halves b.y).1⟩,⟨b.x,(halves b.y).2⟩)

theorem split_sound {b : Box} {p : Point} (h : Has b p) : Has (splitBox b).1 p ∨ Has (splitBox b).2 p := by
  have axis (a : Bounds) (x : ℝ) (hx : Contains a x) : Contains (halves a).1 x ∨ Contains (halves a).2 x := by
    rcases le_total x (((a.lo+a.hi)/2:ℚ):ℝ) with lo|hi
    · exact Or.inl ⟨hx.1,lo⟩
    · exact Or.inr ⟨hi,hx.2⟩
  unfold splitBox
  split
  · rcases axis _ _ h.1 with h1|h2
    · exact Or.inl ⟨h1,h.2⟩
    · exact Or.inr ⟨h2,h.2⟩
  · rcases axis _ _ h.2 with h1|h2
    · exact Or.inl ⟨h.1,h1⟩
    · exact Or.inr ⟨h.1,h2⟩

def check (D : Domain) (b : Box) : Nat → Bool
  | 0 => paid D b
  | k+1 => paid D b || (check D (splitBox b).1 k && check D (splitBox b).2 k)

theorem check_sound {D : Domain} {o w : Point} (H : Realizes D o w) (k : Nat) {b : Box}
    (hw : Has b w) (ok : check D b k=true) : False := by
  induction k generalizing b with
  | zero => exact paid_sound H hw ok
  | succ k ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with pay|⟨left,right⟩
    · exact paid_sound H hw pay
    · rcases split_sound hw with h|h
      · exact ih h left
      · exact ih h right

end DiskCovering.N30.Lower.B17.Ears.EarContraction
