module

public import DiskCovering.N29.Lower.B17.SectorPrice

@[expose] public section

/-! One checked affine exclusion on the closed interval [lo,hi] for a
specified sector. Embeddings are rechecked on the actual 151 physical rods
and the directed original anchor sequence at the point of use. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.Sector
open Geometry.Basic (length length_vsub_swap sqNorm vsub)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk

inductive Role where
  | rod
  | anchor (j : Nat) (t : ℚ) (shift : Int)
  | equalX
  | oppositeY
  deriving Repr, Inhabited

structure Slice where
  span : Nat
  lo : ℚ
  hi : ℚ
  lines : Array Line
  roles : Array Role
  deriving Repr, Inhabited

abbrev Embedding := Array Nat

def tag (M : Embedding) (i : Fin 85) : Nat := M.getD i.val 0

def ruleCheck (s : Slice) (r : Line) : Role → Bool
  | .rod => decide (r.c = -r.a ∧ r.d = -r.b) && rodCheck r.a r.b r.upper
  | .anchor j t k => decide (j ≤ s.span ∧ r.c=0 ∧ r.d=0) &&
      anchorCheck t r.a r.b (bandLo j s.span s.lo s.hi) (bandHi j s.lo s.hi) r.upper k
  | .equalX => decide (r.b=0 ∧ r.d=0 ∧ r.c = -r.a ∧ r.upper=0)
  | .oppositeY => decide (r.a=0 ∧ r.c=0 ∧ r.d=r.b ∧ r.upper=0)

def checks (s : Slice) : Bool :=
  paid s.lines && decide (s.roles.size=s.lines.size ∧
    ∀ j : Fin s.lines.size, ruleCheck s s.lines[j] (s.roles.getD j.val .rod) = true)

def pairBound (es : List (Nat × Nat)) (a b : Nat) : Bool := decide ((a,b) ∈ es ∨ (b,a) ∈ es)

def placed (s : Slice) (M : Embedding) (es : List (Nat × Nat)) (start : Nat) (r : Line) : Role → Bool
  | .rod => pairBound es (tag M r.i) (tag M r.j)
  | .anchor j _ _ => decide (tag M r.i = (start+j)%17)
  | .equalX | .oppositeY => decide (tag M r.i = start%17 ∧ tag M r.j = (start+s.span)%17)

def places (s : Slice) (M : Embedding) (es : List (Nat × Nat)) (start : Nat) : Bool :=
  decide (∀ j : Fin s.lines.size, placed s M es start s.lines[j] (s.roles.getD j.val .rod) = true)

noncomputable def coordinates (s : Slice) (M : Embedding) (p : Nat → Point) (u : Nat → ℝ)
    (start : Nat) (i : Fin 85) : Point := frame p u start s.span (tag M i)

private theorem holds_rule {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (s : Slice) (M : Embedding) (es : List (Nat × Nat)) (start : Nat)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (window : (s.lo : ℝ) ≤ u (start+s.span)-u start ∧ u (start+s.span)-u start ≤ (s.hi : ℝ))
    (r : Line) (mode : Role) (cert : ruleCheck s r mode = true)
    (inside : placed s M es start r mode = true) :
    satisfies r (coordinates s M p u start) := by
  cases mode with
  | rod =>
    obtain ⟨form,num⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨hx,hy⟩ := of_decide_eq_true form
    have close : length (vsub (p (tag M r.i)) (p (tag M r.j))) ≤ (upperBound : ℝ) := by
      rcases of_decide_eq_true inside with ij | ji
      · exact edges _ ij
      · rw [length_vsub_swap]; exact edges _ ji
    have turned := (frame_rod u start s.span (tag M r.i) (tag M r.j)).trans_le close
    have b := rod_projection r.a r.b r.upper num turned
    dsimp [satisfies,coordinates]
    rw [hx,hy]
    push_cast
    linarith only [b]
  | anchor j t shift =>
    obtain ⟨form,num⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨hj,hx,hy⟩ := of_decide_eq_true form
    have site := of_decide_eq_true inside
    have dom := relative_band h start s.span j hj window
    have b := anchor_projection t r.a r.b _ _ r.upper shift num dom
    simpa [satisfies,coordinates,hx,hy,site,relative_anchor h] using b
  | equalX =>
    obtain ⟨hx,hy,hc,zero⟩ := of_decide_eq_true cert
    obtain ⟨l,r'⟩ := of_decide_eq_true inside
    simp only [satisfies,coordinates,l,r',hx,hy,hc,zero,Rat.cast_zero,Rat.cast_neg,
      (endpoint_conjugate h start s.span).1]
    ring_nf; norm_num
  | oppositeY =>
    obtain ⟨hx,hy,hc,zero⟩ := of_decide_eq_true cert
    obtain ⟨l,r'⟩ := of_decide_eq_true inside
    simp only [satisfies,coordinates,l,r',hx,hy,hc,zero,Rat.cast_zero,
      (endpoint_conjugate h start s.span).2]
    ring_nf; norm_num

theorem excluded {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u)
    (s : Slice) (M : Embedding) (es : List (Nat × Nat)) (start : Nat)
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (disk : ∀ j, sqNorm (p j) ≤ 1)
    (cert : checks s = true) (installed : places s M es start = true)
    (window : (s.lo : ℝ) ≤ u (start+s.span)-u start ∧ u (start+s.span)-u start ≤ (s.hi : ℝ)) : False := by
  obtain ⟨weighted,valid⟩ := Bool.and_eq_true_iff.mp cert
  let x := coordinates s M p u start
  apply priced_contradiction s.lines x weighted
  · intro i
    have bound : sqNorm (x i) ≤ 1 := by
      change sqNorm (rotatePoint _ (p _)) ≤ 1
      rw [sqNorm_rotatePoint]
      exact disk _
    dsimp only [sqNorm] at bound
    constructor
    · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (x i).2]
    · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (x i).1]
  · intro j
    exact holds_rule h s M es start edges window _ _
      ((of_decide_eq_true valid).2 j) (of_decide_eq_true installed j)

end DiskCovering.N29.Lower.B17.B17Unit22.Sector
