module

public import DiskCovering.N11.Lower.Classification.VoronoiHeightCore

@[expose] public section

/-! Algebraic support and escape lemmas used by GeometryExit11.  No local
cone classification, Euler identity, or existence of a cell diagram is
assumed here. -/
namespace DiskCovering.N11.Lower.Classification.Frontier.FrontierSupport11
open DiskCovering.N11.Lower.Classification.RadialCapCore
noncomputable section

def H (t : ℝ) (p : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) : ℝ := p.1 + t * p.2
def transverse (t : ℝ) (p : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) : ℝ := p.2 - t * p.1

/-- Expose the slope form used by both support identities. -/
theorem exists_generic_slope {m : ℕ} (direction : Fin m → DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hnonzero : ∀ j, sqNorm (direction j) ≠ 0) :
    ∃ t : ℝ, ∀ j, H t (direction j) ≠ 0 := by
  classical
  let bad : Finset ℝ := Finset.univ.image
    (fun j : Fin m => -(direction j).1 / (direction j).2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, ?_⟩
  intro j hz
  by_cases hdy : (direction j).2 = 0
  · have hdx : (direction j).1 = 0 := by simpa [H, hdy] using hz
    exact hnonzero j (by simp [sqNorm, hdx, hdy])
  · have hteq : t = -(direction j).1 / (direction j).2 := by
      apply (eq_div_iff hdy).mpr
      dsimp [H] at hz
      linarith
    apply ht
    rw [hteq]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem comparison_support (a b p x : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hp : sqDist p b = sqDist p a) (hx : sqDist x b ≤ sqDist x a) :
    dot (subPoint a b) (subPoint x p) ≤ 0 := by
  dsimp [sqDist, dot, subPoint] at *
  nlinarith

theorem middle_support_identity (t : ℝ) (a b c v : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) :
    cross (subPoint a b) (subPoint c b) * H t v =
      (transverse t c - transverse t b) * dot (subPoint a b) v +
      (transverse t b - transverse t a) * dot (subPoint c b) v := by
  dsimp [cross, subPoint, H, transverse, dot]
  ring

theorem middle_support (t : ℝ) (a b c p x : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hab : transverse t a < transverse t b)
    (hbc : transverse t b < transverse t c)
    (hpa : sqDist p b = sqDist p a) (hpc : sqDist p b = sqDist p c)
    (hxa : sqDist x b ≤ sqDist x a) (hxc : sqDist x b ≤ sqDist x c) :
    cross (subPoint a b) (subPoint c b) * (H t x - H t p) ≤ 0 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbc.le)
    (comparison_support a b p x hpa hxa)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le)
    (comparison_support c b p x hpc hxc)
  have hid := middle_support_identity t a b c (subPoint x p)
  have hh : H t (subPoint x p) = H t x - H t p := by dsimp [H, subPoint]; ring
  rw [hh] at hid
  linarith

theorem disk_tangent_support (p x : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hp : sqNorm p = 1) (hx : sqNorm x ≤ 1) : dot p (subPoint x p) ≤ 0 := by
  have hdist := sqDist_nonneg p x
  dsimp [sqNorm, sqDist, dot, subPoint] at *
  nlinarith

def switchS (t : ℝ) (n : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) : ℝ := n.2 - t * n.1
def switchK (t : ℝ) (p : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) : ℝ := t * p.1 - p.2

theorem switch_identity (t : ℝ) (p n v : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) :
    (switchS t n * cross p n) * H t v =
      (switchS t n)^2 * dot p v +
      (switchS t n * switchK t p) * dot n v := by
  dsimp [switchS, switchK, cross, H, dot]
  ring

theorem switch_support (t : ℝ) (p n x : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hp : sqNorm p = 1) (hx : sqNorm x ≤ 1)
    (hside : (switchS t n * switchK t p) * dot n (subPoint x p) ≤ 0) :
    (switchS t n * cross p n) * (H t x - H t p) ≤ 0 := by
  have htangent := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (switchS t n))
    (disk_tangent_support p x hp hx)
  have hid := switch_identity t p n (subPoint x p)
  have hh : H t (subPoint x p) = H t x - H t p := by dsimp [H, subPoint]; ring
  rw [hh] at hid
  linarith

theorem switch_multiplier_ne_zero (t : ℝ) (p n : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hs : switchS t n ≠ 0) (hd : cross p n ≠ 0) :
    switchS t n * cross p n ≠ 0 := mul_ne_zero hs hd

/-- A signed support inequality is already global; no local-to-global theorem is needed. -/
theorem signed_support_alternative {X : Type*} (C : Set X) (f : X → ℝ)
    (p : X) (k : ℝ) (hk : k ≠ 0)
    (hs : ∀ x ∈ C, k * (f x - f p) ≤ 0) :
    (∀ x ∈ C, f x ≤ f p) ∨ (∀ x ∈ C, f p ≤ f x) := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · right; intro x hx
    by_contra hbad
    have hlt : f x - f p < 0 := by linarith
    have hprod := mul_pos_of_neg_of_neg hneg hlt
    linarith [hs x hx]
  · left; intro x hx
    by_contra hbad
    have hlt : 0 < f x - f p := by linarith
    have hprod := mul_pos hpos hlt
    linarith [hs x hx]

def outward (a b : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) : DiskCovering.N11.Lower.Classification.RadialCapCore.Point :=
  (b.2 - a.2, a.1 - b.1)

theorem outward_telescopes (t : ℝ) (a b c : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) :
    H t (outward a b) + H t (outward b c) + H t (outward c a) = 0 := by
  dsimp [H, outward]; ring

theorem outward_third (a b c : DiskCovering.N11.Lower.Classification.RadialCapCore.Point) :
    dot (outward a b) (subPoint c a) = -cross (subPoint b a) (subPoint c a) := by
  dsimp [dot, outward, subPoint, cross]; ring

theorem some_outward_increases (t : ℝ) (a b c : DiskCovering.N11.Lower.Classification.RadialCapCore.Point)
    (hne : H t (outward a b) ≠ 0) :
    0 < H t (outward a b) ∨ 0 < H t (outward b c) ∨ 0 < H t (outward c a) := by
  have hsum := outward_telescopes t a b c
  by_cases h₁ : 0 < H t (outward a b)
  · exact Or.inl h₁
  by_cases h₂ : 0 < H t (outward b c)
  · exact Or.inr (Or.inl h₂)
  have hfirst : H t (outward a b) < 0 := lt_of_le_of_ne (le_of_not_gt h₁) hne
  exact Or.inr (Or.inr (by linarith [le_of_not_gt h₂]))

/-- The F+B+2 bound needs only an injection into signed cell slots. -/
theorem event_budget {E C P : Type*} [Fintype E] [Fintype C]
    (point : E → P) (hp : Function.Injective point) (slot : E → C × Bool)
    (unique : ∀ e f, slot e = slot f → point e = point f) :
    Fintype.card E ≤ 2 * Fintype.card C := by
  have hi : Function.Injective slot := fun e f h => hp (unique e f h)
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective slot hi

end
end DiskCovering.N11.Lower.Classification.Frontier.FrontierSupport11
