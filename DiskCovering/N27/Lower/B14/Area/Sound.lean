module

public import DiskCovering.N27.Lower.B14.Area.Check

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Area.B14Part
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open Geometry.Basic (cross length sqNorm)

noncomputable section

open DiskCovering.Exact

def Excluded (strip : Bool) (word : List Nat) : Prop :=
  ∀ (z : Nat → Point) (s : ℝ), 0 ≤ s → s ≤ upperRadius →
    (∀ i, i < 14 → sqNorm (z i) = 1) →
    (∀ e ∈ rods strip word, sqDist (z e.1) (z e.2) ≤ s^2) →
    (strip = false → polygon word.length 28 z ≤
      ((24-word.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2) →
    (lowerQ : ℝ) ≤ polygon 14 0 z → False

private def twiceArea (edges : List (Energy.Graph.Physical.Edge 80)) (z : Fin 80 → Point) : ℝ :=
  (edges.map fun e => cross (z e.1) (z e.2)).sum

private theorem area_labels (es : List (Energy.Graph.Physical.Edge 80)) (z : Nat → Point)
    (count start : Nat) (he : es.map labels = cycleEdges count start) :
    twiceArea es (fun i => z i.val) / 2 = polygon count start z := by
  unfold twiceArea polygon
  rw [← he]
  simp only [List.map_map]
  rfl

private theorem eval_append {n : Nat} (z : Fin n → Point) (a b : Energy.Schur.Exact.HermitianSchur.Terms n) :
    Energy.Schur.Exact.HermitianSchur.eval z (a ++ b) = Energy.Schur.Exact.HermitianSchur.eval z a + Energy.Schur.Exact.HermitianSchur.eval z b := by
  induction a with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    simp only [List.cons_append, Energy.Schur.Exact.HermitianSchur.eval, ih]
    ring

private theorem eval_rods_bound (rs : List (Energy.Graph.Physical.Rod 80)) (z : Fin 80 → Point) (r : ℝ)
    (h : ∀ e ∈ rs, sqDist (z e.1.1) (z e.1.2) ≤ r^2) :
    Energy.Schur.Exact.HermitianSchur.eval z (rs.map fun e => ((2 * (e.2 : ℚ)), .rod e.1.1 e.1.2)) ≤
      2 * ((rs.map Prod.snd).sum : Nat) * r^2 := by
  induction rs with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons e rest ih =>
    have he := mul_le_mul_of_nonneg_left (h e List.mem_cons_self) (show (0 : ℝ) ≤ 2 * (e.2 : ℝ) by positivity)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at ht ⊢
    linarith

private theorem eval_prices_eq (ps : List (Energy.Graph.Physical.Price 80)) (z : Fin 80 → Point)
    (h : ∀ e ∈ ps, sqNorm (z e.1) = 1) :
    Energy.Schur.Exact.HermitianSchur.eval z (ps.map fun p => ((2 * p.2 : ℚ), .norm p.1)) =
      2 * ((ps.map Prod.snd).sum : Int) := by
  induction ps with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval]
  | cons p rest ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, hp, mul_one] at ht ⊢
    linarith

private theorem eval_cross_eq (es : List (Energy.Graph.Physical.Edge 80)) (z : Fin 80 → Point) (c : ℚ) :
    Energy.Schur.Exact.HermitianSchur.eval z (es.map fun e => (c, .cross e.1 e.2)) =
      (c : ℝ) * twiceArea es z := by
  induction es with
  | nil => simp [Energy.Schur.Exact.HermitianSchur.eval, twiceArea]
  | cons e rest ih =>
    simp only [List.map_cons, Energy.Schur.Exact.HermitianSchur.eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, twiceArea, List.sum_cons, ih]
    ring

private theorem schur_budget (sys : Energy.Graph.Physical.System 80)
    (hg : Energy.Schur.Exact.HermitianSchur.check (toTerms sys) = true) (z' : Fin 80 → Point) (s : ℝ)
    (hrods : ∀ e ∈ sys.rods, sqDist (z' e.1.1) (z' e.1.2) ≤ s^2)
    (hunit : ∀ e ∈ sys.prices, sqNorm (z' e.1) = 1) :
    (sys.anchorPrice : ℝ) * (twiceArea sys.anchors z' / 2) ≤
      ((sys.rods.map Prod.snd).sum : Nat) * s^2 + ((sys.prices.map Prod.snd).sum : Int) +
      (sys.shellPrice : ℝ) * (twiceArea sys.shell z' / 2) := by
  have hs0 := Energy.Schur.Exact.HermitianSchur.check_sound (toTerms sys) hg z'
  unfold toTerms at hs0
  rw [eval_append, eval_append, eval_append] at hs0
  have h1 := eval_rods_bound sys.rods z' s hrods
  have h2 := eval_prices_eq sys.prices z' hunit
  have h3 := eval_cross_eq sys.anchors z' (-(sys.anchorPrice : ℚ))
  have h4 := eval_cross_eq sys.shell z' (sys.shellPrice : ℚ)
  rw [Rat.cast_neg, Rat.cast_natCast] at h3
  rw [Rat.cast_natCast] at h4
  linarith

theorem row_sound (row : Row) (h : row.check = true) : Excluded row.strip row.word := by
  obtain ⟨hb, hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hrod, hunit, hanchor, hshell, _, hbudget⟩ := (of_decide_eq_true hb : Bind row)
  intro z s hs hsU hq he hS hl
  let sys := row.system
  let z' := fun i : Fin 80 => z i.val
  have hphys := schur_budget sys hg z' s
    (fun e hmem => he (labels e.1) (hrod e hmem))
    (fun e hmem => hq e.1.val (hunit e hmem))
  rw [area_labels _ z 14 0 hanchor] at hphys
  let k := ((24 - row.word.length : Nat) : ℝ)
  let w := (((sys.rods.map Prod.snd).sum : Nat) : ℝ)
  let p := (sys.shellPrice : ℝ)
  let a := (sys.anchorPrice : ℝ)
  let d := (((sys.prices.map Prod.snd).sum : Int) : ℝ)
  let t := (triangleQ : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have ht : 0 ≤ t := by norm_num [t, triangleQ]
  have hbalance : p * (twiceArea sys.shell z' / 2) ≤ p * (k * t * s^2) := by
    rcases hshell with hz | ⟨hstrip, hcycle⟩
    · simp [p, sys, hz]
    · rw [area_labels _ z row.word.length 28 hcycle]
      exact mul_le_mul_of_nonneg_left (hS hstrip) hp
  have hcost : (w + p * k * t) * upperRadius^2 + d < a * (lowerQ : ℝ) := by
    dsimp [w, p, k, t, d, a, sys, upperRadius]
    have hq' : ((((row.system.rods.map Prod.snd).sum : Nat) : ℚ) +
        (row.system.shellPrice : ℚ) * ((24 - row.word.length : Nat) : ℚ) * triangleQ) *
          upperRadiusQ ^ 2 + (((row.system.prices.map Prod.snd).sum : Int) : ℚ) <
        (row.system.anchorPrice : ℚ) * lowerQ := by
      simpa [budgetQ] using hbudget
    have hr := (Rat.cast_lt (K := ℝ)).mpr hq'
    simpa [Function.comp_def, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_intCast] using hr
  have hscale : s^2 ≤ upperRadius^2 := by nlinarith [mul_self_le_mul_self hs hsU]
  have hbound := mul_le_mul_of_nonneg_left hscale (show 0 ≤ w + p * k * t by positivity)
  have hlow := mul_le_mul_of_nonneg_left hl ha
  change a * polygon 14 0 z ≤ w * s^2 + d + p * (twiceArea sys.shell z' / 2) at hphys
  nlinarith only [hphys, hbalance, hbound, hlow, hcost]

end

abbrev Block := { keys : List Signature // ∀ t ∈ keys, Excluded t.2.1 t.2.2 }

def checkedBlock (p : Exact.Certificate.CompactStream.Payload) (keys : List Signature)
    (h : accepts p keys = true) : Block := by
  refine ⟨keys, ?_⟩
  intro t ht
  cases hp : decode p with
  | none => simp [accepts, hp] at h
  | some rows =>
    rw [accepts, hp] at h
    obtain ⟨he, hc⟩ := Bool.and_eq_true_iff.mp h
    have eqKeys : rows.map Row.signature = keys := of_decide_eq_true he
    rw [← eqKeys] at ht
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ht
    exact row_sound row (List.all_eq_true.mp hc row hr)

def join (bs : List Block) : Block :=
  ⟨bs.flatMap Subtype.val, by
    intro t ht
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp ht
    exact b.property t h⟩

end DiskCovering.N27.Lower.B14.Area.B14Part
