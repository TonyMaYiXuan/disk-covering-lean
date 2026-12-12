module

public import DiskCovering.N24.Lower.B14.PositiveArea
public import DiskCovering.Geometry.Radial.BoundaryCenterWinding

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

structure PositiveRod (k : ℕ) where
  w : Fin k
  i : Fin k
  price : ℚ

structure PositiveStress (k : ℕ) where
  pin : Fin k
  rods : List (PositiveRod k)
  polygon : List (Fin k × Fin k)

def PositiveRod.atom {k : ℕ} (r : PositiveRod k) (pin : Fin k) : Atom k :=
  if r.w = pin then .norm r.i else if r.i = pin then .norm r.w else .rod r.w r.i

def groundCross {k : ℕ} (pin : Fin k) (e : Fin k × Fin k) : Terms k :=
  if e.1 = pin ∨ e.2 = pin then [] else [(-1/2,.cross e.1 e.2)]

def PositiveStress.terms {k : ℕ} (s : PositiveStress k) : Terms k :=
  (s.rods.map fun r => (r.price,r.atom s.pin)) ++ s.polygon.flatMap (groundCross s.pin)

def PositiveStress.cost {k : ℕ} (s : PositiveStress k) : ℚ := (s.rods.map PositiveRod.price).sum

def PositiveStress.check {k : ℕ} (s : PositiveStress k) : Bool :=
  (s.rods.all (fun r => decide (0 ≤ r.price)) && decide (s.cost < areaRatio)) &&
  Energy.Schur.Exact.HermitianSchur.check s.terms

noncomputable section

def shifted (v p : Point) : Point := (v.1-p.1,v.2-p.2)

theorem shifted_dist (v w p : Point) : sqDist (shifted v p) (shifted w p) = sqDist v w := by
  dsimp [shifted,sqDist]; ring

theorem shifted_cross (v w p : Point) :
    cross (shifted v p) (shifted w p) = cross v w + cross p v - cross p w := by
  dsimp [shifted,cross]; ring

theorem translated_polygon {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (p : List (Fin k × Fin k)) (hp : DiskCovering.N24.Lower.B16.OriginalPolygon D z p) (v : Point) :
    (p.map (fun e => cross (shifted (z e.1) v) (shifted (z e.2) v))).sum =
    (p.map (fun e => cross (z e.1) (z e.2))).sum := by
  obtain ⟨e,rfl,h⟩ := hp
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,shifted_cross,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h₁ : ∑ i : Fin D.B,cross v (z (e i).1) = ∑ i : Fin D.B,cross v (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns i.castSucc)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(h i).1]
  have h₂ : ∑ i : Fin D.B,cross v (z (e i).2) = ∑ i : Fin D.B,cross v (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns i.castSucc)) := by
    let f (i : Fin D.B) := cross v (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (D.boundary.turns i.castSucc))
    calc
      _ = ∑ i,f (finRotate D.B i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(h i).2,D.boundary.switch_eq_next_start,(DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]
      _ = _ := Equiv.sum_comp (finRotate D.B) f
  rw [h₁, h₂]
  ring

private theorem rod_shift {k : ℕ} (z : Fin k → Point) (p : Fin k) (r : PositiveRod k) :
    (r.atom p).eval (fun i => shifted (z i) (z p)) = sqDist (z r.w) (z r.i) := by
  by_cases h : r.w=p
  · rw [PositiveRod.atom,ite_eq_left h,h]
    dsimp [Energy.Schur.Exact.HermitianSchur.Atom.eval,shifted,sqNorm,sqDist]; ring
  · by_cases g : r.i=p
    · rw [PositiveRod.atom,ite_eq_right h,ite_eq_left g,g]
      dsimp [Energy.Schur.Exact.HermitianSchur.Atom.eval,shifted,sqNorm,sqDist]
    · rw [PositiveRod.atom,ite_eq_right h,ite_eq_right g]
      exact shifted_dist _ _ _

private theorem cross_shift {k : ℕ} (z : Fin k → Point) (p : Fin k) (e : Fin k × Fin k) :
    eval (fun i => shifted (z i) (z p)) (groundCross p e) =
      -cross (shifted (z e.1) (z p)) (shifted (z e.2) (z p))/2 := by
  by_cases h : e.1=p ∨ e.2=p
  · rw [groundCross,ite_eq_left h]
    rcases h with h|h <;> rw [h] <;> dsimp [eval,shifted,cross] <;> ring
  · rw [groundCross,ite_eq_right h]
    simp [eval,Energy.Schur.Exact.HermitianSchur.Atom.eval]; ring

theorem rods_at_most {k : ℕ} (z : Fin k → Point) (p : Fin k)
    (rs : List (PositiveRod k)) (u : ℝ)
    (h : ∀ r ∈ rs, (r.price:ℝ)*sqDist (z r.w) (z r.i) ≤ (r.price:ℝ)*u) :
    eval (fun i => shifted (z i) (z p)) (rs.map fun r => (r.price,r.atom p)) ≤
      ((rs.map PositiveRod.price).sum:ℝ)*u := by
  induction rs with
  | nil => simp [eval]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,eval,rod_shift,List.sum_cons,Rat.cast_add,add_mul]
    exact add_le_add hr ht

theorem cross_total {k : ℕ} (z : Fin k → Point) (p : Fin k) (es : List (Fin k × Fin k)) :
    eval (fun i => shifted (z i) (z p)) (es.flatMap (groundCross p)) =
      -(es.map (fun e => cross (shifted (z e.1) (z p)) (shifted (z e.2) (z p)))).sum/2 := by
  induction es with
  | nil => simp [eval]
  | cons e es ih =>
    rw [List.flatMap_cons,eval_append,cross_shift,ih,List.map_cons,List.sum_cons]
    ring

theorem PositiveStress.sound {k n : ℕ} {R : ℝ} (s : PositiveStress k) (accept : s.check = true)
    (D : RadialStrictVoronoiCover n R) (hρ : D.rho ≤ comparisonRadius)
    (z : Fin k → Point) (polygon : DiskCovering.N24.Lower.B16.OriginalPolygon D z s.polygon)
    (actual : ∀ t ∈ s.rods, ∃ g : Group k, DiskCovering.N24.Lower.B16.PinsOnCover D z g ∧ g.witness=t.w ∧
      ∃ p, (t.i,p) ∈ g.prices) : False := by
  simp only [PositiveStress.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨hp,hcost⟩,hs⟩ := accept
  have hu : D.rho^2 ≤ comparisonRadius^2 :=
    sq_le_sq' (by linarith [D.radius_nonneg]) hρ
  have budget := rods_at_most z s.pin s.rods (comparisonRadius^2) (by
    intro t ht
    obtain ⟨g,hg,hw,p,hp'⟩ := actual t ht
    obtain ⟨r,hr,he⟩ := DiskCovering.N24.Lower.B16.pins_have_one_radius D z g hg
    rw [←hw,he t.i p hp']
    exact mul_le_mul_of_nonneg_left (hr.trans hu) (by exact_mod_cast hp t ht))
  have hs' := Energy.Schur.Exact.HermitianSchur.check_sound s.terms hs (fun i => shifted (z i) (z s.pin))
  rw [PositiveStress.terms,eval_append,cross_total,translated_polygon D z s.polygon polygon] at hs'
  have hf := original_switch_area D z s.polygon polygon hρ
  have hq : (s.cost:ℝ)*comparisonRadius^2 < (areaRatio:ℝ)*comparisonRadius^2 :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hcost) (by unfold comparisonRadius comparisonQ; norm_num)
  change _ ≤ (s.cost:ℝ)*comparisonRadius^2 at budget
  linarith

end
end DiskCovering.N24.Lower.B14
