module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open Geometry.Basic (vsmul)
open TwoFan.Prices
open TwoFan.Prices.Radial (L M Q load weightScale tolerance group repeated next incident incident_charge bucket extraRate)
open scoped BigOperators
open Energy.Graph.Exact.CyclicAngleTransport

private theorem sum_average (x : Fin 9 → ℝ) (f : Fin 36 → Fin 9 → Fin 9 → ℝ)
    (s : Finset (Fin 36)) :
    Energy.Analytic.QuadraticSimplex.average x (fun k l => ∑ e ∈ s, f e k l) =
      ∑ e ∈ s, Energy.Analytic.QuadraticSimplex.average x (f e) := by
  induction s using Finset.induction_on with
  | empty => simp [Energy.Analytic.QuadraticSimplex.average]
  | insert a s h ih => simp only [Finset.sum_insert h,Energy.Analytic.QuadraticSimplex.average_add,ih]

private theorem radial_distance (t u α β : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    2*((L:ℝ)^2+(L:ℝ)*(t+u))*(1-Real.cos (β-α)) ≤
      sqDist (vsmul ((L:ℝ)+t) (circle α)) (vsmul ((L:ℝ)+u) (circle β)) := by
  have hv : 0 ≤ 1-Real.cos (β-α) := sub_nonneg.mpr (Real.cos_le_one _)
  have ident : sqDist (vsmul ((L:ℝ)+t) (circle α)) (vsmul ((L:ℝ)+u) (circle β)) =
      (t-u)^2+2*((L:ℝ)+t)*((L:ℝ)+u)*(1-Real.cos (β-α)) := by
    simp only [sqDist,vsmul,circle,Real.cos_sub]
    have he (a : ℝ) : (Real.sin a)^2 = 1-(Real.cos a)^2 := by
      linarith [Real.sin_sq_add_cos_sq a]
    ring_nf
    simp_rw [he]
    ring
  rw [ident]
  nlinarith only [sq_nonneg (t-u),mul_nonneg (mul_nonneg ht hu) hv]

private theorem expanded (c : Chart) (k l : Fin 9) (t : Fin 9 → ℝ) :
    (∑ e, ((L:ℝ)^2+(L:ℝ)*(t (pairs e).1+t (pairs e).2))*
      (D c e:ℝ)*(b c k l e:ℝ)) =
      (L:ℝ)^2*(∑ e,(edgePrice c k l e:ℝ)) + (L:ℝ)*(∑ i,(fee c k l i:ℝ)*t i) := by
  have hc (i : Fin 9) : (fee c k l i:ℝ) = incident (fun e => (edgePrice c k l e:ℝ)) i := by
    simp only [fee,incident,bucket,Rat.cast_add,Rat.cast_sum,apply_ite,Rat.cast_zero]
  simp_rw [hc]
  rw [incident_charge, Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp [edgePrice]; ring

theorem chart_excluded (c : Chart) (hg : Geometry c.box) (hc : AngularValid c) (hp : PriceValid c)
    (z : Fin 34 → Point) (φ : ℝ) (g a t : Fin 9 → ℝ)
    (hcap : ∀ i, g i ≤ (gapCap c.box i:ℝ)) (hs : ∑ i,g i=2*Real.pi)
    (ha : ∀ i, (low c.box i:ℝ) ≤ a i ∧ a i ≤ (high c.box i:ℝ)) (hb : (required c.box.role:ℝ) ≤ ∑ i,a i)
    (ht : ∀ i, load (a (group c.box.role i)) ≤ t i)
    (hex : c.box.role ≠ 0 →
      (extraRate:ℝ)*(g (repeated c.box.role))^2 ≤ t (repeated c.box.role)-load (a (group c.box.role (repeated c.box.role)))
        +(t (next (repeated c.box.role))-load (a (group c.box.role (next (repeated c.box.role))))))
    (hz : ∀ i, z (DiskCovering.N30.Lower.Classification.ThreeFan.anchorNode i) = vsmul ((L:ℝ)+t i) (circle (φ+anglePrefix g i)))
    (hl : ∀ e, sqDist (z (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).1) (z (DiskCovering.N30.Lower.Classification.ThreeFan.rod e).2) ≤ 1) : False := by
  obtain ⟨x,hx,hxsum,hphase,hsquare⟩ := radial_domain c.box hg g hcap hs
  let cst : ℝ := correction c
  let gs : ℝ := (g (repeated c.box.role))^2
  let sqp (k l : Fin 9) : ℝ := squarePrice c k l
  let factor (e : Fin 36) := (L:ℝ)^2+(L:ℝ)*(t (pairs e).1+t (pairs e).2)
  let w (e : Fin 36) := factor e*(D c e:ℝ)
  let term (k l : Fin 9) := ∑ e, w e*(b c k l e:ℝ)
  have hL : 0 ≤ (L:ℝ) := by norm_num [L,Q]
  have hconst : 0 ≤ cst := by
    have hn : 0 ≤ (c.bonus:ℝ) := by exact_mod_cast hp.2.2.1
    have hr : 0 ≤ (extraRate:ℝ) := by norm_num [extraRate,L,M,Q]
    dsimp [cst,correction]
    push_cast
    positivity
  have hpoint (k l : Fin 9) : (1+tolerance:ℝ) + cst*gs ≤ term k l + cst*sqp k l := by
    have hbase := base_cost c hp k l a ha hb
    have hch := mul_le_mul_of_nonneg_left (add_excess c hp k l a t _ ht hex) hL
    dsimp [term,w,factor]
    rw [expanded]
    dsimp [cst,gs,sqp,correction] at hbase ⊢
    push_cast at hbase ⊢
    linarith only [hbase,hch]
  have av := Energy.Analytic.QuadraticSimplex.average_mono x hx (fun _ _ => (1+tolerance:ℝ)+cst*gs)
    (fun k l => term k l+cst*sqp k l) hpoint
  rw [Energy.Analytic.QuadraticSimplex.average_const x hxsum,Energy.Analytic.QuadraticSimplex.average_add,
    Energy.Analytic.QuadraticSimplex.average_smul] at av
  have hsp : Energy.Analytic.QuadraticSimplex.average x sqp ≤ gs := by
    have penalty : (0.0004 : ℝ) = 4 / 10000 := by norm_num
    simpa [sqp,squarePrice,gs,penalty] using hsquare (repeated c.box.role)
  have hlow : (1+tolerance:ℝ) ≤ Energy.Analytic.QuadraticSimplex.average x term := by
    linarith only [av,mul_le_mul_of_nonneg_left hsp hconst]
  have htn (i : Fin 9) : 0 ≤ t i := by
    apply le_trans _ (ht i)
    dsimp [load]
    positivity
  have hd0 (e : Fin 36) : 0 ≤ (D c e:ℝ) := by dsimp [D,weightScale]; positivity
  have hw (e : Fin 36) : 0 ≤ w e :=
    mul_nonneg (add_nonneg (sq_nonneg (L : ℝ))
      (mul_nonneg hL (add_nonneg (htn (pairs e).1) (htn (pairs e).2)))) (hd0 e)
  let angular (e : Fin 36) := 1-Real.cos (anglePrefix g (pairs e).2-anglePrefix g (pairs e).1)
  have hterm : Energy.Analytic.QuadraticSimplex.average x term ≤ ∑ e,w e*angular e := by
    unfold term
    rw [sum_average]
    apply Finset.sum_le_sum
    intro e _
    rw [Energy.Analytic.QuadraticSimplex.average_smul]
    apply mul_le_mul_of_nonneg_left _ (hw e)
    dsimp [angular]
    rw [hphase _ _ (pairs_ordered e)]
    exact TwoFan.Prices.Quadratic.chord_lower _ _ (c.samples e) (by linarith only [hg.1])
      (hc.1 e) (member (pairs e).1 (pairs e).2)
      x hx hxsum _ (fun k l =>
        Rat.cast_le.mpr (hc.2 e (member (pairs e).1 (pairs e).2 k)
          (member (pairs e).1 (pairs e).2 l)))
  have hbudget := response_bound pairs c.graph hp.1 z 1 hl
  have htW : ∑ e,(c.graph.weight e:ℝ) = (weightScale:ℝ) := by exact_mod_cast hp.2.1
  rw [htW, mul_one] at hbudget
  have hpositive : 0 < (weightScale:ℝ) := by norm_num [weightScale]
  have hupper : ∑ e,w e*angular e ≤ 1 := by
    have each (e : Fin 36) : (w e*angular e)*(weightScale:ℝ) ≤
        (c.graph.response e:ℝ)*sqDist (z (pairEdge pairs e).1) (z (pairEdge pairs e).2) := by
      have hrd := radial_distance (t (pairs e).1) (t (pairs e).2)
        (φ+anglePrefix g (pairs e).1) (φ+anglePrefix g (pairs e).2) (htn _) (htn _)
      have hang : (φ+anglePrefix g (pairs e).2)-(φ+anglePrefix g (pairs e).1) =
          anglePrefix g (pairs e).2-anglePrefix g (pairs e).1 := by ring
      rw [hang] at hrd
      calc
        _ = (c.graph.response e:ℝ)*(2*factor e*angular e) := by
          dsimp [w,D]
          push_cast
          field_simp [hpositive.ne']
        _ ≤ _ := by
          simp only [pairEdge,hz]
          exact mul_le_mul_of_nonneg_left hrd (Nat.cast_nonneg _)
    have sumle := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => each e)
    rw [← Finset.sum_mul] at sumle
    have hdiv := (le_div_iff₀ hpositive).2 (sumle.trans hbudget)
    simpa only [div_self hpositive.ne'] using hdiv
  have hbad := hlow.trans (hterm.trans hupper)
  norm_num [tolerance] at hbad

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
