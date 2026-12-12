module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Domain
meta import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open TwoFan.Prices
open TwoFan.Prices.Radial (Q L M load slope apertureCap extraRate weightScale tolerance bucket bucket_charge incident incident_charge repeated group next)
open scoped BigOperators

def boxIntercept {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (k μ v lo hi : α) : α := k*(load v-v*slope v)+min ((k*slope v-μ)*lo) ((k*slope v-μ)*hi)

theorem pricedBox (k μ v a lo hi : ℝ) (hk : 0≤k) (hv : 0≤v) (ha : 0≤a)
    (hl : lo≤a) (hh : a≤hi) : μ*a+boxIntercept k μ v lo hi≤k*load a := by
  have tan:=mul_le_mul_of_nonneg_left (TwoFan.Prices.Radial.tangent a v ha hv) hk
  have bd : min ((k*slope v-μ)*lo) ((k*slope v-μ)*hi)≤(k*slope v-μ)*a := by
    rcases le_total 0 (k*slope v-μ) with pos|neg
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl pos)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh neg)
  dsimp only [boxIntercept]
  linarith only [tan,bd]

structure Chart where
  graph : Row
  box : Box
  samples : Fin 36 → Sample
  lower : Fin 36 → Bool → Bool → ℚ
  bonus : ℚ
  multiplier : Fin 9 → Fin 9 → ℚ
  refAngle : Fin 9 → Fin 9 → Fin 9 → ℚ

def D (c : Chart) (e : Fin 36) : ℚ := 2*(c.graph.response e:ℚ)/weightScale
def b (c : Chart) (k l : Fin 9) (e : Fin 36) : ℚ :=
  c.lower e (member (pairs e).1 (pairs e).2 k) (member (pairs e).1 (pairs e).2 l)
def edgePrice (c : Chart) (k l : Fin 9) (e : Fin 36) := D c e*b c k l e
def fee (c : Chart) (k l : Fin 9) (i : Fin 9) := incident (edgePrice c k l) i
def grouped (c : Chart) (k l : Fin 9) (i : Fin 9) := bucket (group c.box.role) (fee c k l) i
def correction (c : Chart) := L*c.bonus*extraRate
def squarePrice (c : Chart) (k l : Fin 9) :=
  gapVertex c.box (repeated c.box.role) k * gapVertex c.box (repeated c.box.role) l - 4/10000

def minimumPrice (c : Chart) (k l : Fin 9) : ℚ :=
  L^2*(∑ e, edgePrice c k l e) +
    L*(c.multiplier k l*required c.box.role +
      ∑ i, boxIntercept (grouped c k l i) (c.multiplier k l) (c.refAngle k l i)
        (low c.box i) (high c.box i)) + correction c*squarePrice c k l

def AngularValid (c : Chart) : Prop :=
  (∀ e, TwoFan.Prices.Quadratic.TrigValid (phaseCenter c.box (pairs e).1 (pairs e).2) (c.samples e)) ∧
  ∀ e a b', c.lower e a b' ≤ TwoFan.Prices.Quadratic.lower (radiusBound c.box) (c.samples e) a b'
instance (c : Chart) : Decidable (AngularValid c) := by unfold AngularValid; infer_instance

def PriceValid (c : Chart) : Prop :=
  SchurValid pairs c.graph ∧ (∑ e, (c.graph.weight e : ℚ)) = weightScale ∧
    0 ≤ c.bonus ∧ (c.box.role=0 → c.bonus=0) ∧
    ∀ k l, (∀ i, 0 ≤ fee c k l i) ∧
      c.bonus ≤ fee c k l (repeated c.box.role) ∧ c.bonus ≤ fee c k l (next (repeated c.box.role)) ∧
      0 ≤ c.multiplier k l ∧ (∀ i, 0 ≤ c.refAngle k l i) ∧
      1+tolerance ≤ minimumPrice c k l
instance (c : Chart) : Decidable (PriceValid c) := by unfold PriceValid; infer_instance

theorem base_cost (c : Chart) (h : PriceValid c) (k l : Fin 9)
    (a : Fin 9 → ℝ) (ha : ∀ i, (low c.box i:ℝ) ≤ a i ∧ a i ≤ (high c.box i : ℝ))
    (hb : (required c.box.role:ℝ) ≤ ∑ i, a i) :
    (1+tolerance : ℝ) ≤
      (L:ℝ)^2*(∑ e,(edgePrice c k l e:ℝ)) +
      (L:ℝ)*(∑ i,(fee c k l i:ℝ)*load (a (group c.box.role i))) +
      (correction c:ℝ)*(squarePrice c k l:ℝ) := by
  obtain ⟨_,_,_,_,ht⟩ := h
  obtain ⟨hn,_,_,hμ,href,hprice⟩ := ht k l
  have hμ' : 0 ≤ (c.multiplier k l:ℝ) := by exact_mod_cast hμ
  have hkb (i : Fin 9) : 0 ≤ grouped c k l i := by
    unfold grouped bucket
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> first | exact hn _ | exact le_rfl)
  have hlow (i : Fin 9) : (0:ℝ)≤low c.box i := by
    by_cases occurs : c.box.role=0 ∧ c.box.mask.val.testBit i.val <;> norm_num [low,occurs]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 9) _ =>
    pricedBox (grouped c k l i) (c.multiplier k l) (c.refAngle k l i) (a i)
      (low c.box i) (high c.box i) (by exact_mod_cast hkb i) (by exact_mod_cast href i) ((hlow i).trans (ha i).1) (ha i).1 (ha i).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hgrp : (∑ i, (grouped c k l i : ℝ)*load (a i)) =
      ∑ i, (fee c k l i:ℝ)*load (a (group c.box.role i)) := by
    simpa only [grouped,bucket,Rat.cast_sum,apply_ite,Rat.cast_zero] using bucket_charge (group c.box.role)
      (fun i => (fee c k l i:ℝ)) (fun i => load (a i))
  rw [hgrp] at hs
  have haux := mul_le_mul_of_nonneg_left hb hμ'
  have priceReal : (1+tolerance:ℝ) ≤ (L:ℝ)^2 * (∑ e,(edgePrice c k l e:ℝ)) +
      (L:ℝ)*((c.multiplier k l:ℝ)*(required c.box.role:ℝ)+∑ i,
        boxIntercept (grouped c k l i:ℝ) (c.multiplier k l:ℝ) (c.refAngle k l i:ℝ)
          (low c.box i:ℝ) (high c.box i:ℝ)) + (correction c:ℝ)*(squarePrice c k l:ℝ) := by
    unfold minimumPrice at hprice
    unfold boxIntercept load TwoFan.Prices.Radial.slope at hprice ⊢
    exact_mod_cast hprice
  have hL : 0 ≤ (L:ℝ) := by norm_num [L,Q]
  exact priceReal.trans (by gcongr; linarith only [hs,haux])

private theorem separate_two (r : Fin 9) (f η : Fin 9 → ℝ) (m : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, 0 ≤ η i)
    (h1 : m ≤ f r) (h2 : m ≤ f (next r)) :
    m*(η r+η (next r)) ≤ ∑ i, f i*η i := by
  have hne : ∀ i : Fin 9, i ≠ next i := by native_decide
  have hlocal : m*(η r+η (next r)) ≤ ∑ i ∈ ({r,next r} : Finset (Fin 9)), f i*η i := by
    rw [Finset.sum_pair (hne r),mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (hh r))
      (mul_le_mul_of_nonneg_right h2 (hh (next r)))
  exact hlocal.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({r,next r} : Finset (Fin 9)))
    (fun i _ _ => mul_nonneg (hf i) (hh i)))

theorem add_excess (c : Chart) (h : PriceValid c) (k l : Fin 9) (a t : Fin 9 → ℝ) (g : ℝ)
    (ht : ∀ i, load (a (group c.box.role i)) ≤ t i)
    (hbonus : c.box.role ≠ 0 →
      (extraRate : ℝ)*g^2 ≤ t (repeated c.box.role)-load (a (group c.box.role (repeated c.box.role))) +
        (t (next (repeated c.box.role))-load (a (group c.box.role (next (repeated c.box.role)))))) :
    (∑ i,(fee c k l i:ℝ)*load (a (group c.box.role i))) +
      (c.bonus:ℝ)*(extraRate:ℝ)*g^2 ≤ ∑ i, (fee c k l i:ℝ)*t i := by
  let η := fun i => t i-load (a (group c.box.role i))
  have pos (i : Fin 9) : 0 ≤ η i := sub_nonneg.mpr (ht i)
  obtain ⟨_,_,hm,hzero,H⟩ := h
  obtain ⟨hk,hr,hn,_,_,_⟩ := H k l
  have paid : (c.bonus:ℝ)*(extraRate:ℝ)*g^2 ≤ ∑ i,(fee c k l i:ℝ)*η i := by
    by_cases hz : c.box.role=0
    · rw [hzero hz]; simp only [Rat.cast_zero,zero_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (by exact_mod_cast hk i) (pos i))
    · have h1 := separate_two (repeated c.box.role) (fun i => (fee c k l i:ℝ)) η (c.bonus:ℝ)
        (fun i => by exact_mod_cast hk i) pos (by exact_mod_cast hr) (by exact_mod_cast hn)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hbonus hz) (by exact_mod_cast hm)).trans h1
  have eq (i : Fin 9) : (fee c k l i:ℝ)*t i =
      (fee c k l i:ℝ)*load (a (group c.box.role i)) + (fee c k l i:ℝ)*η i := by dsimp [η]; ring
  rw [Finset.sum_congr rfl (fun i _ => eq i), Finset.sum_add_distrib]
  linarith

end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
