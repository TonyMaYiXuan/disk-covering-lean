module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialEnvelope
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialEnvelope

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
open scoped BigOperators

def weightScale : ℚ := 10^10
def extraRate : ℚ := (49/200)*M*L
def tolerance : ℚ := 1/10^6
def usableCap (r : Fin 10) (i : Fin 9) : ℚ := if i ∈ active r then apertureCap else 0

def bucket {m n : ℕ} {α : Type*} [AddCommMonoid α]
    (id : Fin m → Fin n) (w : Fin m → α) (i : Fin n) : α :=
  ∑ e, if id e=i then w e else 0

theorem bucket_charge {m n : ℕ} {α : Type*} [CommSemiring α]
    (id : Fin m → Fin n) (w : Fin m → α) (a : Fin n → α) :
    ∑ i, bucket id w i*a i = ∑ e, w e*a (id e) := by
  unfold bucket
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [ite_mul]

def incident {α : Type*} [AddCommMonoid α] (w : Fin 36 → α) (i : Fin 9) : α :=
  bucket (fun e => (pairs e).1) w i + bucket (fun e => (pairs e).2) w i

theorem incident_charge {α : Type*} [CommSemiring α] (w : Fin 36 → α) (a : Fin 9 → α) :
    (∑ i, incident w i*a i) = ∑ e, w e*(a (pairs e).1+a (pairs e).2) := by
  simp only [incident, add_mul, Finset.sum_add_distrib, bucket_charge, mul_add]

structure Chart where
  graph : Row
  role : Fin 10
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
def grouped (c : Chart) (k l : Fin 9) (i : Fin 9) := bucket (group c.role) (fee c k l) i
def correction (c : Chart) := L*c.bonus*extraRate
def squarePrice (c : Chart) (k l : Fin 9) :=
  gapVertex c.role (repeated c.role) k * gapVertex c.role (repeated c.role) l - 4/10000

def minimumPrice (c : Chart) (k l : Fin 9) : ℚ :=
  L^2*(∑ e, edgePrice c k l e) +
    L*(c.multiplier k l*required c.role +
      ∑ i, intercept (grouped c k l i) (c.multiplier k l) (c.refAngle k l i)
        (usableCap c.role i)) + correction c*squarePrice c k l

def AngularValid (c : Chart) : Prop :=
  (∀ e, trigValid (phaseCenter c.role (pairs e).1 (pairs e).2) (c.samples e)) ∧
  ∀ e a b', c.lower e a b' ≤ polarLower c.role (c.samples e) a b'
instance (c : Chart) : Decidable (AngularValid c) := by unfold AngularValid; infer_instance

def PriceValid (c : Chart) : Prop :=
  SchurValid pairs c.graph ∧ (∑ e, (c.graph.weight e : ℚ)) = weightScale ∧
    0 ≤ c.bonus ∧ (c.role=0 → c.bonus=0) ∧
    ∀ k l, (∀ i, 0 ≤ fee c k l i) ∧
      c.bonus ≤ fee c k l (repeated c.role) ∧ c.bonus ≤ fee c k l (next (repeated c.role)) ∧
      0 ≤ c.multiplier k l ∧ (∀ i, 0 ≤ c.refAngle k l i) ∧
      1+tolerance ≤ minimumPrice c k l
instance (c : Chart) : Decidable (PriceValid c) := by unfold PriceValid; infer_instance

theorem base_cost (c : Chart) (h : PriceValid c) (k l : Fin 9)
    (a : Fin 9 → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (usableCap c.role i : ℝ))
    (hb : (required c.role:ℝ) ≤ ∑ i, a i) :
    (1+tolerance : ℝ) ≤
      (L:ℝ)^2*(∑ e,(edgePrice c k l e:ℝ)) +
      (L:ℝ)*(∑ i,(fee c k l i:ℝ)*load (a (group c.role i))) +
      (correction c:ℝ)*(squarePrice c k l:ℝ) := by
  obtain ⟨_,_,_,_,ht⟩ := h
  obtain ⟨hn,_,_,hμ,href,hprice⟩ := ht k l
  have hμ' : 0 ≤ (c.multiplier k l:ℝ) := by exact_mod_cast hμ
  have hkb (i : Fin 9) : 0 ≤ grouped c k l i := by
    unfold grouped bucket
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> first | exact hn _ | exact le_rfl)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 9) _ =>
    priced (grouped c k l i) (c.multiplier k l) (c.refAngle k l i) (a i)
      (usableCap c.role i) (by exact_mod_cast hkb i) (by exact_mod_cast href i) (ha i).1 (ha i).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hgrp : (∑ i, (grouped c k l i : ℝ)*load (a i)) =
      ∑ i, (fee c k l i:ℝ)*load (a (group c.role i)) := by
    simpa only [grouped,bucket,Rat.cast_sum,apply_ite,Rat.cast_zero] using bucket_charge (group c.role)
      (fun i => (fee c k l i:ℝ)) (fun i => load (a i))
  rw [hgrp] at hs
  have haux := mul_le_mul_of_nonneg_left hb hμ'
  have priceReal : (1+tolerance:ℝ) ≤ (L:ℝ)^2 * (∑ e,(edgePrice c k l e:ℝ)) +
      (L:ℝ)*((c.multiplier k l:ℝ)*(required c.role:ℝ)+∑ i,
        intercept (grouped c k l i:ℝ) (c.multiplier k l:ℝ) (c.refAngle k l i:ℝ)
          (usableCap c.role i:ℝ)) + (correction c:ℝ)*(squarePrice c k l:ℝ) := by
    unfold minimumPrice at hprice
    unfold intercept load slope at hprice ⊢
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
    (ht : ∀ i, load (a (group c.role i)) ≤ t i)
    (hbonus : c.role ≠ 0 →
      (extraRate : ℝ)*g^2 ≤ t (repeated c.role)-load (a (group c.role (repeated c.role))) +
        (t (next (repeated c.role))-load (a (group c.role (next (repeated c.role)))))) :
    (∑ i,(fee c k l i:ℝ)*load (a (group c.role i))) +
      (c.bonus:ℝ)*(extraRate:ℝ)*g^2 ≤ ∑ i, (fee c k l i:ℝ)*t i := by
  let η := fun i => t i-load (a (group c.role i))
  have pos (i : Fin 9) : 0 ≤ η i := sub_nonneg.mpr (ht i)
  obtain ⟨_,_,hm,hzero,H⟩ := h
  obtain ⟨hk,hr,hn,_,_,_⟩ := H k l
  have paid : (c.bonus:ℝ)*(extraRate:ℝ)*g^2 ≤ ∑ i,(fee c k l i:ℝ)*η i := by
    by_cases hz : c.role=0
    · rw [hzero hz]; simp only [Rat.cast_zero,zero_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (by exact_mod_cast hk i) (pos i))
    · have h1 := separate_two (repeated c.role) (fun i => (fee c k l i:ℝ)) η (c.bonus:ℝ)
        (fun i => by exact_mod_cast hk i) pos (by exact_mod_cast hr) (by exact_mod_cast hn)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hbonus hz) (by exact_mod_cast hm)).trans h1
  have eq (i : Fin 9) : (fee c k l i:ℝ)*t i =
      (fee c k l i:ℝ)*load (a (group c.role i)) + (fee c k l i:ℝ)*η i := by dsimp [η]; ring
  rw [Finset.sum_congr rfl (fun i _ => eq i), Finset.sum_add_distrib]
  linarith

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
