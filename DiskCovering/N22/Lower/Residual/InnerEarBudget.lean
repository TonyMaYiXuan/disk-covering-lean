module

public import DiskCovering.N22.Lower.Residual.ScalarBudget

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.InnerEarBudget

open scoped BigOperators

theorem sum_delete_pair {n : ℕ} (p q : Fin n) (hpq : p≠q) (f : Fin n→ℝ) :
    (∑ i,f i)=(∑ i∈Finset.univ\{p,q},f i)+f p+f q := by
  classical
  have h : (∑ i∈Finset.univ\{p,q},f i)=(∑ i,f i)-(f p+f q) := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    simp [hpq]
  linarith

theorem remaining_card {n : ℕ} (hn : n=7) (p q : Fin n) (hpq : p≠q) :
    (Finset.univ\({p,q} : Finset (Fin n))).card=5 := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hpq,hn]

theorem finite_band_impossible {n : ℕ} (hn : n=7) (p q : Fin n) (hpq : p≠q)
    (arc net : Fin n→ℝ) (price f a b : ℝ)
    (hprice : 0≤price) (hcircle : 1≤∑ i,net i)
    (harc : 1-7*arcCap≤∑ i,arc i)
    (hfree : ∀ i,i≠p→i≠q→net i+price*arc i≤f)
    (hear : net p+net q+price*(arc p+arc q)≤a+b)
    (hstrict : 5*f+a+b-price*(1-7*arcCap)<1) : False := by
  classical
  have hrest : (∑ i∈Finset.univ\{p,q},net i)+
      price*(∑ i∈Finset.univ\{p,q},arc i)≤5*f := by
    have h := Finset.sum_le_sum (s := Finset.univ\{p,q}) (fun i hi => by
      have hnmem := (Finset.mem_sdiff.mp hi).2
      have hnp : i≠p := by intro he; apply hnmem; simp [he]
      have hnq : i≠q := by intro he; apply hnmem; simp [he]
      exact hfree i hnp hnq)
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul,remaining_card hn p q hpq,Nat.cast_ofNat] using h
  have hsnet := sum_delete_pair p q hpq net
  have hsarc := sum_delete_pair p q hpq arc
  have hpaid := mul_le_mul_of_nonneg_left harc hprice
  rw [hsnet] at hcircle
  rw [hsarc, add_assoc, mul_add] at hpaid
  linarith only [hcircle, hrest, hear, hpaid, hstrict]

theorem tail_impossible {n : ℕ} (hn : n=7) (p q : Fin n) (hpq : p≠q)
    (arc net : Fin n→ℝ) (price f ear : ℝ)
    (hprice : 0≤price) (hcircle : 1≤∑ i,net i)
    (harc : 1-7*arcCap≤∑ i,arc i) (hp : arc p≤arcCap) (hq : arc q≤arcCap)
    (hfree : ∀ i,i≠p→i≠q→net i+price*arc i≤f)
    (hear : net p+net q≤ear)
    (hstrict : 5*f+ear-price*(1-9*arcCap)<1) : False := by
  have hpair : net p+net q+price*(arc p+arc q)≤ear+2*price*arcCap := by
    have h := mul_le_mul_of_nonneg_left (add_le_add hp hq) hprice
    nlinarith
  apply finite_band_impossible hn p q hpq arc net price f ear (2*price*arcCap)
    hprice hcircle harc hfree hpair
  nlinarith

end DiskCovering.N22.Lower.Residual.InnerEarBudget
