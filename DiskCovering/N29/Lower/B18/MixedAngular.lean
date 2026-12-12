module

public import DiskCovering.N29.Lower.B18.MixedPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval
open scoped BigOperators Classical
noncomputable section

theorem pad_cast {M : ℕ} (f : Fin M→ℚ) (i : Fin 9) : (padRat f i:ℝ)=pad (fun j => (f j:ℝ)) i := by
  by_cases h : i.val<M <;> simp [padRat,pad,h]

theorem average_supported (m : ℕ) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (zero : ∀ i,m≤ i.val → x i=0)
    (f g : (Fin 4→Fin 9)→ℝ) (bound : ∀ t,(∀ j,(t j).val<m) → f t≤g t) :
    Energy.Simplex.QuarticSimplex.average x f≤Energy.Simplex.QuarticSimplex.average x g := by
  apply Finset.sum_le_sum
  intro t _
  by_cases live : ∀ j,(t j).val<m
  · exact mul_le_mul_of_nonneg_left (bound t live) (Finset.prod_nonneg (fun j _ => hx (t j)))
  · push Not at live
    obtain ⟨j,hi⟩ := live
    have van : Energy.Simplex.QuarticSimplex.weight x t=0 := Finset.prod_eq_zero (Finset.mem_univ j) (zero (t j) hi)
    simp only [van,zero_mul,le_refl]

theorem angle_sound (t : Fin 648) (c : Port t→Point)
    (hp : ∀ i,0<length (c i)) (wind : (∑ i,gap c i)=2*Real.pi)
    (lim : ∀ i,|gap c i|≤(maxHalf (double t i):ℝ)+maxHalf (double t (finRotate (m t) i)))
    (ok : angular t (filled t (elimination t))=true) :
    (price t:ℝ)<(∑ p : Fin 36,(cond t (elimination t) p:ℝ)*sqDist
      (anchor (extPoint c (portData.get p).1)) (anchor (extPoint c (portData.get p).2)))+
      ∑ i,(κ t i:ℝ)*gap c i := by
  let A := filled t (elimination t)
  let σ := surplusOf (C t)
  let x := coordinates (C t) (pad (gap c))
  obtain ⟨positive,checks,verified⟩ := of_decide_eq_true ok
  have hm : m t≤9 := by have h := (slots t).2; change m t=7 ∨ m t=8 at h; omega
  have cap (i) : pad (gap c) i≤(C t i:ℝ) := by
    by_cases hi : i.val<m t
    · simpa only [C,pad,padRat,hi,dite_eq_left,localMax,Rat.cast_add] using (le_abs_self _).trans (lim ⟨i.val,hi⟩)
    · simp [C,pad,padRat,hi]
  have σpos : 0<σ := by
    have p : (6283186/1000000:ℝ)<((∑ i,C t i):ℚ) := by
      have cast := (Rat.cast_lt (K:=ℝ)).2 positive
      simpa only [Rat.cast_div,Rat.cast_ofNat] using cast
    dsimp [σ,surplusOf,capSum']; linarith only [p,Real.pi_lt_d6]
  obtain ⟨hx,one,turns⟩ := simplex' (C t) (pad (gap c)) ((pad_sum hm _).trans wind) cap σpos
  have close : |σ-2*(A.radius:ℝ)|≤(eps:ℝ) := by
    change |surplusOf (C t)-2*(H t:ℝ)|≤(eps:ℝ)
    simp only [surplusOf,capSum',H,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
    norm_num [eps]
    apply abs_le.mpr
    constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
  have lo (p) : Energy.Simplex.QuarticSimplex.average x (fun w => (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p w:ℝ)/10000000)≤
      (cond t (elimination t) p:ℝ)*sqDist (anchor (extPoint c (portData.get p).1)) (anchor (extPoint c (portData.get p).2)) := by
    apply (DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.chord_lower A checks σ close p x hx one).trans_eq
    rw [chords (slots t).2 c (C t) wind hp σpos cap p]
    change ((2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*cond t (elimination t) p:ℚ):ℝ)*(1-Real.cos ((maxChord t p:ℝ)-_))=_
    simp [maxChord,σ,x]; ring
  have word (w : Fin 4→Fin 9) (live : ∀ j,(w j).val<m t) :
      (1/10000000:ℝ)≤(∑ p,(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p w:ℝ)/10000000)+(correction t w:ℝ) := by
    have u : (1:ℝ)≤(∑ p,(DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.entry A p w:ℝ))+(⌊correction t w*10000000⌋:ℤ) := by exact_mod_cast verified w live
    have v : ((⌊correction t w*10000000⌋:ℤ):ℝ)≤(correction t w:ℝ)*10000000 := by exact_mod_cast Int.floor_le (correction t w*10000000)
    rw [←Finset.sum_div]; linarith
  have van (i : Fin 9) (h : m t≤ i.val) : x i=0 := by
    simp [x,coordinates,C,padRat,pad,not_lt.mpr h]
  have avg := average_supported (m t) x hx van _ _ word
  rw [Energy.Simplex.QuarticSimplex.average_const x one,Energy.Simplex.QuarticSimplex.average_add,Energy.Simplex.QuarticSimplex.average_sum] at avg
  have formula : (fun w : Fin 4→Fin 9 => (correction t w:ℝ))=
      (fun w => ((∑ i,(K t i:ℝ)*(C t i:ℝ))-((2*(H t:ℝ)+(eps:ℝ))/4)*(∑ j,(K t (w j):ℝ)))-(price t:ℝ)) := by
    funext w; simp [correction]
  rw [formula,Energy.Simplex.QuarticSimplex.average_sub,Energy.Simplex.QuarticSimplex.average_sub,Energy.Simplex.QuarticSimplex.average_const x one,
    Energy.Simplex.QuarticSimplex.average_const x one,Energy.Simplex.QuarticSimplex.average_smul,Energy.Simplex.QuarticSimplex.average_sum] at avg
  have projected (k : Fin 4) : Energy.Simplex.QuarticSimplex.average x (fun w : Fin 4→Fin 9 => (K t (w k):ℝ))=
      ∑ i,x i*(K t i:ℝ) := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.projection x one k (fun i => (K t i:ℝ))
  simp_rw [projected] at avg
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at avg
  have nonneg (i) : 0≤(K t i:ℝ) := by by_cases hi : i.val<m t <;> simp [K,padRat,hi,κ]; positivity
  have line := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_nonneg (hx i) (nonneg i))
  have upper : σ≤2*(H t:ℝ)+(eps:ℝ) := by
    change |σ-2*(H t:ℝ)|≤(eps:ℝ) at close
    linarith only [(abs_le.mp close).2]
  have eq (i : Fin 9) : (K t i:ℝ)*pad (gap c) i=pad (fun j => (κ t j:ℝ)*gap c j) i := by
    by_cases hi : i.val<m t <;> simp [K,padRat,pad,hi]
  have orig : (∑ i,(κ t i:ℝ)*gap c i)=(∑ i,(K t i:ℝ)*(C t i:ℝ))-σ*(∑ i,x i*(K t i:ℝ)) := by
    rw [←pad_sum hm (fun j => (κ t j:ℝ)*gap c j)]
    simp_rw [←eq,turns,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [orig]
  linarith only [avg,Finset.sum_le_sum (s:=Finset.univ) (fun p _ => lo p),mul_le_mul_of_nonneg_right upper line]
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed.Bank
