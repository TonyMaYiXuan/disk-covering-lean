module

public import DiskCovering.N29.Lower.B18.BlendPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
open Geometry.Basic (length vsmul)
open Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.Energy Energy.Graph Energy.Simplex.QuarticSimplex
open scoped BigOperators Classical
noncomputable section

private theorem projection (x : Fin 9→ℝ) (one : ∑ i,x i=1) (k : Fin 5) (f : Fin 9→ℝ) :
    average x (fun t : Fin 5→Fin 9 => f (t k))=∑ i,x i*f i := by
  let E := (Fin.insertNthEquiv (fun _ : Fin 5 => Fin 9) k).symm
  let F (u : Fin 9 × (Fin 4→Fin 9)) := (x u.1*f u.1)*Energy.Simplex.QuarticSimplex.weight x u.2
  have form (t : Fin 5→Fin 9) : Energy.Simplex.QuarticSimplex.weight x t*f (t k)=F (E t) := by
    change (∏ j,x (t j))*f (t k)=(x (t k)*f (t k))*(∏ h,x (t (k.succAbove h)))
    rw [Fin.prod_univ_succAbove (fun j => x (t j)) k]; ring
  unfold average
  simp_rw [form]
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F,←Finset.mul_sum,weight_sum x one,mul_one]

theorem affine (r : Row) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    average x (fun t : Fin 5→Fin 9 => (adjustment r t:ℝ))≤
      (∑ i,(κ r i:ℝ)*((gapCap:ℝ)-surplus*x i))-(ceiling r:ℝ) := by
  have form : (fun t : Fin 5→Fin 9 => (adjustment r t:ℝ))=
      (fun t => (((∑ i,(κ r i:ℝ)*(gapCap:ℝ))-
        (((surplusApprox:ℝ)+(eps:ℝ))/5)*(∑ k,(κ r (t k):ℝ))))-(ceiling r:ℝ)) := by
    funext t
    unfold adjustment
    push_cast
    rfl
  have projected :
      average x (fun t : Fin 5→Fin 9 => ∑ k,(κ r (t k):ℝ)) =
        ∑ _ : Fin 5,∑ i,x i*(κ r i:ℝ) := by
    rw [average_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact projection x one k (fun i => (κ r i:ℝ))
  rw [form,average_sub,average_sub,average_const x one,average_const x one,average_smul,projected]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_sub,Finset.sum_sub_distrib]
  have factor : (∑ i,(κ r i:ℝ)*(surplus*x i))=surplus*(∑ i,x i*(κ r i:ℝ)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [factor]
  have pos : 0≤∑ i,x i*(κ r i:ℝ) := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (by unfold κ; positivity))
  have up : surplus≤(surplusApprox:ℝ)+(eps:ℝ) := by linarith only [(abs_le.mp DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.approx).2]
  linarith only [mul_le_mul_of_nonneg_right up pos]

theorem row_bound {n : ℕ} (r : Row) (E : Elimination) (hG : gramCheck r E=true) (hP : prices r=true)
    (d : Fin n→Point) (o : Fin 9→Fin n) (nr : ∀ i,o i≠o (finRotate 9 i))
    (w : Fin 9→Point) (z : Node→Point)
    (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (out : ∀ i,z (outer i)=vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i))
    (rangeW : ∀ i,radial (d (o i))-1≤radial (w i) ∧ radial (w i)≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (raw : ∀ e : Fin 60,sqDist (z (centers e).1) (z (centers e).2)≤rodCap d o e)
    (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (foot : Real.pi-9*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i))))
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) :
    let x := coordinate o w
    average x (fun t => (rowTicks r (samples r E) t:ℝ)/(scale:ℝ))≤0 := by
  intro x
  let u := fun i => displaced (a r i:ℝ) (b r i:ℝ) (w i)
  let z' := replaceTips z u
  obtain ⟨_,hx,one,turns⟩ := simplex o w wind lim
  have uc (i) : capAt o i=gapCap := by simp only [capAt,angleCap,nr,decide_false,Bool.false_eq_true,ite_false,gapCap]
  have df : deficit o=surplus := by simp [deficit,capSum,uc,surplus,nsmul_eq_mul]
  have turnId (i) : (gapCap:ℝ)-surplus*x i=turn w i := by simpa only [uc,df] using (turns i).symm
  have changed := change_legs d o (labelFor 4) w z (fun i => (a r i:ℝ)) (fun i => (b r i:ℝ)) hw out rangeW raw
  have rods : weightedEnergy centers (fun e => (weight r e:ℝ)) z'≤∑ e : Fin 60,(weight r e:ℝ)*rodBill r d o e :=
    Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (changed e) (by unfold weight; positivity))
  have upper := (gram_sound r E hG z').trans rods
  have lo (p : Fin 36) :
      average x (fun t => (chordTicks (samples r E) p t:ℝ)/(scale:ℝ))≤
        (conductance E p:ℝ)*sqDist (u (portData.get p).1) (u (portData.get p).2) := by
    have m := (average_mono x hx _ _ (sample_le r E p)).trans (DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar.angular (harmonic r E p) p x hx one)
    apply m.trans_eq
    dsimp only [u]
    have chord := displaced_chord o w (fun i => (a r i:ℝ)) (fun i => (b r i:ℝ)) nr hw wind lim p
    dsimp only at chord
    rw [chord]
    simp only [harmonic,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat]
    ring
  have fix := affine r x hx one
  simp_rw [turnId] at fix
  have costs := paid r hP d o w range foot stepCap
  have interpolate (t : Fin 5→Fin 9) : (rowTicks r (samples r E) t:ℝ)/(scale:ℝ)≤
      (∑ p : Fin 36,(chordTicks (samples r E) p t:ℝ)/(scale:ℝ))+(adjustment r t:ℝ) := by
    let v := adjustment r t
    have f : ((⌊v*(scale:ℚ)⌋:ℤ):ℚ)/(scale:ℚ)≤v := (div_le_iff₀ (by norm_num [scale])).mpr (Int.floor_le _)
    have f' : ((⌊v*(scale:ℚ)⌋:ℤ):ℝ)/(scale:ℝ)≤(v:ℝ) := by exact_mod_cast f
    rw [rowTicks,Int.cast_add,Int.cast_sum,add_div,Finset.sum_div]
    exact add_le_add_right f' _
  have avg := average_mono x hx _ _ interpolate
  rw [average_add,average_sum] at avg
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => lo p)
  have e : weightedEnergy tips (fun p => (conductance E p:ℝ)) z' =
      ∑ p : Fin 36,(conductance E p:ℝ)*sqDist (u (portData.get p).1) (u (portData.get p).2) := by
    simp [weightedEnergy,tips,z',replace_tip]
  rw [e] at upper
  linarith only [avg,all,upper,fix,costs]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Bank
