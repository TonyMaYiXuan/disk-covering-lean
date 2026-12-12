module

public import DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.Bounds

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
open scoped Classical BigOperators
noncomputable section

def slot (i : Fin 7) : Fin 9 := ⟨i.val+2,by omega⟩

theorem slot_injective : Function.Injective slot := by
  intro i j h
  apply Fin.ext
  have e:=congrArg Fin.val h
  change i.val+2=j.val+2 at e
  omega

def cap (i : Fin 7) : ℝ := if i=6 then 1.769 else 0.794

private theorem image_sum {α β : Type*} [DecidableEq β] (f : α→β) (v : β→ℝ)
    (pos : ∀ b,0≤v b) (A : Finset α) : ∑ b∈A.image f,v b≤∑ a∈A,v (f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.image_insert,Finset.sum_insert ha]
    by_cases h : f a∈t.image f
    · rw [Finset.insert_eq_of_mem h]
      linarith only [ih,pos (f a)]
    · rw [Finset.sum_insert h]
      exact add_le_add (le_refl (v (f a))) ih

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem excluded (hU : D.rho<upperRadius) (hB : D.B≤17) (o : Fin 9→Fin D.B)
    (profile : Profile o) (g : Fin 7→ℝ) (hs : (∑ i,g i)=2*Real.pi)
    (bill : ∀ i,g i≤cap i-1.03*((D.halfArc (o (slot i)))^2+(D.halfArc (o (slot (finRotate 7 i))))^2))
    (dup : ∀ i : Fin 7,i≠6 → o (slot i)=o (slot (finRotate 7 i)) → g i≤0.573) : False := by
  classical
  let f:=fun i : Fin 7=>o (slot i)
  let a:=fun i : Fin 7=>D.halfArc (f i)
  let V:=Finset.univ.image f
  let fee:=fun i : Fin 7=>cap i-1.03*(a i^2+a (finRotate 7 i)^2)-g i
  have pos (i : Fin 7) : 0≤fee i:=sub_nonneg.mpr (bill i)
  have total : ∑ i,fee i=6.533-2.06*(∑ i,a i^2)-2*Real.pi:=by
    have perm:=Equiv.sum_comp (finRotate 7) (fun i=>a i^2)
    have priceSum : (∑ i,cap i)=6.533:=by norm_num [cap,Fin.sum_univ_succ]
    simp only [fee,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,perm,hs,priceSum]
    ring
  have tangent (v : ℝ) : 0≤(∑ i,a i^2)-2*v*(∑ i,a i)+7*v^2 := by
    have h:=Finset.sum_nonneg (s:=(Finset.univ : Finset (Fin 7))) (fun i _=>sq_nonneg (a i-v))
    have cross : (∑ i, 2 * a i * v) = 2 * v * (∑ i, a i) := by
      calc
        _ = ∑ i, (2 * v) * a i := Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := (Finset.mul_sum ..).symm
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cross, Nat.cast_ofNat] at h
    exact h
  have budget:=DiskCovering.N30.Lower.Classification.TwoFanFootprints.budget D hU V
  have sums : ∑ o∈V,D.halfArc o≤∑ i,a i := image_sum f D.halfArc (fun k=>(D.halfArc_pos k).le) Finset.univ
  have b17 : (D.B:ℝ)≤17:=by exact_mod_cast hB
  by_cases hinj : Function.Injective f
  · have bv : V.card=7:=by simp [V,Finset.card_image_of_injective _ hinj]
    rw [bv] at budget
    have h:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>pos i)
    rw [total] at h
    linarith only [h,tangent 0.135,sums,budget,b17,Real.pi_gt_d6]
  · obtain ⟨u,v,same,ne⟩:=Function.not_injective_iff.mp hinj
    obtain inj|⟨r,eq,loc⟩:=profile
    · exact ne (slot_injective (inj same))
    have swap : ∀ i j : Fin 7,slot j=finRotate 9 (slot i) → i≠6 ∧ j=finRotate 7 i := by decide +kernel
    have pair : ∃ i : Fin 7,slot i=r ∧ i≠6 ∧ f i=f (finRotate 7 i) := by
      rcases loc (slot u) (slot v) same with e|e|e
      · exact False.elim (ne (slot_injective e))
      · have t:=swap u v (e.1.symm ▸ e.2)
        exact ⟨u,e.1,t.1,t.2 ▸ same⟩
      · have t:=swap v u (e.1.symm ▸ e.2)
        exact ⟨v,e.1,t.1,t.2 ▸ same.symm⟩
    obtain ⟨i,role,notLast,rep⟩:=pair
    let E:=(Finset.univ : Finset (Fin 7)).erase i
    have inj : Set.InjOn f E:=by
      intro j hj k hk e
      have nj : slot j≠r:=fun h=>(Finset.mem_erase.mp hj).1 (slot_injective (h.trans role.symm))
      have nk : slot k≠r:=fun h=>(Finset.mem_erase.mp hk).1 (slot_injective (h.trans role.symm))
      obtain eq|h|h:=loc _ _ e
      · exact slot_injective eq
      · exact False.elim (nj h.1)
      · exact False.elim (nk h.1)
    have six : 6≤V.card:=by
      have h:=Finset.card_le_card (Finset.image_mono f (Finset.subset_univ E))
      rw [Finset.card_image_iff.mpr inj] at h
      simpa [E] using h
    have sixR : (6:ℝ)≤V.card:=by exact_mod_cast six
    have sq (j : Fin 7) : (a j)^2≤0.219806^2:=
      pow_le_pow_left₀ (D.halfArc_pos _).le (DiskCovering.N30.Lower.Classification.TwoFanFootprints.half_cap D hU _) 2
    have saved : 0.12≤fee i:=by
      have step:=dup i notLast rep
      dsimp only [fee,cap]
      rw [ite_eq_right notLast]
      linarith only [sq i,sq (finRotate 7 i),step]
    have h:=saved.trans (Finset.single_le_sum (fun j _=>pos j) (Finset.mem_univ i))
    rw [total] at h
    linarith only [h,tangent 0.1,sums,budget,b17,sixR,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile
