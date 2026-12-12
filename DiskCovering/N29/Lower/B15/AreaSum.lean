module

public import DiskCovering.N29.Lower.B15.AreaPrice
public import DiskCovering.N29.Lower.B15.Turns
public import DiskCovering.N29.Lower.Classification.SignedShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenArea
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice DiskCovering.N29.Lower.B15.Classification.FifteenTurns
open scoped BigOperators Classical
noncomputable section

private theorem cancel_count {ι : Type*} (S : Finset ι) {u w : ℝ} (f : ι→ℝ)
    (hn : 0<S.card) (H : ∀ i∈S,u+(S.card:ℝ)*f i≤w) :
    u+∑ i∈S,f i≤w := by
  have h := Finset.sum_le_sum H
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at h
  apply le_of_mul_le_mul_left (a:=(S.card:ℝ)) _ (by exact_mod_cast hn)
  linarith only [h]

/-- A single multiplier and cone bound for an owner's entire set of positive sides.
The choice precedes all angles, radii of shared witnesses and incident edges. -/
def Supports (R : Tariff) (limit : ℕ) : Prop :=
  ∀ m : ℕ, 0<m → m≤limit → ∀ v : ℝ, (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q →
    ∃ l K : ℝ, Real.arcsin (2/v)≤K ∧ 0≤l ∧ l≤(R.c:ℝ) ∧
      ∀ x W δ : ℝ, 0≤δ ∧ δ≤82/100 → DiskCovering.N29.Lower.Classification.EightPrice.Face x W v δ →
        (R.p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v+
          (m:ℝ)*(((R.g:ℝ)+l)*δ/2-x^2*Real.sin δ/2)+((R.c:ℝ)-l)*K ≤
        (R.p:ℝ)*footprintCap+(m:ℝ)*R.fee

theorem fifteen_supports (k : Bool) : Supports (tariff k) 11 := by
  intro m pos small v domain
  let i : Fin 11 := ⟨m-1,by omega⟩
  have bound : (i.val:ℝ)+1=(m:ℝ) := by exact_mod_cast (show i.val+1=m by dsimp [i]; omega)
  obtain ⟨j,hj⟩ := owner_strip domain
  have caps := cone_bound (k:=k) (m:=i) hj
  refine ⟨coupon k i j,coneUp j,caps.1,caps.2.1,caps.2.2,?_⟩
  intro x W δ hδ F
  simpa only [bound] using (positive_edge k i j hj hδ F).le

theorem grouped_with {ι : Type*} {R : Tariff} {limit : ℕ} (prices : Supports R limit)
    (hp : (0:ℝ)≤R.p) (hc : (0:ℝ)≤R.c) (S : Finset ι) {v : ℝ}
    (X Z : ι→ℝ) (small : S.card≤limit)
    (domain : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q)
    (foot : DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v≤(footprintCap:ℝ))
    (actual : ∀ i∈S,∃ x W δ : ℝ, 0≤δ ∧ δ≤82/100 ∧
      DiskCovering.N29.Lower.Classification.EightPrice.Face x W v δ ∧ X i=δ/2 ∧ Z i=x^2*Real.sin δ/2) :
    (R.p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v+
      (R.g:ℝ)*(∑ i∈S,X i)-(∑ i∈S,Z i)+
      (R.c:ℝ)*min (∑ i∈S,X i) (Real.arcsin (2/v)) ≤
    (R.p:ℝ)*footprintCap+(S.card:ℝ)*R.fee := by
  classical
  by_cases empty : S=∅
  · subst S
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    have z := mul_le_mul_of_nonneg_left (min_le_left 0 (Real.arcsin (2/v))) hc
    linarith only [z,mul_le_mul_of_nonneg_left foot hp]
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  obtain ⟨l,K,cone,lc,rc,edge⟩ := prices S.card pos small v domain
  have left := mul_le_mul_of_nonneg_left (min_le_left (∑ i∈S,X i) (Real.arcsin (2/v))) lc
  have right := mul_le_mul_of_nonneg_left
    ((min_le_right (∑ i∈S,X i) (Real.arcsin (2/v))).trans cone) (sub_nonneg.mpr rc)
  have total := cancel_count S (u:=(R.p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v+((R.c:ℝ)-l)*K)
    (w:=(R.p:ℝ)*footprintCap+(S.card:ℝ)*R.fee) (fun i => ((R.g:ℝ)+l)*X i-Z i) pos (by
      intro i hi
      obtain ⟨x,W,δ,hδ,upper,F,hX,hZ⟩ := actual i hi
      rw [hX,hZ]
      linarith only [edge x W δ ⟨hδ,upper⟩ F])
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at total
  change (R.p:ℝ)*_+(R.g:ℝ)*_ - _+(R.c:ℝ)*_≤(R.p:ℝ)*_+_*R.fee
  change l*_≤l*_ at left
  change ((R.c:ℝ)-l)*_≤((R.c:ℝ)-l)*K at right
  linarith only [total,left,right]


theorem grouped_charge {ι : Type*} (S : Finset ι) (k : Bool) {v : ℝ}
    (X Z : ι→ℝ) (small : S.card≤11)
    (domain : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q)
    (foot : DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v≤(footprintCap:ℝ))
    (actual : ∀ i∈S,∃ x W δ : ℝ, 0≤δ ∧ δ≤82/100 ∧
      DiskCovering.N29.Lower.Classification.EightPrice.Face x W v δ ∧ X i=δ/2 ∧ Z i=x^2*Real.sin δ/2) :
    ((tariff k).p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v+
      ((tariff k).g:ℝ)*(∑ i∈S,X i)-(∑ i∈S,Z i)+
      ((tariff k).c:ℝ)*min (∑ i∈S,X i) (Real.arcsin (2/v)) ≤
    ((tariff k).p:ℝ)*footprintCap+(S.card:ℝ)*(tariff k).fee :=
  grouped_with (fifteen_supports k) (by exact_mod_cast (tariff_pos k).1.le)
    (by exact_mod_cast (tariff_pos k).2.2) S X Z small domain foot actual

private theorem fibers {n b : ℕ} (O : Finset (Fin n)) (o : Fin b→Fin n)
    (h : ∀ i,o i∈O) (T : Finset (Fin b)) (f : Fin b→ℝ) :
    (∑ j∈O,∑ i∈T.filter (fun i => o i=j),f i)=∑ i∈T,f i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [h i]

theorem budget_with {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin b→Fin n} {a : Lifts b}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) {R : Tariff} (prices : Supports R b)
    (high : (0:ℝ)≤R.p) (cp : (0:ℝ)≤R.c) (qg : 0≤(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-R.g)
    (credit : Real.pi≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.credit (positiveOwners d) d o a) :
    let T := Finset.univ.filter (fun i => 0≤(a i).val)
    (R.g+R.p+R.c:ℚ)*Real.pi ≤
      (∑ i,radial d (v i)*radial d (v (finRotate b i))*Real.sin (a i).val/2)+
      ((positiveOwners d).card:ℝ)*R.p*footprintCap+(T.card:ℝ)*R.fee+
      ((b-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-R.g)*(41/100)) := by
  classical
  let T := Finset.univ.filter (fun i => 0≤(a i).val)
  let O := positiveOwners d
  let X := fun i => (a i).val/2
  let Z := fun i => radial d (v i)*radial d (v (finRotate b i))*Real.sin (a i).val/2
  let S := fun j => T.filter (fun i => o i=j)
  have qR : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  have ppos := DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos L M W hu
  have delta := fun i => step_limit M W hu L G ppos i
  have row (j : Fin n) (hj : j∈O) := owner_domain M qR hj
  have tcap : T.card≤b := by simpa using Finset.card_le_card (Finset.filter_subset (fun i => 0≤(a i).val) Finset.univ)
  have geom (j : Fin n) (hj : j∈O) (i : Fin b) (hi : i∈S j) :
      ∃ x U δ : ℝ,0≤δ ∧ δ≤82/100 ∧ DiskCovering.N29.Lower.Classification.EightPrice.Face x U (radial d j) δ ∧ X i=δ/2 ∧ Z i=x^2*Real.sin δ/2 := by
    obtain ⟨x,U,xx,_,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face L G M qR i
    obtain ⟨ht,eq⟩ := Finset.mem_filter.mp hi
    rw [eq] at F
    exact ⟨x,U,(a i).val,(Finset.mem_filter.mp ht).2,(abs_le.mp (delta i)).2,F,rfl,by simp [Z,xx]⟩
  let Paid := fun j => min (∑ i∈S j,X i) (Real.arcsin (2/radial d j))
  have foot (j : Fin n) (hj : j∈O) : DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q (radial d j)≤(footprintCap:ℝ) := by
    simpa [footprint, footprintCap] using other_cap M qR hj
  have each (j : Fin n) (hj : j∈O) :
      (R.p:ℝ)*footprint d j+(R.g:ℝ)*(∑ i∈S j,X i)-(∑ i∈S j,Z i)+(R.c:ℝ)*Paid j ≤
      (R.p:ℝ)*footprintCap+((S j).card:ℝ)*R.fee :=
    grouped_with prices high cp (S j) X Z ((Finset.card_le_card (Finset.filter_subset _ T)).trans tcap)
      (row j hj) (foot j hj) (geom j hj)
  have credits : Real.pi≤∑ j∈O,Paid j := by
    apply credit.trans_eq
    rw [←Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    have wall : 1≤DiskCovering.N29.Lower.Classification.ShellCone.scaled d j.val := by
      have h := (row j.val j.property).1
      change (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤DiskCovering.N29.Lower.Classification.ShellCone.scaled d j.val at h
      norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q] at h; linarith
    have amounts : (∑ i∈Finset.univ.filter (fun i => o i=j.val),max (a i).val 0/2) =
          ∑ i∈S j.val,X i := by
      simp only [S,T,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : o i=j.val <;> by_cases t : 0≤(a i).val <;>
        simp [X,e,t,le_of_not_ge]
    change min _ (DiskCovering.N29.Lower.B15.Classification.FifteenTurns.cone d j.val)=Paid j.val
    rw [amounts]
    have radius_eq : DiskCovering.N29.Lower.Classification.ShellCone.scaled d j.val = DiskCovering.N29.Lower.Classification.EightPrice.radial d j.val := rfl
    change min _ (Real.arcsin (2 / max (DiskCovering.N29.Lower.Classification.ShellCone.scaled d j.val) 1)) =
      min _ (Real.arcsin (2 / DiskCovering.N29.Lower.Classification.EightPrice.radial d j.val))
    rw [max_eq_left wall, radius_eq]
  have hm : (∑ j∈O,((S j).card:ℝ))=(T.card:ℝ) := by
    simpa [S] using fibers O o L.2.2.1 T (fun _ => (1:ℝ))
  have hpos := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,
    Finset.sum_const,nsmul_eq_mul,hm] at hpos
  rw [show (∑ j∈O,∑ i∈S j,X i)=∑ i∈T,X i from fibers O o L.2.2.1 T X,
      show (∑ j∈O,∑ i∈S j,Z i)=∑ i∈T,Z i from fibers O o L.2.2.1 T Z] at hpos
  let N := Finset.univ \ T
  have ncard : N.card=b-T.card := by simp [N,Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  have ncost (i : Fin b) (hi : i∈N) :
      (R.g:ℝ)*X i-Z i≤((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-R.g)*(41/100) := by
    have hδ : (a i).val≤0 := by
      by_contra! pos; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos.le⟩)
    obtain ⟨x,U,xx,wall,_⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face L G M qR i
    have sin : (a i).val≤Real.sin (a i).val := by
      have h := Real.sin_le (neg_nonneg.mpr hδ)
      rw [Real.sin_neg] at h; linarith
    have A := mul_le_mul_of_nonneg_left sin (sq_nonneg x)
    have B := mul_le_mul_of_nonpos_right wall hδ
    have C := mul_le_mul_of_nonneg_right (abs_le.mp (delta i)).1 qg
    dsimp only [X,Z]
    rw [←xx]
    linarith only [A,B,C]
  have hneg := Finset.sum_le_sum ncost
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,ncard] at hneg
  have xs : ∑ i,X i=Real.pi := by simp only [X,←Finset.sum_div,G.1]; ring
  have xpart := Finset.sum_sdiff (f:=X) (Finset.subset_univ T)
  have zpart := Finset.sum_sdiff (f:=Z) (Finset.subset_univ T)
  change (∑ i∈N,X i)+_=_ at xpart
  change (∑ i∈N,Z i)+_=_ at zpart
  have xx := congrArg (fun s : ℝ => (R.g:ℝ)*s) (xpart.trans xs)
  have tar := mul_le_mul_of_nonneg_left (target_sum M qR) high
  have clip := mul_le_mul_of_nonneg_left credits cp
  change (((R.g+R.p+R.c:ℚ):ℝ)*Real.pi)≤ (∑ i,Z i)+(O.card:ℝ)*R.p*footprintCap+
    (T.card:ℝ)*R.fee+((b-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-R.g)*(41/100))
  push_cast
  linarith only [hpos,hneg,xx,zpart,tar,clip]


theorem budget {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin b→Fin n} {a : Lifts b}
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (k : Bool)
    (credit : Real.pi≤DiskCovering.N29.Lower.B15.Classification.FifteenTurns.credit (positiveOwners d) d o a) (bsmall : b≤11) :
    let T := Finset.univ.filter (fun i => 0≤(a i).val)
    ((tariff k).g+(tariff k).p+(tariff k).c:ℚ)*Real.pi ≤
      (∑ i,radial d (v i)*radial d (v (finRotate b i))*Real.sin (a i).val/2)+
      ((positiveOwners d).card:ℝ)*(tariff k).p*footprintCap+(T.card:ℝ)*(tariff k).fee+
      ((b-T.card:ℕ):ℝ)*(((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2-(tariff k).g)*(41/100)) := by
  have sup : Supports (tariff k) b := fun m hp hm v dom =>
    fifteen_supports k m hp (hm.trans bsmall) v dom
  exact budget_with M W hu L G sup (by exact_mod_cast (tariff_pos k).1.le)
    (by exact_mod_cast (tariff_pos k).2.2) (by cases k <;> norm_num [tariff,DiskCovering.N29.Lower.Classification.EightPrice.q]) credit

end
end DiskCovering.N29.Lower.B15.Classification.FifteenArea
