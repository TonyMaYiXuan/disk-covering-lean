module

public import DiskCovering.N26.Lower.B16.K9.Radial.FourCells
public import DiskCovering.N26.Lower.B16.K9.Radial.Ledger

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Residual.Star DiskCovering.Geometry.UnitDiskVoronoi Ring.Residual.B16Ring.AttachmentCosts
open scoped BigOperators Classical
noncomputable section
variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem admissible_profiles (k v : ℕ) (distinct : v=0 → k=9)
    (ok : supported 16 9 k v=true) : (k,v)∈profiles := by
  obtain ⟨counts,prices⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vk,total⟩ : v≤k ∧ k+v≤9 := of_decide_eq_true counts
  have budget (i : Fin 8) : 1≤priceBudget 16 k v i :=
    of_decide_eq_true (List.all_eq_true.mp prices i (List.mem_finRange _))
  have large : 6≤k := by
    by_contra! hk
    have near : v≤4 := by omega
    have hk' : (k:ℚ)≤5 := by exact_mod_cast (show k≤5 by omega)
    have hv' : (v:ℚ)≤4 := by exact_mod_cast near
    have h := budget 0
    norm_num [priceBudget,Classification.SupportTangents.linesF,Classification.SupportTangents.linesG] at h
    linarith only [h,hk',hv']
  by_cases hz : v=0
  · simp [profiles,hz,distinct hz]
  by_cases hk : k=6
  · have hv : v=3 := by
      by_contra hne
      have small : (v:ℚ)≤2 := by exact_mod_cast (show v≤2 by omega)
      have h := budget 2
      rw [hk] at h
      norm_num [priceBudget,Classification.SupportTangents.linesF,Classification.SupportTangents.linesG,Classification.SupportTangents.arcCap,max_def] at h
      linarith only [h,small]
    simp [profiles,hk,hv]
  have rest : (k=7 ∧ v=1) ∨ (k=7 ∧ v=2) ∨ (k=8 ∧ v=1) := by omega
  rcases rest with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [profiles]

/-- Count actual support fibers, identifying a triple as the one excess
incidence beyond the two incidences already charged to each repeated owner. -/
theorem four_owner_book (g : Four) (nine : C.cycle.length=9) (hb : D.B=16) :
    let O := ownerLabel C
    let U := used O
    let V := repeatedOwners C
    (U.card,V.card)∈profiles ∧
    (∀ o∈U,multiplicity O o∈[1,2,3]) ∧
    (∑ o∈U,(g.fee (multiplicity O o):ℝ)) =
      (V.card:ℝ)*(g.second:ℝ)+(9-(U.card:ℝ)-V.card)*((g.third:ℝ)-(g.second:ℝ)) := by
  let O := ownerLabel C
  let U := used O
  let V := repeatedOwners C
  let m := multiplicity O
  let ex := fun o => m o-(1+if o∈V then 1 else 0)
  have bound : U.card+V.card≤9 := by
    have h := repeat_budget C
    rw [nine] at h
    exact h
  have possible := actual_supported_at (D:=D) (C:=C) hb
  change supported 16 C.cycle.length U.card V.card=true at possible
  rw [nine] at possible
  have distinct (empty : V.card=0) : U.card=9 := by
    have noRepeat := Finset.card_eq_zero.mp empty
    have injective : Function.Injective O := by
      intro i j eq
      have seen : O i∈usedOwners C := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have sole : soleSupport C (O i) := by
        by_contra h
        have hit : O i∈V := Finset.mem_filter.mpr ⟨seen,h⟩
        simp only [noRepeat,Finset.notMem_empty] at hit
      exact sole i j rfl eq.symm
    change (Finset.univ.image O).card=9
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin,nine]
  have prof := admissible_profiles U.card V.card distinct possible
  have small : 9≤U.card+V.card+1 := by
    rcases (show U.card=9 ∧ V.card=0 ∨ U.card=8 ∧ V.card=1 ∨ U.card=7 ∧ V.card=2 ∨
      U.card=7 ∧ V.card=1 ∨ U.card=6 ∧ V.card=3 by simpa [profiles,Prod.ext_iff] using prof) with h|h|h|h|h <;> omega
  have inc : V⊆U := Finset.filter_subset _ _
  have keep : U.filter (fun o => o∈V)=V := by
    ext o
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => inc h))
  have rep (o) (ho : o∈U) : o∈V ↔ 2≤m o := by
    have sole : soleSupport C o ↔ (fiber O o).card≤1 := by
      rw [Finset.card_le_one]
      constructor
      · intro h i hi j hj
        exact h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      · intro h i j hi hj
        exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    change o∈(usedOwners C).filter (fun q => ¬soleSupport C q) ↔ _
    have seen : o∈usedOwners C := ho
    rw [Finset.mem_filter,and_iff_right seen,sole]
    change ¬m o≤1 ↔ 2≤m o
    omega
  have recover (o) (ho : o∈U) : m o=1+(if o∈V then 1 else 0)+ex o := by
    have pos : 0<m o := mult_pos O ho
    by_cases q : o∈V
    · have h := (rep o ho).mp q
      simp only [ex,ite_eq_left q]; omega
    · simp only [ex,ite_eq_right q]; omega
  have sumM : (∑ o∈U,m o)=9 := by simp only [m,U,summed_mult,Fintype.card_fin,nine]
  have marked : (∑ o∈U,if o∈V then 1 else 0)=V.card := by
    rw [←Finset.sum_filter,keep]; simp
  have total := Finset.sum_congr (s₁:=U) rfl recover
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,marked,sumM,Nat.cast_id] at total
  have excess : (∑ o∈U,ex o)≤1 := by omega
  have each (o) (ho : o∈U) : m o∈[1,2,3] := by
    have h := (Finset.single_le_sum (s:=U) (f:=ex) (fun j _ => Nat.zero_le _) ho).trans excess
    have e := recover o ho
    have pos := mult_pos O ho
    change 0<m o at pos
    by_cases q : o∈V <;> simp [q] at e <;> simp <;> omega
  have exactEx : (∑ o∈U,(ex o:ℝ)) = 9-(U.card:ℝ)-V.card := by
    have eq : (9:ℝ)=(U.card:ℝ)+V.card+∑ o∈U,(ex o:ℝ) := by exact_mod_cast total
    linarith only [eq]
  have convertFee (o) (ho : o∈U) :
      (g.fee (m o):ℝ)=(if o∈V then (g.second:ℝ) else 0)+(ex o:ℝ)*((g.third:ℝ)-(g.second:ℝ)) := by
    rcases (show m o=1 ∨ m o=2 ∨ m o=3 by simpa using each o ho) with u|u|u
    · have off : o∉V := fun h => by have h := (rep o ho).mp h; omega
      simp [Four.fee,ex,off,u]
    · have q : o∈V := (rep o ho).mpr (by omega)
      simp [Four.fee,ex,q,u]
    · have q : o∈V := (rep o ho).mpr (by omega)
      simp [Four.fee,ex,q,u]
  have fees := Finset.sum_congr (s₁:=U) rfl convertFee
  rw [Finset.sum_add_distrib,←Finset.sum_filter,keep,Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul,exactEx] at fees
  exact ⟨prof,each,fees⟩

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
