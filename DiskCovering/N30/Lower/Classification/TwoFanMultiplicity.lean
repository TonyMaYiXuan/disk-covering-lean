module

public import DiskCovering.N30.Lower.Classification.TwoFanSupportAngles

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.Classification.PhysicalRim DiskCovering.N30.Lower.Classification.TwoFanFootprints DiskCovering.N30.Lower.Classification.TwoFanSupportAngles DiskCovering.N30.Lower.Classification.TwoFanTours
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

def owners (P : Data D.center Q) : Finset (Fin D.B) := Finset.univ.image (owner D P)

def edges (P : Data D.center Q) (o : Fin D.B) : Finset (Fin P.size) :=
  Finset.univ.filter (fun i => owner D P i=o)

private theorem equal_support (P : Data D.center Q) {i j : Fin P.size}
    (e : owner D P i=owner D P j) : P.support i=P.support j :=
  (owner_id D P i).symm.trans ((congrArg D.boundary.owner e).trans (owner_id D P j))

theorem group (P : Data D.center Q) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1)
    (o : Fin D.B) (ho : o∈owners P) :
    (∃ i, edges P o={i}) ∨ ∃ i, edges P o={i,finRotate P.size i} := by
  classical
  have adj {i j : Fin P.size} (hi : i∈edges P o) (hj : j∈edges P o) :
      i=j ∨ j=finRotate P.size i ∨ i=finRotate P.size j :=
    DiskCovering.N30.Lower.Classification.TwoFanSupportRoles.adjacent P hk hU hw (equal_support P
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp ho
  have hm : b∈edges P o := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  by_cases h : (edges P o).card=1
  · exact Or.inl (Finset.card_eq_one.mp h)
  · have hpos := Finset.card_pos.mpr ⟨b,hm⟩
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(edges P o).card by omega)
    have ends {k : ℕ} (h9 : k=9) : ∀ i j : Fin k,
        (j=i ∨ i=finRotate k j ∨ j=finRotate k i) →
        (j=finRotate k i ∨ finRotate k i=finRotate k j ∨ j=finRotate k (finRotate k i)) →
        j=i ∨ j=finRotate k i := by
      subst k
      decide +kernel
    have ordered (a : Fin P.size) (ha : a∈edges P o) (ha' : finRotate P.size a∈edges P o) :
        edges P o={a,finRotate P.size a} := by
      ext t
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro ht
        exact ends hk a t (adj ht ha) (adj ht ha')
      · rintro (rfl | rfl)
        · exact ha
        · exact ha'
    rcases adj hi hj with e|e|e
    · exact False.elim (hij e)
    · exact Or.inr ⟨i,ordered i hi (e ▸ hj)⟩
    · exact Or.inr ⟨j,ordered j hj (e ▸ hi)⟩

theorem group_price (P : Data D.center Q) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1)
    (o : Fin D.B) (ho : o∈owners P) :
    (∑ i∈edges P o,turn P i)≤0.404+0.390*((edges P o).card:ℝ)+0.0098-0.28*D.halfArc o := by
  obtain ⟨i,e⟩ | ⟨i,e⟩ := group P hk hU hw o ho
  · have hi : owner D P i=o := (Finset.mem_filter.mp (show i∈edges P o by rw [e]; simp)).2
    have h := single P hU i
    rw [hi] at h
    rw [e,Finset.sum_singleton,Finset.card_singleton]
    norm_num
    nlinarith only [h,sq_nonneg (D.halfArc o-0.07)]
  · have hi : owner D P i=o := (Finset.mem_filter.mp (show i∈edges P o by rw [e]; simp)).2
    have hj : owner D P (finRotate P.size i)=o :=
      (Finset.mem_filter.mp (show finRotate P.size i∈edges P o by rw [e]; simp)).2
    have hn : i≠finRotate P.size i := fun hh => P.consecutive_ne D.normalizedCover i (congrArg P.vertex hh)
    have h := double P hU i (equal_support P (hi.trans hj.symm))
    rw [hi] at h
    rw [e,Finset.sum_pair hn,Finset.card_pair hn]
    norm_num at h ⊢
    nlinarith only [h,sq_nonneg (D.halfArc o-0.07)]

theorem eight_le (P : Data D.center Q) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hB : D.B≤19) (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    8≤(owners P).card := by
  classical
  have maps : ∀ i∈(Finset.univ:Finset (Fin P.size)), owner D P i∈owners P :=
    fun i hi => Finset.mem_image_of_mem _ hi
  have count : (∑ o∈owners P,(edges P o).card)=9 := by
    have fibers := (Finset.card_eq_sum_card_image (owner D P) Finset.univ).symm
    change (∑ o ∈ owners P, (edges P o).card) = (Finset.univ : Finset (Fin P.size)).card at fibers
    simpa only [Finset.card_univ, Fintype.card_fin, hk] using fibers
  have countR : (∑ o∈owners P,((edges P o).card:ℝ))=9 := by exact_mod_cast count
  have full : (∑ o∈owners P,∑ i∈edges P o,turn P i)=2*Real.pi :=
    (Finset.sum_fiberwise_of_maps_to maps (turn P)).trans (total P hU hw)
  have allPrices := Finset.sum_le_sum (s:=owners P) (group_price P hk hU hw)
  rw [full] at allPrices
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,countR] at allPrices
  have hbudget := budget D hU (owners P)
  by_contra! h
  have h7 : ((owners P).card:ℝ)≤7 := by exact_mod_cast (show (owners P).card≤7 by omega)
  have h19 : (D.B:ℝ)≤19 := by exact_mod_cast hB
  linarith only [allPrices,hbudget,h7,h19,Real.pi_gt_d4]

/-- Physical support word in the original cyclic order. If there is a
repetition, its adjacent slots are the only unordered pair of equal labels. -/
def Profile {k : ℕ} {α : Type*} (f : Fin k → α) : Prop :=
  Function.Injective f ∨ ∃ r : Fin k, f r=f (finRotate k r) ∧ ∀ i j, f i=f j →
    i=j ∨ (i=r ∧ j=finRotate k r) ∨ (j=r ∧ i=finRotate k r)

theorem physical (P : Data D.center Q) (hk : P.size=9) (hU : D.rho<upperRadius)
    (hB : D.B≤19) (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P j) (carrier P (finRotate P.size j)))=1) :
    Profile (owner D P) := by
  classical
  let f := owner D P
  by_cases hinj : Function.Injective f
  · exact Or.inl hinj
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hinj
    obtain ⟨r,hr⟩ : ∃ r, f r=f (finRotate P.size r) := by
      rcases DiskCovering.N30.Lower.Classification.TwoFanSupportRoles.adjacent P hk hU hw (equal_support P hij) with e|e|e
      · exact False.elim (hne e)
      · exact ⟨i,by simpa only [←e] using hij⟩
      · exact ⟨j,by simpa only [←e] using hij.symm⟩
    let r' := finRotate P.size r
    have hrne : r≠r' := fun h => P.consecutive_ne D.normalizedCover r (congrArg P.vertex h)
    let A := (Finset.univ : Finset (Fin P.size)).erase r'
    have image : A.image f=owners P := by
      ext o
      constructor
      · intro ho
        exact Finset.image_mono f (Finset.subset_univ A) ho
      · intro ho
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp ho
        by_cases hj : j=r'
        · have ej : f j = o := e
          have er' : f r' = o := (congrArg f hj).symm.trans ej
          exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩,
            hr.trans er'⟩
        · exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,e⟩
    have card : A.card=8 := by simp [A,hk]
    have hge := eight_le P hk hU hB hw
    have hi : Set.InjOn f A := Finset.card_image_iff.mp
      (le_antisymm Finset.card_image_le (by rw [card,image]; exact hge))
    have diff {a b : Fin P.size} (ha : a≠r') (hb : b≠r') (hh : f a=f b) : a=b :=
      hi (Finset.mem_erase.mpr ⟨ha,Finset.mem_univ _⟩)
        (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ _⟩) hh
    refine Or.inr ⟨r,hr,?_⟩
    intro a b hab
    by_cases ha : a=r'
    · by_cases hb : b=r'
      · exact Or.inl (ha.trans hb.symm)
      · exact Or.inr (Or.inr ⟨diff hb hrne (hab.symm.trans ((congrArg f ha).trans hr.symm)),ha⟩)
    · by_cases hb : b=r'
      · exact Or.inr (Or.inl ⟨diff ha hrne (hab.trans ((congrArg f hb).trans hr.symm)),hb⟩)
      · exact Or.inl (diff ha hb hab)

theorem reindex (P : Data D.center Q) (hk : P.size=9) (b : Fin P.size)
    (profile : Profile (owner D P)) :
    Profile (fun i : Fin 9 => owner D P (index hk b i)) := by
  let e : Fin 9 ≃ Fin P.size := (Equiv.addLeft (b.cast hk)).trans (finCongr hk.symm)
  have next (i : Fin 9) : e (finRotate 9 i)=finRotate P.size (e i) := index_next hk b i
  change Profile (fun i => owner D P (e i))
  rcases profile with h | ⟨r,hr,hall⟩
  · exact Or.inl (h.comp e.injective)
  · refine Or.inr ⟨e.symm r,by simpa only [next,Equiv.apply_symm_apply] using hr,?_⟩
    intro i j he
    rcases hall _ _ he with h|h|h
    · exact Or.inl (e.injective h)
    · exact Or.inr (Or.inl ⟨e.eq_symm_apply.mpr h.1,
        e.injective (by simpa only [next,Equiv.apply_symm_apply] using h.2)⟩)
    · exact Or.inr (Or.inr ⟨e.eq_symm_apply.mpr h.1,
        e.injective (by simpa only [next,Equiv.apply_symm_apply] using h.2)⟩)

end
end DiskCovering.N30.Lower.Classification.TwoFanMultiplicity
