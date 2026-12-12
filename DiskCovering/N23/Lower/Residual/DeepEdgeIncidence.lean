module

public import DiskCovering.N23.Lower.Residual.DeepEdgeContraction
meta import DiskCovering.N23.Lower.Residual.DeepEdgeContraction

@[expose] public section

/-! Pair-incidence bounds and free edges after deep-edge contraction.
The local two-to-one edge map has only the two old edges Xu and Yu over
a merged-root edge. If both occur, the original XYu face occupies one
slot on each side, so at most two surviving faces remain. -/
namespace DiskCovering.N23.Lower.Residual.DeepEdgeContraction

open scoped BigOperators Classical
noncomputable section

def liftX (i : Fin 8) : Fin 9:=i.castSucc
def liftY (i : Fin 8) : Fin 9:=if i=7 then 8 else i.castSucc

private theorem lifts_injective : Function.Injective liftX ∧ Function.Injective liftY := by native_decide

def edgeX (e : SmallEdge) : Edge:=⟨e.val.image liftX,Finset.mem_powersetCard.mpr
  ⟨Finset.subset_univ _,by
    rw [Finset.card_image_of_injective _ lifts_injective.1]
    exact (Finset.mem_powersetCard.mp e.property).2⟩⟩
def edgeY (e : SmallEdge) : Edge:=⟨e.val.image liftY,Finset.mem_powersetCard.mpr
  ⟨Finset.subset_univ _,by
    rw [Finset.card_image_of_injective _ lifts_injective.2]
    exact (Finset.mem_powersetCard.mp e.property).2⟩⟩

private theorem small_touch_lifts : ∀ (t : Triangle) (e : SmallEdge),surviving t →
    (e.val⊆t.val.image collapse ↔ (edgeX e).val⊆t.val ∨ (edgeY e).val⊆t.val) := by native_decide

private theorem ordinary_lifts_equal : ∀ e : SmallEdge,(7 : Fin 8)∉e.val → edgeX e=edgeY e := by native_decide

private theorem root_lifts : ∀ e : SmallEdge,(7 : Fin 8)∈e.val →
    ∃ i : Fin 7,edgeX e=rootEdge i ∧ edgeY e=otherEdge i := by native_decide

private theorem surviving_not_both : ∀ (t : Triangle) (i : Fin 7),surviving t →
    ¬((rootEdge i).val⊆t.val ∧ (otherEdge i).val⊆t.val) := by native_decide

def retained (F : Finset Triangle) : Finset Triangle:=F.filter surviving

theorem contracted_pair_le_two (F : Finset Triangle)
    (hp : ∀ e : Edge,(F.filter (fun t=>e.val⊆t.val)).card≤2)
    (hclique : ∀ i : Fin 7,HasEdge F (rootEdge i) → HasEdge F (otherEdge i) → rootTriangle i∈F)
    (e : SmallEdge) : ((retained F).filter (fun t=>e.val⊆t.val.image collapse)).card≤2 := by
  let X:=(retained F).filter (fun t=>(edgeX e).val⊆t.val)
  let Y:=(retained F).filter (fun t=>(edgeY e).val⊆t.val)
  have heq : (retained F).filter (fun t=>e.val⊆t.val.image collapse)=X∪Y := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_union,X,Y]
    by_cases ht : t∈retained F
    · rw [small_touch_lifts t e (Finset.mem_filter.mp ht).2]
      tauto
    · tauto
  rw [heq]
  have hX : X⊆F.filter (fun t=>(edgeX e).val⊆t.val) := by
    intro t ht
    obtain ⟨ht,he⟩:=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,he⟩
  have hY : Y⊆F.filter (fun t=>(edgeY e).val⊆t.val) := by
    intro t ht
    obtain ⟨ht,he⟩:=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,he⟩
  by_cases hroot : (7 : Fin 8)∈e.val
  · obtain ⟨i,hix,hiy⟩:=root_lifts e hroot
    by_cases hx : X.Nonempty
    · by_cases hy : Y.Nonempty
      · have hcx : HasEdge F (rootEdge i) := by
          obtain ⟨t,ht⟩:=hx
          have h:=Finset.mem_filter.mp (hX ht)
          exact ⟨t,h.1,hix ▸ h.2⟩
        have hcy : HasEdge F (otherEdge i) := by
          obtain ⟨t,ht⟩:=hy
          have h:=Finset.mem_filter.mp (hY ht)
          exact ⟨t,h.1,hiy ▸ h.2⟩
        have htri:=hclique i hcx hcy
        have hnX : rootTriangle i∉X := by
          intro h
          have hs:=(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          exact hs (by simp [rootTriangle])
        have hnY : rootTriangle i∉Y := by
          intro h
          have hs:=(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          exact hs (by simp [rootTriangle])
        have hxi : insert (rootTriangle i) X⊆F.filter (fun t=>(rootEdge i).val⊆t.val) := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact Finset.mem_filter.mpr ⟨htri,by simp [rootEdge,rootTriangle]⟩
          · simpa only [hix] using hX ht
        have hyi : insert (rootTriangle i) Y⊆F.filter (fun t=>(otherEdge i).val⊆t.val) := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact Finset.mem_filter.mpr ⟨htri,by simp [otherEdge,rootTriangle]⟩
          · simpa only [hiy] using hY ht
        have hxc:=(Finset.card_le_card hxi).trans (hp (rootEdge i))
        have hyc:=(Finset.card_le_card hyi).trans (hp (otherEdge i))
        rw [Finset.card_insert_of_notMem hnX] at hxc
        rw [Finset.card_insert_of_notMem hnY] at hyc
        have hh:=Finset.card_union_le X Y
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hy,Finset.union_empty]
        exact (Finset.card_le_card hX).trans (hp _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx,Finset.empty_union]
      exact (Finset.card_le_card hY).trans (hp _)
  · have hxy : X=Y := by
      dsimp only [X,Y]
      rw [ordinary_lifts_equal e hroot]
    rw [hxy,Finset.union_self]
    exact (Finset.card_le_card hY).trans (hp _)

/-- Independence plus at-most-two incidence gives a free edge in every
nonempty surviving subfamily. This proves the exact input required by
the single-interior-site Catalan reduction. -/
theorem contracted_free (F : Finset Triangle) (hF : Independent F)
    (hp : ∀ e : Edge,(F.filter (fun t=>e.val⊆t.val)).card≤2)
    (hclique : ∀ i : Fin 7,HasEdge F (rootEdge i) → HasEdge F (otherEdge i) → rootTriangle i∈F)
    (S : Finset Triangle) (hS : S⊆retained F) (hne : S.Nonempty) :
    ∃ e : SmallEdge,(S.filter (fun t=>e.val⊆t.val.image collapse)).card=1 := by
  by_contra hn
  push Not at hn
  let c : Triangle→K:=fun t=>if t∈S then 1 else 0
  have hsupport : ∀ t,t∉F → c t=0 := by
    intro t ht
    have hnS : t∉S:=by intro hs;exact ht (Finset.mem_filter.mp (hS hs)).1
    simp only [c,ite_eq_right hnS]
  have hs : ∀ t,¬surviving t → c t=0 := by
    intro t ht
    have hnS : t∉S:=by intro hs;exact ht (Finset.mem_filter.mp (hS hs)).2
    simp only [c,ite_eq_right hnS]
  have hc : ∀ e : SmallEdge,smallBoundary c e.val=0 := by
    intro e
    have hsub : S.filter (fun t=>e.val⊆t.val.image collapse)⊆
        (retained F).filter (fun t=>e.val⊆t.val.image collapse):=
      Finset.filter_subset_filter _ hS
    have hle:=(Finset.card_le_card hsub).trans (contracted_pair_le_two F hp hclique e)
    have hcount : (S.filter (fun t=>e.val⊆t.val.image collapse)).card=0 ∨
        (S.filter (fun t=>e.val⊆t.val.image collapse)).card=2 := by have hne:=hn e;omega
    have hsum : smallBoundary c e.val=
        ((S.filter (fun t=>e.val⊆t.val.image collapse)).card : K) := by
      unfold smallBoundary
      simp only [c,smallIncident,ite_mul,one_mul,zero_mul]
      rw [←Finset.sum_filter]
      simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
        nsmul_eq_mul,mul_one]
      have hfilter : Finset.univ.filter (fun t : Triangle => t∈S)=S := by
        ext t
        simp
      rw [hfilter]
    rw [hsum]
    rcases hcount with h | h
    · rw [h,Nat.cast_zero]
    · rw [h]
      decide +kernel
  obtain ⟨t,ht⟩:=hne
  have hz:=contracted_independent F hF hclique c hsupport hs hc t
  simp only [c,ite_eq_left ht,one_ne_zero] at hz

end
end DiskCovering.N23.Lower.Residual.DeepEdgeContraction
