module

public import DiskCovering.N23.Lower.Residual.B14DoubleCore
public import Mathlib.Data.ZMod.Basic
meta import DiskCovering.N23.Lower.Residual.B14DoubleCore

@[expose] public section

/-! Exact chain algebra for contracting the two deep labels 7 and 8.

Only the 84 individual triangle slots and 36 edge slots on nine labels
occur in the local identity. No family of triangulations is enumerated.
Adding the two possible XY common-neighbor faces repairs the boundary of
a lifted contracted chain. An original free-edge theorem then proves
independence of the contracted boundaries.
-/
namespace DiskCovering.N23.Lower.Residual.DeepEdgeContraction

open scoped BigOperators Classical
noncomputable section

abbrev K:=ZMod 2
abbrev Triangle:=↥((Finset.univ : Finset (Fin 9)).powersetCard 3)
abbrev Edge:=↥((Finset.univ : Finset (Fin 9)).powersetCard 2)
abbrev SmallEdge:=↥((Finset.univ : Finset (Fin 8)).powersetCard 2)

def collapse (i : Fin 9) : Fin 8:=B14DoubleCore.Data.collapse i
def rim (i : Fin 7) : Fin 9:=⟨i.val,by omega⟩
def rootTriangle (i : Fin 7) : Triangle:=
  ⟨{7,8,rim i},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have h7 : (7 : Fin 9)≠rim i:=by intro h;have:=congrArg Fin.val h;dsimp [rim] at this;omega
    have h8 : (8 : Fin 9)≠rim i:=by intro h;have:=congrArg Fin.val h;dsimp [rim] at this;omega
    simp [h7,h8]⟩⟩
def rootEdge (i : Fin 7) : Edge:=
  ⟨{7,rim i},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have h7 : (7 : Fin 9)≠rim i:=by intro h;have:=congrArg Fin.val h;dsimp [rim] at this;omega
    simp [h7]⟩⟩
def otherEdge (i : Fin 7) : Edge:=
  ⟨{8,rim i},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have h8 : (8 : Fin 9)≠rim i:=by intro h;have:=congrArg Fin.val h;dsimp [rim] at this;omega
    simp [h8]⟩⟩

def incident (t : Finset (Fin 9)) (e : Finset (Fin 9)) : K:=if e⊆t then 1 else 0
def smallIncident (t : Finset (Fin 8)) (e : Finset (Fin 8)) : K:=if e⊆t then 1 else 0
def surviving (t : Triangle) : Prop:=¬((7 : Fin 9)∈t.val ∧ 8∈t.val)
instance (t : Triangle) : Decidable (surviving t):=inferInstanceAs (Decidable (¬(_ ∧ _)))

/-- This is a local boundary identity, tested on one triangle at a time.
The correction kills every edge at label 7; label 8 carries the merged
root's remaining boundary. -/
private theorem basis_identity : ∀ (t : Triangle) (e : Edge),surviving t →
    incident t.val e.val+
      ∑ i : Fin 7,incident t.val (rootEdge i).val*incident (rootTriangle i).val e.val=
    if (7 : Fin 9)∈e.val then 0
    else smallIncident (t.val.image collapse) (e.val.image collapse) := by native_decide

private theorem edge_image_two : ∀ e : Edge,(7 : Fin 9)∉e.val →
    (e.val.image collapse).card=2 := by native_decide

def boundary (c : Triangle→K) (e : Finset (Fin 9)) : K:=
  ∑ t,c t*incident t.val e

def smallBoundary (c : Triangle→K) (e : Finset (Fin 8)) : K:=
  ∑ t,c t*smallIncident (t.val.image collapse) e

def correction (c : Triangle→K) (i : Fin 7) : K:=boundary c (rootEdge i).val

def augmented (c : Triangle→K) (t : Triangle) : K:=
  c t+∑ i : Fin 7,if rootTriangle i=t then correction c i else 0

theorem augmented_boundary (c : Triangle→K) (e : Edge)
    (hs : ∀ t,¬surviving t → c t=0) :
    boundary (augmented c) e.val=
      if (7 : Fin 9)∈e.val then 0 else smallBoundary c (e.val.image collapse) := by
  have hcor : boundary (augmented c) e.val=
      boundary c e.val+∑ i : Fin 7,correction c i*incident (rootTriangle i).val e.val := by
    unfold boundary augmented
    simp_rw [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply congrArg ((∑ t, c t * incident t.val e.val) + ·)
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul,zero_mul]
    simp
  rw [hcor]
  simp only [correction,boundary]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  have hsum : (∑ t : Triangle,(c t*incident t.val e.val+
      ∑ i : Fin 7,c t*incident t.val (rootEdge i).val*incident (rootTriangle i).val e.val))=
      ∑ t : Triangle,c t*(if (7 : Fin 9)∈e.val then 0
        else smallIncident (t.val.image collapse) (e.val.image collapse)) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : surviving t
    · rw [←basis_identity t e ht]
      rw [mul_add,Finset.mul_sum]
      apply congrArg ((c t * incident t.val e.val) + ·)
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp only [hs t ht,zero_mul,Finset.sum_const_zero,add_zero]
  rw [hsum]
  split_ifs <;> simp [smallBoundary]

theorem augmented_boundary_zero (c : Triangle→K)
    (hs : ∀ t,¬surviving t → c t=0)
    (hc : ∀ e : SmallEdge,smallBoundary c e.val=0) (e : Edge) :
    boundary (augmented c) e.val=0 := by
  rw [augmented_boundary c e hs]
  split_ifs with he
  · rfl
  · exact hc ⟨e.val.image collapse,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,edge_image_two e he⟩⟩

theorem augmented_surviving (c : Triangle→K) (t : Triangle) (ht : surviving t) :
    augmented c t=c t := by
  have hn (i : Fin 7) : rootTriangle i≠t := by
    intro h
    have hv:=congrArg Subtype.val h
    apply ht
    rw [←hv]
    simp [rootTriangle]
  simp only [augmented,ite_eq_right (hn _),Finset.sum_const_zero,add_zero]

def Independent (F : Finset Triangle) : Prop:=
  ∀ c : Triangle→K,(∀ t,t∉F → c t=0) →
    (∀ e : Edge,boundary c e.val=0) → ∀ t,c t=0

/-- The same original free-edge theorem yields independence over F₂;
this formulation keeps the ambient list of 84 triangle slots fixed. -/
theorem independent_of_free (F : Finset Triangle)
    (hfree : ∀ S⊆F,S.Nonempty →
      ∃ e : Edge,(S.filter (fun t=>e.val⊆t.val)).card=1) : Independent F := by
  intro c hsupport hboundary t
  by_contra hct
  let S:=F.filter (fun t=>c t≠0)
  have htF : t∈F:=by by_contra ht;exact hct (hsupport t ht)
  have htS : t∈S:=Finset.mem_filter.mpr ⟨htF,hct⟩
  obtain ⟨e,he⟩:=hfree S (Finset.filter_subset _ _) ⟨t,htS⟩
  obtain ⟨u,hu⟩:=Finset.card_eq_one.mp he
  have huS : u∈S:=by
    apply (Finset.mem_filter.mp (show u∈S.filter (fun t=>e.val⊆t.val) by rw [hu];simp)).1
  have hcu : c u≠0:=(Finset.mem_filter.mp huS).2
  have hsum : boundary c e.val=c u := by
    calc
      _ = ∑ v∈S,if e.val⊆v.val then c v else 0 := by
        unfold boundary incident
        simp only [mul_ite,mul_one,mul_zero]
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro v _ hv
        have hcv : c v=0:=by
          by_cases hvF : v∈F
          · by_contra hne
            exact hv (Finset.mem_filter.mpr ⟨hvF,hne⟩)
          · exact hsupport v hvF
        simp [hcv]
      _ = ∑ v∈S.filter (fun t=>e.val⊆t.val),c v := (Finset.sum_filter ..).symm
      _ = c u:=by rw [hu];simp
  exact hcu (hsum.symm.trans (hboundary e))

def HasEdge (F : Finset Triangle) (e : Edge) : Prop:=∃ t∈F,e.val⊆t.val

theorem boundary_nonzero_hasEdge (F : Finset Triangle) (c : Triangle→K)
    (hsupport : ∀ t,t∉F → c t=0) (e : Edge) (he : boundary c e.val≠0) :
    HasEdge F e := by
  by_contra hn
  apply he
  unfold boundary
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t∈F
  · have hnot : ¬e.val⊆t.val:=by intro hh;exact hn ⟨t,ht,hh⟩
    simp only [incident,ite_eq_right hnot,mul_zero]
  · simp only [hsupport t ht,zero_mul]

private theorem other_edge_identity : ∀ (t : Triangle) (i : Fin 7),surviving t →
    incident t.val (rootEdge i).val+incident t.val (otherEdge i).val=
      smallIncident (t.val.image collapse) ((otherEdge i).val.image collapse) := by native_decide

theorem correction_has_both (F : Finset Triangle) (c : Triangle→K)
    (hsupport : ∀ t,t∉F → c t=0)
    (hs : ∀ t,¬surviving t → c t=0)
    (hc : ∀ e : SmallEdge,smallBoundary c e.val=0)
    (i : Fin 7) (hi : correction c i≠0) : HasEdge F (rootEdge i) ∧ HasEdge F (otherEdge i) := by
  refine ⟨boundary_nonzero_hasEdge F c hsupport (rootEdge i) hi,?_⟩
  apply boundary_nonzero_hasEdge F c hsupport (otherEdge i)
  intro hz
  have hsums : boundary c (rootEdge i).val+boundary c (otherEdge i).val=
      smallBoundary c ((otherEdge i).val.image collapse) := by
    unfold boundary smallBoundary
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : surviving t
    · rw [←mul_add,other_edge_identity t i ht]
    · simp only [hs t ht,zero_mul,zero_add]
  have he : (7 : Fin 9)∉(otherEdge i).val:=by
    have hr : (7 : Fin 9)≠rim i:=by intro h;have:=congrArg Fin.val h;dsimp [rim] at this;omega
    simp [otherEdge,hr]
  have hzero:=hc ⟨(otherEdge i).val.image collapse,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,edge_image_two (otherEdge i) he⟩⟩
  rw [hz,add_zero,hzero] at hsums
  exact hi hsums

/-- No closed nonzero chain survives contraction when every actual
three-cycle through XY is an original face. This is the precise algebra
used to transfer the free-edge condition, without presupposing a planar
catalogue or the contracted disk's topology. -/
theorem contracted_independent (F : Finset Triangle) (hF : Independent F)
    (hclique : ∀ i : Fin 7,HasEdge F (rootEdge i) → HasEdge F (otherEdge i) →
      rootTriangle i∈F)
    (c : Triangle→K) (hsupport : ∀ t,t∉F → c t=0)
    (hs : ∀ t,¬surviving t → c t=0)
    (hc : ∀ e : SmallEdge,smallBoundary c e.val=0) : ∀ t,c t=0 := by
  have haug : ∀ t,t∉F → augmented c t=0 := by
    intro t ht
    rw [augmented,hsupport t ht,zero_add]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hrt : rootTriangle i=t
    · rw [ite_eq_left hrt]
      by_contra hi
      obtain ⟨hx,hy⟩:=correction_has_both F c hsupport hs hc i hi
      exact ht (hrt ▸ hclique i hx hy)
    · rw [ite_eq_right hrt]
  have hall:=hF (augmented c) haug (augmented_boundary_zero c hs hc)
  intro t
  by_cases ht : surviving t
  · rw [←augmented_surviving c t ht]
    exact hall t
  · exact hs t ht

end
end DiskCovering.N23.Lower.Residual.DeepEdgeContraction
