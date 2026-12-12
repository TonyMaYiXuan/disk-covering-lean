module

public import DiskCovering.N29.Lower.Residual.DeepCount
meta import DiskCovering.N29.Lower.Residual.DeepCount

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open Geometry.Basic (vsub)
open DiskCovering.N29.Lower.Classification B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical BigOperators
noncomputable section

def fanEnds (g : Fin 9→Fin 3) (k : Fin 3) : Finset (Fin 9) :=
  Finset.univ.filter (fun j => g j=k ∨ g (j-1)=k)
def thirdSector (j : Fin 9) : Fin 3 := ⟨j.val/3,by have := j.isLt; omega⟩
def port (k : Fin 3) : Fin 9 := ⟨3*k.val,by have := k.isLt; omega⟩
def GoodFans (g : Fin 9→Fin 3) := ∃ p : Fin 9,
  (∀ j,g (p+j)=g (p+port (thirdSector j))) ∧
  (∀ k h : Fin 3,g (p+port k)=g (p+port h) → k=h)
instance (g : Fin 9→Fin 3) : Decidable (GoodFans g) := by unfold GoodFans; infer_instance

private theorem local_fans : ∀ a b c d e f g h i : Fin 3,
    let v : Fin 9→Fin 3 := ![a,b,c,d,e,f,g,h,i]
    (∀ k,(fanEnds v k).card≤4) → GoodFans v := by native_decide

theorem fans_of_four (g : Fin 9→Fin 3) (four : ∀ k,(fanEnds g k).card≤4) : GoodFans g := by
  have eq : g=![g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8] := by funext j; fin_cases j <;> rfl
  have h := local_fans (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)
  dsimp only at h
  rw [←eq] at h
  exact h four

private theorem rim_not_triangle : ∀ j k : Fin 9,k≠j → k≠j+1 →
    ¬((∃ a : Fin 9,({j,k}:Finset (Fin 9))={a,finRotate 9 a}) ∧
      ∃ a : Fin 9,({j+1,k}:Finset (Fin 9))={a,finRotate 9 a}) := by decide

private theorem pair_edge {n : ℕ} {F : FaceSet n} {f Q : Finset (Fin n)} (hf : f∈onBlock F Q)
    {a b : Fin n} (ab : a≠b) (aF : a∈f) (bF : b∈f) : ({a,b}:Finset (Fin n))∈onBlock (diskEdges F) Q := by
  obtain ⟨hf,hQ⟩ := Finset.mem_filter.mp hf
  have sub : ({a,b}:Finset (Fin n))⊆f := by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨aF,bF⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_powersetCard.mpr
    ⟨sub,by simp [ab]⟩⟩,sub.trans hQ⟩

private theorem rot9' : ∀ j : Fin 9,finRotate 9 j=j+1 ∧ j≠j+1 ∧ (j-1)+1=j := by decide

/-- The nine block-side faces are determined by three runs of three.
Only the three genuine deep degrees, the complete block, and true
outer shell faces are supplied. Deep adjacencies, layer order, absence
of all-shell faces and central fan positions are conclusions. -/
theorem original_deep_fans_inside {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (qsize : Q.card=12)
    (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (inside : ∀ i∈Q \ Finset.univ.image v,∀ j,({i,j}:Finset (Fin n))∈diskEdges D.labels.1 → j∈Q)
    (six : ∀ i∈Q \ Finset.univ.image v,6≤shellDegree D.labels i) :
    ∃ (p : Fin 9) (u : Fin 3→Fin n), Function.Injective u ∧
      Finset.univ.image u=Q \ Finset.univ.image v ∧
      (∀ k h : Fin 3,k≠h → ({u k,u h}:Finset (Fin n))∈diskEdges D.labels.1) ∧
      ∀ j : Fin 9,({u (thirdSector j),v (p+j),v (p+j+1)}:Finset (Fin n))∈onBlock D.labels.1 Q := by
  let S := Finset.univ.image v
  let T := Q \ S
  let E := onBlock (diskEdges D.labels.1) Q
  have vsub : S⊆Q := by
    change Finset.univ.image v ⊆ Q
    rw [L.2.1]
    exact Finset.filter_subset _ _
  have vs (i : Fin 9) : v i∈S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have sc : S.card=9 := by simp [S,Finset.card_image_of_injective _ L.1]
  have tc : T.card=3 := by have := Finset.card_sdiff_add_card_eq_card vsub; dsimp [T]; omega
  obtain ⟨allDD,shellE,degree⟩ := original_deep_edges_inside D P hs qsize v o L inside six
  let τ : Fin 3 ≃ ↥T := Fintype.equivOfCardEq (by simp [tc])
  let z (k : Fin 3) : Fin n := (τ k).val
  have zi : Function.Injective z := fun i j eq => τ.injective (Subtype.ext eq)
  have zt (k : Fin 3) : z k∈T := (τ k).property
  have zs (k : Fin 3) : z k∉S := (Finset.mem_sdiff.mp (zt k)).2
  have edgeDD (k h : Fin 3) (ne : k≠h) : ({z k,z h}:Finset (Fin n))∈E :=
    allDD (Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨zt k, Finset.singleton_subset_iff.mpr (zt h)⟩,by simp [zi.ne ne]⟩)
  have rimOnly {i j : Fin 9} (h : ({v i,v j}:Finset (Fin n))∈E) :
      ∃ k : Fin 9,({i,j}:Finset (Fin 9))={k,finRotate 9 k} := by
    have no : Disjoint ({v i,v j}:Finset (Fin n)) T := by
      apply Finset.disjoint_left.mpr
      intro a ha ht
      have ns := (Finset.mem_sdiff.mp ht).2
      rcases Finset.mem_insert.mp ha with h | h
      · exact ns (h.symm ▸ vs i)
      · exact ns ((Finset.mem_singleton.mp h).symm ▸ vs j)
    have mem : ({v i,v j}:Finset (Fin n))∈cyclicEdges v := shellE ▸ Finset.mem_filter.mpr ⟨h,no⟩
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp mem
    refine ⟨k,Finset.image_injective L.1 ?_⟩
    simpa only [Finset.image_insert,Finset.image_singleton] using eq.symm
  have ev (j : Fin 9) : ({v j,v (j+1)}:Finset (Fin n))∈E := by
    have hit := L.2.2.2 j
    rw [(rot9' j).1] at hit
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hit,Finset.mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff],by simp [L.1.ne (rot9' j).2.1]⟩⟩,?_⟩
    simp [Finset.insert_subset_iff,vsub (vs j),vsub (vs (j+1))]
  have innerFace (j : Fin 9) : ∃ k : Fin 3,({z k,v j,v (j+1)}:Finset (Fin n))∈onBlock D.labels.1 Q := by
    let e := ({v j,v (j+1)} : Finset (Fin n))
    have inc := P.incidence e (ev j)
    have pos : 0<((onBlock D.labels.1 Q).filter (fun f => e⊆f)).card := by rw [inc]; split <;> decide
    obtain ⟨f,hf⟩ := Finset.card_pos.mp pos
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp hf
    obtain ⟨realF,inQ⟩ := Finset.mem_filter.mp hf
    have sz := (D.incidences.faces _ realF).1
    have ec : e.card=2 := by simp [e,L.1.ne (rot9' j).2.1]
    have extra : ¬ f⊆e := fun sub => by have := Finset.card_le_card sub; omega
    obtain ⟨x,xf,xe⟩ := Finset.not_subset.mp extra
    have notS : x∉S := by
      rintro xm
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp xm
      have kj : k≠j := fun eq => xe (by simp [eq,e])
      have kn : k≠j+1 := fun eq => xe (by simp [eq,e])
      exact rim_not_triangle j k kj kn ⟨rimOnly (pair_edge hf (L.1.ne kj.symm) (he (by simp [e])) xf),
        rimOnly (pair_edge hf (L.1.ne kn.symm) (he (by simp [e])) xf)⟩
    have xt : x∈T := Finset.mem_sdiff.mpr ⟨inQ xf,notS⟩
    let k := τ.symm ⟨x,xt⟩
    have zx : z k=x := congrArg Subtype.val (τ.apply_symm_apply ⟨x,xt⟩)
    have xeq : ({x,v j,v (j+1)}:Finset (Fin n))=f := by
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨xf,he⟩)
      rw [sz,Finset.card_insert_of_notMem xe,ec]
    exact ⟨k,by rw [zx,xeq]; exact hf⟩
  choose g hit using innerFace
  have ends (k : Fin 3) (j : Fin 9) (hj : j∈fanEnds g k) : ({z k,v j}:Finset (Fin n))∈E := by
    have ne : z k≠v j := fun eq => zs k (eq.symm ▸ vs j)
    rcases (Finset.mem_filter.mp hj).2 with eq | eq
    · have F := hit j; rw [eq] at F
      exact pair_edge F ne (by simp) (by simp)
    · have F := hit (j-1); rw [eq,(rot9' j).2.2] at F
      exact pair_edge F ne (by simp) (by simp)
  have four (k : Fin 3) : (fanEnds g k).card≤4 := by
    let links := fun x : Fin n => ({z k,x}:Finset (Fin n))
    let O := (fanEnds g k).image v
    let U := T.erase (z k)
    have dis : Disjoint O U := by
      apply Finset.disjoint_left.mpr
      intro x hx hU
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hU)).2 (vs j)
    have subset : (O∪U).image links⊆E.filter (fun e => z k∈e) := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨?_,by simp [links]⟩
      rcases Finset.mem_union.mp hx with out | inn
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp out; exact ends k j hj
      · obtain ⟨ne,xt⟩ := Finset.mem_erase.mp inn
        apply allDD
        exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨zt k, Finset.singleton_subset_iff.mpr xt⟩,by simp [links,ne.symm]⟩
    have bd := Finset.card_le_card subset
    rw [Finset.card_image_of_injective _ (Classification.LabelIncidence.pair_map (z k)),Finset.card_union_of_disjoint dis,degree _ (zt k)] at bd
    have cs : O.card=(fanEnds g k).card := Finset.card_image_of_injective _ L.1
    have cu : U.card=2 := by simp [U,Finset.card_erase_of_mem (zt k),tc]
    omega
  obtain ⟨p,fan,inj⟩ := fans_of_four g four
  let c := fun k => g (p+port k)
  let u := fun k => z (c k)
  have uc : Function.Injective c := fun k h eq => inj k h eq
  have ui : Function.Injective u := zi.comp uc
  have image : Finset.univ.image u=T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx; exact zt _
    · simp [Finset.card_image_of_injective _ ui,tc]
  refine ⟨p,u,ui,image,fun k h ne => (Finset.mem_filter.mp (edgeDD _ _ (uc.ne ne))).1,?_⟩
  intro j
  have f := hit (p+j)
  rw [fan] at f
  exact f

theorem original_deep_fans {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (qsize : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (v o : Fin 9→Fin n)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (six : ∀ i∈Q \ Finset.univ.image v,6≤shellDegree D.labels i) :
    ∃ (p : Fin 9) (u : Fin 3→Fin n), Function.Injective u ∧
      Finset.univ.image u=Q \ Finset.univ.image v ∧
      (∀ k h : Fin 3,k≠h → ({u k,u h}:Finset (Fin n))∈diskEdges D.labels.1) ∧
      ∀ j : Fin 9,({u (thirdSector j),v (p+j),v (p+j+1)}:Finset (Fin n))∈onBlock D.labels.1 Q := by
  apply original_deep_fans_inside D P hs qsize v o L _ six
  intro i hi j edge
  obtain ⟨iQ,notS⟩ := Finset.mem_sdiff.mp hi
  rw [full];simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
  intro jO
  exact notS (L.2.1.symm ▸ Finset.mem_filter.mpr ⟨iQ,j,jO,edge⟩)

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
