module

public import DiskCovering.N29.Lower.B18.FanRoles
public import DiskCovering.N29.Lower.B18.TwoDeep
meta import DiskCovering.N29.Lower.B18.FanRoles
meta import DiskCovering.N29.Lower.B18.TwoDeep

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (NineLabels slot slot_succ slot_zero)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators Classical
noncomputable section

def fanArc (j : Fin 9) (k : ℕ) := (Finset.range k).image (slot j)
def changes (B : Finset (Fin 9)) := Finset.univ.filter fun i =>
  decide (i∈B)≠decide (finRotate 9 i∈B)
def sector {n : ℕ} (v : Fin 9→Fin n) (x : Fin n) (i : Fin 9) : Finset (Fin n) :=
  {v i,v (finRotate 9 i),x}

private theorem order_masks : ∀ B : Finset (Fin 9),2≤B.card → B.card≤7 → (changes B).card≤2 →
    ∃ j : Fin 9,B=fanArc j B.card ∧ finRotate 9 j∈B ∧
      slot j (B.card-1)∈B ∧ slot j B.card∉B ∧ slot j 8∉B := by native_decide

/-- In the earless case, the actual inside thirds split the nine shell
edges into two single cyclic intervals. Their endpoints are exactly the
two true DDS triangles. The length equals the actual first DSS count. -/
theorem two_contiguous_fans {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inside : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.InnerThirds D.labels.1 Q v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (edge : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (none : ((onBlock D.labels.1 Q).filter (fun f => f⊆shell Q (positiveOwners d) D.labels.1)).card=0) :
    ∃ (j : Fin 9) (k : ℕ),k=(starOnly (onBlock D.labels.1 Q) x y).card ∧ 2≤k ∧ k≤7 ∧
      (∀ i,sector v (if i∈fanArc j k then x else y) i∈onBlock D.labels.1 Q) ∧
      ({x,y,v j}:Finset (Fin n))∈onBlock D.labels.1 Q ∧
      ({x,y,v (slot j k)}:Finset (Fin n))∈onBlock D.labels.1 Q := by
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  have sv (i) : v i∈S := by
    change v i ∈ shell Q (positiveOwners d) D.labels.1
    rw [← P.2.1]
    exact Finset.mem_image_of_mem v (Finset.mem_univ i)
  have qv (i) : v i∈Q := (Finset.mem_filter.mp (sv i)).1
  have dx : x∈Q \ S := by rw [pair]; simp
  have dy : y∈Q \ S := by rw [pair]; simp
  have xne (i) : v i≠x := fun h => (Finset.mem_sdiff.mp dx).2 (h ▸ sv i)
  have yne (i) : v i≠y := fun h => (Finset.mem_sdiff.mp dy).2 (h ▸ sv i)
  have choices (i) : sector v x i∈F ∨ sector v y i∈F := by
    obtain ⟨z,zQ,fz⟩ := inside i
    have subset {U : Finset (Fin n)} (hi : v i ∈ U) (hn : v (finRotate 9 i) ∈ U) (hz : z ∈ U) :
        sector v z i ⊆ U := by
      intro x hx
      simp only [sector, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hi
      · exact hn
      · exact hz
    have mem : sector v z i∈F := Finset.mem_filter.mpr ⟨fz,subset (qv i) (qv _) zQ⟩
    have zs : z∉S := by
      intro zs
      have hit : (F.filter (fun f => f⊆S)).Nonempty := ⟨_,Finset.mem_filter.mpr ⟨mem,subset (sv i) (sv _) zs⟩⟩
      exact (Nat.ne_of_gt (Finset.card_pos.mpr hit)) none
    have zxy := Finset.mem_sdiff.mpr ⟨zQ,zs⟩
    rw [pair] at zxy
    simp only [Finset.mem_insert,Finset.mem_singleton] at zxy
    rcases zxy with rfl|rfl
    · exact Or.inl mem
    · exact Or.inr mem
  let B := Finset.univ.filter (fun i => sector v x i∈F)
  let f := fun i => sector v (if i∈B then x else y) i
  have orig (i) : f i∈F := by
    by_cases hi : i∈B
    · simpa [f,hi] using (Finset.mem_filter.mp hi).2
    · simpa [f,hi] using (choices i).resolve_left (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have data (i) : indices v (f i)={i,finRotate 9 i} := by
    ext t
    by_cases hi : i∈B <;> simp [indices,f,sector,hi,P.1.eq_iff,xne,yne]
  have ninj : Function.Injective (fun i : Fin 9 => ({i,finRotate 9 i}:Finset (Fin 9))) := by native_decide
  have inj : Function.Injective f := fun i j h => ninj ((data i).symm.trans ((congrArg (indices v) h).trans (data j)))
  have intoX : B.image f⊆starOnly F x y := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨orig i,by simp [f,hi,sector,xy.symm,fun i => (yne i).symm]⟩
  have intoY : (Bᶜ).image f⊆starOnly F y x := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    have hn := Finset.mem_compl.mp hi
    exact Finset.mem_filter.mpr ⟨orig i,by simp [f,hn,sector,xy,fun i => (xne i).symm]⟩
  have cx := Finset.card_le_card intoX
  have cy := Finset.card_le_card intoY
  rw [Finset.card_image_of_injective _ inj] at cx cy
  have total : (Bᶜ).card+B.card=9 := by
    simp
  obtain ⟨lx, ly, _, _, sum⟩ := fans
  change 2 ≤ (starOnly F x y).card at lx
  change 2 ≤ (starOnly F y x).card at ly
  have zero : (F.filter (fun f => f ⊆ S)).card = 0 := none
  change (starOnly F x y).card + (starOnly F y x).card + (F.filter (fun f => f ⊆ S)).card = 9 at sum
  rw [zero, Nat.add_zero] at sum
  have nc : B.card=(starOnly F x y).card := by omega
  have b0 : 2≤B.card := by omega
  have b1 : B.card≤7 := by omega
  let g (i : Fin 9) : Finset (Fin n) := {x,y,v (finRotate 9 i)}
  have shellT (i) : g i∩S={v (finRotate 9 i)} := by
    ext t; simp only [g,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|h),hS⟩
      · exact ((Finset.mem_sdiff.mp dx).2 hS).elim
      · exact ((Finset.mem_sdiff.mp dy).2 hS).elim
      · exact h
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),sv _⟩
  have gi : Function.Injective g := by
    intro i j he
    have h := (shellT i).symm.trans ((congrArg (fun t => t∩S) he).trans (shellT j))
    exact (finRotate 9).injective (P.1 (by simpa using h))
  have middle (i) (h : i∈changes B) : g i∈F := by
    let t := finRotate 9 i
    have a : f i∈D.labels.1 := (Finset.mem_filter.mp (orig i)).1
    have b : f t∈D.labels.1 := (Finset.mem_filter.mp (orig t)).1
    have diff := (Finset.mem_filter.mp h).2
    have near : v t∈neighbors D.labels.1 x ∧ v t∈neighbors D.labels.1 y := by
      by_cases hi : i∈B <;> by_cases ht : t∈B
      · have ht' : finRotate 9 i ∈ B := ht
        exact (diff (by rw [decide_eq_true hi, decide_eq_true ht'])).elim
      · simp only [f,ite_eq_left hi,ite_eq_right ht] at a b
        exact ⟨adjacent_of_face a (xne t).symm (by simp [sector]) (by simp [sector,t]),
          adjacent_of_face b (yne t).symm (by simp [sector]) (by simp [sector])⟩
      · simp only [f,ite_eq_right hi,ite_eq_left ht] at a b
        exact ⟨adjacent_of_face b (xne t).symm (by simp [sector]) (by simp [sector]),
          adjacent_of_face a (yne t).symm (by simp [sector]) (by simp [sector,t])⟩
      · have ht' : finRotate 9 i ∉ B := ht
        exact (diff (by rw [decide_eq_false hi, decide_eq_false ht'])).elim
    refine Finset.mem_filter.mpr ⟨original_three D edge near.2 (neighbor_symm near.1),?_⟩
    intro z hz
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp dx).1
    · exact (Finset.mem_sdiff.mp dy).1
    · exact qv _
  have tsub : (changes B).image g⊆F.filter (fun h => x∈h ∧ y∈h) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨middle i hi,by simp [g]⟩
  have nt := Finset.card_le_card tsub
  rw [Finset.card_image_of_injective _ gi,dds] at nt
  obtain ⟨j,e,_,last,after,before⟩ := order_masks B b0 b1 nt
  have jmem : j∈B := by rw [e]; exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),slot_zero j⟩
  have rot0 : finRotate 9 (slot j 8)=j := by
    have h : ∀ j : Fin 9,finRotate 9 (slot j 8)=j := by native_decide
    exact h j
  have rotK : finRotate 9 (slot j (B.card-1))=slot j B.card := by
    have h : B.card-1+1=B.card := by omega
    rw [←slot_succ,h]
  refine ⟨j,B.card,nc,b0,b1,fun i => ?_,?_,?_⟩
  · simpa only [←e] using orig i
  · have h := middle (slot j 8) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [before,rot0,jmem]⟩)
    simpa only [g,rot0,F] using h
  · have h := middle (slot j (B.card-1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [last,rotK,after]⟩)
    simpa only [g,rotK,F] using h

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
