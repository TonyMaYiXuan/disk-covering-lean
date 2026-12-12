module

public import DiskCovering.N29.Lower.B18.EarCore
meta import DiskCovering.N29.Lower.B18.EarCore

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (NineLabels slot)
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell)
open scoped BigOperators Classical
noncomputable section

def advance (E : Finset (Fin 9)) (i : Fin 9) : ℕ→Fin 9
  | 0 => i
  | k+1 => coreNext E (advance E i k)
def coreArc (E : Finset (Fin 9)) (i : Fin 9) (k : ℕ) := (Finset.range k).image (advance E i)
def coreSwitch (E T : Finset (Fin 9)) := (live E).filter fun i =>
  decide (i∈T)≠decide (coreNext E i∈T)

private theorem cycle_order : ∀ E : Finset (Fin 9),(∀ i∈E,slot i 1∉E) →
    ∀ T : Finset (Fin 9),T⊆live E → 2≤T.card → 2≤(live E \ T).card → (coreSwitch E T).card≤2 →
    ∃ i∈live E,T=coreArc E i T.card ∧
        (∃ k∈coreSwitch E T,coreNext E k=i) ∧
        (∃ k∈coreSwitch E T,coreNext E k=advance E i T.card) := by native_decide

def CoreOrder {n : ℕ} (F : FaceSet n) (v : Fin 9→Fin n) (x y : Fin n) : Prop :=
  let B := earStarts F v
  let k := (starOnly F x y).card
  ∃ i∈live B,(∀ j∈live B,coreFace B v j (if j∈coreArc B i k then x else y)∈F) ∧
    ({x,y,v i}:Finset (Fin n))∈F ∧ ({x,y,v (advance B i k)}:Finset (Fin n))∈F

/-- Cutting any number of the actual ears leaves one contiguous sector for
each deep point. The endpoints, the reconstructed core and all removed ear
faces share the same original nine-shell labels. -/
theorem original_core_order {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (ears : EarPositions (onBlock D.labels.1 Q) (shell Q (positiveOwners d) D.labels.1) v)
    {x y : Fin n} (xy : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (dd : y∈neighbors D.labels.1 x) (fans : FanCounts D Q x y)
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2) :
    CoreOrder (onBlock D.labels.1 Q) v x y := by
  let F := onBlock D.labels.1 Q
  let S := shell Q (positiveOwners d) D.labels.1
  let B := earStarts F v
  let V := live B
  have sv (i) : v i∈S := by
    unfold S
    exact P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
  have xm : x∈Q \ S := by rw [pair]; simp
  have ym : y∈Q \ S := by rw [pair]; simp
  have nx (i) : v i≠x := fun h => (Finset.mem_sdiff.mp xm).2 (h ▸ sv i)
  have ny (i) : v i≠y := fun h => (Finset.mem_sdiff.mp ym).2 (h ▸ sv i)
  obtain ⟨vc,next,_,_,distinct,following⟩ := finite_pairs B ears.2.1
  let U := V.filter fun i => coreFace B v i x∈F
  let f (i : Fin 9) := coreFace B v i (if i∈U then x else y)
  have sub : U⊆V := Finset.filter_subset _ _
  have actual (i) (hi : i∈V) : f i∈F := by
    have both := original_core_faces D P inc ears pair i hi
    by_cases h : i∈U
    · simpa only [f,ite_eq_left h] using (Finset.mem_filter.mp h).2
    · have no : coreFace B v i x∉F := fun mem => h (Finset.mem_filter.mpr ⟨hi,mem⟩)
      simpa only [f,ite_eq_right h] using both.resolve_left no
  have idx (i) : indices v (f i)=corePair B i := by
    ext t
    by_cases h : i∈U <;> simp [indices,f,coreFace,corePair,h,P.1.eq_iff,nx,ny]
  have fi : Set.InjOn f (V:Set (Fin 9)) := by
    intro i hi j hj eq
    exact distinct i hi j hj ((idx i).symm.trans ((congrArg (indices v) eq).trans (idx j)))
  have intoX : U.image f⊆starOnly F x y := by
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨actual i (sub hi),by simp [f,hi,coreFace,xy.symm,fun i => (ny i).symm]⟩
  have intoY : (V \ U).image f⊆starOnly F y x := by
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_filter.mpr ⟨actual i hv,by simp [f,hu,coreFace,xy,fun i => (nx i).symm]⟩
  have cx := Finset.card_le_card intoX
  have cy := Finset.card_le_card intoY
  rw [Finset.card_image_of_injOn (fi.mono (show (U:Set (Fin 9))⊆V from sub))] at cx
  rw [Finset.card_image_of_injOn (fi.mono (show (↑(V \ U) : Set (Fin 9))⊆V from Finset.sdiff_subset))] at cy
  have sum := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨dx,dy,_,_,total⟩ := fans
  change (starOnly F x y).card + (starOnly F y x).card + (F.filter (fun f => f⊆S)).card=9 at total
  rw [←ears.2.2.1] at total
  change V.card+B.card=9 at vc
  change (starOnly F x y).card + (starOnly F y x).card + B.card=9 at total
  change 2 ≤ (starOnly F x y).card at dx
  change 2 ≤ (starOnly F y x).card at dy
  have cnt : U.card=(starOnly F x y).card := by omega
  have ux : 2≤U.card := by omega
  have uy : 2≤(V \ U).card := by omega
  let T := coreSwitch B U
  let endFace (i : Fin 9) : Finset (Fin n) := {x,y,v (coreNext B i)}
  have orig (i) (hi : i∈T) : endFace i∈F := by
    obtain ⟨hv,hetero⟩ := Finset.mem_filter.mp hi
    let j := coreNext B i
    have jf := (Finset.mem_filter.mp (actual j (next i hv).1)).1
    have im := (Finset.mem_filter.mp (actual i hv)).1
    have near : v j∈neighbors D.labels.1 x ∧ v j∈neighbors D.labels.1 y := by
      by_cases h : i∈U <;> by_cases h' : j∈U
      · exact (hetero (by simp [h,show coreNext B i∈U from h'])).elim
      · simp only [f,ite_eq_left h,ite_eq_right h'] at im jf
        exact ⟨adjacent_of_face im (nx j).symm (by simp [coreFace]) (by simp [coreFace,j]),
          adjacent_of_face jf (ny j).symm (by simp [coreFace]) (by simp [coreFace])⟩
      · simp only [f,ite_eq_right h,ite_eq_left h'] at im jf
        exact ⟨adjacent_of_face jf (nx j).symm (by simp [coreFace]) (by simp [coreFace]),
          adjacent_of_face im (ny j).symm (by simp [coreFace]) (by simp [coreFace,j])⟩
      · exact (hetero (by simp [h,show coreNext B i∉U from h'])).elim
    exact Finset.mem_filter.mpr ⟨original_three D dd near.2 (neighbor_symm near.1),by
      have hx : x ∈ Q := (Finset.mem_sdiff.mp xm).1
      have hy : y ∈ Q := (Finset.mem_sdiff.mp ym).1
      have hv : v (coreNext B i) ∈ Q := (Finset.mem_filter.mp (sv (coreNext B i))).1
      simpa [endFace, Finset.insert_subset_iff] using (show x ∈ Q ∧ y ∈ Q ∧ v (coreNext B i) ∈ Q from ⟨hx, hy, hv⟩)⟩
  have sur : T.image endFace⊆F.filter (fun f => x∈f ∧ y∈f) := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_filter.mpr ⟨orig i hi,by simp [endFace]⟩
  have ei : Set.InjOn endFace (T:Set (Fin 9)) := by
    have ix (i) : indices v (endFace i)={coreNext B i} := by ext t; simp [indices,endFace,nx,ny,P.1.eq_iff]
    intro i hi j hj h
    have e := (ix i).symm.trans ((congrArg (indices v) h).trans (ix j))
    exact following i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 (by simpa using e)
  have count := Finset.card_le_card sur
  rw [Finset.card_image_of_injOn ei,dds] at count
  obtain ⟨i,hi,word,⟨k,hk,beginAt⟩,⟨l,hl,endAt⟩⟩ := cycle_order B ears.2.1 U sub ux uy count
  change ∃ i∈V,(∀ j∈V,coreFace B v j (if j∈coreArc B i (starOnly F x y).card then x else y)∈F) ∧ _
  rw [←cnt]
  refine ⟨i,hi,?_,?_,?_⟩
  · intro j hj
    simpa only [←word] using actual j hj
  · simpa only [endFace,beginAt] using orig k hk
  · simpa only [endFace,endAt] using orig l hl

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
