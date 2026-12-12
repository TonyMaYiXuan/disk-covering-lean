module

public import DiskCovering.N29.Lower.B15.Four.FacePropagation
meta import DiskCovering.N29.Lower.B15.Four.FacePropagation

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 10→Fin n}
abbrev F (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)):=onBlock D.labels.1 Q

theorem Share.symm {f g : Finset (Fin n)} : Share f g → Share g f :=
  fun ⟨u,uf,z,zf,uz,ug,zg⟩=>⟨u,ug,z,zg,uz,uf,zf⟩

theorem across_rim (A : Autonomous d mark r D.labels Q)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (i : Fin 10) {f g} (ff : f∈F D Q) (gg : g∈F D Q)
    (af : v i∈f) (bf : v (B18.K9.Classification.Eighteen.Chord.slot i 1)∈f) (ag : v i∈g) (bg : v (B18.K9.Classification.Eighteen.Chord.slot i 1)∈g) : f=g :=
  Finset.card_le_one.mp (perimeter_at_most_one D A L i) _ (Finset.mem_filter.mpr ⟨ff,af,bf⟩)
    _ (Finset.mem_filter.mpr ⟨gg,ag,bg⟩)

theorem across_pair {i j : Fin n} (ne : i≠j) {f g h} (ff : f∈D.labels.1) (gg : g∈D.labels.1)
    (hh : h∈D.labels.1) (if' : i∈f) (jf : j∈f) (ig : i∈g) (jg : j∈g) (ih : i∈h) (jh : j∈h)
    (fg : f≠g) (fh : f≠h) : g=h := by
  by_contra gh
  let C:=D.labels.1.filter fun a=>i∈a ∧ j∈a
  have sf : f∈C:=Finset.mem_filter.mpr ⟨ff,if',jf⟩
  have sg : g∈C:=Finset.mem_filter.mpr ⟨gg,ig,jg⟩
  have sh : h∈C:=Finset.mem_filter.mpr ⟨hh,ih,jh⟩
  have lower:=Finset.card_le_card (show ({f,g,h}:Finset (Finset (Fin n)))⊆C by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨sf,sg,sh⟩)
  have upper : C.card≤2:=pair_at_most_two D ne
  simp [fg,fh,gh] at lower
  omega

/-- A true ear has exactly one possible interface to other original inner
faces. Its two perimeter edges already carry the exterior owner faces. -/
theorem ear_base (A : Autonomous d mark r D.labels Q)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (i : Fin 10) {g} (ear : twoStepFace v i∈F D Q) (keep : g∈F D Q) (ne : twoStepFace v i≠g)
    (s : Share (twoStepFace v i) g) : v i∈g ∧ v (B18.K9.Classification.Eighteen.Chord.slot i 2)∈g := by
  let b:=B18.K9.Classification.Eighteen.Chord.slot i 1
  let c:=B18.K9.Classification.Eighteen.Chord.slot i 2
  have next : B18.K9.Classification.Eighteen.Chord.slot b 1=c:=slot_add i 1 1
  have ab (u : v i∈g) (w : v b∈g) : False:=ne (across_rim A L i ear keep
    (by simp [twoStepFace]) (by simp [twoStepFace]) u w)
  have bc (u : v b∈g) (w : v c∈g) : False:=ne (across_rim A L b ear keep
    (by simp [twoStepFace,b]) (by rw [next];simp [twoStepFace,c]) u (next.symm ▸ w))
  obtain ⟨x,xm,y,ym,apart,xg,yg⟩:=s
  change x∈({v i,v b,v c}:Finset (Fin n)) at xm
  change y∈({v i,v b,v c}:Finset (Fin n)) at ym
  simp only [Finset.mem_insert,Finset.mem_singleton] at xm ym
  rcases xm with rfl|rfl|rfl <;> rcases ym with rfl|rfl|rfl <;>
    first | exact (apart rfl).elim | exact (ab xg yg).elim | exact (ab yg xg).elim |
      exact (bc xg yg).elim | exact (bc yg xg).elim | exact ⟨xg,yg⟩ | exact ⟨yg,xg⟩

theorem ear_leaf (A : Autonomous d mark r D.labels Q)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    {f g h} (ff : f∈F D Q) (gg : g∈F D Q) (hh : h∈F D Q)
    (all : EarPositions (F D Q) (shell Q (positiveOwners d) D.labels.1) v)
    (ear : f⊆shell Q (positiveOwners d) D.labels.1) (fg : f≠g) (fh : f≠h)
    (s : Share f g) (t : Share f h) : g=h := by
  have m : f∈(earStarts (F D Q) v).image (twoStepFace v):=all.1.symm ▸ Finset.mem_filter.mpr ⟨ff,ear⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
  obtain ⟨g0,g2⟩:=ear_base A L i ff gg fg s
  obtain ⟨h0,h2⟩:=ear_base A L i ff hh fh t
  exact across_pair (L.1.ne ((by native_decide : ∀ i : Fin 10,i≠B18.K9.Classification.Eighteen.Chord.slot i 2) i))
    (Finset.mem_filter.mp ff).1 (Finset.mem_filter.mp gg).1 (Finset.mem_filter.mp hh).1
    (by simp [twoStepFace]) (by simp [twoStepFace]) g0 g2 h0 h2 fg fh

/-- Distinct remaining faces sharing a side share an original deep vertex.
An SS side has already spent one of its two incidences, on the exterior or on its unique ear. -/
theorem kept_link (A : Autonomous d mark r D.labels Q)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (base : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.OnlyEars D Q v) {f g} (ff : f∈F D Q) (gg : g∈F D Q) (fg : f≠g)
    (df : ¬f⊆shell Q (positiveOwners d) D.labels.1) (dg : ¬g⊆shell Q (positiveOwners d) D.labels.1)
    (s : Share f g) : ∃ z∈Q \ shell Q (positiveOwners d) D.labels.1,z∈f ∧ z∈g := by
  let S:=shell Q (positiveOwners d) D.labels.1
  obtain ⟨x,xf,y,yf,diff,xg,yg⟩:=s
  by_cases xs : x∈S
  · by_cases ys : y∈S
    · have shellEq : Finset.univ.image v = S := L.2.1
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (shellEq.symm ▸ xs)
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (shellEq.symm ▸ ys)
      have inside (k : Fin 10) : v k∈S:=shellEq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)
      have two {a b : Fin 10} (ne : v a≠v b) (eq : b=B18.K9.Classification.Eighteen.Chord.slot a 2)
        (af : v a∈f) (bf : v b∈f) (ag : v a∈g) (bg : v b∈g) : False := by
        let E:=twoStepFace v a
        have ee : E∈F D Q:=base.2 a (eq ▸ adjacent_of_face (Finset.mem_filter.mp ff).1 ne af bf)
        have shellE : E⊆S := by
          simp only [E,twoStepFace,Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨inside _, inside _, inside _⟩
        exact fg (across_pair ne (Finset.mem_filter.mp ee).1 (Finset.mem_filter.mp ff).1 (Finset.mem_filter.mp gg).1
          (by simp [E,twoStepFace]) (by simp [E,twoStepFace,eq]) af bf ag bg
          (fun h=>df (h ▸ shellE)) (fun h=>dg (h ▸ shellE)))
      rcases base.1 i j (adjacent_of_face (Finset.mem_filter.mp ff).1 diff xf yf) with h|h|h|h
      · exact (fg (across_rim A L i ff gg xf (h ▸ yf) xg (h ▸ yg))).elim
      · exact (fg (across_rim A L j ff gg yf (h ▸ xf) yg (h ▸ xg))).elim
      · exact (two diff h xf yf xg yg).elim
      · exact (two diff.symm h yf xf yg xg).elim
    · exact ⟨y,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ff).2 yf,ys⟩,yf,yg⟩
  · exact ⟨x,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ff).2 xf,xs⟩,xf,xg⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
