module

public import DiskCovering.N29.Lower.B15.Four.Junction
meta import DiskCovering.N29.Lower.B15.Four.Junction

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical
noncomputable section

theorem source_counts : ∀ k : Fin 4,Fintype.card (Corner k)+(sourceTriangles.get k).card=6 ∧
    (∀ i,(walkEdge k i).card=2) ∧ ∀ f∈sourceTriangles.get k,f.card=3 := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

def keptFace (B : Finset (Fin 10)) (v : Fin 10→Fin n) (w : Fin 4 ↪ Fin n) (back : Fin 10→Fin 4)
    (i : Fin 10) := coreFace B v i (w (back i))
def drawnComplex (B : Finset (Fin 10)) (k : Fin 4) (w : Fin 4 ↪ Fin n) (v : Fin 10→Fin n)
    (back : Fin 10→Fin 4) (pos : Corner k→Fin 10) : FaceSet n :=
  B.image (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace v) ∪ (live B).image (keptFace B v w back) ∪
    Finset.univ.image (junctionFace k w v pos) ∪ (sourceTriangles.get k).image (fun f=>f.image w)

/-- The sixteen original cells are exactly the SSS ears, survivor-boundary DSS faces,
SDD junctions of the four source graphs, and the source DDD cells, with one shared physical labelling. -/
theorem full_faces {k : Fin 4} {w : Fin 4 ↪ Fin n} {pos : Corner k→Fin 10}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (ps : P.size=10) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (trim : Trimmed D Q v)
    (sites : Finset.univ.image w=Q\shell Q (positiveOwners d) D.labels.1)
    (faces : (sourceTriangles.get k).image (fun f=>f.image w)=(onBlock D.labels.1 Q).filter
      (fun f=>f⊆Q\shell Q (positiveOwners d) D.labels.1))
    (rungs : Rungs (onBlock D.labels.1 Q) k w v pos) :
    ∃ back : Fin 10→Fin 4,drawnComplex (earStarts (onBlock D.labels.1 Q) v) k w v back pos=onBlock D.labels.1 Q := by
  let F:=onBlock D.labels.1 Q
  let S:=shell Q (positiveOwners d) D.labels.1
  let H:=Q\S
  let B:=earStarts F v
  have sv (i : Fin 10) : v i∈S := by
    have mem := Finset.mem_image_of_mem v (Finset.mem_univ i)
    rw [L.2.1] at mem
    exact mem
  have dv (i : Fin 4) : w i∈H := by
    have mem := Finset.mem_image_of_mem w (Finset.mem_univ i)
    rw [sites] at mem
    exact mem
  have vd (i : Fin 10) : v i∉H:=fun h=>(Finset.mem_sdiff.mp h).2 (sv i)
  have ds (i : Fin 4) : w i∉S:=(Finset.mem_sdiff.mp (dv i)).2
  have edgemem {e : Finset (Fin 4)} {z} (ez : z∈e.image w) : z∈H:=by
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ez;exact dv j
  have dss (i : Fin 10) (im : i∈live B) : ∃ j : Fin 4,coreFace B v i (w j)∈F:=by
    obtain ⟨z,zh,face⟩:=trim.2.2.2.1 i im
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (sites.symm ▸ zh)
    exact ⟨j,face⟩
  let back (i : Fin 10):=if h : i∈live B then Classical.choose (dss i h) else 0
  have Bmem {i} (m : i∈live B) : keptFace B v w back i∈F:=by
    simpa only [keptFace,back,dite_eq_left m] using Classical.choose_spec (dss i m)
  let A0:=B.image (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace v)
  let A1:=(live B).image (keptFace B v w back)
  let A2:=Finset.univ.image (junctionFace k w v pos)
  let A3:=(sourceTriangles.get k).image (fun f=>f.image w)
  have a0 : A0=F.filter (fun f=>f⊆S):=trim.1.1
  have n0 : A0.card=B.card:=(congrArg Finset.card a0).trans trim.1.2.2.1.symm
  have keptH (i : Fin 10) : keptFace B v w back i∩H={w (back i)} := by
    ext z
    simp only [keptFace,coreFace,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|rfl),h⟩
      · exact (vd _ h).elim
      · exact (vd _ h).elim
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),dv _⟩
  have keptS (i : Fin 10) : keptFace B v w back i∩S=(corePair B i).image v := by
    ext z
    simp only [keptFace,coreFace,corePair,Finset.image_insert,Finset.image_singleton,
      Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl|rfl),h⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (ds _ h).elim
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,sv _⟩
      · exact ⟨Or.inr (Or.inl rfl),sv _⟩
  have in1 : Set.InjOn (keptFace B v w back) (live B : Set (Fin 10)) := by
    intro i im j jm eq
    have pair:=congrArg (fun f=>f∩S) eq
    rw [keptS,keptS] at pair
    exact (finite_pairs B trim.1.2.1).2.2.2.2.1 i im j jm (Finset.image_injective L.1 pair)
  have jH (i : Corner k) : junctionFace k w v pos i∩H=(walkEdge k i).image w := by
    ext z
    simp only [junctionFace,Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨eq|m,h⟩
      · exact (vd _ (eq ▸ h)).elim
      · exact m
    · intro h;exact ⟨Or.inr h,edgemem h⟩
  have jS (i : Corner k) : junctionFace k w v pos i∩S={v (pos i)} := by
    ext z
    simp only [junctionFace,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨eq|m,h⟩
      · exact eq
      · exact ((Finset.mem_sdiff.mp (edgemem m)).2 h).elim
    · intro eq;exact ⟨Or.inl eq,eq.symm ▸ sv _⟩
  have in2 : Function.Injective (junctionFace k w v pos) := by
    intro i j eq
    have es : (walkEdge k i).image w=(walkEdge k j).image w:=(jH i).symm.trans ((congrArg (fun f=>f∩H) eq).trans (jH j))
    have ns : ({v (pos i)}:Finset (Fin n))={v (pos j)}:=(jS i).symm.trans ((congrArg (fun f=>f∩S) eq).trans (jS j))
    exact rungs.no_reuse _ _ (Finset.image_injective w.injective es) (L.1 (Finset.singleton_inj.mp ns))
  let grade (f : Finset (Fin n)):=(f∩H).card
  have grade0 {f} (m : f∈A0) : grade f=0 := by
    have sub:=(Finset.mem_filter.mp (a0 ▸ m)).2
    have eq : f∩H=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro z zh
      obtain ⟨inf,deep⟩:=Finset.mem_inter.mp zh
      exact (Finset.mem_sdiff.mp deep).2 (sub inf))
    simp [grade,eq]
  have grade1 {f} (m : f∈A1) : grade f=1 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;simp [grade,keptH]
  have grade2 {f} (m : f∈A2) : grade f=2 := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
    change ((junctionFace k w v pos i)∩H).card=2
    rw [jH,Finset.card_image_of_injective _ w.injective,(source_counts k).2.1 i]
  have grade3 {f} (m : f∈A3) : grade f=3 := by
    change f∈(sourceTriangles.get k).image (fun t => t.image w) at m
    rw [faces] at m
    obtain ⟨real,sub⟩:=Finset.mem_filter.mp m
    change (f∩H).card=3
    rw [Finset.inter_eq_left.mpr sub,(D.incidences.faces f (Finset.mem_filter.mp real).1).1]
  have d01 : Disjoint A0 A1:=Finset.disjoint_left.mpr (fun _ a b=>by have:=grade0 a;have:=grade1 b;omega)
  have d2 : Disjoint (A0∪A1) A2:=Finset.disjoint_left.mpr (by
    intro f m h;have u:=grade2 h;rcases Finset.mem_union.mp m with l|l
    · have:=grade0 l;omega
    · have:=grade1 l;omega)
  have d3 : Disjoint (A0∪A1∪A2) A3:=Finset.disjoint_left.mpr (by
    intro f m h;have u:=grade3 h;rcases Finset.mem_union.mp m with l|l
    · rcases Finset.mem_union.mp l with l|l
      · have:=grade0 l;omega
      · have:=grade1 l;omega
    · have:=grade2 l;omega)
  have sub : A0∪A1∪A2∪A3⊆F:=by
    apply Finset.union_subset
    · apply Finset.union_subset
      · apply Finset.union_subset
        · rw [a0];exact Finset.filter_subset _ _
        · intro f m;obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp m;exact Bmem h
      · intro f m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m;exact rungs.real i
    · change (sourceTriangles.get k).image _⊆F
      rw [faces];exact Finset.filter_subset _ _
  refine ⟨back,Finset.eq_of_subset_of_card_le sub ?_⟩
  change F.card≤(A0∪A1∪A2∪A3).card
  rw [Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d01,n0]
  have n1 : A1.card=(live B).card:=Finset.card_image_of_injOn in1
  have n2 : A2.card=Fintype.card (Corner k):=by simp only [A2,Finset.card_image_of_injective _ in2,Finset.card_univ]
  have n3 : A3.card=(sourceTriangles.get k).card:=Finset.card_image_of_injective _ (Finset.image_injective w.injective)
  have n:=P.face_count
  change F.card+P.size+2=2*Q.card at n
  have cover : (live B).card+B.card=10:=trim.2.2.1
  have junctions:=(source_counts k).1
  omega

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
