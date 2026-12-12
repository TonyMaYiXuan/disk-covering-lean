module

public import DiskCovering.N29.Lower.B15.Four.IncidenceCount
meta import DiskCovering.N29.Lower.B15.Four.IncidenceCount

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

private def skipPair (i : Fin 10) : Finset (Fin 10) := {i,B18.K9.Classification.Eighteen.Chord.slot i 2}
private def skipImage (v : Fin 10→Fin n) (i : Fin 10) := (skipPair i).image v

/-- On the ten-shell, the original SS graph is the perimeter, together with precisely one new internal side per true ear. -/
theorem shell_edges
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (short : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.OnlyEars D Q v) :
    let S:=shell Q (positiveOwners d) D.labels.1
    let E:=onBlock (diskEdges D.labels.1) Q
    let B:=earStarts (onBlock D.labels.1 Q) v
    (innerEdges E S).card=10+B.card ∧ boundaryPart E v S=cyclicEdges v ∧
    boundaryPart E v (Q\S)=∅ := by
  let S:=shell Q (positiveOwners d) D.labels.1
  let E:=onBlock (diskEdges D.labels.1) Q
  let B:=earStarts (onBlock D.labels.1 Q) v
  have shellEq : Finset.univ.image v = S := L.2.1
  have sv (i : Fin 10) : v i∈S:=shellEq ▸ Finset.mem_image_of_mem v (Finset.mem_univ _)
  have qv (i : Fin 10) : v i∈Q:=(Finset.mem_filter.mp (sv i)).1
  have one (i : Fin 10) : B18.K9.Classification.Eighteen.Chord.slot i 1=finRotate 10 i:=by simpa only [slot_zero] using slot_succ i 0
  have rim (i : Fin 10) : ({v i,v (B18.K9.Classification.Eighteen.Chord.slot i 1)}:Finset (Fin n))∈cyclicEdges v:=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [one]⟩
  have base (i : Fin 10) (h : v (B18.K9.Classification.Eighteen.Chord.slot i 2)∈neighbors D.labels.1 (v i)) :
      ({v i,v (B18.K9.Classification.Eighteen.Chord.slot i 2)}:Finset (Fin n))∈B.image (skipImage v) :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,short.2 i h⟩,by simp [skipImage,skipPair]⟩
  have support (i j : Fin 10) (h : v j∈neighbors D.labels.1 (v i)) :
      ({v i,v j}:Finset (Fin n))∈innerEdges E S :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_neighbors.mp h,Finset.insert_subset_iff.mpr ⟨qv i,Finset.singleton_subset_iff.mpr (qv j)⟩⟩,Finset.insert_subset_iff.mpr ⟨sv i,Finset.singleton_subset_iff.mpr (sv j)⟩⟩
  have rimsub : cyclicEdges v⊆innerEdges E S := by
    intro e em
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp em
    simpa only [one] using support i _ (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.row_step L i)
  have eq : innerEdges E S=cyclicEdges v ∪ B.image (skipImage v) := by
    ext e
    constructor
    · intro em
      obtain ⟨edge,sub⟩:=Finset.mem_filter.mp em
      obtain ⟨f,_,pair⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp edge).1
      obtain ⟨x,y,xy,rfl⟩:=Finset.card_eq_two.mp (Finset.mem_powersetCard.mp pair).2
      have xs:=sub (Finset.mem_insert_self _ _)
      have ys:=sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (shellEq.symm ▸ xs)
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (shellEq.symm ▸ ys)
      have ij:=mem_neighbors.mpr (Finset.mem_filter.mp edge).1
      rcases short.1 i j ij with h|h|h|h
      · exact Finset.mem_union_left _ (h.symm ▸ rim i)
      · apply Finset.mem_union_left
        rw [Finset.pair_comm,h]
        exact rim j
      · exact Finset.mem_union_right _ (h.symm ▸ base i (h ▸ ij))
      · apply Finset.mem_union_right
        rw [Finset.pair_comm,h]
        exact base j (h ▸ neighbor_symm ij)
    · intro em
      rcases Finset.mem_union.mp em with rimmed|skipped
      · exact rimsub rimmed
      obtain ⟨i,ear,rfl⟩:=Finset.mem_image.mp skipped
      have face:=((Finset.mem_filter.mp ((Finset.mem_filter.mp ear).2)).1)
      have ne:=L.1.ne ((by native_decide : ∀ i : Fin 10,i≠B18.K9.Classification.Eighteen.Chord.slot i 2) i)
      simpa [skipImage,skipPair] using support i _ (adjacent_of_face face ne
        (by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace]) (by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.twoStepFace]))
  have inj : Function.Injective (skipImage v):=fun _ _ h=>
    (by native_decide : Function.Injective skipPair) (Finset.image_injective L.1 h)
  have apart : Disjoint (cyclicEdges v) (B.image (skipImage v)) := by
    apply Finset.disjoint_left.mpr
    intro e em skip
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp em
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp skip
    have no : ∀ i j : Fin 10,skipPair i≠({j,finRotate 10 j}:Finset (Fin 10)):=by native_decide
    exact no i j (Finset.image_injective L.1 (by simpa only [skipImage,Finset.image_insert,Finset.image_singleton] using eq))
  refine ⟨by rw [eq,Finset.card_union_of_disjoint apart,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.boundary_count rfl _ L.1,Finset.card_image_of_injective _ inj],?_,?_⟩
  · ext e
    simp only [boundaryPart,Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨rimsub h,h⟩⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨edge,rimmed⟩:=Finset.mem_filter.mp m
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp rimmed
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp edge).2 (Finset.mem_insert_self _ _))).2 (sv j)

/-- Original SS-DSS and DD-SDD incidences on the same sixteen faces give the exact DD edge count. -/
theorem edge_triangle_count (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (ps : P.size=10) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (short : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.OnlyEars D Q v) (trim : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.Trimmed D Q v) :
    let F:=onBlock D.labels.1 Q
    let E:=onBlock (diskEdges D.labels.1) Q
    let H:=Q \ shell Q (positiveOwners d) D.labels.1
    (innerEdges E H).card=3+(F.filter (fun f=>f⊆H)).card := by
  let F:=onBlock D.labels.1 Q
  let E:=onBlock (diskEdges D.labels.1) Q
  let S:=shell Q (positiveOwners d) D.labels.1
  let H:=Q\S
  let B:=earStarts F v
  have sh : S⊆Q:=fun _ h=>(Finset.mem_filter.mp h).1
  have ins : ∀ f∈F,f⊆Q:=fun _ m=>(Finset.mem_filter.mp m).2
  have three : ∀ f∈F,f.card=3:=fun f m=>(D.incidences.faces f (Finset.mem_filter.mp m).1).1
  have full (J : Finset (Fin n)) : bin F J 3=F.filter (fun f=>f⊆J) := by
    ext f
    simp only [bin,Finset.mem_filter]
    apply and_congr_right
    intro m
    constructor
    · intro num
      exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [num,three f m]))
    · intro sub;rw [Finset.inter_eq_left.mpr sub,three f m]
  have n:=P.face_count
  change F.card+P.size+2=2*Q.card at n
  have total : F.card=16:=by omega
  have ears : (bin F S 3).card=B.card:=(congrArg Finset.card (full S)).trans trim.1.2.2.1.symm
  obtain ⟨eS,bS,bH⟩:=shell_edges L short
  have inc:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.incidence A P ps L
  have cs:=incidence_sum S inc
  have ch:=incidence_sum H inc
  have c0:=congrArg Finset.card (complement_bin sh ins three (by decide : 3+0=3))
  have c1:=congrArg Finset.card (complement_bin sh ins three (by decide : 2+1=3))
  obtain ⟨_,sumS⟩:=bins S three
  obtain ⟨classH,sumH⟩:=bins H three
  change (∑ f∈F,pairsIn S f) + (boundaryPart E v S).card = 2*(innerEdges E S).card at cs
  change (∑ f∈F,pairsIn H f) + (boundaryPart E v H).card = 2*(innerEdges E H).card at ch
  have rim : boundaryPart E v S = cyclicEdges v := bS
  have inside : boundaryPart E v H = ∅ := bH
  have count : (innerEdges E S).card = 10+B.card := eS
  rw [sumS,rim,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval.boundary_count rfl _ L.1,count] at cs
  rw [sumH,inside,Finset.card_empty] at ch
  change (innerEdges E H).card=3+(F.filter _).card
  rw [←full H]
  change (bin F S 3).card=(bin F H 0).card at c0
  change (bin F S 2).card=(bin F H 1).card at c1
  change (bin F S 2).card+3*(bin F S 3).card+10=2*(10+B.card) at cs
  omega

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
