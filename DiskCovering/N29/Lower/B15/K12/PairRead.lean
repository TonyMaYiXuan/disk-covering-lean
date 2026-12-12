module

public import DiskCovering.N29.Lower.B15.K12.PairSides

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem split_card (p : Vtx→Prop) [DecidablePred p] :
    (Finset.univ.filter p).card=(Finset.univ.filter (fun i:S=>p (.inl i))).card+
      (if p (.inr false) then 1 else 0)+(if p (.inr true) then 1 else 0):=by
  calc
    _=∑ i : Vtx,if p i then 1 else 0:=by simp [Finset.sum_boole]
    _=_:=by
      rw [Fintype.sum_sum_type,Fintype.sum_bool]
      have left : (∑ i : S,(if p (.inl i) then 1 else 0):ℕ) =
          (Finset.univ.filter (fun i : S=>p (.inl i))).card := by simp [Finset.sum_boole]
      rw [left]
      omega

theorem read_star (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=12)
    {v o : S→Fin n} (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) (full : Q∪positiveOwners d=Finset.univ)
    (paid : DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.Residual (patch P sz L inc)) {x y : Fin n} (xy : x≠y)
    (labs : Q\shell Q (positiveOwners d) D.labels.1={x,y}) (miss : y∉neighbors (F D) x)
    {K : Chords} (real : ∀ i j,adjacent K i j ↔ v j∈neighbors (F D) (v i)) :
    starOK K (members (F D) v x) := by
  let P':=patch P sz L inc
  let b:=label v x y
  let U:=members (F D) v x
  have xD : x∈Q\shell Q (positiveOwners d) D.labels.1:=labs.symm ▸ Finset.mem_insert_self _ _
  have q:=paid.1 x xD rfl
  have dU : U.card=(neighbors (F D) x).card:=by rw [←neighbors_image labs full L.2.1 miss,Finset.card_image_of_injective _ L.1]
  have ex : (touches U).card=DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.exposed P' x:=by
    let e : S ≃ Fin P'.size := finCongr (show 12=P'.size from rfl)
    unfold DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar.exposed
    apply Finset.card_bijective e e.bijective
    intro i
    unfold touches
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,U,members,Finset.mem_filter]
    exact (exposed_iff P' xD (e i)).symm
  refine ⟨dU.symm ▸ q.1,fun c=>ex.symm ▸ q.2 (dU.symm.trans c),?_⟩
  intro i im
  have names:=labelled xy L.1 L.2.1 labs
  have edge : related (F D) b (.inr false) (.inl i):=(Finset.mem_filter.mp im).2
  have count:=thirds P' names.1 names.2 edge
  have off : ({x,v i}:Finset (Fin n))∉cyclicEdges P'.vertices:=by
    intro m;obtain ⟨j,_,eq⟩:=Finset.mem_image.mp m
    have hit : x∈({P'.vertices j,P'.vertices (finRotate P'.size j)}:Finset (Fin n)):=eq.symm ▸ Finset.mem_insert_self _ _
    have sub : ({P'.vertices j,P'.vertices (finRotate P'.size j)}:Finset (Fin n))⊆shell Q (positiveOwners d) D.labels.1:=by
      have any (k) : P'.vertices k∈shell Q (positiveOwners d) D.labels.1 := by
        change P'.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
        rw [←P'.vertex_set]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      exact Finset.insert_subset_iff.mpr ⟨any j,Finset.singleton_subset_iff.mpr (any (finRotate P'.size j))⟩
    exact (Finset.mem_sdiff.mp xD).2 (sub hit)
  change (common (F D) b (.inr false) (.inl i)).card=if ({x,v i}:Finset (Fin n))∈cyclicEdges P'.vertices then 1 else 2 at count
  rw [ite_eq_right off] at count
  unfold common at count
  rw [split_card] at count
  have group : (Finset.univ.filter (fun j:S=>related (F D) b (.inr false) (.inl j) ∧ related (F D) b (.inl i) (.inl j)))=link K U i:=by
    ext j;simp [link,U,members,b,related,label,real]
  rw [group] at count
  simpa [related,b,label,not_self,miss] using count

theorem read_two (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=12)
    {v o : S→Fin n} (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v) {x y : Fin n} (xy : x≠y)
    (labs : Q\shell Q (positiveOwners d) D.labels.1={x,y}) {K : Chords}
    (real : ∀ i j,adjacent K i j ↔ v j∈neighbors (F D) (v i))
    (num : K.card+(members (F D) v x).card+(members (F D) v y).card≤15) :
    twoOK K (members (F D) v x) (members (F D) v y) := by
  let P':=patch P sz L inc
  let b:=label v x y
  have names:=labelled xy L.1 L.2.1 labs
  refine ⟨num,?_⟩
  intro i j e
  have edge : related (F D) b (.inl i) (.inl j):=(real i j).mp e
  have price:=thirds P' names.1 names.2 edge
  change (common (F D) b (.inl i) (.inl j)).card=if ({v i,v j}:Finset (Fin n))∈cyclicEdges v then 1 else 2 at price
  simp only [rim_image L.1 i j] at price
  unfold common at price
  rw [split_card] at price
  have root (z : Fin n) (s : S) : z∈neighbors (F D) (v s) ↔ s∈members (F D) v z:=by
    simp only [members,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨neighbor_symm,neighbor_symm⟩
  have group : (Finset.univ.filter (fun h:S=>related (F D) b (.inl i) (.inl h) ∧ related (F D) b (.inl j) (.inl h)))=cornerSet K i j:=by
    ext k;simp [cornerSet,real,related,b,label]
  rw [group] at price
  simpa only [related,b,label,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true,root,owns,quota] using price

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
