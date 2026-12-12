module

public import DiskCovering.N30.Lower.Classification.TwoFanJunctions

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanEars
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.TwoFanJunctions
open scoped BigOperators Classical
noncomputable section

abbrev Near {k : ℕ} (i j : Fin k) : Prop :=
  j=finRotate k i ∨ i=finRotate k j ∨
  j=finRotate k (finRotate k i) ∨ i=finRotate k (finRotate k j)

-- On the anchored nine-cycle the possible differences are ±1 and ±2.
private theorem ordered_triple {k : ℕ} (hk : k=9) (a b c : Fin k)
    (hab : Near a b) (hac : Near a c) (hbc : Near b c) :
    ∃ i, ({a,b,c} : Finset _)={i,finRotate k i,finRotate k (finRotate k i)} := by
  subst k
  simp only [Near,finRotate_apply] at hab hac hbc ⊢
  have canon : ∀ u v : Fin 9,
      (u=1 ∨ 0=u+1 ∨ u=1+1 ∨ 0=u+1+1) →
      (v=1 ∨ 0=v+1 ∨ v=1+1 ∨ 0=v+1+1) →
      (v=u+1 ∨ u=v+1 ∨ v=u+1+1 ∨ u=v+1+1) →
      ∃ j, ({0,u,v} : Finset _)={j,j+1,j+1+1} := by decide +kernel
  have hu : b-a=1 ∨ 0=(b-a)+1 ∨ b-a=1+1 ∨ 0=(b-a)+1+1 := by
    rcases hab with h|h|h|h
    · left; rw [h]; abel
    · right; left; rw [h]; abel
    · right; right; left; rw [h]; abel
    · right; right; right; rw [h]; abel
  have hv : c-a=1 ∨ 0=(c-a)+1 ∨ c-a=1+1 ∨ 0=(c-a)+1+1 := by
    rcases hac with h|h|h|h
    · left; rw [h]; abel
    · right; left; rw [h]; abel
    · right; right; left; rw [h]; abel
    · right; right; right; rw [h]; abel
  have huv : c-a=(b-a)+1 ∨ b-a=(c-a)+1 ∨ c-a=(b-a)+1+1 ∨ b-a=(c-a)+1+1 := by
    rcases hbc with h|h|h|h
    · left; rw [h]; abel
    · right; left; rw [h]; abel
    · right; right; left; rw [h]; abel
    · right; right; right; rw [h]; abel
  obtain ⟨j,hj⟩ := canon (b-a) (c-a) hu hv huv
  refine ⟨a+j,?_⟩
  have hm := congrArg (Finset.image (fun t : Fin 9 => a+t)) hj
  simpa only [Finset.image_insert,Finset.image_singleton,add_zero,
    show a+(b-a)=b by abel,show a+(c-a)=c by abel,add_assoc] using hm

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}

theorem locate (P : Data D.center Q) (hk : P.size=9)
    (hs : ∀ i j : Fin P.size, VoronoiAdjacent D.center (P.vertex i) (P.vertex j) → Near i j)
    (f : D.Face) (hf : f.val ⊆ Q ∩ shellSites D.center) :
    ∃ i, f.val={P.vertex i,P.vertex (finRotate P.size i),
      P.vertex (finRotate P.size (finRotate P.size i))} := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp (D.face_card f)
  have ha : a∈f.val := by rw [he]; simp
  have hb : b∈f.val := by rw [he]; simp
  have hc : c∈f.val := by rw [he]; simp
  have lift (t : Fin D.m) (ht : t∈f.val) : ∃ i, P.vertex i=t := by
    have h := hf ht
    rw [←P.vertex_image] at h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨i,e⟩
  obtain ⟨i,rfl⟩ := lift a ha
  obtain ⟨j,rfl⟩ := lift b hb
  obtain ⟨k,rfl⟩ := lift c hc
  obtain ⟨s,h⟩ := ordered_triple hk i j k
    (hs _ _ (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hab ha hb))
    (hs _ _ (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hac ha hc))
    (hs _ _ (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hbc hb hc))
  refine ⟨s,he.trans ?_⟩
  simpa only [Finset.image_insert,Finset.image_singleton] using
    congrArg (Finset.image (fun t => P.vertex t)) h

/-- Original three-label incidence, with its third label on the actual deep edge. -/
def DeepFace (S : Spine D Q) (f : D.Face) (a b : Fin D.m) : Prop :=
  ∃ d, (d=S.x ∨ d=S.y) ∧ f.val={a,b,d}

theorem deep_face_of_mixed (S : Spine D Q) (hQ : Q ⊆ interiorSites D.center)
    (f : D.Face) (hsub : f.val⊆Q) (hn : ¬f.val⊆Q∩shellSites D.center)
    {a b : Fin D.m} (hab : a≠b) (ha : a∈f.val) (hb : b∈f.val)
    (has : a∈shellSites D.center) (hbs : b∈shellSites D.center) : DeepFace S f a b := by
  obtain ⟨d,hd,hda,hdb⟩ := face_exists_third_label f a b
  have he := face_vertices_of_three D.normalizedCover f hab hda.symm hdb.symm ha hb hd
  have hns : d∉shellSites D.center := by
    intro hs
    apply hn
    rw [he]
    exact Finset.insert_subset (Finset.mem_inter.mpr ⟨hsub ha,has⟩)
      (Finset.insert_subset (Finset.mem_inter.mpr ⟨hsub hb,hbs⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hsub hd,hs⟩)))
  have hm : d∈deepSites D.center := Finset.mem_sdiff.mpr ⟨hQ (hsub hd),hns⟩
  rw [S.deep,Finset.mem_insert,Finset.mem_singleton] at hm
  exact ⟨d,hm,he⟩

private theorem inside_deep (S : Spine D Q) (hQ : Q ⊆ interiorSites D.center)
    (P : Data D.center Q) (i : Fin P.size)
    (hn : ¬ (P.insideFace i).val⊆Q∩shellSites D.center) :
    DeepFace S (P.insideFace i) (P.vertex i) (P.vertex (finRotate P.size i)) := by
  obtain ⟨_,_,ha,hb,hab,_⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge i)
  exact deep_face_of_mixed S hQ _ (P.inside_subset i) hn hab ha hb
    (Finset.mem_inter.mp (P.vertex_mem _)).2 (Finset.mem_inter.mp (P.vertex_mem _)).2

/-- After removing the middle site of the unique ear, the new rim chord
has a second, actual central triangle. Its third site is one of the two deep sites. -/
theorem inner_chord (S : Spine D Q) (hQ : Q ⊆ interiorSites D.center)
    (P : Data D.center Q) (hk : P.size=9) (s : Fin P.size) (e : D.Face)
    (he : e.val={P.vertex s,P.vertex (finRotate P.size s),P.vertex (finRotate P.size (finRotate P.size s))})
    (uniqueEar : ∀ f : D.Face, f.val⊆Q∩shellSites D.center → f=e) :
    ∃ f : D.Face, f≠e ∧ f.val⊆Q ∧ DeepFace S f (P.vertex s)
      (P.vertex (finRotate P.size (finRotate P.size s))) := by
  classical
  let j := finRotate P.size (finRotate P.size s)
  have indexFacts {k : ℕ} (h9 : k=9) : ∀ a : Fin k,
      a≠finRotate k (finRotate k a) ∧
      finRotate k (finRotate k a)≠finRotate k a ∧ a≠finRotate k (finRotate k (finRotate k a)) := by
    subst k
    simp only [finRotate_apply]
    decide +kernel
  have hindex := indexFacts hk s
  have hne : P.vertex s ≠ P.vertex j := fun h => hindex.1 (P.vertex.injective h)
  let F := pairFaces D.center Q (P.vertex s) (P.vertex j)
  have hsub : e.val⊆Q := by
    rw [he]
    exact Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem _)).1
      (Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem _)).1
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (P.vertex_mem _)).1))
  have hem : e∈F := mem_pairFaces.mpr ⟨hsub,by rw [he]; simp,by rw [he]; simp [j]⟩
  have hnr : ¬ ((P.vertex s,P.vertex j)∈rim D.center Q ∨ (P.vertex j,P.vertex s)∈rim D.center Q) := by
    intro hh
    obtain ⟨i,hi|hi⟩ := (P.rim_pair_iff_cycle _ _).mp hh
    · have ei := P.vertex.injective hi.1
      exact hindex.2.1 (by simpa only [← ei] using P.vertex.injective hi.2)
    · have ei := P.vertex.injective hi.1
      exact hindex.2.2 (by simpa only [← ei] using P.vertex.injective hi.2)
  have hcard : F.card=2 := (pair_card D.normalizedCover hne ⟨e,hem⟩).trans (ite_eq_right hnr)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<F.card by omega)
  have other (f : D.Face) (hf : f∈F) (hne' : f≠e) : f≠e ∧ f.val⊆Q ∧
      DeepFace S f (P.vertex s) (P.vertex j) := by
    obtain ⟨hs,hsa,hsb⟩ := mem_pairFaces.mp hf
    exact ⟨hne',hs,deep_face_of_mixed S hQ f hs (fun hh => hne' (uniqueEar f hh))
      hne hsa hsb (Finset.mem_inter.mp (P.vertex_mem _)).2 (Finset.mem_inter.mp (P.vertex_mem _)).2⟩
  by_cases h : a=e
  · exact ⟨b,other b hb (fun hh => hab (h.trans hh.symm))⟩
  · exact ⟨a,other a ha h⟩

/-- Every uncut rim edge has an original deep triangle. In the one-ear case
the two removed edges share the very same ear, and the shortcut has its own
original deep triangle. -/
inductive Cut (S : Spine D Q) (P : Data D.center Q) : Prop
  | zero (noEar : ∀ f : D.Face, ¬ f.val⊆Q∩shellSites D.center)
      (edge : ∀ i, DeepFace S (P.insideFace i) (P.vertex i) (P.vertex (finRotate P.size i)))
  | one (s : Fin P.size) (e f : D.Face)
      (labels : e.val={P.vertex s,P.vertex (finRotate P.size s),
        P.vertex (finRotate P.size (finRotate P.size s))})
      (earLeft : P.insideFace s=e) (earRight : P.insideFace (finRotate P.size s)=e)
      (uniqueEar : ∀ g : D.Face, g.val⊆Q∩shellSites D.center → g=e)
      (other : f≠e) (central : f.val⊆Q)
      (chord : DeepFace S f (P.vertex s) (P.vertex (finRotate P.size (finRotate P.size s))))
      (edge : ∀ i, i≠s → i≠finRotate P.size s →
        DeepFace S (P.insideFace i) (P.vertex i) (P.vertex (finRotate P.size i)))

theorem classify (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (A : CutData D.center) (S : Spine D A.block) (hQ : A.block ⊆ interiorSites D.center)
    (P : Data D.center A.block) (hk : P.size=9)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
      (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1) : Cut S P := by
  classical
  by_cases hex : ∃ e : D.Face, e.val⊆A.block∩shellSites D.center
  · obtain ⟨e,he⟩ := hex
    have uniqueEar (f : D.Face) (hf : f.val⊆A.block∩shellSites D.center) : f=e :=
      DiskCovering.N30.Lower.Classification.NineShellEars.eq_of_shell_faces D hU A P hk hw f e hf he
    obtain ⟨s,hs⟩ := locate P hk (DiskCovering.N30.Lower.Classification.TwoDeepEdge.short_order hk P.vertex (VoronoiAdjacent D.center)
      (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P hk hw)) e he
    obtain ⟨f,hfe,hfs,hfd⟩ := inner_chord S hQ P hk s e hs uniqueEar
    refine Cut.one s e f hs
      (DiskCovering.N30.Lower.Classification.NineShellEars.inside_of_shell D A P s e he (by rw [hs]; simp) (by rw [hs]; simp)).symm
      (DiskCovering.N30.Lower.Classification.NineShellEars.inside_of_shell D A P (finRotate P.size s) e he (by rw [hs]; simp) (by rw [hs]; simp)).symm
      uniqueEar hfe hfs hfd ?_
    intro i hi hin
    apply inside_deep S hQ P i
    intro hsub
    have heq := uniqueEar _ hsub
    obtain ⟨_,_,ha,hb,_⟩ := directed_edge_owners D.normalizedCover _ (P.inside_edge i)
    rw [heq,hs] at ha hb
    have mem (t : Fin P.size) (ht : P.vertex t∈({P.vertex s,P.vertex (finRotate P.size s),
        P.vertex (finRotate P.size (finRotate P.size s))}:Finset _)) :
        t∈({s,finRotate P.size s,finRotate P.size (finRotate P.size s)}:Finset _) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht ⊢
      rcases ht with h | h | h
      · exact Or.inl (P.vertex.injective h)
      · exact Or.inr (Or.inl (P.vertex.injective h))
      · exact Or.inr (Or.inr (P.vertex.injective h))
    have onlyEdges {k : ℕ} (h9 : k=9) : ∀ (a t : Fin k),
        t∈({a,finRotate k a,finRotate k (finRotate k a)}:Finset _) →
        finRotate k t∈({a,finRotate k a,finRotate k (finRotate k a)}:Finset _) →
        t=a ∨ t=finRotate k a := by
      subst k
      simp only [finRotate_apply]
      decide +kernel
    exact (onlyEdges hk s i (mem i ha) (mem _ hb)).elim hi hin
  · have hnone (f : D.Face) : ¬f.val⊆A.block∩shellSites D.center := fun hf => hex ⟨f,hf⟩
    exact Cut.zero hnone (fun i => inside_deep S hQ P i (hnone _))

theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    ∃ (S : Spine M.diagram (originalBlock M.root)) (P : Data M.diagram.center (originalBlock M.root)),
      P.size=9 ∧ (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
        (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1 ∧ Cut S P := by
  obtain ⟨S⟩ := DiskCovering.N30.Lower.Classification.TwoFanJunctions.physical M hN
  obtain ⟨P,hk,_,_,_,hw⟩ := (M.critical hN).rim
  let A := cutData M.root M.at_origin (deep_bypass M.diagram.normalizedCover)
  exact ⟨S,P,hk,hw,classify M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) A S
    (originalBlock_subset M.root) P hk hw⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanEars
