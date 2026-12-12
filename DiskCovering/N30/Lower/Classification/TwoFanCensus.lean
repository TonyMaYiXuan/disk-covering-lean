module

public import DiskCovering.N30.Lower.Classification.TwoFanTours

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanCensus
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.TwoFanJunctions DiskCovering.N30.Lower.Classification.TwoFanTours
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {Q : Finset (Fin D.m)}
variable {S : Spine D Q} {P : Data D.center Q} {k : ℕ} (T : Tour S P k)

def site (i : Fin k) : Fin D.m := vertex P T.size_eq T.base (i.castLE T.length_le)

theorem site_injective : Function.Injective (site T) := by
  intro i j h
  have same := index_injective T.size_eq T.base (P.vertex.injective h)
  exact Fin.ext (congrArg (fun j : Fin 9 => j.val) same)

theorem site_shell (i : Fin k) : site T i ∈ Q∩shellSites D.center :=
  P.vertex_mem _

theorem owner_not_shell (i : Fin k) : T.owner i ∉ shellSites D.center := by
  rcases T.deep i with h | h
  · rw [h]; exact (deep_not_shell S).1
  · rw [h]; exact (deep_not_shell S).2

theorem site_ne_owner (i j : Fin k) : site T i≠T.owner j :=
  fun h => owner_not_shell T j (h ▸ (Finset.mem_inter.mp (site_shell T i)).2)

theorem site_in_face (i : Fin k) : site T i ∈ (T.face i).val ∧
    site T (finRotate k i) ∈ (T.face i).val ∧ T.owner i ∈ (T.face i).val := by
  rw [T.labels]
  simp [site]

theorem shell_label_iff (i : Fin k) {a : Fin D.m} (ha : a∈shellSites D.center) :
    a∈(T.face i).val ↔ a=site T i ∨ a=site T (finRotate k i) := by
  rw [T.labels i,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  have hn : a≠T.owner i := fun h => owner_not_shell T i (h ▸ ha)
  simp only [hn,or_false,site]

theorem deep_label_iff (i : Fin k) {a : Fin D.m} (ha : a∉shellSites D.center) :
    a∈(T.face i).val ↔ a=T.owner i := by
  have hn (j : Fin k) : a≠site T j :=
    fun h => ha (h.symm ▸ (Finset.mem_inter.mp (site_shell T j)).2)
  change a∈(T.face i).val ↔ _
  rw [T.labels]
  change (a∈({site T i,site T (finRotate k i),T.owner i}:Finset _)) ↔ _
  simp [hn]

theorem face_injective (hk : k=8 ∨ k=9) : Function.Injective T.face := by
  have noBack : ∀ i : Fin k, finRotate k (finRotate k i)≠i := by
    rcases hk with rfl | rfl <;> decide +kernel
  intro i j h
  have hmem := site_in_face T i
  rw [h] at hmem
  have hi := (shell_label_iff T j (Finset.mem_inter.mp (site_shell T i)).2).mp hmem.1
  have hn := (shell_label_iff T j (Finset.mem_inter.mp (site_shell T _)).2).mp hmem.2.1
  rcases hi with hi | hi
  · exact site_injective T hi
  · have he := site_injective T hi
    rcases hn with hn | hn
    · exact False.elim (noBack j (by simpa only [he] using site_injective T hn))
    · exact (finRotate k).injective (site_injective T hn)

theorem ear_shell (e : D.Face) (he : e∈T.ears) : e.val⊆Q∩shellSites D.center := by
  rw [T.ear_labels e he]
  exact Finset.insert_subset (P.vertex_mem _) (Finset.insert_subset (P.vertex_mem _)
    (Finset.singleton_subset_iff.mpr (P.vertex_mem _)))

/-- All eleven original faces are accounted for by the labelled tour, the two
deep-edge faces and the optional ear. -/
theorem complete (hk : k=8 ∨ k=9) (H : DeepClosed D Q)
    (hcard : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card=11) :
    faces D.center Q = insert S.leftFace
      (insert S.rightFace (T.ears ∪ Finset.univ.image T.face)) := by
  classical
  let E := Finset.univ.image T.face
  let F := faces D.center Q
  have count : F.card=11 := by
    have hmap : F.image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q := by
      ext t
      constructor
      · intro ht
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
      · intro ht
        obtain ⟨hface,hsub⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_image.mpr ⟨⟨t,hface⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩,rfl⟩
    rw [←Finset.card_image_of_injective F Subtype.val_injective,hmap,hcard]
  have hE : E.card=k := by
    rw [Finset.card_image_of_injective _ (face_injective T hk)]
    simp
  have dis : Disjoint T.ears E := by
    apply Finset.disjoint_left.mpr
    intro f he hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact owner_not_shell T i (Finset.mem_inter.mp (ear_shell T _ he (site_in_face T i).2.2)).2
  have notBoth (f : D.Face) (hx : S.x∈f.val) (hy : S.y∈f.val) : f∉T.ears∪E := by
    intro hf
    rcases Finset.mem_union.mp hf with he | he
    · exact (deep_not_shell S).1 (Finset.mem_inter.mp (ear_shell T _ he hx)).2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact S.xy (((deep_label_iff T i (deep_not_shell S).1).mp hx).trans
        ((deep_label_iff T i (deep_not_shell S).2).mp hy).symm)
  have hr := notBoth S.rightFace (by rw [S.right_labels]; simp) (by rw [S.right_labels]; simp)
  have hl := notBoth S.leftFace (by rw [S.left_labels]; simp) (by rw [S.left_labels]; simp)
  have hli : S.leftFace∉insert S.rightFace (T.ears∪E) := by simp [S.distinct_faces,hl]
  have hx : S.x∈deepSites D.center := by rw [S.deep]; simp
  have hy : S.y∈deepSites D.center := by rw [S.deep]; simp
  have hxQ : S.x∈Q := H.contains hx
  have hyQ : S.y∈Q := H.contains hy
  have spineFace (f : D.Face) (v : Fin D.m) (hv : v∈Q) (hf : f.val={S.x,S.y,v}) : f∈F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hf]
    exact Finset.insert_subset hxQ (Finset.insert_subset hyQ (Finset.singleton_subset_iff.mpr hv))
  have sub : insert S.leftFace (insert S.rightFace (T.ears∪E))⊆F := by
    apply Finset.insert_subset (spineFace _ _ (Finset.mem_inter.mp S.left_shell).1 S.left_labels)
    apply Finset.insert_subset (spineFace _ _ (Finset.mem_inter.mp S.right_shell).1 S.right_labels)
    intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hf with he | he
    · exact (ear_shell T _ he).trans Finset.inter_subset_left
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      exact T.central i
  have hsize : (insert S.leftFace (insert S.rightFace (T.ears∪E))).card=11 := by
    rw [Finset.card_insert_of_notMem hli,Finset.card_insert_of_notMem hr,
      Finset.card_union_of_disjoint dis,hE,T.ears_card]
  exact (Finset.eq_of_subset_of_card_le sub (by rw [count,hsize])).symm

theorem owner_adjacent (i : Fin k) : VoronoiAdjacent D.center (T.owner i) (site T i) ∧
    VoronoiAdjacent D.center (T.owner i) (site T (finRotate k i)) := by
  have h := site_in_face T i
  exact ⟨DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D _ (site_ne_owner T i i).symm h.2.2 h.1,
    DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D _ (site_ne_owner T _ i).symm h.2.2 h.2.1⟩

/-- A shell site meeting just one deep vertex survives the ear cut. Both
incident edges have that same deep owner. -/
theorem private_run (hk : k=8 ∨ k=9) (H : DeepClosed D Q)
    (hcard : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card=11)
    {x y a : Fin D.m} (hdeep : deepSites D.center={x,y})
    (hlabels : (x=S.x ∧ y=S.y) ∨ (x=S.y ∧ y=S.x))
    (ha : a∈Q∩shellSites D.center) (hx : VoronoiAdjacent D.center x a)
    (hy : ¬ VoronoiAdjacent D.center y a) :
    ∃ i : Fin k, site T i=a ∧ T.owner i=x ∧ T.owner ((finRotate k).symm i)=x := by
  classical
  have hd : x∈deepSites D.center := by rw [hdeep]; simp
  have hyD : y∈deepSites D.center := by rw [hdeep]; simp
  have hxi := Finset.mem_sdiff.mp hd
  have han := (Finset.mem_inter.mp ha).2
  have hya : y≠a := fun h => (Finset.mem_sdiff.mp hyD).2 (h.symm ▸ han)
  obtain ⟨f,hxf,haf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover
    (mem_interiorSites.mp hxi.1) (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hx)
  have hyf : y∉f.val := fun h => hy (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hya h haf)
  have hf : f∈faces D.center Q := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro t ht
    by_cases he : x=t
    · exact he ▸ H.contains hd
    · exact H.neighbors x hd t (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f he hxf ht)
  rw [complete T hk H hcard] at hf
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hf
  have yh (g : D.Face) (v : Fin D.m) (hg : g.val={S.x,S.y,v}) : y∈g.val := by
    rw [hg]
    rcases hlabels with h | h <;> simp [h.2]
  obtain hf | hf | hf | ⟨j,hj⟩ := hf
  · exact False.elim (hyf (hf.symm ▸ yh _ _ S.left_labels))
  · exact False.elim (hyf (hf.symm ▸ yh _ _ S.right_labels))
  · exact False.elim (hxi.2 (Finset.mem_inter.mp (ear_shell T f hf hxf)).2)
  · rw [←hj] at haf
    obtain ⟨i,hi⟩ : ∃ i, site T i=a := by
      rcases (shell_label_iff T j han).mp haf with h | h
      · exact ⟨j,h.symm⟩
      · exact ⟨_,h.symm⟩
    have forced (m : Fin k) (h : VoronoiAdjacent D.center (T.owner m) a) : T.owner m=x := by
      have hne : T.owner m≠y := fun e => hy (e ▸ h)
      rcases hlabels with hxy | hxy <;> rcases T.deep m with h | h <;> grind
    refine ⟨i,hi,forced i (hi ▸ (owner_adjacent T i).1),forced _ ?_⟩
    simpa only [Equiv.apply_symm_apply,hi] using (owner_adjacent T ((finRotate k).symm i)).2

end
end DiskCovering.N30.Lower.Classification.TwoFanCensus
