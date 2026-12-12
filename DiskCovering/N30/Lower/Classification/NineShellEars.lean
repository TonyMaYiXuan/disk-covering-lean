module

public import DiskCovering.N30.Lower.Classification.NineShellCaps
public import DiskCovering.N30.Lower.Geometry.CentralPatchSupportUnique

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.NineShellEars
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def short (i : Fin 9) : Prop := i=1 ∨ i=2 ∨ i=7 ∨ i=8

/-- At an original vertex, two labelled triangles containing the same short chord
can have different third labels only if the shared edge is on the rim. The small
finite check fixes the common vertex at zero. Translation below is exact in Fin 9. -/
theorem shared_pair {k : ℕ} (hk : k=9) {α : Type*} (v : Fin k → α) (adj : α → α → Prop)
    (screen : ∀ i t : Fin k, adj (v i) (v ((finRotate k)^[t.val] i)) →
      t.val=1 ∨ t.val=2 ∨ t.val=7 ∨ t.val=8)
    (a b c d : Fin k) (hab : adj (v a) (v b))
    (hac : adj (v a) (v c)) (had : adj (v a) (v d))
    (hbc : adj (v b) (v c)) (hbd : adj (v b) (v d)) :
    b=finRotate k a ∨ a=finRotate k b ∨ c=d := by
  subst k
  have localStep (i j : Fin 9) (hij : adj (v i) (v j)) : short (j-i) := by
    have hrot : (finRotate 9)^[(j-i).val] i=j := by
      rw [←finCycle_eq_finRotate_iterate]
      change i+(j-i)=j
      abel
    obtain h | h | h | h := screen i (j-i) (by simpa only [hrot] using hij)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have canon : ∀ (s x y : Fin 9), short s → short x → short y → short (x-s) →
      short (y-s) → s=1 ∨ s=8 ∨ x=y := by
    unfold short
    decide +kernel
  have h := canon (b-a) (c-a) (d-a) (localStep _ _ hab) (localStep _ _ hac) (localStep _ _ had)
    (by rw [show (c-a)-(b-a)=c-b by abel]; exact localStep _ _ hbc)
    (by rw [show (d-a)-(b-a)=d-b by abel]; exact localStep _ _ hbd)
  rcases h with h | h | h
  · left
    rw [finRotate_apply]
    calc
      b=a+(b-a) := by abel
      _=a+1 := by rw [h]
  · right; left
    rw [finRotate_apply]
    calc
      a=(b+1)+(-(b-a)-1) := by abel
      _=b+1 := by rw [h,show -(8:Fin 9)-1=0 by decide,add_zero]
  · right; right
    calc
      c=(c-a)+a := by abel
      _=(d-a)+a := by rw [h]
      _=d := by abel

variable {n : ℕ} {R : ℝ}

theorem face_adjacent (D : RadialStrictVoronoiCover n R) (f : D.Face) {i j : Fin D.m}
    (hne : i≠j) (hi : i∈f.val) (hj : j∈f.val) : VoronoiAdjacent D.center i j :=
  ⟨hne,D.witness f,D.witness_nearest f hi,D.witness_nearest f hj⟩

theorem inside_of_shell (D : RadialStrictVoronoiCover n R) (A : CutData D.center)
    (P : Data D.center A.block) (i : Fin P.size) (f : D.Face) (hsub : f.val ⊆ A.blockShell)
    (ha : P.vertex i∈f.val) (hb : P.vertex (finRotate P.size i)∈f.val) : f=P.insideFace i := by
  let h := D.normalizedCover
  rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
    (positiveTriangle_valid h f) _ _).mpr
    ⟨P.consecutive_ne h i,by simpa only [positiveTriangle_vertices] using ha,
     by simpa only [positiveTriangle_vertices] using hb⟩ with he | he
  · exact directed_edge_unique h f (P.insideFace i) _ he (P.inside_edge i)
  · have heq := directed_edge_unique h f (P.outsideFace i) _ he (P.outside_edge i)
    have ho : P.support i∈f.val := by rw [heq,P.outside_vertices]; simp
    have hs : P.support i∈shellSites D.center := (Finset.mem_inter.mp (hsub ho)).2
    exact False.elim ((mem_interiorSites.mp (Finset.mem_filter.mp hs).1) (P.support_outer i))

theorem eq_of_shell_faces (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (A : CutData D.center) (P : Data D.center A.block) (hk : P.size=9)
    (hw : (∑ j, DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
      (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1)
    (f g : D.Face) (hf : f.val⊆A.blockShell) (hg : g.val⊆A.blockShell) : f=g := by
  classical
  have hc : A.blockShell.card=9 := P.size_eq_shell_card.symm.trans hk
  obtain ⟨s,hsf,hsg⟩ := Finset.not_disjoint_iff.mp (DiskCovering.N30.Lower.Classification.NineShellCaps.disjoint_faces D hU A hc f g hf hg)
  have hsN := DiskCovering.N30.Lower.Classification.NineShellCaps.shell_degree D hU A hc (hf hsf)
  have hsub : (f.val∪g.val).erase s ⊆ DiskCovering.N30.Lower.Classification.NineShellCaps.neighbors D A s := by
    intro j hj
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
    rcases Finset.mem_union.mp hmem with hj | hj
    · exact Finset.mem_filter.mpr ⟨hf hj,face_adjacent D f hne.symm hsf hj⟩
    · exact Finset.mem_filter.mpr ⟨hg hj,face_adjacent D g hne.symm hsg hj⟩
  have hdeg := (Finset.card_le_card hsub).trans hsN
  rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hsf)] at hdeg
  have hcount := Finset.card_union_add_card_inter f.val g.val
  simp only [D.face_card] at hcount
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp
    (show 1<(f.val∩g.val).card by omega)
  obtain ⟨haf,hag⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbf,hbg⟩ := Finset.mem_inter.mp hb
  obtain ⟨c,hcf,hca,hcb⟩ := face_exists_third_label f a b
  obtain ⟨d,hdg,hda,hdb⟩ := face_exists_third_label g a b
  have lift (j : Fin D.m) (hj : j∈A.blockShell) : ∃ i, P.vertex i=j := by
    change j∈A.block∩shellSites D.center at hj
    rw [←P.vertex_image] at hj
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
    exact ⟨i,hi⟩
  obtain ⟨ia,rfl⟩ := lift a (hf haf)
  obtain ⟨ib,rfl⟩ := lift b (hf hbf)
  obtain ⟨ic,rfl⟩ := lift c (hf hcf)
  obtain ⟨id',rfl⟩ := lift d (hg hdg)
  rcases shared_pair hk P.vertex (VoronoiAdjacent D.center) (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P hk hw)
    ia ib ic id' (face_adjacent D f hab haf hbf)
    (face_adjacent D f hca.symm haf hcf) (face_adjacent D g hda.symm hag hdg)
    (face_adjacent D f hcb.symm hbf hcf) (face_adjacent D g hdb.symm hbg hdg) with hs | hs | he
  · subst ib
    exact (inside_of_shell D A P ia f hf haf hbf).trans (inside_of_shell D A P ia g hg hag hbg).symm
  · subst ia
    exact (inside_of_shell D A P ib f hf hbf haf).trans (inside_of_shell D A P ib g hg hbg hag).symm
  · subst id'
    exact Subtype.ext ((face_vertices_of_three D.normalizedCover f hab hca.symm hcb.symm haf hbf hcf).trans
      (face_vertices_of_three D.normalizedCover g hab hda.symm hdb.symm hag hbg hdg).symm)

/-- The original face family at the actual nine-shell root contains at most one
all-shell triangle. The vertex set used in the filter is the original block shell. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    let Q := originalBlock M.root ∩ shellSites M.diagram.center
    ((Finset.univ : Finset M.diagram.Face).filter (fun f => f.val⊆Q)).card≤1 := by
  classical
  let D := M.diagram
  let A := cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  obtain ⟨P,h9,_,_,_,hw⟩ := (M.critical hN).rim
  apply Finset.card_le_one.mpr
  intro f hf g hg
  exact eq_of_shell_faces D (D.rho_lt.trans radius_lt_upperRadius) A P h9 hw f g
    (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2

end
end DiskCovering.N30.Lower.Classification.NineShellEars
