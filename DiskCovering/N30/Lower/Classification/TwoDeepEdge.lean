module

public import DiskCovering.N30.Lower.Classification.NineShellEars
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoDeepEdge
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ}

def used (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)} (P : Data D.center Q) :
    Finset D.Face := Finset.univ.image P.insideFace

theorem in_used (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (hQ : Q ⊆ interiorSites D.center) (P : Data D.center Q) (f : D.Face) (hf : f.val ⊆ Q)
    (i : Fin P.size) (ha : P.vertex i∈f.val) (hb : P.vertex (finRotate P.size i)∈f.val) :
    f∈used D P := by
  let h := D.normalizedCover
  rcases (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f) (positiveTriangle_valid h f) _ _).mpr
    ⟨P.consecutive_ne h i,by simpa only [positiveTriangle_vertices] using ha,
     by simpa only [positiveTriangle_vertices] using hb⟩ with he | he
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,
      (directed_edge_unique h f (P.insideFace i) _ he (P.inside_edge i)).symm⟩
  · have heq := directed_edge_unique h f (P.outsideFace i) _ he (P.outside_edge i)
    have ho : P.support i∈f.val := by rw [heq,P.outside_vertices]; simp
    exact False.elim ((mem_interiorSites.mp (hQ (hf ho))) (P.support_outer i))

theorem two_unused (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)} (P : Data D.center Q)
    (hk : P.size=9) (hF : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q).card=11) :
    ∃ f g : D.Face, f≠g ∧ f.val⊆Q ∧ g.val⊆Q ∧ f∉used D P ∧ g∉used D P := by
  let F := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center Q
  have he : F.image Subtype.val = DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center Q := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro ht
      obtain ⟨hface,hQ⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨⟨t,hface⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩,rfl⟩
  have hcard : F.card=11 := by
    rw [←Finset.card_image_of_injective F Subtype.val_injective,he,hF]
  have hused : (used D P).card≤9 := by
    have h := Finset.card_image_le (s:=(Finset.univ : Finset (Fin P.size))) (f:=P.insideFace)
    simpa only [Finset.card_univ,Fintype.card_fin,hk,used] using h
  have hsub : used D P ⊆ F := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.inside_subset i⟩
  have hdiff := Finset.card_sdiff_of_subset hsub
  obtain ⟨f,hf,g,hg,hne⟩ := Finset.one_lt_card.mp (show 1 < (F \ used D P).card by omega)
  have hf' := Finset.mem_sdiff.mp hf
  have hg' := Finset.mem_sdiff.mp hg
  exact ⟨f,g,hne,(Finset.mem_filter.mp hf'.1).2,(Finset.mem_filter.mp hg'.1).2,hf'.2,hg'.2⟩

theorem ring_edge (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (i : Fin P.size) :
    VoronoiAdjacent D.center (P.vertex i) (P.vertex (finRotate P.size i)) :=
  DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D (P.outsideFace i) (P.consecutive_ne D.normalizedCover i)
    (by rw [P.outside_vertices]; simp) (by rw [P.outside_vertices]; simp)

theorem symmetry {m : ℕ} {c : Fin m → Point} {i j : Fin m} (h : VoronoiAdjacent c i j) :
    VoronoiAdjacent c j i := ⟨h.1.symm,h.2.choose,h.2.choose_spec.2,h.2.choose_spec.1⟩

def NoDeepEdge (D : RadialStrictVoronoiCover n R) : Prop :=
  ∀ a∈deepSites D.center, ∀ b∈deepSites D.center, ¬VoronoiAdjacent D.center a b

theorem two_shell_labels (D : RadialStrictVoronoiCover n R) (hn : NoDeepEdge D)
    {Q : Finset (Fin D.m)} (hQ : Q⊆interiorSites D.center) (f : D.Face) (hf : f.val⊆Q) :
    ∃ a∈f.val, ∃ b∈f.val, a≠b ∧ a∈shellSites D.center ∧ b∈shellSites D.center := by
  obtain ⟨a,b,c,hab,hac,hbc,hf'⟩ := Finset.card_eq_three.mp (D.face_card f)
  have ha : a∈f.val := by rw [hf']; simp
  have hb : b∈f.val := by rw [hf']; simp
  have hc : c∈f.val := by rw [hf']; simp
  have atleast {x y : Fin D.m} (hx : x∈f.val) (hy : y∈f.val) (hne : x≠y) :
      x∈shellSites D.center ∨ y∈shellSites D.center := by
    by_contra! h
    exact hn x (Finset.mem_sdiff.mpr ⟨hQ (hf hx),h.1⟩) y
      (Finset.mem_sdiff.mpr ⟨hQ (hf hy),h.2⟩) (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hne hx hy)
  by_cases h : a∈shellSites D.center
  · rcases atleast hb hc hbc with h' | h'
    · exact ⟨a,ha,b,hb,hab,h,h'⟩
    · exact ⟨a,ha,c,hc,hac,h,h'⟩
  · exact ⟨b,hb,c,hc,hbc,(atleast ha hb hab).resolve_left h,(atleast ha hc hac).resolve_left h⟩

theorem short_order {k : ℕ} (hk : k=9) {α : Type*} (v : Fin k → α) (adj : α → α → Prop)
    (hshort : ∀ i t : Fin k, adj (v i) (v ((finRotate k)^[t.val] i)) →
      t.val=1 ∨ t.val=2 ∨ t.val=7 ∨ t.val=8)
    (i j : Fin k) (h : adj (v i) (v j)) :
    j=finRotate k i ∨ i=finRotate k j ∨ j=finRotate k (finRotate k i) ∨ i=finRotate k (finRotate k j) := by
  subst k
  have hrot : (finRotate 9)^[(j-i).val] i=j := by
    rw [←finCycle_eq_finRotate_iterate]
    change i+(j-i)=j
    abel
  obtain h1 | h2 | h7 | h8 := hshort i (j-i) (by simpa only [hrot] using h)
  all_goals simp only [finRotate_apply]
  · exact Or.inl ((show j=i+(j-i) by abel).trans (congrArg (i+·) (Fin.ext h1 : j-i=(1:Fin 9))))
  · right; right; left
    calc
      j=i+(j-i) := by abel
      _=i+1+1 := by rw [show j-i=(2:Fin 9) from Fin.ext h2,show (2:Fin 9)=1+1 by decide]; abel
  · right; right; right
    calc
      i=(j+1+1)+(-(j-i)-2) := by rw [show (2:Fin 9)=1+1 by decide]; abel
      _=j+1+1 := by rw [show j-i=(7:Fin 9) from Fin.ext h7,show -(7:Fin 9)-2=0 by decide,add_zero]
  · right; left
    calc
      i=(j+1)+(-(j-i)-1) := by abel
      _=j+1 := by rw [show j-i=(8:Fin 9) from Fin.ext h8,show -(8:Fin 9)-1=0 by decide,add_zero]

structure Cap {m : ℕ} {c : Fin m → Point} {Q : Finset (Fin m)} (P : Data c Q) (f : VoronoiFace c) where
  start : Fin P.size
  left_mem : P.vertex start∈f.val
  right_mem : P.vertex (finRotate P.size (finRotate P.size start))∈f.val
  triangle : VoronoiFace c
  labels : triangle.val={P.vertex start,P.vertex (finRotate P.size start),
    P.vertex (finRotate P.size (finRotate P.size start))}

theorem exists_cap (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius) (hn : NoDeepEdge D)
    {Q : Finset (Fin D.m)} (hQ : Q⊆interiorSites D.center) (P : Data D.center Q)
    (hk : P.size=9) (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j)
      (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1) (f : D.Face) (hf : f.val⊆Q)
    (newFace : f∉used D P) : Nonempty (Cap P f) := by
  obtain ⟨a,ha,b,hb,hab,has,hbs⟩ := two_shell_labels D hn hQ f hf
  have lift {s : Fin D.m} (hs : s∈Q∩shellSites D.center) : ∃ i, P.vertex i=s := by
    rw [←P.vertex_image] at hs
    obtain ⟨i,_,hh⟩ := Finset.mem_image.mp hs
    exact ⟨i,hh⟩
  obtain ⟨i,rfl⟩ := lift (Finset.mem_inter.mpr ⟨hf ha,has⟩)
  obtain ⟨j,rfl⟩ := lift (Finset.mem_inter.mpr ⟨hf hb,hbs⟩)
  have build (s : Fin P.size) (hl : P.vertex s∈f.val)
      (hr : P.vertex (finRotate P.size (finRotate P.size s))∈f.val)
      (hne : P.vertex s ≠ P.vertex (finRotate P.size (finRotate P.size s))) : Nonempty (Cap P f) := by
    obtain ⟨e,he⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
      D.prepared.private_points (ring_edge D P s) (ring_edge D P _) (symmetry (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hne hl hr))
    exact ⟨⟨s,hl,hr,e,he⟩⟩
  rcases short_order hk P.vertex (VoronoiAdjacent D.center) (DiskCovering.N30.Lower.Classification.NineRimChords.short_chords D hU P hk hw)
    i j (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hab ha hb) with hh | hh | hh | hh
  · subst j; exact False.elim (newFace (in_used D hQ P f hf i ha hb))
  · subst i; exact False.elim (newFace (in_used D hQ P f hf j hb ha))
  · subst j; exact build i ha hb hab
  · subst i; exact build j hb ha hab.symm

theorem cap_triangle_subset {m : ℕ} {c : Fin m → Point} {Q : Finset (Fin m)}
    {P : Data c Q} {f : VoronoiFace c} (K : Cap P f) : K.triangle.val⊆Q∩shellSites c := by
  rw [K.labels]
  exact Finset.insert_subset (P.vertex_mem _) (Finset.insert_subset (P.vertex_mem _)
    (Finset.singleton_subset_iff.mpr (P.vertex_mem _)))

theorem cap_ends_ne {m : ℕ} {c : Fin m → Point} {Q : Finset (Fin m)}
    {P : Data c Q} {f : VoronoiFace c} (K : Cap P f) :
    P.vertex K.start ≠ P.vertex (finRotate P.size (finRotate P.size K.start)) := by
  have h := K.triangle.card
  rw [K.labels] at h
  exact (Finset.card_triple_eq_three_iff.mp h).2.1

theorem ends_of_common_cap (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (hQ : Q⊆interiorSites D.center) (P : Data D.center Q) {f g : D.Face} (K : Cap P f) (H : Cap P g)
    (hcap : K.triangle=H.triangle) (hg : g.val⊆Q) (hnew : g∉used D P) :
    P.vertex K.start∈g.val ∧ P.vertex (finRotate P.size (finRotate P.size K.start))∈g.val := by
  let a := P.vertex K.start
  let b := P.vertex (finRotate P.size K.start)
  let c := P.vertex (finRotate P.size (finRotate P.size K.start))
  let x := P.vertex H.start
  let y := P.vertex (finRotate P.size (finRotate P.size H.start))
  have hx : x∈({a,b,c}:Finset _) := by
    change x∈{P.vertex K.start,P.vertex (finRotate P.size K.start),
      P.vertex (finRotate P.size (finRotate P.size K.start))}
    rw [←K.labels,hcap,H.labels]
    simp [x]
  have hy : y∈({a,b,c}:Finset _) := by
    change y∈{P.vertex K.start,P.vertex (finRotate P.size K.start),
      P.vertex (finRotate P.size (finRotate P.size K.start))}
    rw [←K.labels,hcap,H.labels]
    simp [y]
  have hgx : x∈g.val := H.left_mem
  have hgy : y∈g.val := H.right_mem
  have hne : x≠y := cap_ends_ne H
  have hbp : b∉g.val := by
    intro hbg
    have only_mid (s : Fin D.m) (hs : s∈({a,b,c}:Finset _)) (hsg : s∈g.val) : s=b := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hs
      rcases hs with hs | hs | hs
      · rw [hs] at hsg
        exact False.elim (hnew (in_used D hQ P g hg K.start hsg hbg))
      · exact hs
      · rw [hs] at hsg
        exact False.elim (hnew (in_used D hQ P g hg (finRotate P.size K.start) hbg hsg))
    exact hne ((only_mid x hx hgx).trans (only_mid y hy hgy).symm)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  change a∈g.val ∧ c∈g.val
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> grind

theorem exists_edge (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (A : CutData D.center) (hQ : A.block ⊆ interiorSites D.center) (P : Data D.center A.block)
    (hk : P.size=9) (hF : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center A.block).card=11)
    (hw : (∑ j,DiskCovering.Geometry.Basic.SignedAngle.turn (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P j) (DiskCovering.N30.Lower.Classification.PhysicalRim.carrier P (finRotate P.size j)))=1) :
    ∃ x∈deepSites D.center, ∃ y∈deepSites D.center, VoronoiAdjacent D.center x y := by
  classical
  by_contra! hn
  obtain ⟨f,g,hfg,hf,hg,hfn,hgn⟩ := two_unused D P hk hF
  obtain ⟨K⟩ := exists_cap D hU hn hQ P hk hw f hf hfn
  obtain ⟨H⟩ := exists_cap D hU hn hQ P hk hw g hg hgn
  have hcap := DiskCovering.N30.Lower.Classification.NineShellEars.eq_of_shell_faces D hU A P hk hw K.triangle H.triangle
    (cap_triangle_subset K) (cap_triangle_subset H)
  have hends := ends_of_common_cap D hQ P K H hcap hg hgn
  let a := P.vertex K.start
  let b := P.vertex (finRotate P.size K.start)
  let c := P.vertex (finRotate P.size (finRotate P.size K.start))
  let E := pairFaces D.center A.block a c
  have hfa : f∈E := mem_pairFaces.mpr ⟨hf,K.left_mem,K.right_mem⟩
  have hga : g∈E := mem_pairFaces.mpr ⟨hg,hends⟩
  have hsub : K.triangle.val⊆A.block := (cap_triangle_subset K).trans Finset.inter_subset_left
  have hta : a∈K.triangle.val := by rw [K.labels]; simp [a]
  have htb : b∈K.triangle.val := by rw [K.labels]; simp [b]
  have htc : c∈K.triangle.val := by rw [K.labels]; simp [c]
  have htm : K.triangle∈E := mem_pairFaces.mpr ⟨hsub,hta,htc⟩
  have hu := in_used D hQ P K.triangle hsub K.start hta htb
  have hlt : 2<E.card := Finset.two_lt_card.mpr
    ⟨f,hfa,g,hga,K.triangle,htm,hfg,fun he => hfn (by simpa only [he] using hu),fun he => hgn (by simpa only [he] using hu)⟩
  exact hlt.not_ge (pair_card_le_two D.normalizedCover A.block (cap_ends_ne K))

/-- The same two original deep labels are adjacent, and their common edge
belongs to two distinct original faces. -/
theorem physical {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    ∃ x y : Fin M.diagram.m, x≠y ∧ deepSites M.diagram.center={x,y} ∧
      VoronoiAdjacent M.diagram.center x y ∧ ∃ f g : M.diagram.Face, f≠g ∧
        x∈f.val ∧ y∈f.val ∧ x∈g.val ∧ y∈g.val := by
  classical
  let D := M.diagram
  let A := cutData M.root M.at_origin (deep_bypass D.normalizedCover)
  obtain ⟨P,hk,hd,hF,_,hw⟩ := (M.critical hN).rim
  obtain ⟨x,hx,y,hy,hadj⟩ := exists_edge D (D.rho_lt.trans radius_lt_upperRadius) A
    (originalBlock_subset M.root) P hk hF hw
  have hs : ({x,y}:Finset _)⊆deepSites D.center :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have he : deepSites D.center={x,y} := (Finset.eq_of_subset_of_card_le hs (by
    rw [hd,Finset.card_pair hadj.1])).symm
  have hin := mem_interiorSites.mp (Finset.mem_sdiff.mp hx).1
  obtain ⟨f,hfx,hfy⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face D.normalizedCover hin
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
  obtain ⟨g,hgf,hgx,hgy⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover hin
    f hfx hfy hadj.1
  exact ⟨x,y,hadj.1,he,hadj,f,g,hgf.symm,hfx,hfy,hgx,hgy⟩

/-- The two actual faces of the deep edge have different third labels on the
same original shell. Their original face witnesses remain available from f and g. -/
theorem common_shell_vertices {ρ : ℝ} (M : StrictModel ρ) (hN : M.diagram.m=M.diagram.B+11) :
    let D := M.diagram
    let S := originalBlock M.root ∩ shellSites D.center
    ∃ x y z w : Fin D.m, x≠y ∧ deepSites D.center={x,y} ∧ VoronoiAdjacent D.center x y ∧
      z≠w ∧ z∈S ∧ w∈S ∧ ∃ f g : D.Face, f≠g ∧ f.val={x,y,z} ∧ g.val={x,y,w} := by
  classical
  let D := M.diagram
  obtain ⟨x,y,hxy,hlabels,hadj,f,g,hfg,hxf,hyf,hxg,hyg⟩ := physical M hN
  obtain ⟨z,hz,hzx,hzy⟩ := face_exists_third_label f x y
  obtain ⟨w,hw,hwx,hwy⟩ := face_exists_third_label g x y
  have hf := face_vertices_of_three D.normalizedCover f hxy hzx.symm hzy.symm hxf hyf hz
  have hg := face_vertices_of_three D.normalizedCover g hxy hwx.symm hwy.symm hxg hyg hw
  have hzw : z≠w := by
    intro he
    apply hfg
    apply Subtype.ext
    rw [hf,hg,he]
  have hx : x∈deepSites D.center := by rw [hlabels]; simp
  have hdeep := Finset.mem_sdiff.mp hx
  have shell (v : Fin D.m) (hvx : v≠x) (hvy : v≠y) (hactive : VoronoiAdjacent D.center x v) :
      v∈originalBlock M.root ∩ shellSites D.center := by
    have hi := deep_neighbor_interior hdeep.1 hdeep.2 hactive
    rw [(M.critical hN).all_interior]
    refine Finset.mem_inter.mpr ⟨hi,?_⟩
    by_contra hnot
    have hm : v∈deepSites D.center := Finset.mem_sdiff.mpr ⟨hi,hnot⟩
    rw [hlabels,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim hvx hvy
  exact ⟨x,y,z,w,hxy,hlabels,hadj,hzw,shell _ hzx hzy (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f hzx.symm hxf hz),
    shell _ hwx hwy (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D g hwx.symm hxg hw),f,g,hfg,hf,hg⟩

end
end DiskCovering.N30.Lower.Classification.TwoDeepEdge
