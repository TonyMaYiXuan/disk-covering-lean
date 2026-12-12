module

public import DiskCovering.N30.Lower.Classification.ShortCapsChordCharge

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def FaceLink (f g : D.Face) : Prop :=
  ∃ e∈directedEdges (positiveTriangle f), e.swap∈directedEdges (positiveTriangle g)

theorem faceLink_symm {f g : D.Face} (h : FaceLink D f g) : FaceLink D g f := by
  obtain ⟨e,hef,heg⟩ := h
  exact ⟨e.swap,heg,by simpa only [Prod.swap_swap] using hef⟩

def IsOwnerFace (f : D.Face) := f.val⊆unitBoundaryCells D.center

theorem original_pair {f : D.Face} {x y : Fin D.m} (hxy : x≠y) (hx : x∈f.val) (hy : y∈f.val) :
    VoronoiAdjacent D.center x y := ⟨hxy,f.witness,f.witness_mem D.normalizedCover.no_three_collinear
      _ hx,f.witness_mem D.normalizedCover.no_three_collinear _ hy⟩

private theorem step_reversal {i j : Fin D.B} (h16 : D.B=16) {k : ℕ} (hk : k≤2)
    (hv : delta D i j=16-k) : path D j k=i := by
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,h16] at hv hi hj ⊢
  omega

theorem common_outer_impossible (i : Fin D.B) {f g : D.Face}
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (hc : D.boundary.owner i∈g.val) (hd : D.boundary.owner (D.boundary.next i)∈g.val) : f=g :=
  directed_edge_unique D.normalizedCover f g (outerPair D i)
    (boundary_face_directed D.boundary D.normalizedCover D.rho_half i f ha hb)
    (boundary_face_directed D.boundary D.normalizedCover D.rho_half i g hc hd)

/-- Cyclic boundary conclusion for original mixed faces. -/
def MixedSpan := ∀ (f : D.Face), ¬IsOwnerFace D f → ∀ i j : Fin D.B,
  D.boundary.owner i∈f.val → D.boundary.owner j∈f.val → D.boundary.owner i≠D.boundary.owner j →
    path D i 1=j ∨ path D j 1=i ∨ path D i 2=j ∨ path D j 2=i

theorem mixed_span_sixteen (h16 : D.B=16) (hU : D.rho<upperRadius) : MixedSpan D := by
  intro f _ i j ha hb hne
  have he := original_pair D hne ha hb
  have hpath := path_delta D i j
  rcases owner_steps_sixteen D h16 hU he with h|h|h|h
  · exact Or.inl (h ▸ hpath)
  · exact Or.inr (Or.inr (Or.inl (h ▸ hpath)))
  · exact Or.inr (Or.inr (Or.inr (step_reversal D h16 (k:=2) (by decide) h)))
  · exact Or.inr (Or.inl (step_reversal D h16 (k:=1) (by decide) h))

theorem mixed_span_seventeen (h17 : D.B=17) (hN : D.m≤30) (hU : D.rho<upperRadius) : MixedSpan D := by
  intro f hm i j ha hb hne
  obtain ⟨p,hp,hn⟩ := Finset.not_subset.mp hm
  exact mixed_steps_seventeen D h17 hN hU ha hb hne (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩) hp

theorem inner_chord {f g : D.Face} (hfg : f≠g) {i j : Fin D.B}
    (span : MixedSpan D) (hm : ¬IsOwnerFace D g) (hne : D.boundary.owner i≠D.boundary.owner j)
    (ha : D.boundary.owner i∈f.val) (hb : D.boundary.owner j∈f.val)
    (hc : D.boundary.owner i∈g.val) (hd : D.boundary.owner j∈g.val) :
    path D i 2=j ∨ path D j 2=i := by
  rcases span g hm i j hc hd hne with h|h|h|h
  · rw [show path D i 1=D.boundary.next i from path_step D i 0] at h
    exact (hfg (common_outer_impossible D i ha (h ▸ hb) hc (h ▸ hd))).elim
  · rw [show path D j 1=D.boundary.next j from path_step D j 0] at h
    exact (hfg (common_outer_impossible D j hb (h ▸ ha) hd (h ▸ hc))).elim
  · exact Or.inl h
  · exact Or.inr h

theorem ear_opposite_mixed {f g : D.Face} {u : Fin D.B} (hfg : f≠g) (hm : ¬IsOwnerFace D g)
    (hne : D.boundary.owner u≠D.boundary.owner (path D u 2))
    (huf : D.boundary.owner u∈f.val) (hvf : D.boundary.owner (path D u 2)∈f.val)
    (hug : D.boundary.owner u∈g.val) (hvg : D.boundary.owner (path D u 2)∈g.val) :
    f.val={D.boundary.owner u,D.boundary.owner (path D u 1),D.boundary.owner (path D u 2)} := by
  obtain ⟨t,ht⟩ := two_step_ear D (original_pair D hne huf hvf)
  have htO : IsOwnerFace D t := by
    rw [IsOwnerFace,ht]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
  have htt : t=f := by
    by_contra htF
    let r := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent (original_pair D hne huf hvf)
    let E := Finset.univ.filter (fun v : D.Face=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch v r)
    have hcard : E.card≤2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two D.normalizedCover r
    have mem (v : D.Face) (h₁ : D.boundary.owner u∈v.val) (h₂ : D.boundary.owner (path D u 2)∈v.val) :
        v∈E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_subset_iff.mpr
          ⟨h₁,Finset.singleton_subset_iff.mpr h₂⟩⟩
    have sub : ({t,f,g}:Finset D.Face)⊆E := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mem t (by rw [ht]; simp) (by rw [ht]; simp),mem f huf hvf,mem g hug hvg⟩
    have htG : t≠g := fun h=>hm (h ▸ htO)
    have H := Finset.card_le_card sub
    simp [htF,htG,hfg] at H
    omega
  exact htt ▸ ht

private theorem no_two_mixed {f g : D.Face} (span : MixedSpan D)
    (hf : ¬IsOwnerFace D f) (hg : ¬IsOwnerFace D g)
    {a b : Fin D.m} (hef : (a,b)∈directedEdges (positiveTriangle f))
    (heg : (b,a)∈directedEdges (positiveTriangle g)) : a∈D.interiorSites ∨ b∈D.interiorSites := by
  by_contra! hno
  obtain ⟨i,hi⟩ := (D.owner_iff a).mp (by simpa [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites] using hno.1)
  obtain ⟨j,hj⟩ := (D.owner_iff b).mp (by simpa [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites] using hno.2)
  obtain ⟨_,_,haf,hbf,hne,_⟩ := directed_edge_owners D.normalizedCover f hef
  obtain ⟨_,_,hbg,hag,_⟩ := directed_edge_owners D.normalizedCover g heg
  have hfg : f≠g := fun he=>DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f hef (he ▸ heg)
  simp only [←hi,←hj] at hne haf hbf hag hbg
  have one (u v : Fin D.B) (ev : path D u 2=v) (hne' : D.boundary.owner u≠D.boundary.owner v)
      (huf : D.boundary.owner u∈f.val) (hvf : D.boundary.owner v∈f.val)
      (hug : D.boundary.owner u∈g.val) (hvg : D.boundary.owner v∈g.val) : False := by
    subst v
    have h := ear_opposite_mixed D hfg hg hne' huf hvf hug hvg
    apply hf
    rw [IsOwnerFace,h]
    exact Finset.insert_subset_iff.mpr ⟨D.boundary.owner_boundary _,Finset.insert_subset_iff.mpr
      ⟨D.boundary.owner_boundary _,Finset.singleton_subset_iff.mpr (D.boundary.owner_boundary _)⟩⟩
  rcases inner_chord D hfg span hg hne haf hbf hag hbg with h|h
  · exact one _ _ h hne haf hbf hag hbg
  · exact one _ _ h hne.symm hbf haf hbg hag

/-- Across an edge shared by two mixed faces at least one common endpoint is a true
nonowner. Thus crossing the edge keeps the original nonowner component. -/
theorem shared_nonowner {f g : D.Face} (span : MixedSpan D)
    (hf : ¬IsOwnerFace D f) (hg : ¬IsOwnerFace D g) (he : FaceLink D f g) :
    ∃ z∈D.interiorSites, z∈f.val ∧ z∈g.val := by
  obtain ⟨⟨a,b⟩,ha,hb⟩ := he
  obtain ⟨_,_,haf,hbf,_⟩ := directed_edge_owners D.normalizedCover f ha
  obtain ⟨_,_,hbg,hag,_⟩ := directed_edge_owners D.normalizedCover g hb
  rcases no_two_mixed D span hf hg ha hb with h|h
  · exact ⟨a,h,haf,hag⟩
  · exact ⟨b,h,hbf,hbg⟩

/-- The other face across a pure ear's chord is its sole dual neighbor. -/
theorem owner_face_one_neighbor {f g t : D.Face} (span : MixedSpan D) (hg : ¬IsOwnerFace D g)
    (hO : IsOwnerFace D f) (hfg : FaceLink D f g) (hft : FaceLink D f t) : g=t := by
  obtain ⟨⟨a,b⟩,ha,hb⟩ := hfg
  obtain ⟨⟨m,n'⟩,hm,hn⟩ := hft
  obtain ⟨_,_,haf,hbf,hab,_⟩ := directed_edge_owners D.normalizedCover f ha
  obtain ⟨_,_,hbg,hag,_⟩ := directed_edge_owners D.normalizedCover g hb
  obtain ⟨_,_,hmf,hnf,hmn,_⟩ := directed_edge_owners D.normalizedCover f hm
  obtain ⟨_,_,hnt,hmt,_⟩ := directed_edge_owners D.normalizedCover t hn
  have hgf : f≠g := fun h=>DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f ha (h ▸ hb)
  have htf : f≠t := fun h=>DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f hm (h ▸ hn)
  obtain ⟨i,hi⟩ := (D.boundary.owner_range a).mp (hO haf)
  obtain ⟨j,hj⟩ := (D.boundary.owner_range b).mp (hO hbf)
  simp only [←hi,←hj] at hab haf hbf hag hbg
  have ends (u v : Fin D.B) (uv : path D u 2=v) (hne : D.boundary.owner u≠D.boundary.owner v)
      (huf : D.boundary.owner u∈f.val) (hvf : D.boundary.owner v∈f.val)
      (hug : D.boundary.owner u∈g.val) (hvg : D.boundary.owner v∈g.val) : g=t := by
    subst v
    let w := path D u 1
    have h := ear_opposite_mixed D hgf hg hne huf hvf hug hvg
    have hw : D.boundary.owner w∈f.val := by rw [h]; simp [w]
    have hfar : D.boundary.owner w∉t.val := by
      intro H
      have eu : D.boundary.next u=w := (path_step D u 0).symm
      have ew : D.boundary.next w=path D u 2 := (path_step D u 1).symm
      have hmu := common_outer_impossible D (g:=t) u huf (eu ▸ hw)
      have hmv := common_outer_impossible D (g:=t) w hw (ew ▸ hvf)
      rw [eu] at hmu
      rw [ew] at hmv
      have hnt : m∈f.val ∧ n'∈f.val := ⟨hmf,hnf⟩
      rw [h] at hnt
      simp only [Finset.mem_insert,Finset.mem_singleton] at hnt
      have hmu' : D.boundary.owner u∉t.val := fun htt => htf (hmu htt H)
      have hmv' : D.boundary.owner (path D u 2)∉t.val := fun htt => htf (hmv H htt)
      change D.boundary.owner (path D u 1)∈t.val at H
      grind
    have hu : D.boundary.owner u∈t.val ∧ D.boundary.owner (path D u 2)∈t.val := by
      rw [h] at hmf hnf
      simp only [Finset.mem_insert,Finset.mem_singleton] at hmf hnf
      change D.boundary.owner (path D u 1)∉t.val at hfar
      grind
    have H := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover t)
      (D.boundary.owner u) (D.boundary.owner (path D u 2))).mpr
      ⟨hne,positiveTriangle_vertices t ▸ hu.1,positiveTriangle_vertices t ▸ hu.2⟩
    have G := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g)
      (D.boundary.owner u) (D.boundary.owner (path D u 2))).mpr
      ⟨hne,positiveTriangle_vertices g ▸ hug,positiveTriangle_vertices g ▸ hvg⟩
    have F := (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f)
      (D.boundary.owner u) (D.boundary.owner (path D u 2))).mpr
      ⟨hne,positiveTriangle_vertices f ▸ huf,positiveTriangle_vertices f ▸ hvf⟩
    rcases F with F|F <;> rcases G with G|G <;> rcases H with H|H
    all_goals
      first
      | exact directed_edge_unique D.normalizedCover g t _ G H
      | exact (hgf (directed_edge_unique D.normalizedCover f g _ F G)).elim
      | exact (htf (directed_edge_unique D.normalizedCover f t _ F H)).elim
  rcases inner_chord D hgf span hg hab haf hbf hag hbg with h|h
  · exact ends _ _ h hab haf hbf hag hbg
  · exact ends _ _ h hab.symm hbf haf hbg hag

end
end DiskCovering.N30.Lower.Classification.ShortCaps
