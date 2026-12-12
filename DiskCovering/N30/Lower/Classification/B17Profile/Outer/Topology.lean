module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
public import DiskCovering.N30.Lower.Classification.ShortCapsConnected

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (layer)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev Q := interiorSites D.center
abbrev O (i : Fin D.B) := D.boundary.owner i
abbrev N (i : Fin D.B) := D.boundary.next i

theorem out (i : Fin D.B) : O D i∉Q D := fun h=>mem_interiorSites.mp h (D.boundary.owner_boundary i)

theorem pure_iff (f : D.Face) : IsOwnerFace D f ↔ f∈layer D (Q D) 0 := by
  simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_eq_zero]
  constructor
  · intro pure; apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u h
    exact mem_interiorSites.mp (Finset.mem_inter.mp h).2 (pure (Finset.mem_inter.mp h).1)
  · intro no u hu
    by_contra hn
    have hm : u∈f.val∩Q D:=Finset.mem_inter.mpr ⟨hu,mem_interiorSites.mpr hn⟩
    simp [no] at hm

theorem mixed (f : D.Face) (hf : f∈layer D (Q D) 1) : ¬IsOwnerFace D f := by
  intro h
  have a:=(Finset.mem_filter.mp ((pure_iff D f).mp h)).2
  have b:=(Finset.mem_filter.mp hf).2
  omega

theorem owners (f : D.Face) (hf : f∈layer D (Q D) 1) :
    ∃ i j : Fin D.B,O D i≠O D j ∧ O D i∈f.val ∧ O D j∈f.val := by
  have count:=(Finset.mem_filter.mp hf).2
  have sum:=Finset.card_sdiff_add_card_inter f.val (Q D)
  have card:=f.card
  obtain ⟨a,b,ab,hpair⟩:=Finset.card_eq_two.mp (show (f.val\Q D).card=2 by omega)
  have ha : a∈f.val\Q D:=by rw [hpair]; simp
  have hb : b∈f.val\Q D:=by rw [hpair]; simp
  obtain ⟨i,ei⟩:= (D.boundary.owner_range a).mp (by simpa only [Q,mem_interiorSites,not_not] using (Finset.mem_sdiff.mp ha).2)
  obtain ⟨j,ej⟩:= (D.boundary.owner_range b).mp (by simpa only [Q,mem_interiorSites,not_not] using (Finset.mem_sdiff.mp hb).2)
  exact ⟨i,j,by rw [O,O,ei,ej]; exact ab,by rw [O,ei]; exact (Finset.mem_sdiff.mp ha).1,by rw [O,ej]; exact (Finset.mem_sdiff.mp hb).1⟩

theorem boundary_labels (i : Fin D.B) :
    O D i∈(face D i).val ∧ O D (N D i)∈(face D i).val ∧ O D i≠O D (N D i) := by
  obtain ⟨_,_,a,b,ne,_⟩:=directed_edge_owners D.normalizedCover (face D i) (directed D i)
  exact ⟨a,b,ne⟩

theorem link_pair {f g : D.Face} (ne : f≠g) {a b : Fin D.m} (ab : a≠b)
    (af : a∈f.val) (bf : b∈f.val) (ag : a∈g.val) (bg : b∈g.val) : FaceLink D f g := by
  have edge (k : D.Face) (ak : a∈k.val) (bk : b∈k.val) :=
    (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover k) a b).mpr
      ⟨ab,positiveTriangle_vertices k ▸ ak,positiveTriangle_vertices k ▸ bk⟩
  rcases edge f af bf with F|F <;> rcases edge g ag bg with G|G
  all_goals first | exact (ne (directed_edge_unique D.normalizedCover f g _ F G)).elim |
    exact ⟨_,F,G⟩

structure Ear (f : D.Face) (i : Fin D.B) : Prop where
  endpoints : O D i∈f.val ∧ O D (N D (N D i))∈f.val
  distinct : O D i≠O D (N D (N D i))
  same : face D (N D i)=face D i
  pure : IsOwnerFace D (face D i)
  linked : FaceLink D (face D i) f

theorem bundle (span : MixedSpan D) {f : D.Face} (hf : f∈layer D (Q D) 1) :
    ∃ i : Fin D.B,face D i=f ∨ Ear D f i := by
  obtain ⟨a,b,ne,ha,hb⟩:=owners D f hf
  have unit (u v : Fin D.B) (hu : O D u∈f.val) (hv : O D v∈f.val) (h : path D u 1=v) :
      ∃ i : Fin D.B,face D i=f ∨ Ear D f i := by
    have next : N D u=v:=(path_step D u 0).symm.trans h
    exact ⟨u,Or.inl (common_outer_impossible D u (boundary_labels D u).1 (boundary_labels D u).2.1 hu (by change O D (N D u)∈f.val; rwa [next]))⟩
  have two (u v : Fin D.B) (hneq : O D u≠O D v) (hu : O D u∈f.val) (hv : O D v∈f.val) (eq : path D u 2=v) :
      ∃ i : Fin D.B,face D i=f ∨ Ear D f i := by
    subst v
    obtain ⟨k,hk⟩:=two_step_ear D (original_pair D hneq hu hv)
    have step₁ : path D u 1=N D u:=path_step D u 0
    have step₂ : path D u 2=N D (N D u):=by rw [path_step D u 1,step₁]
    rw [step₁,step₂] at hk
    rw [step₂] at hv hneq
    have x : O D u∈k.val:=by rw [hk]; simp
    have y : O D (N D u)∈k.val:=by rw [hk]; simp
    have z : O D (N D (N D u))∈k.val:=by rw [hk]; simp
    have pure : IsOwnerFace D k:=by
      rw [IsOwnerFace,hk]
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨D.boundary.owner_boundary _,D.boundary.owner_boundary _,D.boundary.owner_boundary _⟩
    have left:=common_outer_impossible D u (boundary_labels D u).1 (boundary_labels D u).2.1 x y
    have right:=common_outer_impossible D (N D u) (boundary_labels D _).1 (boundary_labels D _).2.1 y z
    refine ⟨u,Or.inr ⟨⟨hu,hv⟩,hneq,right.trans left.symm,left.symm ▸ pure,?_⟩⟩
    rw [left]
    exact link_pair D (fun e=>mixed D f hf (e ▸ pure)) hneq x z hu hv
  rcases span f (mixed D f hf) a b ha hb ne with h|h|h|h
  · exact unit a b ha hb h
  · exact unit b a hb ha h
  · exact two a b ne ha hb h
  · exact two b a ne.symm hb ha h

end
end DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
