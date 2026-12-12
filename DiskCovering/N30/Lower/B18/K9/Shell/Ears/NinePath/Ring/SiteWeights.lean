module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.FaceSum

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable {C : Slots M P whole A} {hk : P.size=9} (K : CoreChart C hk)

def onSites (hm : M.diagram.m=30) (hb : M.diagram.B=18) : Fin 30 ≃ Fin M.diagram.m:=
  Equiv.ofBijective (fun j : Fin 30=>source K j.val) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨source_injective K hb,by simp [hm]⟩)

def weight (hm : M.diagram.m=30) (hb : M.diagram.B=18) (w : ℕ→ℝ) (j : Fin M.diagram.m):=
  w ((onSites K hm hb).symm j).val

theorem weight_at (hm : M.diagram.m=30) (hb : M.diagram.B=18) (w : ℕ→ℝ) (i : ℕ) (h : i<30) :
    weight K hm hb w (source K i)=w i:=
  congrArg (fun s : Fin 30=>w s.val) ((onSites K hm hb).symm_apply_apply ⟨i,h⟩)

theorem outer_source (i : Fin 18) : source K i.val=O M.diagram (outer C i):=ite_eq_left i.isLt

private theorem inQ (v : ℕ) (h : 18≤v) : source K v∈Q M.diagram:=by
  rw [source,ite_eq_right (not_lt.mpr h)]
  split
  · exact whole ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1
  · exact (Finset.mem_sdiff.mp (deep_in K _)).1

private theorem inner_image (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    inner.image (source K)=Q M.diagram:=by
  ext z
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact inQ K v (Finset.mem_filter.mp hv).2
  · intro h
    obtain ⟨v,rfl⟩:=(onSites K hm hb).surjective z
    change source K v.val∈Q M.diagram at h
    have hi : 18≤v.val:=by
      by_contra! l
      rw [source,ite_eq_left l] at h;exact out M.diagram _ h
    exact Finset.mem_image.mpr ⟨v.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt,hi⟩,rfl⟩

theorem sum_inner (hm : M.diagram.m=30) (hb : M.diagram.B=18) (w : ℕ→ℝ) :
    (∑i∈Q M.diagram,weight K hm hb w i)=∑v∈inner,w v:=by
  have lim {i : ℕ} (h : i∈inner):i<30:=Finset.mem_range.mp (Finset.mem_filter.mp h).1
  rw [←inner_image K hm hb,Finset.sum_image (fun x hx y hy eq=>source_eq_of_lt K hb (lim hx) (lim hy) eq)]
  exact Finset.sum_congr rfl (fun v hv=>weight_at K hm hb w v (lim hv))

theorem face_angles (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (w : ℕ→ℝ) (t : Mesh.Tri) (ht : t∈triangles K.g K.p) :
    let D:=M.diagram
    let W:=weight K hm hb w
    let f:=originalFace K hb two t
    DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.angles D A W (fun j=>W (O D j)) f=∑i∈t.names,w i*angleAt (source K i) f:=by
  let D:=M.diagram;let f:=originalFace K hb two t;let W:=weight K hm hb w
  let U:=(DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept D A).image (O D)
  let F:=fun z=>W z*angleAt z f
  have distinct : Disjoint (Q D) U:=by
    apply Finset.disjoint_left.mpr
    rintro z h m
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m
    exact out D _ h
  have actual:= (face_at K hb two t ht).2
  have names : f.val=t.names.image (source K):=by
    simpa only [Mesh.Tri.names,Finset.image_insert,Finset.image_singleton,labels,f] using actual
  have lim {z : ℕ} (hz : z∈t.names):z<30:=by
    obtain ⟨a,b,c,_⟩:=(Mesh.shape K.legal).1 t (List.mem_toFinset.mp ht)
    rcases (show z=t.a ∨ z=t.b ∨ z=t.c by simpa only [Mesh.Tri.names,Finset.mem_insert,Finset.mem_singleton] using hz) with rfl|rfl|rfl <;> assumption
  have inSet : f.val⊆Q D∪U:=by
    intro z member
    rw [names] at member
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp member
    by_cases bound : v<18
    · let j : Fin 18:=⟨v,bound⟩
      have no:=Mesh.no_tips K.legal t (List.mem_toFinset.mp ht)
      have liveJ : j∈live:=by
        simp only [live,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,not_or]
        constructor
        · intro e; have k : v = 1 := congrArg Fin.val e; exact no.1 (k ▸ hv)
        · intro e; have k : v = 17 := congrArg Fin.val e; exact no.2 (k ▸ hv)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨outer C j,(outer_live C hb j).mpr liveJ,(outer_source K j).symm⟩
    · exact Finset.mem_union_left _ (inQ K v (not_lt.mp bound))
  have raw : (∑j∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept D A,F (O D j))=∑z∈U,F z:=(Finset.sum_image
    (fun i _ j _ e=>D.boundary.owner_injective e)).symm
  change (∑z∈Q D,F z)+(∑j∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.kept D A,F (O D j))=_
  rw [raw,←Finset.sum_union distinct,←Finset.sum_subset inSet (fun z _ miss=>by simp [F,angleAt,miss]),names,
    Finset.sum_image (fun x hx y hy e=>source_eq_of_lt K hb (lim hx) (lim hy) e)]
  exact Finset.sum_congr rfl (fun v hv=>by dsimp only [F,W];rw [weight_at K hm hb w v (lim hv)])

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
