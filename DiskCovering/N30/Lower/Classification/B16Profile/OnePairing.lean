module

public import DiskCovering.N30.Lower.Classification.B16Profile.RimCycle

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

/-- Both original sides of the ear are retained. The eight ordinary rim edges
have the original DSS/SSO pair. The start just before the tip has the extra DSS
across the ear base. The two original collar faces at the tip stay distinct. -/
structure OnePairing where
  tip : Fin P.size
  base : Index M P
  tip_set : tips M P={tip}
  before : finRotate P.size base.val=tip
  base_next : finish M P base.val=finRotate P.size tip
  ear : shellTriangles M.diagram={P.insideFace base.val}
  ear_labels : (P.insideFace base.val).val={P.vertex base.val,P.vertex tip,P.vertex (finRotate P.size tip)}
  ordinary : ∀ i : Index M P,i≠base → W.inner i=P.insideFace i.val
  paired_count : ((Finset.univ : Finset (Index M P)).erase base).card=8
  outer_remainder : (Finset.univ : Finset (Fin P.size)) \ (((Finset.univ : Finset (Index M P)).erase base).image Subtype.val) =
    {base.val,tip}

theorem one_pairing (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (one : (shellTriangles M.diagram).card=1) :
    Nonempty (OnePairing M P W) := by
  obtain ⟨t,ht⟩:=Finset.card_eq_one.mp ((count M P hn hb whole hk).1.trans one)
  let b:=(finRotate P.size).symm t
  have step : finRotate P.size b=t:=(finRotate P.size).apply_symm_apply t
  have bt : b≠t:=by
    intro eq
    have e : P.vertex b=P.vertex (finRotate P.size b):=congrArg P.vertex (eq.trans step.symm)
    exact P.consecutive_ne M.diagram.normalizedCover b e
  let i : Index M P:=⟨b,by rw [ht]; simpa using bt⟩
  have hit : t∈tips M P:=by rw [ht]; simp
  have lab:=labels M P whole (Or.inl hk) hit (P.insideFace b) (whole ▸ P.inside_subset b) (step ▸ (rim_inside M P b).2)
  have faceEq : P.insideFace t=P.insideFace b:=unique_inside M P hit (whole ▸ P.inside_subset t)
    (whole ▸ P.inside_subset b) (rim_inside M P t).1 (step ▸ (rim_inside M P b).2)
  refine ⟨⟨t,i,ht,step,?_,?_,?_,?_,?_,?_⟩⟩
  · change (if finRotate P.size b∈tips M P then finRotate P.size (finRotate P.size b) else finRotate P.size b)=_
    rw [step,ite_eq_left hit]
  · have member:=faceEq ▸ tip_face M P whole hk hit
    obtain ⟨f,eq⟩:=Finset.card_eq_one.mp one
    have same:=Finset.mem_singleton.mp (eq ▸ member)
    rw [eq,same]
  · simpa only [i,b,tripleVertices,Finset.image_insert,Finset.image_singleton] using lab.symm
  · rintro ⟨k, _⟩ ne
    apply W.regular
    intro h
    dsimp only at h
    rw [ht, Finset.mem_singleton] at h
    exact ne (Subtype.ext ((finRotate P.size).injective (h.trans step.symm)))
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    change Fintype.card {j : Fin P.size // ¬j∈tips M P}-1=8
    rw [Fintype.card_subtype_compl (fun j=>j∈tips M P),Fintype.card_fin,Fintype.card_coe,ht,Finset.card_singleton,hk]
  · ext j
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_erase,
      and_true,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro missing
      by_cases jb : j=b
      · exact Or.inl jb
      by_cases jt : j=t
      · exact Or.inr jt
      exact (missing ⟨⟨j,by rwa [ht,Finset.mem_singleton]⟩,fun e=>jb (congrArg Subtype.val e),rfl⟩).elim
    · rintro (rfl|rfl) ⟨v,vne,e⟩
      · exact vne (Subtype.ext e)
      · exact v.property (e.symm ▸ hit)

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
