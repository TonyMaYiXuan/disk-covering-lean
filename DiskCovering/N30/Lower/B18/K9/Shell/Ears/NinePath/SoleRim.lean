module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ManyExit
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Unequal.Exit
public import DiskCovering.N30.Lower.Classification.B17Profile.Six.Canonical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Six.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.TwoFanTours DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem regular (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) : Nonempty (Regular M P hk):=by
  let D:=M.diagram
  have sum:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at sum
  rw [←whole] at sum
  have count : (originalBlock M.root).card=12:=by dsimp only [D] at sum; omega
  have sub : deepSites D.center⊆originalBlock M.root:=by rw [whole];exact Finset.sdiff_subset
  have cnt:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep sub (by omega) P
  have fc : (layer D (interiorSites D.center) 3).card=13:=by
    rw [core_card]
    change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (Q M.diagram)).card = 13
    rw [←whole]; omega
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  let third:=fun i=>Classification.B17Profile.Path.SeventeenProfile.third M P whole free i
  let H : Colored M P t:=
    ⟨fun i=>(third i).choose,fun i=>(third i).choose_spec.2,fun i=>center.symm ▸ (third i).choose_spec.1⟩
  exact canonical_of_colored M P hk H center (quota H center whole free fc hk (Unequal.six M P hm hb two whole hk t center))

theorem onto {k : ℕ} (h : k=9) (b : Fin k) : Function.Surjective (Classification.TwoFanTours.index h b):=by
  subst k
  intro i
  exact ⟨i-b,by simp [Classification.TwoFanTours.index]⟩

/-- Either endpoint of an SS edge may be the shared shell site. At least one
of the two neighboring rim edges has the same physical deep site. -/
theorem neighboring_pair (hk : P.size=9) (R : Regular M P hk) (i : Fin P.size) :
    ∃ j : Fin P.size, (finRotate P.size j=i ∨ j=finRotate P.size i) ∧
      ∃ x∈deepSites M.diagram.center,
      (P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),x} ∧
      (P.insideFace j).val={P.vertex j,P.vertex (finRotate P.size j),x}:=by
  obtain ⟨a,rfl⟩:=onto hk R.base i
  let f:=Classification.TwoFanTours.index hk R.base
  obtain ⟨t,labels,deep⟩:=R.central
  have depth (k : Fin 3) : R.site k∈deepSites M.diagram.center:=by
    rw [←deep,labels]
    fin_cases k <;> simp
  have inner (k : Fin 9) : (P.insideFace (f k)).val=
      {P.vertex (f k),P.vertex (finRotate P.size (f k)),R.site (run k)}:=by
    simpa only [f,Classification.TwoFanTours.vertex,Classification.TwoFanTours.index_next] using R.rim k
  have runChoice : ∀k : Fin 9,run ((finRotate 9).symm k)=run k ∨ run (finRotate 9 k)=run k:=by decide
  rcases runChoice a with prev|next
  · let b:=(finRotate 9).symm a
    have touch : finRotate P.size (f b)=f a:=by dsimp only [f]; rw [←Classification.TwoFanTours.index_next]; dsimp only [b]; rw [Equiv.apply_symm_apply]
    exact ⟨f b,Or.inl touch,R.site (run a),depth _,inner _,by simpa only [b,prev] using inner b⟩
  · let b:=finRotate 9 a
    exact ⟨f b,Or.inr (Classification.TwoFanTours.index_next hk R.base a),R.site (run a),depth _,inner _,
      by simpa only [b,next] using inner b⟩

/-- The shared owner and the two SS pairs are marked in the same original disk. -/
theorem sole_rim (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) :
    ∃ z : Fin M.diagram.B,Touch M.diagram A z ∧ ∃ i j : Fin P.size,
      spokes M P z={i} ∧ P.support i=O M.diagram z ∧
      (finRotate P.size j=i ∨ j=finRotate P.size i) ∧ ∃ x∈deepSites M.diagram.center,
      (P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),x} ∧
      (P.insideFace j).val={P.vertex j,P.vertex (finRotate P.size j),x}:=by
  obtain ⟨R⟩:=regular M P hm hb two whole hk t center
  obtain ⟨z,touch,one⟩:=Many.sole M P hm hb two whole hk t center A
  obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
  have hit : i∈spokes M P z:=by rw [eq];simp
  obtain ⟨j,side,x,dx,f,g⟩:=neighboring_pair M P hk R i
  exact ⟨z,touch,i,j,eq,(Finset.mem_filter.mp hit).2,side,x,dx,f,g⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
