module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SoleRim

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Six.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.TwoFanTours DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- On each of the six shell vertices in the interiors of the three deep
fans the only incident core faces are the two original adjacent DSS faces. -/
theorem private_core (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (R : Regular M P hk)
    (k : Fin 9) (away : ∀u : Fin 3,k≠boundaryIndex u)
    (f : M.diagram.Face) (core : f∈layer M.diagram (Q M.diagram) 3)
    (shell : Classification.TwoFanTours.vertex P hk R.base k∈f.val) :
    f=P.insideFace (Classification.TwoFanTours.index hk R.base k) ∨
      f=P.insideFace (Classification.TwoFanTours.index hk R.base ((finRotate 9).symm k)):=by
  let D:=M.diagram
  let I:=Classification.TwoFanTours.index hk R.base
  let V:=Classification.TwoFanTours.vertex P hk R.base
  let S:=V k
  let K:=Classification.EighteenEar.residual M P
  have inject : Function.Injective V:=P.vertex.injective.comp (Classification.TwoFanTours.index_injective hk R.base)
  have off (a : Fin 9) : V a∉deepSites D.center:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2
  obtain ⟨t,labels,ctr⟩:=R.central
  have sd (u : Fin 3) : R.site u∈deepSites D.center:=by rw [←ctr,labels];fin_cases u <;> simp
  let J:=fun u=>(R.junction u).choose
  have jl (u : Fin 3) : (J u).val={R.site u,R.site (finRotate 3 u),V (boundaryIndex u)}:=(R.junction u).choose_spec
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  have member (g : D.Face) {x y : Fin D.m} (ne : x≠y) (dx : x∈deepSites D.center) (dy : y∈deepSites D.center)
      (xg : x∈g.val) (yg : y∈g.val) : g∈K:=by
    refine Finset.mem_sdiff.mpr ⟨at_deep D dx xg,?_⟩
    intro hit
    obtain ⟨i,_,e⟩:=Finset.mem_image.mp hit
    obtain ⟨d,_,row⟩:=Classification.B17Profile.Path.SeventeenProfile.third M P whole free i
    rw [←e,row] at xg yg
    have notRim {v : Fin D.m} (dv : v∈deepSites D.center) (i : Fin P.size) : v≠P.vertex i:=
      fun h=>(Finset.mem_sdiff.mp dv).2 (h ▸ (Finset.mem_inter.mp (P.vertex_mem i)).2)
    simp only [Finset.mem_insert,Finset.mem_singleton] at xg yg
    exact ne (((xg.resolve_left (notRim dx i)).resolve_left (notRim dx _)).trans
      ((yg.resolve_left (notRim dy i)).resolve_left (notRim dy _)).symm)
  have jm (u : Fin 3) : J u∈K:=member (J u) (R.injective.ne (by fin_cases u <;> decide)) (sd u) (sd (finRotate 3 u))
    (by rw [jl];simp) (by rw [jl];simp)
  have tm : t∈K:=member t (R.injective.ne (by decide : (0:Fin 3)≠1)) (sd 0) (sd 1)
    (by rw [labels];simp) (by rw [labels];simp)
  have identify (u : Fin 3) (a : Fin 9) (owned : V a∈(J u).val) : a=boundaryIndex u:=by
    rw [jl,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at owned
    exact inject ((owned.resolve_left (fun e=>off a (e ▸ sd u))).resolve_left (fun e=>off a (e ▸ sd _)))
  have ji : Function.Injective J:=by
    intro u v e
    have d:=identify v (boundaryIndex u) (by rw [←e,jl];simp)
    exact (show Function.Injective boundaryIndex by decide) d
  have tj : t∉Finset.univ.image J:=by
    intro ht
    obtain ⟨u,_,e⟩:=Finset.mem_image.mp ht
    apply off (boundaryIndex u)
    rw [←ctr,←e,jl];simp
  let F:=insert t (Finset.univ.image J)
  have sub : F⊆K:=by
    intro g hg
    rcases Finset.mem_insert.mp hg with eq|j
    · exact eq ▸ tm
    · obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp j;exact jm u
  have sum:=owner_partition D; change D.B+(Q M.diagram).card=D.m at sum; rw [←whole] at sum
  have card : (originalBlock M.root).card=12:=by dsimp only [D] at sum; omega
  have size : F.card=4:=by dsimp only [F]; rw [Finset.card_insert_of_notMem tj, Finset.card_image_of_injective _ ji, Finset.card_univ, Fintype.card_fin]
  have equal : K=F:=(Finset.eq_of_subset_of_card_le sub (by
    change (Classification.EighteenEar.residual M P).card≤F.card
    rw [size,Classification.EighteenEar.residual_four M P hk hb.le whole card])).symm
  have used : f∈Classification.TwoDeepEdge.used D P:=by
    by_contra no
    have un : f∈K:=Finset.mem_sdiff.mpr ⟨core,no⟩
    rw [equal] at un
    rcases Finset.mem_insert.mp un with e|ju
    · exact off k (ctr ▸ (e ▸ shell))
    · obtain ⟨u,_,e⟩:=Finset.mem_image.mp ju
      exact away u (identify u k (e.symm ▸ shell))
  obtain ⟨i,_,e⟩:=Finset.mem_image.mp used
  obtain ⟨a,rfl⟩:=onto hk R.base i
  have hits:=shell
  rw [←e,R.rim,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hits
  rcases hits with l|r|d
  · exact Or.inl (by rw [←e,show k=a from inject l])
  · have ka : k=finRotate 9 a:=inject r
    exact Or.inr (by rw [←e,ka,Equiv.symm_apply_apply])
  · exact (off k (by dsimp only [V, D]; rw [d]; exact sd _)).elim

/-- An endpoint of the unique spoke at the common owner has exactly two
incident core faces. Their opposite shell vertices and their common deep
center are taken directly from the regular original nine-cycle. -/
def ExclusivePair {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : Prop :=
  ∃ z : Fin M.diagram.B,Touch M.diagram A z ∧ ∃ i j s : Fin P.size,
    spokes M P z={i} ∧ P.support i=O M.diagram z ∧
    ((finRotate P.size j=i ∧ s=i) ∨ (finRotate P.size i=j ∧ s=j)) ∧
    (∀ f∈layer M.diagram (Q M.diagram) 3,P.vertex s∈f.val → f=P.insideFace i ∨ f=P.insideFace j) ∧
    ∃ x∈deepSites M.diagram.center,
    (P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),x} ∧
    (P.insideFace j).val={P.vertex j,P.vertex (finRotate P.size j),x}

theorem exclusive_pair (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    {span : Classification.ShortCaps.MixedSpan M.diagram} (A : TwoCuts M.diagram span) : ExclusivePair M P A:=by
  obtain ⟨R⟩:=regular M P hm hb two whole hk t center
  obtain ⟨z,touch,one⟩:=Many.sole M P hm hb two whole hk t center A
  obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
  obtain ⟨k,rfl⟩:=onto hk R.base i
  let I:=Classification.TwoFanTours.index hk R.base
  have hit : I k∈spokes M P z:=by rw [eq];simp [I]
  have support : P.support (I k)=O M.diagram z:=(Finset.mem_filter.mp hit).2
  obtain ⟨v,lab,ctr⟩:=R.central
  have sd (u : Fin 3) : R.site u∈deepSites M.diagram.center:=by rw [←ctr,lab];fin_cases u <;> simp
  have edge (a : Fin 9) : (P.insideFace (I a)).val={P.vertex (I a),P.vertex (finRotate P.size (I a)),R.site (run a)}:=by
    simpa only [I,Classification.TwoFanTours.vertex,Classification.TwoFanTours.index_next] using R.rim a
  have options : ∀a : Fin 9,
      ((∀u : Fin 3,a≠boundaryIndex u) ∧ run ((finRotate 9).symm a)=run a) ∨
      ((∀u : Fin 3,finRotate 9 a≠boundaryIndex u) ∧ run (finRotate 9 a)=run a):=by decide
  rcases options k with ⟨away,same⟩|⟨away,same⟩
  · let j:=(finRotate 9).symm k
    have prev : finRotate P.size (I j)=I k:=by dsimp only [I]; rw [←Classification.TwoFanTours.index_next]; dsimp only [j]; rw [Equiv.apply_symm_apply]
    refine ⟨z,touch,I k,I j,I k,eq,support,Or.inl ⟨prev,rfl⟩,?_,R.site (run k),sd _,edge _,?_⟩
    · exact private_core M P hm hb whole hk R k away
    · simpa only [j,same] using edge j
  · let j:=finRotate 9 k
    refine ⟨z,touch,I k,I j,I j,eq,support,Or.inr ⟨(Classification.TwoFanTours.index_next hk R.base k).symm,rfl⟩,
      ?_,R.site (run k),sd _,edge _,?_⟩
    · intro f core sh
      have h:=private_core M P hm hb whole hk R j away f core sh
      simpa only [j,Equiv.symm_apply_apply,or_comm] using h
    · simpa only [j,same] using edge j

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
