module

public import DiskCovering.N30.Lower.B18.TwoEarsLongFaces
meta import DiskCovering.N30.Lower.B18.TwoEarsLongFaces

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem outer (hU : D.rho<upperRadius) {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B)
    (touch : Touch D A z) :
    (∑ f∈layer D (Q D) 1,(area f upperRadius-angleAt (O D z) f))≤
      2*0.438+(∑j∈Finset.univ\slots D A.i A.j,chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j)):=by
  let S:=layer D (Q D) 1
  let V:=S\{A.x.val,A.y.val}
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let c:=fun f : D.Face=>area f upperRadius-angleAt (O D z) f
  let K:=fun i=>chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D i)
  have inS : ({A.x.val,A.y.val}:Finset _)⊆S:=Finset.insert_subset A.x.property (Finset.singleton_subset_iff.mpr A.y.property)
  have separate : A.x.val≠A.y.val:=fun eq=>A.diff (Subtype.ext eq)
  have sources (f : ↑V) : ∃j : Fin D.B,face D j=f.val ∧ j∉slots D A.i A.j:=by
    obtain ⟨s,avoid⟩:=Finset.mem_sdiff.mp f.property
    let t : Subscribers D:=⟨f.val,s⟩
    exact ordinary_source D A t
      (fun e=>avoid (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val e))))
      (fun e=>avoid (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Subtype.val e)))))
  let key:=fun f : ↑V=>(sources f).choose
  have hit (f : ↑V) : face D (key f)=f.val ∧ key f∉slots D A.i A.j:=(sources f).choose_spec
  have inj : Function.Injective key:=fun f g same=>Subtype.ext ((hit f).1.symm.trans ((congrArg (face D) same).trans (hit g).1))
  have pay (f : ↑V) : c f.val≤K (key f):=by
    obtain ⟨a,b,ne⟩:=boundary_labels D (key f)
    rw [(hit f).1] at a b
    have hf:=(Finset.mem_sdiff.mp f.property).1
    have chord:=chord_of_pair D (Finset.mem_filter.mp hf).2 ne a b (out D _) (out D _) upperRadius
    have price:=one_face D 0 (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le hf
    rw [zero_mul,add_zero,chord] at price
    dsimp only [c,K]
    have low:=lower_angle D (O D z) f.val
    dsimp only [c,K,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N] at price low ⊢
    linarith only [price,low]
  have sub : Finset.univ.image key⊆E:=by
    intro i hi;obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hit f).2⟩
  have pos (j : Fin D.B) : 0≤K j:=by
    have d : 0≤Classification.B17Profile.Switch.SeventeenProfile.chord D j:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
    dsimp only [K,chordCapacity]
    apply le_trans _ (le_max_left _ _)
    rw [zero_mul,add_zero]
    exact mul_nonneg d (by positivity)
  have normal:=Finset.sum_le_sum_of_subset_of_nonneg (f:=K) sub (fun i _ _=>pos i)
  rw [Finset.sum_image inj.injOn] at normal
  have others : (∑f∈V,c f)≤∑j∈E,K j:=by
    rw [Finset.sum_subtype V (fun _=>Iff.rfl) c]
    exact (Finset.sum_le_sum (fun f _=>pay f)).trans normal
  have cut (f : D.Face) (hz : O D z∈f.val) : c f≤0.438:=by
    have price:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-1) (C:=0.438) (s:=-1) (cap:=0.438) (by norm_num) (by norm_num)
      (by native_decide) (angle_domain hz)
    dsimp only [c]
    linarith only [price,Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f hz]
  have ext:=(external D A z touch).2
  have left : A.x.val∈B16.StarFaceGeometry.star D.center (O D z)∩S:=by rw [show B16.StarFaceGeometry.star D.center (O D z)∩S={A.x.val,A.y.val} from ext];simp
  have right : A.y.val∈B16.StarFaceGeometry.star D.center (O D z)∩S:=by rw [show B16.StarFaceGeometry.star D.center (O D z)∩S={A.x.val,A.y.val} from ext];simp
  have all:=Finset.sum_sdiff inS (f:=c)
  rw [Finset.sum_pair separate] at all
  change (∑f∈S,c f)≤2*0.438+(∑i∈E,K i)
  linarith only [others,all,cut _ ((mem_star _ _).mp (Finset.mem_inter.mp left).1),cut _ ((mem_star _ _).mp (Finset.mem_inter.mp right).1)]

theorem boundary_floor (hb : D.B=18) (hU : D.rho<upperRadius) {span : MixedSpan D}
    (A : TwoCuts D span) (z : Fin D.B) (touch : Touch D A z) :
    let cost:=fun f : D.Face=>area f upperRadius-angleAt (O D z) f
    2*Real.pi*9.54-14*1.913-2*3.25-2*0.438≤
      (∑f∈layer D (Q D) 3,cost f)+(∑f∈layer D (Q D) 2,cost f):=by
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let V:=fun j=>edgeCross D j/(2*upperRadius^2)
  let C:=fun j=>cross (D.center (O D j)) (D.center (O D (N D (N D j))))/(2*upperRadius^2)
  let K:=fun j=>chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let F:=layer D (Q D) 0
  let S:=layer D (Q D) 1
  let G:=layer D (Q D) 2
  let I:=layer D (Q D) 3
  let q:=fun f : D.Face=>angleAt (O D z) f
  let cost:=fun f : D.Face=>area f upperRadius-q f
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun e=>(boundary_labels D j).2.2 (congrArg (O D) e)
  have ec : E.card=14:=by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),slots,
      Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),Finset.card_univ,Fintype.card_fin,hb]
  have allSum (k : Fin D.B→ℝ) :
      (∑t∈E,k t)+((k A.i+k (N D A.i))+(k A.j+k (N D A.j)))=∑t,k t:=by
    simpa only [E,slots,Finset.sum_union dis,Finset.sum_pair (ne A.i),Finset.sum_pair (ne A.j)] using
      Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=k)
  have bill (j : Fin D.B) : 9.54*edgeTurn D j-1.913≤V j-K j:=ordinary D hU j
  have normal:=Finset.sum_le_sum (s:=E) (fun j _=>bill j)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,ec,Nat.cast_ofNat] at normal
  have chooseCut {f : Subscribers D} (j : Fin D.B) (h : Ear D f.val j) :
      9.54*(edgeTurn D j+edgeTurn D (N D j))+eta D j (N D (N D j))-3.25≤C j ∧
      9.54*(edgeTurn D j+edgeTurn D (N D j))+eta D (N D (N D j)) j-3.25≤C j:=ray_bill D hU h
  have cx:=chooseCut A.i A.first
  have cy:=chooseCut A.j A.second
  have sumCuts : 9.54*((edgeTurn D A.i+edgeTurn D (N D A.i))+(edgeTurn D A.j+edgeTurn D (N D A.j)))+
      (∑ f∈Finset.univ\F,q f)-2*3.25≤C A.i+C A.j:=by
    rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
    · have eq:=corner_turn D hU A.first A.second h A.distinct
      dsimp only [F]; rw [A.original]
      change _+(∑f∈(Finset.univ : Finset D.Face)\{face D A.i,face D A.j},angleAt (O D A.j) f)-_≤_
      rw [eq]
      have back:=cx.2
      rw [h] at back
      linarith only [back,cy.1]
    · have eq:=corner_turn D hU A.second A.first h A.distinct.symm
      dsimp only [F]; rw [A.original, Finset.pair_comm (face D A.i) (face D A.j)]
      change _+(∑f∈(Finset.univ : Finset D.Face)\{face D A.j,face D A.i},angleAt (O D A.i) f)-_≤_
      rw [eq]
      have back:=cy.2
      rw [h] at back
      linarith only [cx.1,back]
  have vo : (∑t,V t)=∑ f : D.Face,area f upperRadius:=by
    change (∑t,edgeCross D t/(2*upperRadius^2))=_
    rw [total,←Finset.sum_div]
    rfl
  have earsArea (f : Subscribers D) (j : Fin D.B) (link : Ear D f.val j) :
      area (face D j) upperRadius=V j+V (N D j)-C j:=by
    dsimp only [V,C,edgeCross]
    rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr (by simpa only [mul_comm] using ear_identity D link)
  have pure : (∑f∈F,area f upperRadius)=area (face D A.i) upperRadius+area (face D A.j) upperRadius:=by dsimp only [F]; rw [A.original, Finset.sum_pair A.distinct]
  have theta:=allSum (edgeTurn D)
  rw [full_turns] at theta
  have net:=layers D cost
  change (∑f∈F,cost f)+(∑f∈S,cost f)+(∑f∈G,cost f)+(∑f∈I,cost f)=∑f,cost f at net
  have outerCost:=outer D hU A z touch
  change (∑f∈S,cost f)≤2*0.438+∑j∈E,K j at outerCost
  have netArea : (∑f,cost f)=(∑f : D.Face,area f upperRadius)-∑f,q f:=by dsimp only [cost]; exact Finset.sum_sub_distrib _ _
  have ringArea : (∑f∈F,cost f)=(∑f∈F,area f upperRadius)-∑f∈F,q f:=by dsimp only [cost]; exact Finset.sum_sub_distrib _ _
  change _≤(∑f∈I,cost f)+(∑f∈G,cost f)
  linarith only [net,normal,sumCuts,outerCost,theta,vo,allSum V,earsArea A.x A.i A.first,earsArea A.y A.j A.second,
    Finset.sum_sdiff (Finset.subset_univ F) (f:=q),pure,netArea,ringArea]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- At most two original SSO faces are incident to the common cut endpoint. -/
theorem at_most_two (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (z : Fin M.diagram.B)
    (touch : Touch M.diagram A z) : (spokes M P z).card≤2:=by
  have lower:=boundary_floor M.diagram hb (M.diagram.rho_lt.trans radius_lt_upperRadius) A z touch
  have upper:=core_pairs M P hm hb whole size z
  by_contra! many
  have three : (3:ℝ)≤(spokes M P z).card:=by exact_mod_cast (show 3≤(spokes M P z).card by omega)
  dsimp only at lower upper
  linarith only [lower,upper,three,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan
