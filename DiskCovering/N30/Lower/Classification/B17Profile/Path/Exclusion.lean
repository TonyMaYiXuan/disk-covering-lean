module

public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Rim

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (at_deep core_card core_iff edgeCount face_angles flux layer one_face physical rim_faces_injective sector sector_on)
open SevenArc.SeventeenProfile (nine_ear_free)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.ShortCaps
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem other_vertex {x y z : Fin D.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites D.center={x,y,z}) (path : edgeCount D x y z=2) (f : D.Face) :
    ∃ s∈f.val,s∉deepSites D.center := by
  by_contra! no
  have eq : f.val=deepSites D.center:=Finset.eq_of_subset_of_card_le no
    (by rw [deep,Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz,f.card])
  have mem (v : Fin D.m) (h : v∈({x,y,z}:Finset _)) : v∈f.val:=eq.symm ▸ (deep.symm ▸ h)
  have a:=mem x (by simp); have b:=mem y (by simp); have c:=mem z (by simp)
  simp [edgeCount,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xy a b,DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz a c,
    DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f yz b c] at path

theorem residual_at (p cap : ℝ) (p0 : 0≤p)
    (support : ∀x∈Set.Icc 0 Real.pi,DiskCovering.N30.Lower.B16.StarAngleSupport.faceSupport x-p*x≤cap) (hU : D.rho≤upperRadius) (f : D.Face) {s : Fin D.m}
    (sf : s∈f.val) (out : s∉deepSites D.center) :
    area f upperRadius+p*sector D (deepSites D.center) f≤cap+p*Real.pi := by
  have incl : f.val∩deepSites D.center⊆f.val.erase s:=by
    intro z hz
    obtain ⟨inF,inD⟩:=Finset.mem_inter.mp hz
    exact Finset.mem_erase.mpr ⟨fun e=>out (e ▸ inD),inF⟩
  have price:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z=>angleAt z f) incl
    (fun z hz _=>(angle_domain (Finset.mem_erase.mp hz).2).1)
  have split:=Finset.sum_erase_add f.val (fun z=>angleAt z f) sf
  rw [face_angles D f] at split
  have upper:=face_bound D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f sf
  have priceBound:=support _ (angle_domain sf)
  have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by have h:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D; positivity)
    (by have h:=pow_le_pow_left₀ D.radius_nonneg hU 2; linarith only [h])
  rw [sector_on]
  linarith only [mul_le_mul_of_nonneg_left price p0,congrArg (fun x : ℝ=>p*x) split,upper,priceBound,scale]

private theorem residual (hU : D.rho≤upperRadius) (f : D.Face) {s : Fin D.m}
    (sf : s∈f.val) (out : s∉deepSites D.center) :
    area f upperRadius+(3/5)*sector D (deepSites D.center) f≤0.739+(3/5)*Real.pi :=
  residual_at D (3/5) 0.739 (by norm_num) (fun _ hx=>negative_price hx) hU f sf out

theorem full_deep_angles :
    (∑ f∈layer D (interiorSites D.center) 3,sector D (deepSites D.center) f)=
      ((deepSites D.center).card:ℝ)*(2*Real.pi) := by
  unfold sector
  rw [Finset.sum_comm]
  have angles (u : Fin D.m) (h : u∈deepSites D.center) :
      (∑ f∈layer D (interiorSites D.center) 3,angleAt u f)=2*Real.pi:=
    all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp h).1)
      (fun f hf=>at_deep D h ((mem_star _ _).mp hf))
  simpa using Finset.sum_congr rfl angles

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem impossible (hm : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=9)
    {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z) (deep : deepSites M.diagram.center={x,y,z})
    (path : edgeCount M.diagram x y z=2) : False := by
  let D:=M.diagram
  let Q:=interiorSites D.center
  let Z:=deepSites D.center
  let F:=layer D Q 3
  let I:=Finset.univ.image P.insideFace
  let G:=layer D Q 2
  let S:=layer D Q 1
  let O:=layer D Q 0
  let c:=fun f : D.Face=>area f upperRadius+(3/5)*sector D Z f
  let d:=fun f : D.Face=>area f upperRadius-(1/2)*sector D (Finset.univ\Q) f
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨hall,_,T,_,cnt,_,_,_⟩:=physical M hm hb
  have st:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have fc : F.card=13:=by dsimp only [F,Q,D]; rw [core_card,←hall]; omega
  have free:=nine_ear_free M hm hb P size
  have ic : I.card=9:=by dsimp only [I]; rw [Finset.card_image_of_injective _ (inside_injective M P hall free)]; simpa using size
  have sub : I⊆F:=by
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (hall ▸ P.inside_subset i)
  have diff : (F\I).card=4:=by rw [Finset.card_sdiff_of_subset sub]; omega
  have pair (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.706:=by
    have h:=pair_price M P hall free i
    dsimp only [c, d, Z, Q, D]
    rw [show Finset.univ \ originalBlock M.root = Finset.univ \ interiorSites M.diagram.center from congrArg _ hall] at h
    exact h
  have pairs:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pair i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (P.size:ℝ)=9 by exact_mod_cast size] at pairs
  have inside : (∑ i,c (P.insideFace i))=∑ f∈I,c f:=(Finset.sum_image (inside_injective M P hall free).injOn).symm
  have outside : (∑ i,d (P.outsideFace i))=∑ f∈G,d f:=by
    have go:=outer_image M P hall
    rw [show layer M.diagram (originalBlock M.root) 2 = G by dsimp only [G, Q, D]; rw [hall]] at go
    rw [show G=Finset.univ.image P.outsideFace from go.symm,Finset.sum_image (rim_faces_injective M P).injOn]
  rw [inside,outside] at pairs
  have other (f : D.Face) (_ : f∈F\I) : c f≤0.739+(3/5)*Real.pi:=by
    obtain ⟨s,h,no⟩:=other_vertex D xy xz yz deep path f
    exact residual D hU.le f h no
  have rest:=Finset.sum_le_sum other
  rw [Finset.sum_const,diff] at rest
  have split:=Finset.sum_sdiff (f:=c) sub
  have block : (∑ f∈F,c f)+(∑ f∈G,d f)≤9*2.706+4*(0.739+(3/5)*Real.pi):=by
    norm_num [nsmul_eq_mul] at rest pairs
    linarith only [pairs,rest,split]
  have deepCount : Z.card=3:=by
    dsimp only [Z]
    rw [deep,Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz]
  have full:=full_deep_angles D
  change (∑ f∈F,sector D Z f)=(Z.card:ℝ)*(2*Real.pi) at full
  rw [deepCount] at full
  have turn:=flux M P hall
  dsimp only at turn; rw [hall] at turn
  change (∑ f∈S,sector D Q f)-(∑ f∈G,sector D (Finset.univ\Q) f)=2*Real.pi at turn
  have realEstate:=Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [Outer.SeventeenProfile.total] at realEstate
  change (∑ f∈O,area f upperRadius)+(∑ f∈S,area f upperRadius)+(∑ f∈G,area f upperRadius)+
    (∑ f∈F,area f upperRadius)=_ at realEstate
  have low:=Outer.SeventeenProfile.all_paid D (mixed_span_seventeen D hb (by dsimp only [D]; omega) hU) M.root hU
  rw [Outer.SeventeenProfile.total_reserve,hb] at low
  change (∑ f∈S,Outer.SeventeenProfile.H D f)+(∑ f∈O,Outer.SeventeenProfile.earCost D f)≤_ at low
  simp only [Outer.SeventeenProfile.earCost,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at low
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑ f∈S,(area f upperRadius+(1/2)*sector D Q f))≤∑ f∈S,Outer.SeventeenProfile.H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  simp only [c,d,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at block
  have earTax : 0≤(O.card:ℝ)*(51/100):=by positivity
  norm_num [Switch.SeventeenProfile.slope,Switch.SeventeenProfile.offset] at low full block
  linarith only [block,turn,full,low,realEstate,soo,earTax,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile

namespace DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (degreeValues edgeCount nine_graph physical)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section

def NineDeepTriangle {ρ : ℝ} (M : StrictModel ρ) : Prop :=
  ∀ P : Data M.diagram.center (originalBlock M.root),P.size=9 →
    ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center ∧
      ((∀ z∈f.val,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card=6) ∨
        f.val.image (fun z=>(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card)={5,6,7})

theorem nine_deep_triangle {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    NineDeepTriangle M := by
  intro P size
  let D:=M.diagram
  obtain ⟨_,_,T,h,_,_,_,_⟩:=physical M hm hb
  have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have d3 : (deepSites D.center).card=3:=by rcases h with h|h <;> obtain ⟨s,v⟩:=h <;> omega
  obtain ⟨x,y,z,xy,xz,yz,deep⟩:=Finset.card_eq_three.mp d3
  rcases nine_graph M hm hb P size x y z xy xz yz deep with ⟨p,_⟩|⟨tri,deg⟩
  · exact False.elim (SeventeenProfile.impossible M P hm hb size xy xz yz deep p)
  have a : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center x y ∧ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center x z ∧
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center y z:=by
    unfold edgeCount at tri
    split_ifs at tri <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
  obtain ⟨f,labels⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points a.1 a.2.2 (DiskCovering.N30.Lower.Classification.TwoDeepEdge.symmetry a.2.1)
  refine ⟨f,labels.trans deep.symm,?_⟩
  have image : f.val.image (fun v=>(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v).card)=degreeValues D x y z:=by
    rw [labels]; simp [degreeValues]
  rcases deg with three|six
  · exact Or.inr (image.trans three)
  · apply Or.inl
    intro i hi
    exact Finset.mem_singleton.mp ((image.trans six) ▸ Finset.mem_image_of_mem _ hi)

end
end DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile
