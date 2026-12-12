module

public import DiskCovering.N30.Lower.B18.K10.Ears.Original
public import DiskCovering.N30.Lower.B18.K9.Shell.Annulus

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry B17.Mothers.OneEar DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

theorem near (i : Fin D.B) (hb : D.B=18) (g : Fin D.B→ℝ) :
    (∑k∈Finset.range 16,g (path D i (2+k)))=∑j∈Finset.univ\B17.Mothers.OneEar.slots D i,g j:=by
  let K:=Finset.range 16
  let c:=fun j=>path D i (2+j)
  let E:=Finset.univ\B17.Mothers.OneEar.slots D i
  have inj:=path_injOn D i (k:=18) (by omega)
  have one:path D i 1=N D i:=path_step D i 0
  have offset : Set.InjOn c K:=by
    intro a ha b hb H
    have al:=Finset.mem_range.mp ha;have bl:=Finset.mem_range.mp hb
    have hit:=inj (Finset.mem_range.mpr (by omega : 2+a<18)) (Finset.mem_range.mpr (by omega : 2+b<18)) H
    omega
  have sub : K.image c⊆E:=by
    intro j hj
    obtain ⟨m,within,rfl⟩:=Finset.mem_image.mp hj
    have hm:=Finset.mem_range.mp within
    have near :=Finset.mem_range.mpr (by omega : 2+m<18)
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
    simp only [B17.Mothers.OneEar.slots,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · exact fun h=>by have hit:=inj near (Finset.mem_range.mpr (by decide : 0<18)) (show c m=path D i 0 from h);omega
    · exact fun h=>by have hit:=inj near (Finset.mem_range.mpr (by decide : 1<18)) (h.trans one.symm);omega
  have diff:i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
  have card : E.card=16:=by
    simp only [E,Finset.card_sdiff_of_subset (Finset.subset_univ _),B17.Mothers.OneEar.slots,Finset.card_pair diff,
      Finset.card_univ,Fintype.card_fin,hb]
  have eq : K.image c=E:=Finset.eq_of_subset_of_card_le sub (by rw [card,Finset.card_image_of_injOn offset];decide)
  change (∑k∈K,g (c k))=∑j∈E,g j
  rw [←eq,Finset.sum_image offset]

theorem regular_sum (accepted : Book false) (i : Fin D.B) (hb : D.B=18) :
    16*(-1.65146)+V D 3 i+V D 3 (N D (N D i))≤∑j∈Finset.univ\B17.Mothers.OneEar.slots D i,flux D j:=by
  let z:=path D i
  have step (j : Nat) : z (j+1)=N D (z j):=path_step D i j
  have z2 : z 2=N D (N D i):=by rw [show z 2=N D (z 1) from step 1,show z 1=N D i from step 0]
  have z18 : z 18=i:=by
    apply Fin.ext
    simp only [z,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb]
    have small : i.val < 18 := hb ▸ i.isLt
    omega
  have forward (m : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z m)-V D j.castSucc (z (m+1))≤flux D (z m):=by
    rw [step];exact (regular D accepted _ j).1
  have backward (m : Nat) (j : Fin 3) :
      -1.65146+V D j.succ (z (m+1))-V D j.castSucc (z m)≤flux D (z m):=by
    rw [step];exact (regular D accepted _ j).2
  have global (m : Nat) : -1.65146≤flux D (z m):=by
    dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.flux]
    linarith only [DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOrdinary.ordinary D (z m)]
  have f2:=forward 2 2;have f3:=forward 3 1;have f4:=forward 4 0
  have b15:=backward 15 0;have b16:=backward 16 1;have b17:=backward 17 2
  change -1.65146+V D 3 (z 2)-V D 2 (z 3)≤_ at f2
  change -1.65146+V D 2 (z 3)-V D 1 (z 4)≤_ at f3
  change -1.65146+V D 1 (z 4)-V D 0 (z 5)≤_ at f4
  change -1.65146+V D 1 (z 16)-V D 0 (z 15)≤_ at b15
  change -1.65146+V D 2 (z 17)-V D 1 (z 16)≤_ at b16
  change -1.65146+V D 3 (z 18)-V D 2 (z 17)≤_ at b17
  have free (j : Nat) : V D 0 (z j)=0:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base _
  rw [free] at f4 b15
  rw [←near D i hb]
  change _≤∑k∈Finset.range 16,flux D (z (2+k))
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,add_zero,zero_add,Nat.reduceAdd]
  conv_lhs at f2 => rw [z2]
  rw [z18] at b17
  linarith only [f2,f3,f4,b15,b16,b17,global 5,global 6,global 7,global 8,global 9,
    global 10,global 11,global 12,global 13,global 14]

theorem supply (plain : Book false) (marked : Book true) (hb : D.B=18)
    {span : MixedSpan D} (A : Cut D span) :
    7.85*(2*Real.pi)-16*1.65146-2.3345+(∑f∈layer D (Q D) 1,dueAt D (9/20) f)+
      (∑f∈layer D (Q D) 0,area f upperRadius)≤∑f : D.Face,area f upperRadius:=by
  let E:=Finset.univ\B17.Mothers.OneEar.slots D A.i
  let W:=fun j=>edgeCross D j/(2*upperRadius^2)
  let K:=fun j=>chordCapacity (9/20) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let C:=K9.Shell.Ears.NinePath.Retained.wedge D A.i (N D (N D A.i))
  have distinct:A.i≠N D A.i:=fun h=>(boundary_labels D A.i).2.2 (congrArg (O D) h)
  have account (g : Fin D.B→ℝ) : (∑j∈E,g j)+(g A.i+g (N D A.i))=∑j,g j:=by
    simpa only [E,B17.Mothers.OneEar.slots,Finset.sum_pair distinct] using Finset.sum_sdiff (Finset.subset_univ (B17.Mothers.OneEar.slots D A.i)) (f:=g)
  have t:=account (edgeTurn D);rw [full_turns] at t
  have total:(∑j,W j)=∑f : D.Face,area f upperRadius:=by
    change (∑j,edgeCross D j/(2*upperRadius^2))=_
    rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div]; rfl
  have lift:=account W
  have box:=ordinary_faces D A (9/20) (by norm_num)
  have cut:=cut_price D marked A.link
  have corner:area (face D A.i) upperRadius=W A.i+W (N D A.i)-C:=by
    dsimp only [W,C,K9.Shell.Ears.NinePath.Retained.wedge,edgeCross];rw [←add_div,←sub_div]
    exact (eq_div_iff (by norm_num [upperRadius,upperRadiusQ] : 2*upperRadius^2≠0)).mpr
      (by simpa only [mul_comm] using ear_identity D A.link)
  have budget:=regular_sum D plain A.i hb
  change _≤(∑j∈E,(W j-K j-7.85*edgeTurn D j)) at budget
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at budget
  rw [A.original,Finset.sum_singleton]
  change _≤dueAt D (9/20) A.x.val+∑j∈E,K j at box
  change _≤C-dueAt D (9/20) A.x.val at cut
  linarith only [t,total,lift,box,cut,corner,budget]

theorem physical_of_books {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (one : ears M.diagram=1)
    (plain : Book false) (marked : Book true) :
    (7.85+0.45)*(2*Real.pi)-16*1.65146-2.3345≤
      (∑f∈layer M.diagram (Q M.diagram) 3,area f upperRadius)+
      ∑f∈layer M.diagram (Q M.diagram) 2,(area f upperRadius-0.45*sector M.diagram (Finset.univ\Q M.diagram) f):=by
  let D:=M.diagram
  obtain ⟨A⟩:=exists_cut D (mixed_span M P whole (by omega)) M.root one
  have lower:=supply D plain marked hb A
  have u:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have parts:=Finset.sum_le_sum (s:=layer D (Q D) 1) (fun f hf=>one_face D (9/20) u
    (D.rho_lt.trans radius_lt_upperRadius).le hf)
  have total:=Classification.B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  have F:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at F
  rw [whole] at F
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at parts ⊢
  dsimp only [dueAt] at lower
  linarith only [lower,parts,total,F]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter
