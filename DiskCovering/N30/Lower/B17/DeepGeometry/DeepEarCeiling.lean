module

public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepPairCeiling
public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open OneDeep.Nine B16.StarFaceGeometry B16.TwoFiveStars
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Signed deviation from the uniform price of its own layer. -/
def deviation (f : D.Face) : ℝ :=
  if f∈core D then area f upperRadius-1.2991 else outerCharge D f-0.8224

private theorem separation : Disjoint (core D) (rim D) := by
  apply Finset.disjoint_left.mpr
  intro f h k
  have a:=(Finset.mem_filter.mp h).2
  have b:=(Finset.mem_filter.mp k).2
  omega

private theorem nonpos (hU : D.rho<upperRadius) (f : D.Face) (mem : f∈core D∪rim D) :
    deviation D f≤0 := by
  rw [deviation]
  split
  next c=>linarith only [inner_price D hU f]
  next c=>linarith only [outer_price D hU f ((Finset.mem_union.mp mem).resolve_left c)]

private theorem pair {z : Fin D.m} (dz : z∈deepSites D.center) (hU : D.rho<upperRadius) (f : Star D z) :
    deviation D f.val+deviation D (mate D dz f)≤ -1.1775+1.4*faceAngle f := by
  have line:=paid_pair_at D (-(7/5)) 1.3148 0.944 (fun _ lo hi=>pairs lo hi) dz hU f
  dsimp only at line
  simp only [deviation,ite_eq_left (star_inside D dz f)]
  by_cases h:mate D dz f∈core D
  · simp only [ite_eq_left h] at line ⊢
    simp only [angleAt,dite_eq_left f.property] at line
    linarith only [line]
  · simp only [ite_eq_right h] at line ⊢
    simp only [angleAt,dite_eq_left f.property] at line
    linarith only [line]

theorem star_bound {z : Fin D.m} (dz : z∈deepSites D.center) (hU : D.rho<upperRadius) :
    (∑f∈core D,area f upperRadius)+(∑f∈rim D,outerCharge D f)≤
      (core D).card*1.2991+(rim D).card*0.8224-
      ((neighbors D.center z).card:ℝ)*1.1775+1.4*(2*Real.pi):=by
  let A:=(Finset.univ : Finset (Star D z)).image Subtype.val
  let B:=(Finset.univ : Finset (Star D z)).image (mate D dz)
  let C:=core D∪rim D
  have ab : Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro f ha hb
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp hb
    exact off_star D dz j (eq.symm ▸ i.property)
  have sub : A∪B⊆C:=by
    intro f hf
    rcases Finset.mem_union.mp hf with a|b
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp a
      exact Finset.mem_union_left _ (star_inside D dz i)
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp b
      exact Finset.mem_union.mpr (mate_domain D dz i)
  have rest:=Finset.sum_le_sum (s:=C\(A∪B)) (fun f hf=>nonpos D hU f (Finset.mem_sdiff.mp hf).1)
  simp only [Finset.sum_const_zero] at rest
  have combine:=Finset.sum_sdiff sub (f:=deviation D)
  rw [Finset.sum_union ab] at combine
  have aEq : (∑f∈A,deviation D f)=∑f : Star D z,deviation D f.val :=
    Finset.sum_image (Subtype.val_injective.injOn)
  have bEq : (∑f∈B,deviation D f)=∑f : Star D z,deviation D (mate D dz f) :=
    Finset.sum_image (mate_injective D dz).injOn
  have bound:=Finset.sum_le_sum (s:=Finset.univ) (fun (f : Star D z) _=>pair D dz hU f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum,
    Finset.card_univ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover
      (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)] at bound
  have deg:=incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)
  simp only [nsmul_eq_mul,deg] at bound
  have cc (f : D.Face) (hf : f∈core D) : deviation D f=area f upperRadius-1.2991 := by simp [deviation,hf]
  have rr (f : D.Face) (hf : f∈rim D) : deviation D f=outerCharge D f-0.8224 := by
    have h:f∉core D:=fun hc=>Finset.disjoint_left.mp (separation D) hc hf
    simp [deviation,h]
  have all : (∑f∈C,deviation D f)=(∑f∈core D,area f upperRadius)-(core D).card*1.2991+
      ((∑f∈rim D,outerCharge D f)-(rim D).card*0.8224) := by
    rw [Finset.sum_union (separation D),Finset.sum_congr rfl cc,Finset.sum_congr rfl rr,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul]
  linarith only [all,rest,combine,aEq,bEq,bound]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

include P in
theorem demand (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (one : ears M.diagram=1) :
    24.6843≤(∑f∈core M.diagram,area f upperRadius)+(∑f∈rim M.diagram,outerCharge M.diagram f) := by
  let G:=M.diagram
  let O:=layer G (Q G) 0
  let S:=layer G (Q G) 1
  let T:=rim G
  have hu:=G.rho_lt.trans radius_lt_upperRadius
  have lo:=Mothers.OneEar.boundary M hm.le hb one
  have soo:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face G (1/2)
    (by norm_num [upperRadius,upperRadiusQ]) hu.le hf)
  change (∑f∈S,(area f upperRadius+(1/2)*sector G (Q G) f))≤∑f∈S,Classification.B17Profile.Outer.SeventeenProfile.H G f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  change 19*Real.pi-15*2.3245-3.28+(∑f∈S,Classification.B17Profile.Outer.SeventeenProfile.H G f)+(∑f∈O,area f upperRadius)≤_ at lo
  have turn:=flux M P whole
  dsimp only at turn;rw [whole] at turn
  change (∑f∈S,sector G (Q G) f)-(∑f∈T,sector G (Finset.univ\Q G) f)=2*Real.pi at turn
  have land:=Classification.B17Profile.Outer.SeventeenProfile.layers G (fun f=>area f upperRadius)
  change (∑f∈O,area f upperRadius)+(∑f∈S,area f upperRadius)+
    (∑f∈T,area f upperRadius)+(∑f∈core G,area f upperRadius)=_ at land
  change _≤(∑f∈core G,area f upperRadius)+∑f∈T,outerCharge G f
  simp only [outerCharge,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [turn,land,soo,lo,Real.pi_gt_d6]

theorem eight (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (shape : Classification.OriginalShape.Shape M P) (size : P.size=10 ∨ P.size=11) (one : ears M.diagram=1)
    {z : Fin M.diagram.m} (dz : z∈deepSites M.diagram.center) : (neighbors M.diagram.center z).card≤8 := by
  let G:=M.diagram
  have upper:=star_bound G dz (G.rho_lt.trans radius_lt_upperRadius)
  have low:=demand M P hm hb whole one
  have two:(rim G).card=P.size:=by change (layer G (Q G) 2).card=P.size;rw [←whole];exact two_count M P whole
  have block : (originalBlock M.root).card=13:=by
    have h:=owner_partition M.diagram
    rw [whole]
    change (interiorSites M.diagram.center).card=13
    omega
  have fc:=shape.faces
  have three:(core G).card+P.size=24:=by
    change (layer G (Q G) 3).card+P.size=24
    rw [core_card,←whole]
    dsimp only [G] at fc ⊢
    omega
  by_contra! high
  have hn : (9:ℝ)≤(neighbors G.center z).card:=by
    have h9 : 9≤(neighbors M.diagram.center z).card:=by dsimp only [G] at *; omega
    exact_mod_cast h9
  rw [two] at upper
  rcases size with h|h <;> rw [h] at upper three
  · rw [show (core G).card=14 by omega] at upper
    norm_num only [Nat.cast_ofNat] at upper
    linarith only [upper,low,hn,Real.pi_lt_d6]
  · rw [show (core G).card=13 by omega] at upper
    norm_num only [Nat.cast_ofNat] at upper
    linarith only [upper,low,hn,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
