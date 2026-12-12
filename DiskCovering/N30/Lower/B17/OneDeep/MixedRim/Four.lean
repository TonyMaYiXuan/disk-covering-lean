module

public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Cover
public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Prices

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.MixedRim
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def weight (o : Fin M.diagram.B) := (9/4:ℝ)*min (groupHalf M P o) (outerAngle M o)+M.diagram.halfArc o

private theorem one_edge (i : Fin P.size) :
    rimHalf M P i≤Real.arcsin (1/(length (scaledSite M.diagram (P.support i))-1)) := by
  let D:=M.diagram
  let u:=upperRadius
  let w:=length (carrier P i)
  let l:=length (D.center (P.support i))
  have up : 0<u:=DiskCovering.N30.Lower.B17.OneDeep.Eleven.u_pos
  have cap : D.rho<u:=D.rho_lt.trans radius_lt_upperRadius
  have low : u<1/3:=by norm_num [u,upperRadius,upperRadiusQ]
  have base:=boundary_center_far D.covering (P.support_outer i)
  change 1-D.rho≤l at base
  have far : D.rho<w:=by
    change _<length (carrier P i)
    linarith only [carrier_radius D P i,cap,low]
  have lo : 0<l-u:=by linarith only [base,cap,low]
  have rel:=witness_radial D P i
  rw [owner_id] at rel
  change l-D.rho≤w at rel
  have mult : D.rho/(w)≤u/(l-u):=by
    apply (div_le_div_iff₀ (D.radius_nonneg.trans_lt far) lo).mpr
    exact (mul_le_mul_of_nonneg_right cap.le lo.le).trans
      (mul_le_mul_of_nonneg_left (by linarith only [rel,cap] : l-u≤w) up.le)
  have ratio : u/(l-u)=1/(length (scaledSite D (P.support i))-1):=by
    rw [DiskCovering.N30.Lower.B17.OneDeep.Eleven.scaled_length]
    change u/(l-u)=1/(l/u-1)
    have gt : l/u-1≠0:=ne_of_gt (sub_pos.mpr ((one_lt_div up).mpr (by linarith only [lo])))
    field_simp [up.ne',lo.ne',gt]
  have rods:=carrier_rods D P i
  have angle:=DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle D.radius_nonneg far
    ((sqDist_swap _ _).trans_le rods.1) ((sqDist_swap _ _).trans_le rods.2.1)
  have arc:=Real.arcsin_le_arcsin (mult.trans_eq ratio)
  dsimp only [rimHalf]
  linarith only [angle,arc]

private theorem tariffs (o : Fin M.diagram.B) :
    weight M P o≤1.402 ∧
    ((B16.OneDeep.edges M.diagram P o).card=1 → weight M P o≤0.973) ∧
    ((B16.OneDeep.edges M.diagram P o).card=0 → weight M P o≤0.21981) := by
  let D:=M.diagram
  let t:=length (scaledSite D (D.boundary.owner o))
  let h:=B16.OneDeep.edges D P o
  have mem:=DiskCovering.N30.Lower.B17.OneDeep.Eleven.owner_range M o
  have pos : 0<t:=by
    have a:=(DiskCovering.N30.Lower.B17.OneDeep.Eleven.owner_range M o).1
    norm_num [Eleven.Scalar.Q] at a
    change 0<length (scaledSite D (D.boundary.owner o))
    linarith only [a]
  have wall:=DiskCovering.N30.Lower.B17.OneDeep.Eleven.actual_arc M o
  have group : weight M P o≤(9/4:ℝ)*outerAngle M o+DiskCovering.N30.Lower.B17.OneDeep.Eleven.beta Eleven.Scalar.Q t :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) wall
  have shared:=Rate.sound pos 8 mem Rate.shared
  have sh : (9/4:ℝ)*outerAngle M o+DiskCovering.N30.Lower.B17.OneDeep.Eleven.beta Eleven.Scalar.Q t≤1.402:=by
    norm_num only [Rat.cast_ofNat,Rat.cast_zero,sub_zero,Rat.cast_div] at shared
    change (9/4:ℝ)*Real.arcsin (2/t)+DiskCovering.N30.Lower.B17.OneDeep.Eleven.beta Eleven.Scalar.Q t≤1.402
    linarith only [shared]
  refine ⟨group.trans sh,?_,?_⟩
  · intro one
    obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
    have member : owner D P i=o:=(Finset.mem_filter.mp (show i∈h by change i∈B16.OneDeep.edges D P o;rw [eq];simp)).2
    have names : P.support i=D.boundary.owner o:=(owner_id D P i).symm.trans (congrArg D.boundary.owner member)
    have single:=one_edge M P i
    rw [names] at single
    have fee : groupHalf M P o=rimHalf M P i:=by rw [groupHalf,eq,Finset.sum_singleton]
    have paid : min (groupHalf M P o) (outerAngle M o)≤Real.arcsin (1/(t-1)):=
      (min_le_left _ _).trans (fee.symm ▸ single)
    have cap:=Rate.sound pos 8 mem Rate.single
    norm_num only [Rat.cast_ofNat,Rat.cast_one,Rat.cast_div] at cap
    refine (add_le_add (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤9/4)) wall).trans ?_
    convert cap using 1; norm_num
  · intro none
    have empty:=Finset.card_eq_zero.mp none
    have hl : groupHalf M P o=0:=by rw [groupHalf,empty,Finset.sum_empty]
    have below:=min_le_left (groupHalf M P o) (outerAngle M o)
    rw [hl] at below
    have ceil:=half_cap D (D.rho_lt.trans radius_lt_upperRadius) o
    dsimp only [weight]
    rw [hl]
    linarith only [below,ceil]

/-- Eight genuine edges are supported away from each distinguished owner.
The bound holds for every positive shell-cycle length. -/
theorem off_owner (hb : M.diagram.B=17) (size : 0<P.size)
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1)
    (o : Fin M.diagram.B) : (B16.OneDeep.edges M.diagram P o).card+8≤P.size := by
  let D:=M.diagram
  let n (j : Fin D.B):=(B16.OneDeep.edges D P j).card
  let T:=Finset.univ.erase o
  by_contra no
  change ¬(n o+8≤P.size) at no
  have totalN:=(Finset.sum_erase_add Finset.univ n (Finset.mem_univ o)).trans (B16.OneDeep.edge_count D P)
  have rem : (∑ j∈T,n j)≤7:=by
    have hsum : (∑ j∈T,n j)+n o=P.size:=totalN
    omega
  have rem' : (∑ j∈T,(n j:ℝ))≤7:=by exact_mod_cast rem
  have card : T.card=16:=by dsimp only [T];rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hb]
  have simple (j : Fin D.B) : weight M P j≤0.21981+(n j:ℝ)*0.75319 := by
    have pay:=tariffs M P j
    by_cases zero : n j=0
    · simpa [zero] using pay.2.2 zero
    · by_cases one : n j=1
      · have v:=pay.2.1 one
        rw [one];norm_num; linarith only [v]
      · have two : 2≤n j:=by omega
        have two' : (2:ℝ)≤n j:=by exact_mod_cast two
        linarith only [pay.1,two']
  have rest:=Finset.sum_le_sum (s:=T) (fun j _=>simple j)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,card] at rest
  have erase:=Finset.sum_erase_add Finset.univ (weight M P) (Finset.mem_univ o)
  have sum : (9/4:ℝ)*Real.pi+Real.pi≤∑ j,weight M P j:=by
    simpa only [weight,Finset.sum_add_distrib,←Finset.mul_sum,M.diagram.halfArc_sum] using
      add_le_add (mul_le_mul_of_nonneg_left (angular_cover M P size hw) (by norm_num : (0:ℝ)≤9/4))
        (show Real.pi≤∑ j,M.diagram.halfArc j from M.diagram.halfArc_sum.symm.le)
  change (∑ j∈T,weight M P j)+weight M P o=∑ j,weight M P j at erase
  linarith only [sum,erase,rest,rem',(tariffs M P o).1,Real.pi_gt_d20]

theorem four (hb : M.diagram.B=17) (size : 0<P.size ∧ P.size≤12)
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1)
    (o : Fin M.diagram.B) : (B16.OneDeep.edges M.diagram P o).card≤4 := by
  have budget:=off_owner M P hb size.1 hw o
  omega

theorem nine_distinct (hb : M.diagram.B=17) (size : P.size=9)
    (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    Function.Injective (owner M.diagram P) := by
  intro i j eq
  let o:=owner M.diagram P j
  have bound:=off_owner M P hb (by omega) hw o
  have card : (B16.OneDeep.edges M.diagram P o).card≤1:=by omega
  exact Finset.card_le_one.mp card i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

end
end DiskCovering.N30.Lower.B17.OneDeep.MixedRim
