module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Exit
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.Rim
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.B16Profile.SixteenProfile.LabelBalance
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- A four-valent vertex on the central triangle receives one DSS and all
three of its remaining angles are on actual residual faces. -/
theorem triangle_five (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center) (x : Fin M.diagram.m) (xt : x∈t.val) :
    5≤(neighbors M.diagram.center x).card:=by
  let D:=M.diagram;let Z:=deepSites D.center
  have dx : x∈Z:=by rw [deep] at xt; exact xt
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let W:=R.W
  let S:=residue M P W
  let A:=fun v=>if v=x then (2.773:ℝ) else 2.099
  let w:=fun v=>if v=x then (0.664:ℝ) else 0
  have cost₁ : PairPaid 0.664 2.773:=by
    simpa only [Rat.cast_ofScientific] using paid 0.664 2.773 (by native_decide) (by native_decide)
  have cost₀ : PairPaid 0 2.099:=by
    simpa only [Rat.cast_zero,Rat.cast_ofScientific] using paid 0 2.099 (by native_decide) (by native_decide)
  have joint (v : Fin D.m) (_ : v∈Z) : PairPaid (w v) (A v):=by
    by_cases hit : v=x
    · simpa [w,A,hit] using cost₁
    · simpa [w,A,hit] using cost₀
  have ledger:=price M P hk hb whole R w A joint
  have floor:=need M P hm hb two whole w
  have weights : ∑v∈Z,w v=0.664:=by simp only [w,Finset.sum_ite_eq',ite_eq_left dx]
  rw [weights] at floor
  have total:=owner_partition M.diagram;change M.diagram.B + (Q M.diagram).card = M.diagram.m at total;rw [←whole] at total
  have count : (originalBlock M.root).card=12:=by omega
  have four : S.card=4:=by dsimp only [S]; rw [Classification.EighteenFan.residue_eq R free];exact Classification.EighteenEar.residual_four M P hk hb.le whole count
  have small:=Classification.EighteenFan.triangle_charge M P hk hb hm whole t deep x xt R
  have incid:=incidence_of_injective M P W (Classification.EighteenFan.faithful R whole free) dx
  by_contra! bad
  have lo:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have b4 : (neighbors M.diagram.center x).card=4:=by dsimp only [D] at lo;omega
  have one : (fiber M P W x).card=1:=by dsimp only [W];omega
  have three : (S.filter (fun f=>x∈f.val)).card=3:=by dsimp only [S];omega
  have nc : Fintype.card (Index M P)=9:=by
    change Fintype.card {j : Fin P.size // j∉Classification.B16Profile.SixteenProfile.Shell.tips M P}=9
    rw [Fintype.card_subtype_compl (fun j=>j∈Classification.B16Profile.SixteenProfile.Shell.tips M P),R.no_tip,Fintype.card_coe,Finset.card_empty,
      Fintype.card_fin,Nat.sub_zero,hk]
  have group (j : Index M P) : A (W.apex j)=2.099+(if j∈fiber M P W x then (0.674:ℝ) else 0):=by
    by_cases h : W.apex j=x <;> simp [A,fiber,h];norm_num
  have fees : (∑j,A (W.apex j))=9*2.099+0.674:=by
    simp only [group,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,
      Finset.card_univ,nc,one,nsmul_eq_mul,Nat.cast_one,Nat.cast_ofNat,one_mul]
  have line (f : D.Face) : core D w f≤1.2991+(if f∈S.filter (fun f=>x∈f.val) then (0.788:ℝ) else 0)
      ∨ f∉S:=by
    by_cases ins : f∈S
    · left
      have eq : core D w f=area f upperRadius+0.664*angleAt x f:=by
        simp only [core,w,ite_mul,zero_mul,Finset.sum_ite_eq']
        have dx' : x∈deepSites D.center:=dx
        rw [ite_eq_left dx']
      rw [eq]
      by_cases here : x∈f.val
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨ins,here⟩)]
        have val:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=0.664) (C:=2.087) (s:=0.664) (cap:=2.087) (by norm_num) (by norm_num) (by native_decide) (angle_domain here)
        linarith only [val,Classification.B17Profile.Marked.SeventeenProfile.scaled_face D (D.rho_lt.trans radius_lt_upperRadius).le f here]
      · have notMem : f∉S.filter (fun g=>x∈g.val):=fun h=>here (Finset.mem_filter.mp h).2
        rw [ite_eq_right notMem,show angleAt x f=0 by simp [angleAt,here],mul_zero,add_zero,add_zero]
        linarith only [TwoEars.Fan.Single.flat_single (angle_domain (f.labels_mem 0)),
          Classification.B17Profile.Marked.SeventeenProfile.scaled_face D (D.rho_lt.trans radius_lt_upperRadius).le f (f.labels_mem 0)]
    · exact Or.inr ins
  have bill:=Finset.sum_le_sum (s:=S) (fun f h=>(line f).resolve_right (fun no=>no h))
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.sum_const,nsmul_eq_mul,four,three,Nat.cast_ofNat] at bill
  rw [fees] at ledger
  linarith only [ledger,bill,floor,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
