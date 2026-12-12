module

public import DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
public import DiskCovering.Exact.Interval.QuadraticCircleCap
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
meta import DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
meta import DiskCovering.Exact.Interval.QuadraticCircleCap
meta import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps DiskCovering.Geometry.Circle.CircleDiskCapacity DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators
noncomputable section

namespace SupportCount

private theorem u_pos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]

private theorem free_width {x : ℝ} (bounds : 1≤x ∧ x≤5) :
    width 2.58 1 x≤0.4/Real.pi:=by
  have b : Exact.Interval.Contains ⟨1,5⟩ x:=by simpa [Exact.Interval.Contains] using bounds
  have h:=Exact.Interval.QuadraticCircleCap.sound (radius:=129/50) (angle:=2/5) (box:=⟨1,5⟩) (by native_decide) b
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  change Real.arccos ((x^2+2.58^2-1^2)/(2*x*2.58))≤0.4
  calc
    _=Real.arccos ((((129/50:ℚ):ℝ)^2+x^2-1)/(2*((129/50:ℚ):ℝ)*x)):=by
      congr 1
      push_cast
      field_simp [show x≠0 by linarith [bounds.1]]; ring
    _≤_:=by convert h using 1; norm_num

private theorem shared_width {x : ℝ} (bounds : 3.57≤x ∧ x≤5) :
    width 2.58 3 x≤1/Real.pi:=by
  have b : Exact.Interval.Contains ⟨119/100,2⟩ (x/3):=by
    norm_num [Exact.Interval.Contains];constructor <;> linarith [bounds.1,bounds.2]
  have h:=Exact.Interval.QuadraticCircleCap.sound (radius:=43/50) (angle:=1) (box:=⟨119/100,2⟩) (by native_decide) b
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  change Real.arccos ((x^2+2.58^2-3^2)/(2*x*2.58))≤1
  calc
    _=Real.arccos ((((43/50:ℚ):ℝ)^2+(x/3)^2-1)/(2*((43/50:ℚ):ℝ)*(x/3))):=by
      congr 1
      push_cast
      field_simp [show x≠0 by linarith [bounds.1]]; ring
    _≤_:=by simpa using h

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def supported (o : Fin M.diagram.B) : Finset (Fin P.size) :=
  Finset.univ.filter (fun i=>0<DiskCovering.N30.Lower.B17.OneDeep.GroupWindow.legs M.diagram P o i)

private theorem bound_length (i : Fin M.diagram.m) : length (scaledSite M.diagram i)≤5:=by
  have wall:=M.diagram.radial_wall i
  have le:=length_le_of_sq_le (by norm_num : (0:ℝ)≤1)
    (by nlinarith only [wall,sq_nonneg M.diagram.rho] : sqNorm (M.diagram.center i)≤1^2)
  rw [scaledSite,length_vsmul_nonneg _ _ (inv_nonneg.mpr u_pos.le)]
  norm_num [upperRadius,upperRadiusQ] at *
  linarith only [le]

private theorem shell_lower (i : Fin P.size) : 1≤length (scaledSite M.diagram (P.vertex i)):=by
  have far:=shell_far M.diagram.covering (Finset.mem_inter.mp (P.vertex_mem i)).2
  have u:=M.diagram.rho_lt.trans radius_lt_upperRadius
  rw [scaledSite,length_vsmul_nonneg _ _ (inv_nonneg.mpr u_pos.le)]
  norm_num [upperRadius,upperRadiusQ] at u ⊢
  linarith only [far,u]

theorem owner_lower (o : Fin M.diagram.B) : 3.57≤length (scaledSite M.diagram (M.diagram.boundary.owner o)):=by
  have far:=boundary_center_far M.diagram.covering (M.diagram.boundary.owner_boundary o)
  have u:=M.diagram.rho_lt.trans radius_lt_upperRadius
  rw [scaledSite,length_vsmul_nonneg _ _ (inv_nonneg.mpr u_pos.le)]
  norm_num [upperRadius,upperRadiusQ] at u ⊢
  linarith only [far,u]

private theorem rim_covers {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (a : ℝ) :
    ∃ i,sqDist (vsmul 2.58 (boundaryPoint a)) (scaledSite M.diagram (P.vertex i))≤1^2:=by
  let D:=M.diagram
  let p:=vsmul (2.58*upperRadius) (boundaryPoint a)
  have u:=D.rho_lt.trans radius_lt_upperRadius
  have plen : length p=2.58*upperRadius:=DiskCovering.Geometry.CentralPatch.DiskRayCone.length_positive_ray (mul_pos (by norm_num) u_pos) _
  have cap : p∈centralDisk (1-2*D.rho):=by
    change sqNorm p≤(1-2*D.rho)^2
    rw [←length_sq,plen]
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num) u_pos.le)
    norm_num [upperRadius,upperRadiusQ] at u ⊢
    linarith only [u]
  obtain ⟨v,hin,leg⟩:=M.autonomous cap
  have sh : v∈shellSites D.center:=by
    by_contra ns
    have deep : v∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root hin,ns⟩
    rw [single,Finset.mem_singleton] at deep
    have ecc:=Classification.ProtectedCore.eccentricity D u single
    have tri:=length_vsub_triangle p (D.center v) (0,0)
    rw [length_vsub_zero,length_vsub_zero,plen] at tri
    have rod:=length_le_radius_of_sqDist_le D.radius_nonneg leg
    rw [deep] at tri rod
    norm_num [upperRadius,upperRadiusQ] at u tri ecc
    linarith only [tri,rod,ecc,u]
  obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨hin,sh⟩ :
    v∈Finset.univ.image P.vertex)
  have e : vsmul upperRadius⁻¹ p=vsmul 2.58 (boundaryPoint a):=by
    ext <;> dsimp [p,vsmul] <;> field_simp [u_pos.ne']
  refine ⟨i,?_⟩
  rw [eq,←e,scaledSite,DiskCovering.Geometry.CentralPatch.DiskRayCone.sqDist_smul]
  calc
    _≤upperRadius⁻¹^2*upperRadius^2:=mul_le_mul_of_nonneg_left
      (leg.trans (pow_le_pow_left₀ D.radius_nonneg u.le 2)) (sq_nonneg _)
    _=1^2:=by field_simp [u_pos.ne']

/-- At least six shell disks have neither rim edge supported by the specified
owner.  All the other shell disks pay through a single radius-three cap. -/
theorem six_free {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B) :
    6≤((supported M P o)ᶜ).card:=by
  let D:=M.diagram
  let S:=(supported M P o)ᶜ
  let Ow:=scaledSite D (D.boundary.owner o)
  let shell (i : Fin P.size):=scaledSite D (P.vertex i)
  let site : Option (↥S)→Point:=Option.elim' Ow (fun i=>shell i.val)
  let rad : Option (↥S)→ℝ:=Option.elim' 3 (fun _=>1)
  let fee (v : Option (↥S)):=width 2.58 (rad v) (length (site v))
  have pos : ∀ v,0<length (site v):=by
    rintro (_|i)
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3.57) (owner_lower M o)
    · exact lt_of_lt_of_le zero_lt_one (shell_lower M P i.val)
  have demand : 1≤∑ v,fee v:=by
    apply DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (center:=fun v=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center (site v))
      (width:=fee) (fun v=>DiskCovering.Geometry.CentralPatch.DiskRayCone.center_mem _) (fun v=>width_mem _ _ _)
    intro a _
    let p:=vsmul 2.58 (boundaryPoint a)
    obtain ⟨i,good⟩:=rim_covers M P single a
    by_cases e : i∈S
    · exact ⟨some ⟨i,e⟩,disk_footprint (by norm_num : (0:ℝ)<2.58) (pos (some ⟨i,e⟩)) good⟩
    · have inside : i∈supported M P o:=by simpa only [S,Finset.mem_compl,not_not] using e
      have shared:=DiskCovering.N30.Lower.B17.OneDeep.GroupWindow.owner_rod D P i o (Finset.mem_filter.mp inside).2
      have close:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) good
      have tri:=length_vsub_triangle p (shell i) Ow
      have leg : length (vsub p Ow)≤3:=by
        dsimp only [p,shell,Ow,D] at tri ⊢
        dsimp only [D] at shared
        linarith only [shared,close,tri]
      have sq : sqDist p Ow≤3^2:=by
        change sqNorm (vsub p Ow)≤3^2
        simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) leg 2
      exact ⟨none,disk_footprint (by norm_num : (0:ℝ)<2.58) (pos none) sq⟩
  have ordinary : (∑ i : ↥S,fee (some i))≤(S.card:ℝ)*(0.4/Real.pi):=by
    calc
      _≤∑ _ : ↥S,0.4/Real.pi:=Finset.sum_le_sum fun i _=>free_width ⟨shell_lower M P i.val,bound_length M _⟩
      _=_:=by simp
  have common : fee none≤1/Real.pi:=shared_width ⟨owner_lower M o,bound_length M _⟩
  rw [Fintype.sum_option] at demand
  by_contra! small
  have card : (S.card:ℝ)≤5:=by
    change S.card<6 at small
    exact_mod_cast (show S.card≤5 by omega)
  have b:=mul_le_mul_of_nonneg_right card (show 0≤0.4/Real.pi by positivity)
  have le : (1:ℝ)≤(1+5*0.4)/Real.pi:=by
    rw [add_div,mul_div_assoc];linarith only [demand,ordinary,common,b]
  exact (not_le.mpr Real.pi_gt_three) (by linarith only [(le_div_iff₀ Real.pi_pos).mp le])

end SupportCount

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Every nonempty set of edges supported by one physical owner is a proper
subgraph of the rim cycle and uses at least one more vertex than edge. -/
theorem owner_edge_budget {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z})
    (hk : 7≤P.size) (o : Fin M.diagram.B) : (B16.OneDeep.edges M.diagram P o).card+7≤P.size:=by
  let D:=M.diagram
  let A:=B16.OneDeep.edges D P o
  let S:=SupportCount.supported M P o
  have free:=SupportCount.six_free M P single o
  have split : S.card+(Sᶜ).card=P.size:=by simp
  have ends (i : Fin P.size) (hi : i∈A) : i∈S ∧ finRotate P.size i∈S:=by
    have h : owner D P i=o:=(Finset.mem_filter.mp hi).2
    dsimp only [D] at h
    have cancel : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P (finRotate P.size i)=i:=(finRotate P.size).symm_apply_apply i
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [GroupWindow.legs,h]⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [GroupWindow.legs,cancel,h]; simp⟩
  rcases A.eq_empty_or_nonempty with empty|⟨i,hi⟩
  · change A.card+7≤P.size
    simpa only [empty,Finset.card_empty,zero_add] using hk
  have sub : A⊆S:=fun j hj=>(ends j hj).1
  have proper : A≠S:=by
    intro eq
    have all:=DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.rotate_predicate_complete (fun j=>j∈A)
      (fun j hj=>eq.symm ▸ (ends j hj).2) i hi
    have univ : S=Finset.univ:=Finset.eq_univ_of_forall (fun j=>eq ▸ all j)
    change 6≤(Sᶜ).card at free
    simp [univ] at free
  have strict:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,proper⟩)
  change 6≤(Sᶜ).card at free
  change A.card+7≤P.size
  omega

end
end DiskCovering.N30.Lower.B17.OneDeep
