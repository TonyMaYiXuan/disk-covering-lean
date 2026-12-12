module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.AllAcute
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Exterior
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ticks
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.AllAcute
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Exterior
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ticks

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B17Profile.Six.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan Classification.B16Profile.SixteenProfile.LabelBalance Classification.B16Profile.SixteenProfile.Rim B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem receiver_prices : Ring.grid 4200 5000 0 0 0 0 46066000000=true ∧
    Ring.grid 4200 (-5000) 0 0 0 0 26822000000=true:=by native_decide

private theorem receiver_bill {n : ℕ} {b : ℝ} (D : RadialStrictVoronoiCover n b)
    (hU : D.rho<upperRadius) (f : D.Face) {x y : Fin D.m} (xy : x≠y) (xf : x∈f.val) (yf : y∈f.val)
    (u cap : ℤ) (cert : Ring.grid 4200 u 0 0 0 0 cap=true)
    (base : max (Ring.rate 4200) (max (Ring.rate u) 0)*Real.pi≤Ring.money cap) :
    area f upperRadius+0.42*angleAt x f+Ring.rate u*angleAt y f≤Ring.money cap+0.00021:=by
  obtain ⟨z,zf,zx,zy⟩:=face_exists_third_label f x y
  have zero : Ring.rate 0=0:=by norm_num [Ring.rate]
  have err : 0≤Ring.error 192 0 0 0:=by dsimp only [Ring.error];positivity
  have cap0 : max (Ring.rate 4200) (max (Ring.rate u) (Ring.rate 0))*Real.pi≤
      Ring.money cap+Ring.error 192 (Ring.rate 0) (Ring.rate 0) (Ring.rate 0):=by rw [zero];linarith only [base,err]
  have a:=Ring.face_price D hU f xf yf zf xy zx.symm zy.symm 192 (by decide) _ _ _ _ _ _ _ cap0
    (fun i j h eq=>Ring.grid_sound cert eq)
  have hi:=pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  norm_num only [zero,zero_mul,add_zero,zero_div] at a
  have lim : Ring.error 192 0 0 0≤0.00021:=by norm_num [Ring.error];linarith only [hi]
  have eq : Ring.rate 4200=0.42:=by norm_num [Ring.rate]
  rw [eq] at a
  linarith only [a,lim]

private theorem shell_bill (whole : originalBlock M.root=Q M.diagram) (free : shellTriangles M.diagram=∅)
    (j s : Fin P.size) (onEdge : s=j ∨ s=finRotate P.size j) :
    let S:=P.vertex s;let f:=P.insideFace j;let g:=P.outsideFace j
    DiskCovering.N30.Lower.B18.OriginalEars.deepBill M.diagram f+collarDue M.diagram g+0.42*(angleAt S f+angleAt S g)≤2.304+1.342:=by
  let D:=M.diagram;let Z:=deepSites D.center;let S:=P.vertex s
  let f:=P.insideFace j;let g:=P.outsideFace j
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨x,xd,labels⟩:=Classification.B17Profile.Path.SeventeenProfile.third M P whole free j
  have off (i : Fin P.size) : P.vertex i∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2
  have one : f.val∩Z={x}:=by
    rw [show f.val=_ from labels];ext v
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,hz⟩;exact (h.resolve_left (fun e=>off _ (e ▸ hz))).resolve_left (fun e=>off _ (e ▸ hz))
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),xd⟩
  have deep : sector D Z f=angleAt x f:=by rw [sector_on,one,Finset.sum_singleton]
  let k:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex D.boundary P j
  have owner : P.support j=O D k:=(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P j).symm
  have sq : S∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem s)).1
  have sf : S∈f.val:=by change P.vertex s∈f.val;rcases onEdge with e|e <;> rw [e,show f.val=_ from labels] <;> simp
  have sg : S∈g.val:=by change P.vertex s∈(P.outsideFace j).val;rcases onEdge with e|e <;> rw [e,P.outside_vertices] <;> simp
  have xf : x∈f.val:=by rw [show f.val=_ from labels];simp
  have rg : O D k∈g.val:=by rw [P.outside_vertices,owner];simp
  have a:=receiver_bill D hU f (show S≠x from fun h=>off s (by dsimp only [S] at h; exact h.symm ▸ xd)) sf xf 5000 46066000000 receiver_prices.1
    (by norm_num [Ring.rate,Ring.money];linarith only [Real.pi_lt_d6])
  have b:=receiver_bill D hU g (show S≠O D k from fun h=>out D k (h ▸ sq)) sg rg (-5000) 26822000000 receiver_prices.2
    (by norm_num [Ring.rate,Ring.money];linarith only [Real.pi_lt_d6])
  norm_num [Ring.rate,Ring.money] at a b
  change area f upperRadius+(1/2)*sector D Z f+(area g upperRadius-(1/2)*sector D (Finset.univ\Q D) g)+_≤_
  rw [deep,TwoEars.Fan.Single.outer_corner M P j k owner]
  linarith only [a,b]

/-- Each of the six shell vertices strictly inside a three-edge deep fan
actually receives an original SOO triangle. -/
theorem private_receives (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (R : Classification.B17Profile.Six.SeventeenProfile.Regular M P hk)
    (k : Fin 9) (away : ∀v : Fin 3,k≠Classification.B17Profile.Six.SeventeenProfile.boundaryIndex v) :
    1≤width M P whole (Classification.TwoFanTours.index hk R.base k):=by
  let D:=M.diagram;let I:=Classification.TwoFanTours.index hk R.base
  let s:=I k;let j:=I ((finRotate 9).symm k)
  let S:=P.vertex s;let T:=B15.PositiveCells.ShellFan.star M P whole s
  have next : finRotate P.size j=s:=by dsimp only [j, I]; rw [←Classification.TwoFanTours.index_next, Equiv.apply_symm_apply]
  have js : j≠s:=by
    intro e
    exact P.consecutive_ne D.normalizedCover j (congrArg P.vertex (e.trans next.symm))
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨t,_,center⟩:=R.central
  have low:=two_pair_floor M P hm hb two whole hk t center j s js
  have payJ:=shell_bill M P whole free j s (Or.inr next.symm)
  have payS:=shell_bill M P whole free s s (Or.inl rfl)
  by_contra! zero
  have three:=length_three M P whole s
  change T.length-3<1 at zero
  let O':=Finset.univ.image T.face
  let K:Finset D.Face:={P.insideFace j,P.insideFace s}
  let G:Finset D.Face:={P.outsideFace j,P.outsideFace s}
  have outer (a : Fin P.size) (onEdge : s=a ∨ s=finRotate P.size a) : P.outsideFace a∈O':=by
    have notSub : ¬(P.outsideFace a).val⊆originalBlock M.root:=by
      intro sub
      have sup:=sub (show P.support a∈(P.outsideFace a).val by rw [P.outside_vertices];simp)
      exact mem_interiorSites.mp (Eq.mp (congrArg (P.support a ∈ ·) whole) sup) (P.support_outer a)
    have h : S∈(P.outsideFace a).val:=by change P.vertex s∈_;rcases onEdge with e|e <;> rw [e,P.outside_vertices] <;> simp
    obtain ⟨a',eq⟩:=T.face_complete _ notSub h
    exact Finset.mem_image.mpr ⟨a',Finset.mem_univ _,eq⟩
  have nj:=Classification.B17Profile.Path.SeventeenProfile.inside_injective M P whole free
  have ng:=rim_faces_injective M P
  have actual : G=O':=by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (outer j (Or.inr next.symm))
      (Finset.singleton_subset_iff.mpr (outer s (Or.inl rfl))))
    dsimp only [O', G]
    rw [Finset.card_image_of_injective _ T.face.injective, Finset.card_univ, Fintype.card_fin, Finset.card_pair (ng.ne js)]
    omega
  have dis : Disjoint K G:=by
    rw [actual]
    apply Finset.disjoint_left.mpr
    intro f hK hO
    obtain ⟨v,_,e⟩:=Finset.mem_image.mp hO
    rcases Finset.mem_insert.mp hK with h|h
    · exact T.face_allowed v ((e.trans h).symm ▸ P.inside_subset j)
    · exact T.face_allowed v ((e.trans (Finset.mem_singleton.mp h)).symm ▸ P.inside_subset s)
  have sub : B16.StarFaceGeometry.star D.center S⊆K∪G:=by
    intro f h
    have hit:=(mem_star _ _).mp h
    by_cases ins : f.val⊆originalBlock M.root
    · have a:=private_core M P hm hb whole hk R k away f ((core_iff D f).mpr (Eq.mp (congrArg (f.val ⊆ ·) whole) ins)) hit
      exact Finset.mem_union_left _ (Finset.mem_insert.mpr (a.symm.imp_right Finset.mem_singleton.mpr))
    · obtain ⟨b,eq⟩:=T.face_complete f ins hit
      exact Finset.mem_union_right _ (actual.symm ▸ Finset.mem_image.mpr ⟨b,Finset.mem_univ _,eq⟩)
  have full:=all_angles D.normalizedCover (mem_interiorSites.mp (Eq.mp (congrArg (S ∈ ·) whole) (Finset.mem_inter.mp (P.vertex_mem s)).1)) sub
  rw [Finset.sum_union dis] at full; dsimp only [K, G] at full; rw [Finset.sum_pair (nj.ne js), Finset.sum_pair (ng.ne js)] at full
  linarith only [low,payJ,payS,full,Real.pi_gt_d6]

theorem private_receivers (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9)
    (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center) :
    ∃R : Classification.B17Profile.Six.SeventeenProfile.Regular M P hk,∀k : Fin 9,(∀v : Fin 3,k≠Classification.B17Profile.Six.SeventeenProfile.boundaryIndex v) →
      1≤width M P whole (Classification.TwoFanTours.index hk R.base k):=by
  obtain ⟨R⟩:=regular M P hm hb two whole hk t center
  exact ⟨R,private_receives M P hm hb two whole hk R⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
