module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Balance
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Tips

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity chord_of_pair face_angles layer one_face sector sector_on shellTriangles two_face)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem area_scaled (hu : D.rho<upperRadius) (f : D.Face) : area f upperRadius≤area f D.rho :=
  div_le_div_of_nonneg_left (abs_nonneg _) (by have p:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D; positivity)
    (by have h:=pow_le_pow_left₀ D.radius_nonneg hu.le 2; linarith only [h])

theorem collar (hU : D.rho<upperRadius) (f : D.Face) (h : f∈layer D (Q D) 2) :
    collarBill D f≤0.780 :=
  two_face D 0.55 0.780 (fun _ hx=>single_owner hx)
    (by norm_num [upperRadius,upperRadiusQ]) hU.le h

theorem one_deep_at (w cap : ℝ) (single : ∀ x∈Set.Icc 0 Real.pi, DiskCovering.N30.Lower.B16.StarAngleSupport.faceSupport x+w*x≤cap) (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=1) :
    area f upperRadius+w*sector D (deepSites D.center) f≤cap := by
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp h
  have m : z∈f.val:=(Finset.mem_inter.mp (hz.symm ▸ Finset.mem_singleton_self z)).1
  rw [sector_on,hz,Finset.sum_singleton]
  linarith only [area_scaled D hU f,face_bound D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f m,
    single _ (angle_domain m)]

theorem two_deep_at (w cap : ℝ) (wpos : 0≤w) (single : ∀ x∈Set.Icc 0 Real.pi, DiskCovering.N30.Lower.B16.StarAngleSupport.faceSupport x-w*x≤cap) (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=2) :
    area f upperRadius+w*sector D (deepSites D.center) f≤w*Real.pi+cap := by
  have cnt:=Finset.card_sdiff_add_card_inter f.val (deepSites D.center)
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp (show (f.val\deepSites D.center).card=1 by have:=f.card; omega)
  obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp (hz.symm ▸ Finset.mem_singleton_self z)
  have sub : f.val∩deepSites D.center⊆f.val.erase z:=by
    intro y hy
    obtain ⟨m,s⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_erase.mpr ⟨fun e=>out (e ▸ s),m⟩
  have price:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v=>angleAt v f) sub
    (fun v hv _=>(angle_domain (Finset.mem_erase.mp hv).2).1)
  have split:=Finset.sum_erase_add f.val (fun v=>angleAt v f) mem
  rw [face_angles D f] at split
  rw [sector_on]
  linarith only [area_scaled D hU f,face_bound D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f mem,
    single _ (angle_domain mem),mul_le_mul_of_nonneg_left (show (∑ v∈f.val∩deepSites D.center,angleAt v f)≤Real.pi-angleAt z f by linarith only [price,split]) wpos]

theorem one_deep (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=1) :
    centralBill D f≤1.5555 := one_deep_at D 0.234 1.5555 (fun _ hx=>single_deep hx) hU f h

theorem two_deep (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=2) :
    centralBill D f≤0.234*Real.pi+1.065 :=
  two_deep_at D 0.234 1.065 (by norm_num) (fun _ hx=>opposite_shell hx) hU f h

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem paired_at (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (Z : Finset (Fin M.diagram.m)) {p q C : ℝ}
    (aout : P.vertex i∉Z) (bout : P.vertex (finRotate P.size i)∉Z)
    (count : ((P.insideFace i).val∩Z).card=1)
    (support : ∀ d : ℝ,0≤d → d≤1 → chordCapacity q d+chordCapacity (-p) d≤C) :
    area (P.insideFace i) upperRadius+q*sector M.diagram Z (P.insideFace i)+(area (P.outsideFace i) upperRadius-p*sector M.diagram (Finset.univ\Q M.diagram) (P.outsideFace i))≤C := by
  let D:=M.diagram
  let a:=P.vertex i
  let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i
  let g:=P.outsideFace i
  let O:=Finset.univ\Q D
  have aq : a∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have bq : b∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
  have ao : a∉O:=fun h=>(Finset.mem_sdiff.mp h).2 aq
  have bo : b∉O:=fun h=>(Finset.mem_sdiff.mp h).2 bq
  have oo : P.support i∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>mem_interiorSites.mp h (P.support_outer i)⟩
  have oc : g.val∩O={P.support i}:=by
    rw [P.outside_vertices i]; ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩; exact (h.resolve_left (fun e=>ao (by dsimp only [a]; rw [←e]; exact d))).resolve_left (fun e=>bo (by dsimp only [b]; rw [←e]; exact d))
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),oo⟩
  have gc : (g.val∩O).card=1:=by rw [oc,Finset.card_singleton]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have s:=one_face D q u hU.le (Q:=Z) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩)
  have t:=one_face D (-p) u hU.le (Q:=O) (f:=g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gc⟩)
  have ab:=P.consecutive_ne D.normalizedCover i
  obtain ⟨af,bf⟩:=B16Profile.SixteenProfile.Shell.rim_inside M P i
  have ag : a∈g.val:=by rw [P.outside_vertices]; simp [a]
  have bg : b∈g.val:=by rw [P.outside_vertices]; simp [b]
  rw [chord_of_pair D count ab af bf aout bout] at s
  rw [chord_of_pair D gc ab ag bg ao bo] at t
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  have cap:=support (length (vsub (D.center b) (D.center a))/(2*upperRadius)) (div_nonneg (length_nonneg _) (by positivity))
    ((div_le_one (by positivity)).mpr (by linarith only [hU,rod]))
  change area f upperRadius+q*sector D Z f+(area g upperRadius-p*sector D O g)≤C
  linarith only [cap,s,t]

theorem one_pair (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (count : ((P.insideFace i).val∩deepSites M.diagram.center).card=1) :
    centralBill M.diagram (P.insideFace i)+collarBill M.diagram (P.outsideFace i)≤2.278 :=
  paired_at M P whole i (deepSites M.diagram.center) (p:=0.55) (q:=0.234)
    (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
    (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
    count (fun _ h0 h1=>dss_pair h0 h1)

theorem pure_pair_at (w p cap : ℝ)
    (support : ∀ d : ℝ,0≤d → d≤1 → chordCapacity 0 d+chordCapacity (-p) d≤cap)
    (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (pure : P.insideFace i∈shellTriangles M.diagram) :
    area (P.insideFace i) upperRadius+w*sector M.diagram (deepSites M.diagram.center) (P.insideFace i)+
      (area (P.outsideFace i) upperRadius-p*sector M.diagram (Finset.univ\Q M.diagram) (P.outsideFace i))≤cap := by
  let D:=M.diagram
  let f:=P.insideFace i
  let a:=P.vertex i
  let b:=P.vertex (finRotate P.size i)
  let Z:=f.val\{a,b}
  obtain ⟨af,bf⟩:=B16Profile.SixteenProfile.Shell.rim_inside M P i
  have ab:=P.consecutive_ne D.normalizedCover i
  have chips : ({a,b}:Finset _)⊆f.val:=Finset.insert_subset_iff.mpr ⟨af,Finset.singleton_subset_iff.mpr bf⟩
  have count : (f.val∩Z).card=1:=by
    rw [Finset.inter_eq_right.mpr (by exact Finset.sdiff_subset : Z⊆f.val)]
    dsimp [Z]; rw [Finset.card_sdiff_of_subset chips,f.card,Finset.card_pair ab]
  have free : f.val∩deepSites D.center=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z h
    obtain ⟨m,d⟩:=Finset.mem_inter.mp h
    exact (Finset.mem_sdiff.mp d).2 ((Finset.mem_filter.mp pure).2 m))
  have price:=paired_at M P whole i Z (p:=p) (q:=0) (fun h=>(Finset.mem_sdiff.mp h).2 (by simp [a]))
    (fun h=>(Finset.mem_sdiff.mp h).2 (by simp [b])) count support
  change area f upperRadius+w*sector D (deepSites D.center) f+_≤_
  rw [sector_on,free,Finset.sum_empty,mul_zero,add_zero]
  simpa only [mul_zero,zero_mul,add_zero] using price

theorem pure_pair (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (pure : P.insideFace i∈shellTriangles M.diagram) :
    centralBill M.diagram (P.insideFace i)+collarBill M.diagram (P.outsideFace i)≤2.052 :=
  pure_pair_at M P 0.234 0.55 2.052 (fun _ h0 h1=>ear_pair h0 h1) whole i pure

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
