module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ObtuseLedger
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.ObtuseLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open scoped BigOperators
noncomputable section

private theorem short_cap {d : ℝ} (d0 : 0≤d) (d1 : d≤1) (small : Real.arcsin d≤0.65) :
    chordCapacity (1/2) d+chordCapacity (-(1/2)) d<2.189:=by
  let a:=Real.arcsin d;let c:=Real.sqrt (1-d^2)
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr d0
  have top : a≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sine : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have cos : Real.cos a=c:=Real.cos_arcsin d
  have value (k b : ℚ) (inside : |k|≤7) (cost : (Exact.Interval.RationalTrig.sinRadianBounds k).2≤b) : Real.sin (k:ℝ)≤(b:ℝ):=
    (Exact.Interval.RationalTrig.sinRadian_enclosed k inside).2.trans (Rat.cast_le.mpr cost)
  have lo:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤a by linarith only [Real.pi_pos,a0])
    (show 0.65≤Real.pi/2 by linarith only [Real.pi_gt_d6]) small
  have hi:=Real.sin_le_sin_of_le_of_le_pi_div_two (show -(Real.pi/2)≤2*a by linarith only [Real.pi_pos,a0])
    (show 1.3≤Real.pi/2 by linarith only [Real.pi_gt_d6]) (show 2*a≤1.3 by linarith only [small])
  have p:=value 0.65 0.606 (by norm_num) (by native_decide)
  have r:=value 1.3 0.965 (by norm_num) (by native_decide)
  norm_num only [Rat.cast_ofScientific] at p r
  rw [Real.sin_two_mul,sine,cos] at hi
  rw [sine] at lo
  have ac : 0≤d*c:=mul_nonneg d0 (Real.sqrt_nonneg _)
  change max (d*(1+c)+(1/2)*a) (d*(1-c)+(1/2)*(Real.pi-a))+
    max (d*(1+c)+(-(1/2))*a) (d*(1-c)+(-(1/2))*(Real.pi-a))<2.189
  rw [max_eq_left (by linarith only [ac,top] : d*(1-c)+(-(1/2))*(Real.pi-a)≤d*(1+c)+(-(1/2))*a),←max_add_add_right]
  apply max_lt
  · linarith only [lo,p,hi,r]
  · by_cases t : a≤0.6
    · have h:=Real.sin_le a0;rw [sine] at h
      linarith only [h,t,Real.pi_lt_d6]
    · linarith only [lo,p,le_of_not_ge t,Real.pi_lt_d6]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The lower area estimates concern each actual triangle of the two-face
pair, before replacing either triangle by its chord capacity. -/
theorem face_bounds (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=9) (t : M.diagram.Face)
    (center : t.val=deepSites M.diagram.center) (i : Fin P.size) :
    let D:=M.diagram;let f:=P.insideFace i;let g:=P.outsideFace i
    let deep:=sector D (deepSites D.center) f
    0.65<deep ∧ 0.65<angleAt (P.support i) g ∧ 0.63<area g upperRadius ∧
      0.11<area f upperRadius ∧ (deep≤Real.pi/2 → 0.42<area f upperRadius):=by
  let D:=M.diagram;let a:=P.vertex i;let b:=P.vertex (finRotate P.size i)
  let f:=P.insideFace i;let g:=P.outsideFace i;let O:=Finset.univ\Q D;let Z:=deepSites D.center
  have free:=Classification.EighteenEar.no_shell_face M P hk hb.le whole
  obtain ⟨R⟩:=Classification.EighteenFan.original M P hk whole free
  let j:Classification.B16Profile.SixteenProfile.Rim.Index M P:=⟨i,by rw [R.no_tip];simp⟩
  have count : (f.val∩Z).card=1:=by change ((P.insideFace j.val).val∩Z).card=1;rw [←R.inner j,Classification.B16Profile.SixteenProfile.Rim.inner_deep M P R.W j,Finset.card_singleton]
  have aq : a∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1
  have bq : b∈Q D:=whole ▸ (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).1
  have ao : a∉O:=fun h=>(Finset.mem_sdiff.mp h).2 aq
  have bo : b∉O:=fun h=>(Finset.mem_sdiff.mp h).2 bq
  have oo : P.support i∈O:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>mem_interiorSites.mp h (P.support_outer i)⟩
  have oc : g.val∩O={P.support i}:=by
    rw [P.outside_vertices i]; ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h,d⟩
      exact (h.resolve_left (fun e=>ao (by dsimp only [a]; rw [← e]; exact d))).resolve_left
        (fun e=>bo (by dsimp only [b]; rw [← e]; exact d))
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl),oo⟩
  have gc : (g.val∩O).card=1:=by rw [oc,Finset.card_singleton]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ab:=P.consecutive_ne D.normalizedCover i
  obtain ⟨af,bf⟩:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i
  have ag : a∈g.val:=by rw [P.outside_vertices];simp [a]
  have bg : b∈g.val:=by rw [P.outside_vertices];simp [b]
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  have az (k : Fin P.size) : P.vertex k∉Z:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem k)).2
  have fch : normalizedChord D upperRadius Z f=d:=chord_of_pair D count ab af bf (az i) (az _) upperRadius
  have gch : normalizedChord D upperRadius O g=d:=chord_of_pair D gc ab ag bg ao bo upperRadius
  have fo:=one_face D (1/2) u hU.le (Q:=Z) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩)
  have go:=one_face D (-(1/2)) u hU.le (Q:=O) (f:=g) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gc⟩)
  rw [fch] at fo;rw [gch] at go
  have need:=pair_floor M P hm hb two whole hk t center i
  change 2.189≤area f upperRadius+(1/2)*sector D Z f+(area g upperRadius-(1/2)*sector D O g) at need
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f bf) (D.witness_rods f af)
  change length (vsub (D.center b) (D.center a))≤2*D.rho at rod
  have angle : 0.65<Real.arcsin d:=by
    by_contra! bad
    have no:=short_cap (d:=d) (by dsimp only [d]; exact div_nonneg (length_nonneg _) (by linarith only [u]))
      ((div_le_one (by linarith only [u])).mpr (by linarith only [hU,rod])) bad
    linarith only [need,fo,go,no]
  have h:=single_aperture D u hU.le count
  have k:=single_aperture D u hU.le gc
  rw [fch] at h;rw [gch] at k
  have eq : sector D O g=angleAt (P.support i) g:=by rw [sector_on,oc,Finset.sum_singleton]
  have deepPaid:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D (1/2) 1.874
    (fun _ hx=>Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=1/2) (C:=1.874) (by norm_num) (by norm_num) (by native_decide) hx) hU f count
  have layerG : g∈layer D (Q D) 2:=by
    have out : Finset.image P.outsideFace Finset.univ = layer D (Q D) 2 :=
      (Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole).trans (by rw [whole])
    rw [←out]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have shellPaid:=two_face D (1/2) 0.8224 (fun _ hx=>by linarith only [half_support hx]) u hU.le
    layerG
  have areaMax:=Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le g (g.labels_mem 0)
  have single:=TwoEars.Fan.Single.flat_single (angle_domain (g.labels_mem 0))
  change area f upperRadius+(1/2)*sector D Z f≤1.874 at deepPaid
  change area g upperRadius-(1/2)*sector D O g≤0.8224 at shellPaid
  refine ⟨angle.trans_le h.1,eq ▸ angle.trans_le k.1,?_,?_,?_⟩
  · linarith only [angle,k.1,deepPaid,need]
  · linarith only [angle,h.2,need,shellPaid,Real.pi_lt_d6]
  · intro acute
    linarith only [angle,k.1,acute,areaMax,single,need,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath
