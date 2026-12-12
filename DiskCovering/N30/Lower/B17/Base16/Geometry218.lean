module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
meta import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N30.Lower.B16.StarAngleSupport
meta import DiskCovering.N30.Lower.B17.Base16.Geometry203
public import DiskCovering.N30.Lower.B17.Base16.Geometry213
meta import DiskCovering.N30.Lower.B17.Base16.Geometry213
public import DiskCovering.N30.Lower.B17.Base16.Geometry217
meta import DiskCovering.N30.Lower.B17.Base16.Geometry217
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.B17Profile.ChordCapacity
meta import DiskCovering.N30.Lower.Classification.B17Profile.ChordCapacity
public import DiskCovering.N30.Lower.Classification.StarDegreeBudget
meta import DiskCovering.N30.Lower.Classification.StarDegreeBudget
public import DiskCovering.N30.Lower.Classification.TwoFanEars
meta import DiskCovering.N30.Lower.Classification.TwoFanEars
public import Mathlib.Data.Finset.Powerset
meta import Mathlib.Data.Finset.Powerset

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.DeepEuler
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchEuler
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)

private theorem labels (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.LabelConnected (src (c:=M.diagram.center) (Q:=deepSites M.diagram.center)) dst := by
  intro x hx u v
  let A:=(deepSites M.diagram.center).filter (fun i=>∃h:i∈deepSites M.diagram.center,x ⟨i,h⟩=x u)
  have step {j k:Vertex (deepSites M.diagram.center)} (edge:VoronoiAdjacent M.diagram.center j.val k.val) : x j=x k := by
    let e:PatchEdge M.diagram.center (deepSites M.diagram.center):=⟨edgeOfAdjacent edge,by
      simp only [edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff];exact ⟨j.property,k.property⟩⟩
    have ja:j.val∈e.val.val:=by simp [e,edgeOfAdjacent]
    have kb:k.val∈e.val.val:=by simp [e,edgeOfAdjacent]
    rcases (e.val.mem_iff j.val).mp ja with a|a <;> rcases (e.val.mem_iff k.val).mp kb with b|b
    · rw [show j=src e from Subtype.ext a,show k=src e from Subtype.ext b]
    · rw [show j=src e from Subtype.ext a,show k=dst e from Subtype.ext b];exact hx e
    · rw [show j=dst e from Subtype.ext a,show k=src e from Subtype.ext b];exact (hx e).symm
    · rw [show j=dst e from Subtype.ext a,show k=dst e from Subtype.ext b]
  have full:A=deepSites M.diagram.center:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.connected M hm hb A (Finset.filter_subset _ _) ⟨u.val,
    Finset.mem_filter.mpr ⟨u.property,u.property,rfl⟩⟩ (by
      intro j hj k hk ad
      obtain ⟨_,jQ,same⟩:=Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hk,hk,(step (j:=⟨j,jQ⟩) (k:=⟨k,hk⟩) ad).symm.trans same⟩)
  have member:v.val∈A:=full.symm ▸ v.property
  obtain ⟨_,_,same⟩:=Finset.mem_filter.mp member
  exact same.symm

/-- Cycles on the connected deep graph fill inside the actual deep set:
every shell label has an owner route outside the filling. -/
theorem balance (hm:M.diagram.m=30) (hb:M.diagram.B=16) (nonempty:((deepSites M.diagram.center).Nonempty)) :
    (faceSets M.diagram.center (deepSites M.diagram.center)).card+((deepSites M.diagram.center).card)=(edges M.diagram.center (deepSites M.diagram.center)).card+1 := by
  obtain ⟨w,hw⟩:=nonempty
  let : Nonempty (Vertex (deepSites M.diagram.center)):=⟨⟨w,hw⟩⟩
  let hends:∀e:Edge M.diagram.center,e.val⊆deepSites M.diagram.center → e.src∈deepSites M.diagram.center ∧ e.dst∈deepSites M.diagram.center:=
    fun e he=>⟨he (e.labels_mem 0),he (e.labels_mem 1)⟩
  have conn:DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.LabelConnected
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.restrictedSrc DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst (fun v=>v∈deepSites M.diagram.center) (fun e:Edge M.diagram.center=>e.val⊆deepSites M.diagram.center) hends)
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.restrictedDst DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst (fun v=>v∈deepSites M.diagram.center) (fun e:Edge M.diagram.center=>e.val⊆deepSites M.diagram.center) hends):=
    labels M hm hb
  have eq:=DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.restricted_euler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst
    (fun e:Edge M.diagram.center=>e.src_ne_dst) faceBoundary (faceBoundary_linearIndependent M.diagram.normalizedCover)
    (faceBoundary_closed M.diagram.normalizedCover) (fun v=>v∈deepSites M.diagram.center) (fun e:Edge M.diagram.center=>e.val⊆deepSites M.diagram.center)
    (fun f:M.diagram.Face=>f.val⊆deepSites M.diagram.center) hends
    (by intro f hf e he;have no:¬touch f e:=fun h=>he (h.trans hf);simp [faceBoundary,no]) conn
    (exists_patch_filling M.diagram.normalizedCover (deepSites M.diagram.center) Finset.sdiff_subset (Finset.Subset.refl _))
  simpa only [face_card,edge_card,Fintype.card_coe] using eq

end
end DiskCovering.N30.Lower.B17.Base16.B16.DeepEuler
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open Classification.OwnerAreaBudget DiskCovering.N30.Lower.B16.StarAngleSupport
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {z : Fin D.m}
local notation "F" => IncidentFace D.center z

theorem without (f : F) : otherSet f={other f 0,other f 1} := by
  simp [otherSet,face_eq f,(other_ne f 0).symm,(other_ne f 1).symm]

theorem side (f : F) (deep : z∈deepSites D.center) :
    ∃ g : D.Face, z∉g.val ∧ otherSet f⊆g.val := by
  let a:=other f 0
  let b:=other f 1
  have za:=Classification.NineShellEars.face_adjacent D f.val (other_ne f 0).symm f.prop (other_mem f 0)
  have ab:=Classification.NineShellEars.face_adjacent D f.val (other_distinct f) (other_mem f 0) (other_mem f 1)
  obtain ⟨zi,ds⟩:=Finset.mem_sdiff.mp deep
  have ai:=deep_neighbor_interior zi ds za
  let H:=Finset.univ.filter (fun g : D.Face=>a∈g.val ∧ b∈g.val)
  have count : H.card=2 := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp ai) ab
  obtain ⟨g,h,ne,eq⟩:=Finset.card_eq_two.mp count
  have there : f.val∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,other_mem f 0,other_mem f 1⟩
  have another : ∃ g∈H,g≠f.val := by
    rw [eq] at there ⊢
    rcases Finset.mem_insert.mp there with ef|ef
    · exact ⟨h,by simp,ef.symm ▸ ne.symm⟩
    · exact ⟨g,by simp,(Finset.mem_singleton.mp ef).symm ▸ ne⟩
  obtain ⟨u,hu,diff⟩:=another
  obtain ⟨ua,ub⟩:=(Finset.mem_filter.mp hu).2
  have subs : otherSet f⊆u.val := by rw [without];exact Finset.insert_subset_iff.mpr ⟨ua,Finset.singleton_subset_iff.mpr ub⟩
  refine ⟨u,fun zu=>diff (Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm),subs⟩
  · rw [face_eq f]
    exact Finset.insert_subset_iff.mpr ⟨zu,without D f ▸ subs⟩
  · rw [u.card,f.val.card]

theorem distinct (G : F→D.Face) (ends : ∀ f,otherSet f⊆(G f).val) : Function.Injective G := by
  intro f g same
  by_contra ne
  have differing : ¬otherSet g⊆otherSet f := by
    intro sub
    have eq:=Finset.eq_of_subset_of_card_le sub (by rw [other_card,other_card])
    have rep (t : F) : insert z (otherSet t)=t.val.val := Finset.insert_erase t.prop
    exact (fun e=>ne e.symm) (Subtype.ext (Subtype.ext ((rep g).symm.trans ((congrArg (insert z) eq).trans (rep f)))))
  obtain ⟨w,gw,fw⟩:=Finset.not_subset.mp differing
  let a:=other f 0
  let b:=other f 1
  have wa : w≠a := fun e=>fw (by rw [without,e];simp [a])
  have wb : w≠b := fun e=>fw (by rw [without,e];simp [b])
  have we:=Finset.mem_erase.mp gw
  let u:=G f
  have aw : a∈u.val := ends f (by rw [without];simp [a])
  have bw : b∈u.val := ends f (by rw [without];simp [b])
  have ww : w∈u.val := by dsimp only [u]; rw [same]; exact ends g gw
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
    (Classification.NineShellEars.face_adjacent D f.val (other_ne f 0).symm f.prop (other_mem f 0))
    (Classification.NineShellEars.face_adjacent D f.val (other_ne f 1).symm f.prop (other_mem f 1))
    (Classification.NineShellEars.face_adjacent D g.val we.1.symm g.prop we.2)
    (Classification.NineShellEars.face_adjacent D f.val (other_distinct f) (other_mem f 0) (other_mem f 1))
    (Classification.NineShellEars.face_adjacent D u wa.symm aw ww) (Classification.NineShellEars.face_adjacent D u wb.symm bw ww)

theorem shared_length {x : Fin D.m} (f : F) (g : IncidentFace D.center x)
    (e : otherSet f=otherSet g) : oppositeLength f=oppositeLength g := by
  have h0 : other f 0∈otherSet g := e ▸ Finset.mem_erase.mpr ⟨other_ne f 0,other_mem f 0⟩
  have h1 : other f 1∈otherSet g := e ▸ Finset.mem_erase.mpr ⟨other_ne f 1,other_mem f 1⟩
  rw [without D g,Finset.mem_insert,Finset.mem_singleton] at h0 h1
  rcases h0 with a|a <;> rcases h1 with b|b
  · exact (other_distinct f (a.trans b.symm)).elim
  · simp only [oppositeLength,a,b]
  · simp only [oppositeLength,a,b,length_vsub_swap (D.center (other g 1)) (D.center (other g 0))]
  · exact (other_distinct f (a.trans b.symm)).elim

private theorem checked : check (-(1118/1000)) (361/1000) 19 0 (13/4)=true := by native_decide

private theorem support (f : F) (g : D.Face) (ends : otherSet f⊆g.val) :
    area g D.rho ≤ (361/1000:ℝ)+(1118/1000:ℝ)*faceAngle f := by
  have hr:=positive_radius D
  obtain ⟨x,hx,xa,xb⟩:=face_exists_third_label g (other f 0) (other f 1)
  have outside : x∉otherSet f := by rw [without];simp [xa,xb]
  let t : IncidentFace D.center x:=⟨g,hx⟩
  have subs : otherSet f⊆otherSet t := fun v hv=>Finset.mem_erase.mpr ⟨fun e=>outside (e ▸ hv),ends hv⟩
  have same:=shared_length D f t (Finset.eq_of_subset_of_card_le subs (by rw [other_card,other_card]))
  let d:=oppositeLength f/(2*D.rho)
  have range:=normalized_chord_mem D.normalizedCover hr (le_refl _) f
  have cap:=chord_capacity D.normalizedCover hr (le_refl _) t 0
  change area g D.rho+0*faceAngle t≤chordCapacity 0 _ at cap
  rw [←same] at cap
  have upper : area g D.rho≤faceSupport (Real.arcsin d) := by
    have nonneg : 0≤d:=range.1
    have gap := mul_nonneg nonneg (Real.sqrt_nonneg (1-d^2))
    have step : d*(1-Real.sqrt (1-d^2))≤d*(1+Real.sqrt (1-d^2)) := by linarith only [gap]
    change area g D.rho+0*faceAngle t≤chordCapacity 0 d at cap
    simpa only [chordCapacity,zero_mul,add_zero,max_eq_left step,faceSupport,
      Real.sin_arcsin (by linarith only [nonneg] : -1≤d) range.2,Real.cos_arcsin] using cap
  have domain : ((0:ℚ):ℝ)≤Real.arcsin d ∧ Real.arcsin d≤((13/4:ℚ):ℝ) := by
    rw [Rat.cast_zero]
    exact ⟨Real.arcsin_nonneg.mpr range.1,by push_cast;linarith only [Real.arcsin_le_pi_div_two d,Real.pi_lt_d2]⟩
  have bound:=check_sound 19 checked domain
  have budget:=edge_arcsin_le D.normalizedCover hr (le_refl _) f
  change Real.arcsin d≤faceAngle f at budget
  norm_num at bound
  linarith only [upper,bound,budget]

/-- Charge each original deep-star face and its different original neighbour
across the link to the same subtended angle. The two complete face families
are disjoint and the opposite faces are all distinct by the four-clique ban. -/
theorem degree_le_nine (hm : D.m=30) (hb : D.B=16) (hU : D.rho<upperRadius) (deep : z∈deepSites D.center) :
    DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤9 := by
  by_contra! large
  choose G Gout ends using fun f : F=>side D f deep
  have inj:=distinct D G ends
  let K:=(Finset.univ : Finset F).image G
  let H:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z
  have sep : Disjoint H K := by
    apply Finset.disjoint_left.mpr
    intro g hg h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp h
    exact Gout f ((mem_star _ _).mp hg)
  have localArea (f : F) : area f.val D.rho≤(361/1000:ℝ)+(1118/1000:ℝ)*faceAngle f := by
    exact support D f f.val fun _ hv=>(Finset.mem_erase.mp hv).2
  have two (f : F) : 2*(1299038/1000000:ℝ)-2*(361/1000)-2*(1118/1000)*faceAngle f ≤
      tax D.rho f.val+tax D.rho (G f) := by
    dsimp only [tax]
    linarith only [maximum_lower,localArea f,support D f (G f) (ends f)]
  have first : (∑f : F,tax D.rho f.val)=∑f∈H,tax D.rho f := (Finset.sum_subtype H (fun f=>mem_star f z) (tax D.rho)).symm
  have second : (∑f : F,tax D.rho (G f))=∑g∈K,tax D.rho g := (Finset.sum_image (fun _ _ _ _ eq=>inj eq)).symm
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>two f)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_add_distrib,first,second,←Finset.sum_union sep] at all
  have zi:=mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1
  have tally:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover zi
  rw [tally,incident_card_eq_neighbor_card D.normalizedCover zi] at all
  have whole:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (H∪K))
    (fun g _ _=>tax_nonneg D.normalizedCover (positive_radius D) g)
  have cap:=deficit_budget D hb (by decide) (by decide) hU
  rw [hm] at cap
  have max' : (deficitCap 30 16:ℝ)<439/100 := by norm_num [deficitCap,Classification.OwnerAreaBudget.support]
  have count : (10:ℝ)≤(DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z:ℝ) := by exact_mod_cast large
  change (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z:ℝ)*_-_≤_ at all
  linarith only [all,whole,cap,max',count,Real.pi_lt_d6]

end
end DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell charged)

open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {band : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C band P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)

/-- The physical collar supplies every inherited price and the winding floor.
Only the displayed extra incidences and actual area sums have to be realized
when constructing a shell or equality chart. -/
theorem impossible (hn : M.diagram.m = 30) (hB : M.diagram.B = 16)
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (two : C.inside = 2)
    (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u)
    (i : Fin 125) (z : Site → Point) (matchWord : (chartAt i.val).word = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev)
    (collar : ∀ u : Site, u.val < 70 → z u = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb u)
    (extra : ∀ b ∈ (chartAt i.val).extra, Fits z (optimalRadius M.count) b) : False := by
  obtain ⟨small, row, gram⟩ := certified_checks (certified i)
  have old := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.charged M R K hb hn hB S A two fill loads
  have paid (b : Charge) (mem : b ∈ (chartAt i.val).bills) : Fits z (optimalRadius M.count) b := by
    rcases List.mem_append.mp mem with inherited | added
    · have copy := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form collar (List.all_eq_true.mp small b inherited)
      rw [matchWord] at inherited
      have receipt := old b (List.mem_append_left _ inherited)
      simpa only [Fits, copy] using receipt
    · exact extra b added
  have floor := chart_floor M hb (SixRing.Bank.origin16 M (C := C) (rev := rev) hb)
    rev (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.interiorPoints M R K)
  change 8 * ↑floorCap ≤ valuation (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb) DiskCovering.N30.Lower.B16.Leaf.Price.objective at floor
  rw [← DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form collar DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.objective_range] at floor
  exact Eight.TwoSite.rejectFor _ z (optimalRadius M.count) (by linarith only [M.above_fifth]) (radius_bound M).le
    row gram paid floor

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def middle (j : ℕ) := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode j
def before (j : ℕ) := (j+10)%11
def after (j : ℕ) := (j+1)%11
def earFace (j : ℕ) : Tri := (middle (before j), middle j, middle (after j))

def outerFaces (w : List ℕ) (j : ℕ) :=
  (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.triangles w).filter (fun t => decide (middle j ∈ corners t))

def rootRod (t a b w : ℕ) : List (ℕ × ℤ) := [(t,1),(a,-1),(b,-1),(w,1)]
def edgeRod (w t : ℕ) : List (ℕ × ℤ) := [(w,1),(t,-1)]

def rawRods (w : List ℕ) (j : ℕ) :=
  [rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33, rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
    ((corners (earFace j)).map (edgeRod 70) ++
      (if j = 3 then [rootRod (middle (before j)) 32 35 33] else []))

def starRate (d : ℕ) : ℚ := if d = 4 then 4 else 5*triCap-27/100

def Bills (c : Chart) : Prop :=
  c.extraRods = rawRods c.word c.slot ∧ c.faceBills =
    [⟨true, [earFace c.slot], 14*triCap⟩,
     ⟨false, outerFaces c.word c.slot ++ [earFace c.slot], starRate c.degree⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word c.slot) = true ∧
  (outerFaces c.word c.slot).length + 1 = c.degree ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false = true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true = true ∧
  (corners (earFace c.slot)).all (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite 11) = true ∧
  ((outerFaces c.word c.slot ++ [earFace c.slot]).map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf).Nodup

instance (c : Chart) : Decidable (Bills c) := by unfold Bills; infer_instance

def IsShort (c : Chart) : Prop := c.kind = .plain ∧ c.word[c.slot]! + 3 = c.degree
instance (c : Chart) : Decidable (IsShort c) := by unfold IsShort; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i =>
    decide (IsShort (chartAt i.val) → Bills (chartAt i.val))) = true := by native_decide

theorem read (i : Fin 125) (short : IsShort (chartAt i.val)) : Bills (chartAt i.val) :=
  of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_finRange i)) short

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Classification.TwoFanJunctions DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)

def shell (j : Fin 12) := P.vertex (j.cast hk.symm)
def inner (j : Fin 12) := P.insideFace (j.cast hk.symm)

def changes (A : Finset (Fin 12)) := Finset.univ.filter fun i : Fin 12 =>
  ¬ (i∈A ↔ i-1∈A)

def arc (A : Finset (Fin 12)) : Prop :=
  ∃ s : Fin 12, ∀ j : Fin 12, s+j∈A ↔ j.val<A.card

instance (A : Finset (Fin 12)) : Decidable (arc A) := by unfold arc; infer_instance

set_option maxRecDepth 100000 in
private theorem interval_table : (Finset.univ : Finset (Fin 12)).powerset.checkAll
    (fun A => decide ((changes A).card≤2 → arc A))=true := by
  unfold arc changes
  native_decide

theorem arc_of_changes (A : Finset (Fin 12)) (h : (changes A).card≤2) : arc A :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp interval_table A
    (Finset.mem_powerset.mpr (Finset.subset_univ _))) h

/-- All original triangles of a bare twelve-shell core are recovered from one
cyclic interval of edges, together with the two original deep-edge faces. -/
structure Chart (S : Spine D Q) where
  slots : Finset (Fin 12)
  cyclic : arc slots
  leftDegree : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=slots.card+2
  rightDegree : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=14-slots.card
  runBounds : 3≤slots.card ∧ slots.card≤9
  labels : ∀ i, (inner M P hk i).val={shell M P hk i,shell M P hk (i+1),if i∈slots then S.x else S.y}
  allFaces : faces M.diagram.center Q=insert S.leftFace (insert S.rightFace (Finset.univ.image (inner M P hk)))
  switches : (changes slots).image (shell M P hk)={S.z,S.w}

include T in
theorem chart (hm : M.diagram.m=30) (hb : M.diagram.B=16) (S : Spine D Q) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S)
    (bare : (shellTriangles D).card=0) : Nonempty (Chart M P hk S) := by
  classical
  let v := shell M P hk
  let f := inner M P hk
  have inj : Function.Injective v := fun i j e=>Fin.ext (by simpa using congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective e))
  have shellMem (i : Fin 12) : v i∈shellSites M.diagram.center := (Finset.mem_inter.mp (P.vertex_mem _)).2
  have step (i : Fin 12) : finRotate P.size (i.cast hk.symm)=(i+1).cast hk.symm := by
    apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have edge (i : Fin 12) : (v i,v (i+1))∈directedEdges (positiveTriangle (f i)) := by
    simpa only [v,f,shell,inner,step] using P.inside_edge (i.cast hk.symm)
  have third (i : Fin 12) : ∃ d, (d=S.x ∨ d=S.y) ∧ (f i).val={v i,v (i+1),d} := by
    obtain ⟨_,_,a,b,ab,_⟩ := directed_edge_owners M.diagram.normalizedCover _ (edge i)
    apply Classification.TwoFanEars.deep_face_of_mixed S (originalBlock_subset M.root) (f i) (P.inside_subset _) _ ab a b (shellMem _) (shellMem _)
    intro every
    have mem : f i∈shellTriangles D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,every.trans Finset.inter_subset_right⟩
    rw [Finset.card_eq_zero.mp bare] at mem
    exact Finset.notMem_empty _ mem
  choose d kind labels using third
  have nonshell (i : Fin 12) : d i∉shellSites M.diagram.center :=
    (kind i).elim (fun e=>e.symm ▸ (deep_not_shell S).1) (fun e=>e.symm ▸ (deep_not_shell S).2)
  have deepAt (i : Fin 12) {x : Fin M.diagram.m} (h : x∉shellSites M.diagram.center) : x∈(f i).val ↔ x=d i := by
    have diff (j : Fin 12) : x≠v j := fun e=>h (e.symm ▸ shellMem j)
    rw [labels]
    simp only [Finset.mem_insert,Finset.mem_singleton,diff,false_or]
  have shellAt (i j : Fin 12) : v j∈(f i).val ↔ j=i ∨ j=i+1 := by
    have ne : v j≠d i := fun e=>nonshell i (e ▸ shellMem j)
    rw [labels]
    simp only [Finset.mem_insert,Finset.mem_singleton,ne,or_false,inj.eq_iff]
  have fi : Function.Injective f := by
    intro i j e
    have a := (shellAt j i).mp (e ▸ (shellAt i i).mpr (Or.inl rfl))
    have b := (shellAt j (i+1)).mp (e ▸ (shellAt i (i+1)).mpr (Or.inr rfl))
    exact (show ∀ i j : Fin 12,(i=j ∨ i=j+1) → (i+1=j ∨ i+1=j+1) → i=j by decide) i j a b
  let E := Finset.univ.image f
  have twoDeep (g : M.diagram.Face) (hx : S.x∈g.val) (hy : S.y∈g.val) : g∉E := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
    exact S.xy (((deepAt i (deep_not_shell S).1).mp (eq.symm ▸ hx)).trans
      ((deepAt i (deep_not_shell S).2).mp (eq.symm ▸ hy)).symm)
  have left := twoDeep S.leftFace (by rw [S.left_labels];simp) (by rw [S.left_labels];simp)
  have right := twoDeep S.rightFace (by rw [S.right_labels];simp) (by rw [S.right_labels];simp)
  have xdeep : S.x∈deepSites M.diagram.center := by rw [S.deep]; simp
  have ydeep : S.y∈deepSites M.diagram.center := by rw [S.deep]; simp
  have central (g : M.diagram.Face) (hx : S.x∈g.val) : g∈faces M.diagram.center Q := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D g).mp (at_deep D xdeep hx)⟩
  have complete : faces M.diagram.center Q=insert S.leftFace (insert S.rightFace E) := by
    have incl : insert S.leftFace (insert S.rightFace E)⊆faces M.diagram.center Q := by
      apply Finset.insert_subset (central _ (by rw [S.left_labels];simp))
      apply Finset.insert_subset (central _ (by rw [S.right_labels];simp))
      intro g hg
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.inside_subset _⟩
    have sz := T.marked.shape.faces
    have total := T.marked.shape.partition
    have deep := T.partition
    have twoDeepCard : (deepSites M.diagram.center).card = 2 := by rw [H.edge.allDeep, Finset.card_pair H.edge.distinct]
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
    have fourteen : (faces M.diagram.center Q).card=14 := by omega
    apply (Finset.eq_of_subset_of_card_le incl ?_).symm
    rw [fourteen,Finset.card_insert_of_notMem (by simp [S.distinct_faces,left]),
      Finset.card_insert_of_notMem right,show E.card=12 by dsimp only [E]; rw [Finset.card_image_of_injective _ fi];simp]
  let A := Finset.univ.filter fun i : Fin 12=>d i=S.x
  have member (i : Fin 12) : i∈A ↔ d i=S.x := by simp [A]
  have atslot (i : Fin 12) : d i=if i∈A then S.x else S.y := by
    by_cases hit : i∈A
    · rw [ite_eq_left hit];exact (member _).mp hit
    · rw [ite_eq_right hit];exact (kind i).resolve_left (fun e=>hit ((member _).mpr e))
  have star : DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center S.x=insert S.leftFace (insert S.rightFace (A.image f)) := by
    ext g
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    constructor
    · intro hx
      have inFaces := central g hx
      rw [complete,Finset.mem_insert,Finset.mem_insert] at inFaces
      rcases inFaces with e|e|e
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl e))
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i,(member _).mpr ((deepAt i (deep_not_shell S).1).mp hx).symm,rfl⟩))
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [S.left_labels];simp
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [S.right_labels];simp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (deepAt i (deep_not_shell S).1).mpr ((member _).mp hi).symm
  have dx : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=A.card+2 := by
    rw [show DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center S.x).card from
      (DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp xdeep).1)).symm,star]
    have sub : A.image f⊆E := Finset.image_mono (f := f) (Finset.subset_univ _)
    have notLeft : S.leftFace∉A.image f := fun h=>left (sub h)
    rw [Finset.card_insert_of_notMem (by simp [S.distinct_faces,notLeft]),
      Finset.card_insert_of_notMem (fun h=>right (sub h)),Finset.card_image_of_injective _ fi]
  have both := H.edge.degree_sum
  have bound {u : Fin M.diagram.m} (hu : u∈deepSites M.diagram.center) : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D u<12 := by
    have deg := Classification.StarDegreeBudget.physical D (M.diagram.rho_lt.trans radius_lt_upperRadius)
      (Or.inr ⟨hm,by omega,by omega⟩) (mem_interiorSites.mp (Finset.mem_sdiff.mp hu).1)
    simpa [Classification.StarDegreeBudget.cutoff,hm,hb,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree] using deg
  have xlt := bound xdeep
  have ylt := bound ydeep
  have neighbors (i : Fin 12) : VoronoiAdjacent M.diagram.center (d i) (v i) ∧ VoronoiAdjacent M.diagram.center (d i) (v (i+1)) := by
    have siteNe (j : Fin 12) : d i≠v j := fun e=>nonshell i (e.symm ▸ shellMem _)
    exact ⟨Classification.NineShellEars.face_adjacent D (f i) (siteNe _) (by rw [labels];simp) (by rw [labels];simp),
      Classification.NineShellEars.face_adjacent D (f i) (siteNe _) (by rw [labels];simp) (by rw [labels];simp)⟩
  have switches : (changes A).image v⊆{S.z,S.w} := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have flip := (Finset.mem_filter.mp hi).2
    have now := (neighbors i).1
    have prev := (neighbors (i-1)).2
    rw [sub_add_cancel] at prev
    have meets : VoronoiAdjacent M.diagram.center S.x (v i) ∧ VoronoiAdjacent M.diagram.center S.y (v i) := by
      by_cases yes : i∈A
      · have no : i-1∉A := fun h=>flip ⟨fun _=>h,fun _=>yes⟩
        simpa only [atslot i,atslot (i-1),ite_eq_left yes,ite_eq_right no] using And.intro now prev
      · have before : i-1∈A := by by_contra no; exact flip ⟨fun h=>(yes h).elim,fun h=>(no h).elim⟩
        simpa only [atslot i,atslot (i-1),ite_eq_right yes,ite_eq_left before] using And.intro prev now
    exact Finset.mem_insert.mpr (((common_iff S _).mp meets).imp_right (fun h=>Finset.mem_singleton.mpr h))
  have count := Finset.card_le_card switches
  rw [Finset.card_image_of_injective _ inj,Finset.card_pair S.zw] at count
  have cyclic := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp interval_table A
    (Finset.mem_powerset.mpr (Finset.subset_univ _))) count
  have lo : 3≤A.card := by omega
  have hi : A.card≤9 := by omega
  have two : 2≤(changes A).card := by
    have all : (Finset.univ : Finset (Fin 12)).powerset.checkAll (fun B=>
        decide (3≤B.card → B.card≤9 → 2≤(changes B).card))=true := by
      unfold changes
      native_decide
    exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp all A (Finset.mem_powerset.mpr (Finset.subset_univ _))) lo hi
  have ends := Finset.eq_of_subset_of_card_le switches (by
    rw [Finset.card_image_of_injective _ inj,Finset.card_pair S.zw]
    exact two)
  exact ⟨⟨A,cyclic,dx,by omega,⟨lo,hi⟩,fun i=>(labels i).trans (by rw [atslot]),complete,ends⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare
end
