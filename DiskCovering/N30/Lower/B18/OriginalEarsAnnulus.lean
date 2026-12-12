module

public import DiskCovering.N30.Lower.B18.OriginalEarsEdges
public import DiskCovering.N30.Lower.Classification.OriginalShape

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length_nonneg)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open B16.Individual.PhysicalFloor
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def bill (i : Fin D.B) : Option (Fin D.B)→ℝ
  | none => chordCapacity 0.4 (chordSize D i)
  | some j => chordCapacity 0.4 (Classification.B17Profile.Switch.SeventeenProfile.chord D j)

private theorem nonnegative (i : Fin D.B) (j : Option (Fin D.B)) : 0≤bill D i j:=by
  have non {d : ℝ} (hd : 0≤d) : 0≤chordCapacity 0.4 d :=
    (show 0≤d*(1+Real.sqrt (1-d^2))+0.4*Real.arcsin d from
      add_nonneg (mul_nonneg hd (by positivity)) (mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr hd))).trans (le_max_left _ _)
  cases j <;> exact non (div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ]))

theorem assigned (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B} (P : TripleChord D i) :
    (∑ f∈layer D (Q D) 1,chordCapacity 0.4 (normalizedChord D upperRadius (Q D) f))≤
      chordCapacity 0.4 (chordSize D i)+(∑ j∈exterior D i,chordCapacity 0.4 (Classification.B17Profile.Switch.SeventeenProfile.chord D j)) := by
  let F:=layer D (Q D) 1
  let E:=exterior D i
  let sub:=fun f : ↑F => fun j : Option (Fin D.B) => match j with
    | none => vertex D i 0∈f.val.val ∧ vertex D i 3∈f.val.val
    | some j => j∈E ∧ face D j=f.val
  have cover (f : ↑F) : ∃ j,sub f j := by
    rcases subscribers D hb hn hU P f.property with ⟨j,mem,eq⟩|h
    · exact ⟨some j,mem,eq⟩
    · exact ⟨none,h⟩
  let chosen:=fun f : ↑F=>(cover f).choose
  have spec (f : ↑F) : sub f (chosen f):=(cover f).choose_spec
  let labels:=insert none (E.image (@some (Fin D.B)))
  have included : Finset.univ.image chosen⊆labels:=by
    intro j h
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp h
    have hh:=spec f
    rw [e] at hh
    cases j with
    | none=>exact Finset.mem_insert_self _ _
    | some j=>exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hh.1,rfl⟩)
  have inj : Function.Injective chosen:=by
    intro f g e
    have sf:=spec f;have sg:=spec g
    rw [←e] at sg
    cases h : chosen f with
    | none=>
      rw [h] at sf sg
      exact Subtype.ext (cut_unique D hb hn hU P f.property g.property sf.1 sf.2 sg.1 sg.2)
    | some j=>
      rw [h] at sf sg
      exact Subtype.ext (sf.2.symm.trans sg.2)
  have pay (f : ↑F) : chordCapacity 0.4 (normalizedChord D upperRadius (Q D) f.val)=bill D i (chosen f):=by
    have s:=spec f
    cases e : chosen f with
    | none=>
      rw [e] at s
      have eq:=chord_of_pair D (Finset.mem_filter.mp f.property).2 P.1.symm s.2 s.1 (out D _) (out D _) upperRadius
      exact congrArg (chordCapacity 0.4) eq
    | some j=>
      rw [e] at s
      obtain ⟨a,b,ne⟩:=boundary_labels D j
      have eq:=s.2
      rw [eq] at a b
      exact congrArg (chordCapacity 0.4) (chord_of_pair D (Finset.mem_filter.mp f.property).2 ne a b (out D _) (out D _) upperRadius)
  have sum:=(Finset.sum_congr rfl (fun f (_:f∈(Finset.univ:Finset ↑F))=>pay f))
  have comparison:=Finset.sum_le_sum_of_subset_of_nonneg included (fun j _ _=>nonnegative D i j)
  rw [Finset.sum_image inj.injOn] at comparison
  have unused : none∉E.image (@some (Fin D.B)):=by simp
  rw [show labels=insert none (E.image (@some (Fin D.B))) from rfl,Finset.sum_insert unused,
    Finset.sum_image (Option.some_injective _).injOn] at comparison
  exact ((Finset.sum_subtype F (fun _=>Iff.rfl) (fun f=>chordCapacity 0.4 (normalizedChord D upperRadius (Q D) f))).trans sum).trans_le comparison

theorem boundary_paid (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B} (P : TripleChord D i) :
    9.12*(2*Real.pi)-15*2.0882-3.405 +
      (∑ f∈layer D (Q D) 1,chordCapacity 0.4 (normalizedChord D upperRadius (Q D) f)) ≤
      (∑ f : D.Face,area f upperRadius)-(∑ f∈layer D (Q D) 0,area f upperRadius) := by
  obtain ⟨f,_,fa,fb⟩:=Classification.OwnerChord.chord_face D (by omega : 3≤D.B) P (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) P)
  have cut:=cut_bill D hb hU P fa fb
  have ord:=Finset.sum_le_sum (s:=exterior D i) (fun j _=>ordinary_bill D hU j)
  have cards : (exterior D i).card=15:=by
    rw [exterior,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,steps_card D i (by omega)];omega
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,cards,Nat.cast_ofNat,←Finset.sum_div] at ord
  have sub:=assigned D hb hn hU P
  have tr:=Finset.sum_sdiff (Finset.subset_univ (steps D i 3)) (f:=edgeTurn D)
  rw [full_turns D] at tr
  have shoelace:=Finset.sum_sdiff (Finset.subset_univ (steps D i 3)) (f:=edgeCross D)
  have cap:=Classification.OwnerChord.integrated D P (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) P) (by omega)
    (edgeFlux D) (fun a b=>by dsimp [edgeFlux,cross];ring)
  change (∑ f∈Classification.OwnerChord.cap D P,faceFlux D f)=(∑ j∈steps D i 3,edgeCross D j)-cross (point D i 0) (point D i 3) at cap
  have pos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have each (f : D.Face) : faceFlux D f/(2*upperRadius^2)=area f upperRadius:=by
    rw [show faceFlux D f=_ from Classification.OwnerAreaBudget.face_flux_eq D f]
    unfold area
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',pos.ne']
  have total:=full_flux D
  have total':=congrArg (fun u:ℝ=>u/(2*upperRadius^2)) total
  have cap':=congrArg (fun u:ℝ=>u/(2*upperRadius^2)) cap
  have edges:=congrArg (fun u:ℝ=>u/(2*upperRadius^2)) shoelace
  rw [Finset.sum_div] at total'
  rw [Finset.sum_div,sub_div,←all_two D hb hn hU P] at cap'
  simp_rw [each] at total' cap'
  rw [add_div] at edges
  change (∑ j∈exterior D i,edgeTurn D j)+_=2*Real.pi at tr
  change (∑ j∈exterior D i,edgeCross D j)/(2*upperRadius^2)+_=_ at edges
  linarith only [sub,ord,cut,tr,edges,cap',total']

variable {ρ : ℝ} (M : StrictModel ρ)

/-- On a strict thirty-disk representative the remaining ring uses the fifteen
original switch edges and the actual cut chord. -/
theorem no_quadrilateral (hm : M.diagram.m=30) (hb : M.diagram.B=18) {i : Fin M.diagram.B}
    (C : TripleChord M.diagram i) : False:=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨P,S,whole,_⟩:=Classification.OriginalShape.eighteen_30 M hm hb
  have paid:=boundary_paid D hb hm.le hU C
  have ann:=annulus_at M 0.4 0.9104 shell_bound (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]
  simp only [hl1,hl2,hnc] at ann
  have split:=layers D (fun f=>area f upperRadius)
  have taxes:=tax_area D hU
  have free:=tax_nonnegative D
  have count:=S.faces
  have hsites:=owner_partition D
  dsimp only [D] at hsites
  rw [←whole] at hsites
  have block : (originalBlock M.root).card=12:=by omega
  rw [block] at count
  have fc : (layer D (Q D) 3).card+P.size=22:=by rw [core_card]; dsimp only [Q,D]; rw [←whole]; omega
  have eq : ((layer D (Q D) 3).card:ℝ)+(P.size:ℝ)=22:=by exact_mod_cast fc
  have low : (9:ℝ)≤P.size:=by exact_mod_cast S.lower
  linarith only [eq,low,taxes,free,split,ann,paid,Real.pi_gt_d6]

theorem independent_only (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    MixedSpan M.diagram ∧ Independent M.diagram := by
  rcases (physical M.diagram M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)).2 with h|⟨i,q⟩
  · exact h
  · exact (no_quadrilateral M hm hb q.chord).elim

end
end DiskCovering.N30.Lower.B18.OriginalEars
