module

public import DiskCovering.N30.Lower.Classification.B17Profile.ChordCapacity
meta import DiskCovering.N30.Lower.Classification.B17Profile.ChordCapacity

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def singleLabel {Q : Finset (Fin D.m)} {f : D.Face} (h : (f.val∩Q).card=1) :=
  (Finset.card_eq_one.mp h).choose

theorem single_mem {Q : Finset (Fin D.m)} {f : D.Face} (h : (f.val∩Q).card=1) :
    singleLabel D h∈f.val∩Q := by
  rw [(Finset.card_eq_one.mp h).choose_spec]
  exact Finset.mem_singleton_self _

private theorem single_sector {Q : Finset (Fin D.m)} {f : D.Face} (h : (f.val∩Q).card=1) :
    sector D Q f=faceAngle (⟨f,(Finset.mem_inter.mp (single_mem D h)).1⟩ :
      IncidentFace D.center (singleLabel D h)) := by
  rw [sector_on]
  conv_lhs => rw [(Finset.card_eq_one.mp h).choose_spec,Finset.sum_singleton]
  simp only [angleAt]
  exact dite_eq_left (Finset.mem_inter.mp (single_mem D h)).1

def normalizedChord (U : ℝ) (Q : Finset (Fin D.m)) (f : D.Face) : ℝ :=
  if h : (f.val∩Q).card=1 then oppositeLength (⟨f,(Finset.mem_inter.mp (single_mem D h)).1⟩ :
    IncidentFace D.center (singleLabel D h))/(2*U) else 0

theorem chord_of_pair {Q : Finset (Fin D.m)} {f : D.Face} (h : (f.val∩Q).card=1)
    {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val) (ao : a∉Q) (bo : b∉Q) (U : ℝ) :
    normalizedChord D U Q f=length (vsub (D.center b) (D.center a))/(2*U) := by
  let z:=singleLabel D h
  let g : IncidentFace D.center z:=⟨f,(Finset.mem_inter.mp (single_mem D h)).1⟩
  have zq : z∈Q:=(Finset.mem_inter.mp (single_mem D h)).2
  have other_pair (i : Fin D.m) (hf : i∈f.val) (no : i∉Q) : i=other g 0 ∨ i=other g 1 := by
    change i∈g.val.val at hf
    rw [face_eq g] at hf
    simpa only [Finset.mem_insert,Finset.mem_singleton,show i≠z from fun e=>no (e ▸ zq),false_or] using hf
  rw [normalizedChord,dite_eq_left h]
  change length (vsub (D.center (other g 0)) (D.center (other g 1)))/(2*U)=_
  rcases other_pair a ha ao with eq|eq <;> rcases other_pair b hb bo with eb|eb
  all_goals first | exact (ne (eq.trans eb.symm)).elim | (rw [eq,eb]; done) |
    (rw [eq,eb]; exact congrArg (fun t : ℝ => t/(2*U)) (length_vsub_swap _ _))

theorem one_face (p : ℝ) {U : ℝ} (hU : 0<U) (hrU : D.rho≤U) {Q : Finset (Fin D.m)} {f : D.Face} (hf : f∈layer D Q 1) :
    area f U+p*sector D Q f≤chordCapacity p (normalizedChord D U Q f) := by
  have h:=(Finset.mem_filter.mp hf).2
  let g : IncidentFace D.center (singleLabel D h):=⟨f,(Finset.mem_inter.mp (single_mem D h)).1⟩
  have H:=chord_capacity D.normalizedCover hU hrU g p
  rw [normalizedChord,dite_eq_left h,single_sector D h]
  change area f U+p*faceAngle g≤chordCapacity p (oppositeLength g/(2*U))
  linarith only [H]

theorem single_aperture {U : ℝ} (hU : 0<U) (hrU : D.rho≤U) {Q : Finset (Fin D.m)} {f : D.Face}
    (hf : (f.val∩Q).card=1) :
    let a:=Real.arcsin (normalizedChord D U Q f)
    a≤sector D Q f ∧ sector D Q f≤Real.pi-a:=by
  let g : IncidentFace D.center (singleLabel D hf):=⟨f,(Finset.mem_inter.mp (single_mem D hf)).1⟩
  obtain ⟨dp,xp,side,_⟩:=chord_inputs D.normalizedCover hU hrU g
  let d:=oppositeLength g/(2*U)
  have d1 : d≤1:=side.trans (Real.sin_le_one _)
  have within (a : ℝ) (dom : a∈Set.Ioo 0 Real.pi) (s : d≤Real.sin a) : Real.arcsin d≤a:=by
    by_cases low : a≤Real.pi/2
    · exact (Real.arcsin_le_iff_le_sin ⟨by linarith only [dp],d1⟩ ⟨by linarith only [dom.1,Real.pi_pos],low⟩).mpr s
    · exact (Real.arcsin_le_pi_div_two d).trans (le_of_not_ge low)
  have l:=within _ xp side
  have r:=within (Real.pi-faceAngle g) ⟨by linarith only [xp.2],by linarith only [xp.1]⟩ (by rwa [Real.sin_pi_sub])
  rw [single_sector D hf,normalizedChord,dite_eq_left hf]
  exact ⟨l,by linarith only [r]⟩

theorem nonacute_one_face (p : ℝ) {U : ℝ} (hU : 0<U) (hrU : D.rho≤U) {Q : Finset (Fin D.m)} {f : D.Face}
    (hf : f∈layer D Q 1) (obtuse : Real.pi/2≤sector D Q f) :
    let d:=normalizedChord D U Q f
    area f U+p*sector D Q f≤max (d^2+p*(Real.pi/2))
      (d*(1-Real.sqrt (1-d^2))+p*(Real.pi-Real.arcsin d)):=by
  have h:=(Finset.mem_filter.mp hf).2
  let g : IncidentFace D.center (singleLabel D h):=⟨f,(Finset.mem_inter.mp (single_mem D h)).1⟩
  rw [single_sector D h] at obtuse
  have H:=nonacute_chord_capacity D.normalizedCover hU hrU g p obtuse
  rw [normalizedChord,dite_eq_left h,single_sector D h]
  exact H

theorem half_support {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-x/2≤8224/10000 := by
  have h := check_sound (k:=-1/2) (cap:=8224/10000) 18 (x:=x)
    (a:=0) (b:=13/4) (by native_decide)
    (by norm_num; exact ⟨hx.1,by linarith [hx.2,Real.pi_lt_d2]⟩)
  norm_num at h ⊢
  linarith only [h]

theorem two_face (p cap : ℝ) (support : ∀ x∈Set.Icc 0 Real.pi,faceSupport x-p*x≤cap) {U : ℝ} (_hU : 0<U) (hrU : D.rho≤U) {Q : Finset (Fin D.m)} {f : D.Face} (hf : f∈layer D Q 2) :
    area f U-p*sector D (Finset.univ\Q) f≤cap := by
  have h:=(Finset.mem_filter.mp hf).2
  have partition:=Finset.card_sdiff_add_card_inter f.val Q
  have nh : (f.val∩(Finset.univ\Q)).card=1 := by
    rw [←Finset.inter_sdiff_assoc,Finset.inter_univ]
    have card:=f.card
    omega
  let z:=singleLabel D nh
  have hz : z∈f.val:=(Finset.mem_inter.mp (single_mem D nh)).1
  have eq : sector D (Finset.univ\Q) f=angleAt z f := by
    rw [single_sector D nh,angleAt,dite_eq_left hz]
  rw [eq]
  have scaled : area f U≤area f D.rho := div_le_div_of_nonneg_left (abs_nonneg _)
    (by have := DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D; positivity)
    (by have hr:=pow_le_pow_left₀ D.radius_nonneg hrU 2; linarith only [hr])
  linarith only [scaled,face_bound D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) f hz,
    support _ (angle_domain hz)]

variable {ρ : ℝ} (M : StrictModel ρ)

theorem annulus_at (p cap : ℝ) (support : ∀ x∈Set.Icc 0 Real.pi,faceSupport x-p*x≤cap)
    {U : ℝ} (hU : 0<U) (hrU : M.diagram.rho≤U) (P : Data M.diagram.center (originalBlock M.root))
    (hall : originalBlock M.root=interiorSites M.diagram.center) :
    let Q:=originalBlock M.root
    let D:=M.diagram
    (∑ f∈layer D Q 1,area f U)+(∑ f∈layer D Q 2,area f U) ≤
      (∑ f∈layer D Q 1,chordCapacity p (normalizedChord D U Q f))+
      (P.size:ℝ)*cap-p*(2*Real.pi) := by
  dsimp only
  have a:=Finset.sum_le_sum (s:=layer M.diagram (originalBlock M.root) 1) (fun f hf => one_face M.diagram p hU hrU hf)
  have b:=Finset.sum_le_sum (s:=layer M.diagram (originalBlock M.root) 2) (fun f hf => two_face M.diagram p cap support hU hrU hf)
  have turn:=flux M P hall
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul] at a b
  rw [show (layer M.diagram (originalBlock M.root) 2).card = P.size from two_count M P hall] at b
  change (∑ f∈layer M.diagram (originalBlock M.root) 1,sector M.diagram (originalBlock M.root) f)-
    (∑ f∈layer M.diagram (originalBlock M.root) 2,sector M.diagram (Finset.univ\originalBlock M.root) f)=_ at turn
  have paid:=congrArg (fun x : ℝ=>p*x) turn
  linarith only [a,b,paid]

/-- Half-unit angle pricing on both actual rings, retaining every SOO
chord and the common angular flux of the annulus. -/
theorem annulus {U : ℝ} (hU : 0<U) (hrU : M.diagram.rho≤U)
    (P : Data M.diagram.center (originalBlock M.root))
    (hall : originalBlock M.root=interiorSites M.diagram.center) :
    let Q:=originalBlock M.root
    let D:=M.diagram
    (∑ f∈layer D Q 1,area f U)+(∑ f∈layer D Q 2,area f U) ≤
      (∑ f∈layer D Q 1,chordCapacity (1/2) (normalizedChord D U Q f))+
      (P.size:ℝ)*(8224/10000)-Real.pi := by
  have h:=annulus_at M (1/2) (8224/10000) (fun x hx => by linarith only [half_support hx]) hU hrU P hall
  dsimp only at h ⊢
  linarith only [h]

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
