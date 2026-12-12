module

public import DiskCovering.N24.Lower.B15.Stride.Original
public import DiskCovering.N24.Lower.B15.Stride.Cells
meta import DiskCovering.N24.Lower.B15.Stride.Original
meta import DiskCovering.N24.Lower.B15.Stride.Cells

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length sqDist_eq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Rings Rings.OriginalMesh
open Rings.StrideGeometry DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators

theorem dimension_pos (c : Cell) : 0<Cells.m c := by have:=Cells.dimension c;omega

def endIndex (c : Cell) (j : Fin 8) : Fin (Cells.m c) :=
  ⟨guard (cellModel c) j%Cells.m c,Nat.mod_lt _ (dimension_pos c)⟩
def host (c : Cell) (j : Fin (Cells.m c)) := Cells.host c j.val
def pairIndex (c : Cell) (j : Node) : Fin (Cells.m c) := ⟨j.val%Cells.m c,Nat.mod_lt _ (dimension_pos c)⟩

private theorem registry : ∀ c : Cell,
    digits 5 (word c)=cellWord c 1 ∧ ((List.finRange 8).filter (fun j=>0<word c j)).length=Cells.m c ∧
    (∀ h,endIndex c (host c h)=h ∧ 0<word c (host c h)) ∧
    (∀ j,host c (endIndex c j)=j ∨ word c j=0 ∧ finRotate 8 (host c (endIndex c j))=j) ∧
    (∀ i,finRotate 8 (host c i)=host c (finRotate _ i) ∨ word c (finRotate 8 (host c i))=0 ∧
          finRotate 8 (finRotate 8 (host c i))=host c (finRotate _ i)) ∧
    (∀ h : Fin (Cells.m c),(node h.val).val<retained (cellModel c) ∧
      label (cellModel c) (word c) (node h.val)=ow (Stride.wordPrefix (word c) (finRotate 8 (host c h)))) ∧
    ∀ p,(ends (cellModel c) p).1.val<Cells.m c ∧ (ends (cellModel c) p).2.val<Cells.m c := by
  native_decide

theorem ends_lt (c : Cell) (p : Pair) : (ends (cellModel c) p).1.val<Cells.m c ∧
    (ends (cellModel c) p).2.val<Cells.m c := (registry c).2.2.2.2.2.2 p

private theorem radiusFloor : ∀ k : Radial.DirectPrice.Bin, (2 : ℚ) ≤ Radial.DirectPrice.tmin k := by
  native_decide

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (hb : D.B=15) (a : Action) (L : Labels D C) (g : Core) (c : Cell)

def originalPhase (j : ℕ) := Rings.StrideGeometry.phasePrefix (fun k : Fin (Cells.m c)=>
  fanGap D C H a (Cells.host c ((k.val+1)%Cells.m c))) j

theorem same_phase {f c : Cell} (dim : Cells.m f=Cells.m c) (key : cellWord f 1=cellWord c 1) :
    originalPhase D C H a f=originalPhase D C H a c := by
  have w : word f=word c:=funext fun j=>by simp only [word,key]
  have h : Cells.host f=Cells.host c := by funext j;simp only [Cells.host,w]
  let phaseFor (n : ℕ) (hosts : ℕ → Fin 8) := Rings.StrideGeometry.phasePrefix
    (fun k : Fin n => fanGap D C H a (hosts ((k.val + 1) % n)))
  exact congrArg₂ phaseFor dim h

structure Frame where
  budget : Budget D C H hb a L g
  owner : Fin (Cells.m c)→Fin D.B
  r : Fin (Cells.m c)→ℝ
  s : Fin (Cells.m c)→ℝ
  gap : Fin (Cells.m c)→ℝ
  phase : ℕ→ℝ
  pin : Fin (Cells.m c)→Point
  at_rod : ∀ j,pin j=position (D:=D) (cellModel c) (word c) budget.place.site (node j.val)
  radius_eq : ∀ j,r j=Circle.SixGuardRadius.normRadius (D.center (D.boundary.owner (owner j)))
  share_eq : ∀ j,s j=Rings.StrideGeometry.share D (owner j)
  responsibility : 1-(15-(Cells.m c:ℝ))*arcMax≤∑ j,s j
  assigned : ∀ j,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner j)≤s j
  domain : ∀ j,s j∈physicalDomain comparisonRadius
  radius_bounds : ∀ j,3≤r j ∧ r j≤4
  radial : ∀ j,radialT comparisonRadius (s j)≤r j
  local_gap : ∀ i,gap i≤(s i+s (finRotate _ i))/2+((Cells.steps c i.val-1:ℕ):ℝ)*arcMax
  gap_domain : ∀ i,0≤gap i ∧ gap i≤(Cells.cap c i.val:ℝ)
  gap_sum : ∑ i,gap i=1
  phase_eq : ∀ j,phase j=Rings.StrideGeometry.phasePrefix gap j
  actual_phase : phase=originalPhase D C H a c
  chamber : Cells.Realizes (Cells.m c) (Cells.root c) phase
  chord : ∀ i j,sqDist (pin i) (pin j)=r i^2+r j^2-
    2*(r i*r j)*Real.cos (2*Real.pi*(phase j.val-phase i.val))
  energy : (∑ p,(stiffness (cellModel c) p:ℝ)*
    sqDist (pin (pairIndex c (ends (cellModel c) p).1)) (pin (pairIndex c (ends (cellModel c) p).2)))≤(DiskCovering.N24.Lower.B15.Circle.massScale:ℝ)

include hb in
private theorem real_width (hr : R≤comparisonRadius) (j : Fin 8) :
    widthAt D C H a j=Rings.StrideGeometry.width D C H a j := Rings.Admissible.row_width D C H hb a hr j

include hb in
private theorem real_count (hr : R≤comparisonRadius) (matchWidth : word c=widthAt D C H a) :
    (B14.SupportCircle.used D C.rim).card=Cells.m c := by
  rw [Rings.Admissible.active_count D C H a hr hb,←(registry c).2.1]
  apply congrArg List.length
  apply List.filter_congr
  intro j _
  let site:=Rings.ActualClock.order D C H a j
  have zero : Rings.StrideGeometry.width D C H a j=0 ↔ Rings.ActualClock.len D C H a j=0 := by
    constructor
    · intro z
      have q:=B14.NoAttachment.run_forward D (B14.OwnerFan.guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim site)) (B14.OwnerFan.guard D C site)
      change B14.Footprint.run D _ (Rings.StrideGeometry.width D C H a j)=_ at q
      rw [z] at q
      have f:=(DiskCovering.N24.Lower.B15.ZeroFans.zero_degree D C site q).1
      change (star D C site).length-3=0
      omega
    · intro z
      have eq:=Rings.Admissible.equal_guards D C (s:=site) z
      change DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward (B14.OwnerFan.guard D C (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim site)) (B14.OwnerFan.guard D C site)=0
      rw [eq];simp [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward]
  have key:=congrFun matchWidth j
  rw [real_width D C H hb a hr j] at key
  simp only [key,Nat.pos_iff_ne_zero]
  exact decide_eq_decide.mpr (not_congr zero.symm)

include hb in
theorem codeWidth (hr : R≤comparisonRadius) (j : Fin 8) :
    widthAt D C H a j<5 := by
  have s:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) (Rings.ActualClock.order D C H a j)
  rw [real_width D C H hb a hr j];exact Nat.lt_succ_of_le s

include hb in
theorem width_of_code (hr : R≤comparisonRadius) (key : cellWord c 1=digits 5 (widthAt D C H a)) :
    word c=widthAt D C H a := by
  funext j
  exact (congrArg (fun n=>n/5^j.val%5) key).trans (Rings.Wedges.read_digit 5 (by decide) _ (codeWidth D C H hb a hr) j)

theorem actual_frame (hr : R≤comparisonRadius) (classified : (family D C L).image vertices=pattern g a)
    (tag : modelCore (cellModel c)=g) (matchWidth : word c=widthAt D C H a) : Nonempty (Frame D C H hb a L g c) := by
  let K:=Cells.m c
  have facts:=registry c
  have w : word c=Rings.StrideGeometry.width D C H a := matchWidth.trans (funext (real_width D C H hb a hr))
  let P : Ports (Rings.StrideGeometry.width D C H a) K := {
    host:=host c
    label:=endIndex c
    identifies:=fun k=>(facts.2.2.1 k).1
    positive:=fun k=>by rw [←w];exact (facts.2.2.1 k).2
    support:=fun j=>by rw [←w];exact facts.2.2.2.1 j
    successor:=fun i=>by rw [←w];exact facts.2.2.2.2.1 i }
  have count:=real_count D C H hb a c hr matchWidth
  let hu:=D.rho_lt.le.trans hr
  have V:=physical D C H a P hr hb count (dimension_pos c)
  obtain ⟨B⟩:=placed D C H hr hb a L g classified
  let pt:=fun k=>D.center (D.boundary.owner (Rings.StrideGeometry.anchor D C H a P k))
  let r:=fun k=>Circle.SixGuardRadius.normRadius (pt k)
  let s:=fun k=>Rings.StrideGeometry.share D (Rings.StrideGeometry.anchor D C H a P k)
  let gap:=Rings.StrideGeometry.gain D C H a P
  let ph:=Rings.StrideGeometry.phasePrefix gap
  let pin:=fun k=>Circle.SixGuardRadius.clip (pt k)
  have steps (i : Fin K) : Cells.steps c i.val=stride D C H a P i := by
    change word c (Cells.host c ((i.val+1)%K))=Rings.StrideGeometry.width D C H a (Cells.host c (finRotate K i).val)
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,w]
  have capEq (i : Fin K) : (Cells.cap c i.val:ℝ)=Rings.StrideGeometry.cap (stride D C H a P i) := by
    unfold Cells.cap Rings.StrideGeometry.cap
    rw [←steps]
    push_cast
    norm_num [arcMax,Circle.GuardAngles.cap]
  have z (h : Fin K) : pin h=position (D:=D) (cellModel c) (word c) B.place.site (node h.val) := by
    obtain ⟨small,eq⟩:=facts.2.2.2.2.2.1 h
    rw [position,ite_eq_left (by omega),B.site_eq,eq,outer_site]
    apply congrArg Circle.SixGuardRadius.clip
    apply congrArg D.center
    have nex:=Rings.ActualClock.joins D C H hb a hr (host c h)
    have at0:=Rings.ActualClock.placed_node D C H hb a hr (finRotate 8 (host c h)) 0 (Nat.zero_le _)
    change D.boundary.owner (Rings.StrideGeometry.finish D C H a (host c h))=_
    rw [show Rings.StrideGeometry.finish D C H a (host c h)=_ from nex]
    simpa only [Stride.wordPrefix,matchWidth,widthAt,Rings.ActualClock.offset,Rings.ActualClock.before,List.take_zero,
      List.sum_nil,Nat.add_zero] using at0
  have rr (j : Fin K) : 3≤r j ∧ r j≤4 := by
    obtain ⟨k,_,_,lo,hi⟩:=Circle.SixGuardRadius.actual D hu (Rings.StrideGeometry.anchor D C H a P j)
    have min : (2:ℝ)≤Radial.DirectPrice.tmin k := by exact_mod_cast radiusFloor k
    have top : Circle.SixGuardRadius.cut/comparisonRadius≤4 := by
      apply (div_le_iff₀ (by norm_num [comparisonRadius,comparisonQ])).mpr
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num [comparisonRadius,comparisonQ]
    exact ⟨by dsimp [r,pt];linarith only [lo,min],hi.trans top⟩
  have ch : Cells.Realizes K (Cells.root c) ph := by
    obtain ⟨x,nn,total,_,rep⟩:=V.barycentric
    refine ⟨x,nn,total,fun j=>?_⟩
    rw [show ph j= _ from rep j]
    apply Finset.sum_congr rfl;intro h _
    apply congrArg (fun z:ℝ=>x h*z)
    by_cases cut:h.val<j <;> simp only [Cells.root,Rings.StrideGeometry.vertex,Rings.StrideGeometry.phasePrefix,Rings.StrideGeometry.excess,
      cut,ite_true,ite_false,Rat.cast_sub,Rat.cast_sum,Rat.cast_zero,Rat.cast_one,capEq] <;> rfl
  have actualph : ph=originalPhase D C H a c := by
    funext j
    change Rings.StrideGeometry.phasePrefix (Rings.StrideGeometry.gain D C H a P) j = _
    apply congrArg (fun gains : Fin K → ℝ => Rings.StrideGeometry.phasePrefix gains j)
    funext k
    change fanGap D C H a (Cells.host c (finRotate K k).val) =
      fanGap D C H a (Cells.host c ((k.val + 1) % K))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  obtain ⟨theta,angles⟩:=polar_frame D C H a P hu (dimension_pos c) V
  have metric (i j : Fin K) : sqDist (pin i) (pin j)=r i^2+r j^2-
      2*(r i*r j)*Real.cos (2*Real.pi*(ph j.val-ph i.val)) := by
    rw [show pin i=_ from angles i,show pin j=_ from angles j,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint]
    let α:=ph i.val
    let β:=ph j.val
    by_cases b : Rings.ActualClock.flip a=true
    · simp only [ite_eq_left b]
      rw [show theta+(-1)*(2*Real.pi)*β-(theta+(-1)*(2*Real.pi)*α)=-(2*Real.pi*(β-α)) by ring,Real.cos_neg]
      change _=r i^2+r j^2-2*(r i*r j)*Real.cos (2*Real.pi*(β-α))
      ring
    · simp only [ite_eq_right b]
      rw [show theta+1*(2*Real.pi)*β-(theta+1*(2*Real.pi)*α)=2*Real.pi*(β-α) by ring]
      ring
  have en:=B.upper c tag ((facts.1).symm.trans (congrArg (digits 5) matchWidth))
  have identify (t : Node) (bound : t.val<K) : node (pairIndex c t).val=t := by
    apply Fin.ext
    change t.val % K % 41 = t.val
    rw [Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt t.isLt]
  refine ⟨⟨B,Rings.StrideGeometry.anchor D C H a P,r,s,gap,ph,pin,z,fun _=>rfl,fun _=>rfl,V.responsible,
    fun j=>(Rings.StrideGeometry.owner D hu _).assigned,fun j=>(Rings.StrideGeometry.owner D hu _).domain,rr,
    fun j=>(Rings.StrideGeometry.owner D hu _).lower,fun j=>?_,fun j=>?_,V.mass,fun _=>rfl,actualph,ch,metric,?_⟩⟩
  · rw [steps];exact V.gap_local j
  · rw [capEq];exact V.gap_caps j
  · apply le_trans (le_of_eq ?_) en
    apply Finset.sum_congr rfl;intro p _
    rw [z,z,identify _ (facts.2.2.2.2.2.2 p).1,identify _ (facts.2.2.2.2.2.2 p).2]

end
end DiskCovering.N24.Lower.B15.Stride
