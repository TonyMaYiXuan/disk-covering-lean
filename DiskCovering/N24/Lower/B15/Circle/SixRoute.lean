module

public import DiskCovering.N24.Lower.B15.Rings.AdmissibleCore
public import DiskCovering.N24.Lower.B15.Rings.UniformPrice
public import DiskCovering.N24.Lower.B15.Circle.SixBlockChord
public import DiskCovering.N24.Lower.B15.Circle.SixPriceActual
meta import DiskCovering.N24.Lower.B15.Rings.AdmissibleCore
meta import DiskCovering.N24.Lower.B15.Rings.UniformPrice
meta import DiskCovering.N24.Lower.B15.Circle.SixBlockChord
meta import DiskCovering.N24.Lower.B15.Circle.SixPriceActual

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixRoute
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreCatalogue DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.GuardRuns DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.N24.Lower.B15.Rings DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy

abbrev rot := finRotate 8
def eligible : List Core := [16,17,18,19,20,23,25,26,31,32,33,34,35,36,37]
def code (g : Core) (u v : Port) := (DiskCovering.N24.Lower.B15.Circle.SixGuardData.routes.getD (64*g.val+8*min u.val v.val+max u.val v.val) 0).toNat
def selected (g : Core) (u v : Port) : Mark := ⟨(code g u v)/16%37,by omega⟩
def action (g : Core) (u v : Port) : Action := ⟨code g u v%16,by omega⟩

def chordOK (g : Core) (u v : Port) := ∀ (f j k : Port), j≠k → rot j≠k → rot k≠j →
    Fin.castAdd 1 j∈bits g f → Fin.castAdd 1 k∈bits g f → j=u ∨ j=v ∨ k=u ∨ k=v

def routeResult (g : Core) (u v : Port) : Prop :=
  tag (selected g u v) = g ∧ pattern g (action g u v) = pattern g 0 ∧ ∀ k : Port,
    DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard (selected g u v) (rot.symm k) = DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard (selected g u v) k ↔
      sitePort (action g u v) k = u ∨ sitePort (action g u v) k = v

local instance (g : Core) (u v : Port) : Decidable (chordOK g u v) := by
  unfold chordOK
  infer_instance

local instance (g : Core) (u v : Port) : Decidable (routeResult g u v) := by
  unfold routeResult
  infer_instance

private theorem routesChecked : ∀ (g : Core) (u v : Port),
    g ∈ eligible → u ≠ v → rot u ≠ v → rot v ≠ u →
      2 ≤ (Rings.Admissible.masked g u).length → 2 ≤ (Rings.Admissible.masked g v).length →
      chordOK g u v → routeResult g u v := by
  native_decide

private theorem routes : ∀ (g : Core) (u v : Port),g∈eligible → u≠v → rot u≠v → rot v≠u →
    2≤(Rings.Admissible.masked g u).length → 2≤(Rings.Admissible.masked g v).length → chordOK g u v →
    let m:=selected g u v
    let q:=action g u v
    tag m=g ∧ pattern g q=pattern g 0 ∧ ∀ k,
      (DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m (rot.symm k)=DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m k ↔ sitePort q k=u ∨ sitePort q k=v) := routesChecked

private def representative (m : Mark) (p : Fin 6) := ((List.finRange 8).find? (fun k=>DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m k=p)).getD 0
private theorem near : ∀ (m : Mark) (i : Port),
    let s:=representative m (DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m i)
    s=i ∨ (s=rot.symm i ∧ DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m (rot.symm i)=DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m i) ∨
       (i=rot.symm s ∧ DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m (rot.symm s)=DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m s) := by native_decide

private theorem cast_rotate {n n' : ℕ} (h : n=n') (x : Fin n) :
    (finRotate n x).cast h=finRotate n' (x.cast h) := by subst n';rfl

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C) (V : Cut D C) (L : Labels D C)

def slot (a : Action) : Port≃Port := (Rings.Wedges.order D C H a).trans V.site.symm

private theorem direction (a : Action) (i : Port) :
    if a.val<8 then slot D C H V a (rot i)=rot (slot D C H V a i)
    else slot D C H V a i=rot (slot D C H V a (rot i)) := by
  by_cases h : a.val<8
  · rw [ite_eq_left h]
    apply V.site.injective
    simp only [slot,Equiv.trans_apply,Equiv.apply_symm_apply,V.next]
    exact (congrArg (Fin.cast H.shells.symm) (forward_step a h i)).trans (cast_rotate _ _)
  · rw [ite_eq_right h]
    apply V.site.injective
    simp only [slot,Equiv.trans_apply,Equiv.apply_symm_apply,V.next]
    exact (congrArg (Fin.cast H.shells.symm) (backward_step a h i)).trans (cast_rotate _ _)

private theorem zero_iff (a : Action) (k : Port) :
    slot D C H V a k∈zeros D C V ↔
      B14.OwnerFan.guard D C (previous C.rim (Rings.Wedges.order D C H a k))=B14.OwnerFan.guard D C (Rings.Wedges.order D C H a k) := by
  let t:=slot D C H V a k
  have eq : V.site t=Rings.Wedges.order D C H a k:=V.site.apply_symm_apply _
  have pr : V.site (rot.symm t)=previous C.rim (V.site t) := by
    apply (finRotate _).injective
    rw [←V.next,Equiv.apply_symm_apply,next_previous]
  change t ∈ Finset.univ.filter (fun j : Port =>
    B14.OwnerFan.guard D C (V.site (rot.symm j)) = B14.OwnerFan.guard D C (V.site j)) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pr,eq]

private theorem adjacency (a : Action) (g : Core) (hit : (family D C L).image vertices=pattern g a)
    {j k f : Port} (ne : j≠k) (u : Fin.castAdd 1 j∈bits g f) (v : Fin.castAdd 1 k∈bits g f) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center (C.rim.vertex (Rings.Wedges.order D C H a j)) (C.rim.vertex (Rings.Wedges.order D C H a k)) := by
  have tf : (bits g f).image (act a)∈pattern g a:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [←hit] at tf
  obtain ⟨e,he,eq⟩:=Finset.mem_image.mp tf
  obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp he
  have owns (z : Port) (p : Fin.castAdd 1 z∈bits g f) : C.rim.vertex (Rings.Wedges.order D C H a z)∈F.val := by
    have inside : act a (Fin.castAdd 1 z)∈vertices (encoded D C L F) := eq.symm ▸ Finset.mem_image_of_mem _ p
    have mem:=(DiskCovering.N24.Lower.B15.Circle.CoreIncidence.occurs D C L hF _).mp inside
    rw [site_act,shell_cast D C L H.shells] at mem
    exact mem
  exact ⟨C.rim.vertex.injective.ne ((Rings.Wedges.order D C H a).injective.ne ne),D.witness F,
    D.witness_nearest F (owns j u),D.witness_nearest F (owns k v)⟩

private theorem physical_adjacent (a : Action) (g : Core) (P : DiskCovering.N24.Lower.B15.Circle.SixGuardRods.Realization D C H L g a) (k : Port) :
    P.guard (rot.symm k)=P.guard k ↔ slot D C H V a k∈zeros D C V := by
  rw [←P.owners.injective.eq_iff,P.guard_id,P.guard_id,zero_iff]
  let s:=Rings.Wedges.order D C H a k
  let pred:=previous C.rim s
  have pp (x : Port) : (rot.symm x).cast H.shells.symm=previous C.rim (x.cast H.shells.symm) := by
    apply (finRotate _).injective
    rw [←cast_rotate,Equiv.apply_symm_apply,next_previous]
  by_cases h : a.val<8
  · have t : sitePort a (rot.symm k)=rot.symm (sitePort a k) := by
      apply rot.injective
      rw [←forward_step a h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simp only [DiskCovering.N24.Lower.B15.Circle.SixGuardRods.rimEdge,edgePort,h,ite_true,t,pp];rfl
  · have t : sitePort a (rot k)=rot.symm (sitePort a k) :=
      rot.eq_symm_apply.mpr (backward_step a h k).symm
    simp only [DiskCovering.N24.Lower.B15.Circle.SixGuardRods.rimEdge,edgePort,ite_eq_right h,Equiv.apply_symm_apply,t,pp]
    exact eq_comm

private theorem physical_onto (a : Action) (g : Core) (P : DiskCovering.N24.Lower.B15.Circle.SixGuardRods.Realization D C H L g a)
    (six : (B14.SupportCircle.used D C.rim).card=6) : Function.Surjective P.guard := by
  let E:=Rings.Wedges.order D C H a
  have onto : Function.Surjective (DiskCovering.N24.Lower.B15.Circle.SixGuardRods.rimEdge D C H a) := by
    intro p
    let k:=E.symm p
    by_cases f:a.val<8
    · refine ⟨k, ?_⟩
      simp only [DiskCovering.N24.Lower.B15.Circle.SixGuardRods.rimEdge, edgePort, ite_eq_left f]
      exact E.apply_symm_apply p
    · refine ⟨rot.symm k, ?_⟩
      simp only [DiskCovering.N24.Lower.B15.Circle.SixGuardRods.rimEdge, edgePort, ite_eq_right f, Equiv.apply_symm_apply]
      exact E.apply_symm_apply p
  have eq : (Finset.univ.image P.guard).image P.owners=B14.SupportCircle.used D C.rim := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,B14.SupportCircle.used]
    constructor
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨_,(P.guard_id k).symm⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨k,rfl⟩:=onto j
      exact ⟨_,⟨k,rfl⟩,P.guard_id k⟩
  have c:=congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ P.owners.injective,six] at c
  have sur : Finset.univ.image P.guard=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [c])
  intro p
  have mem : p∈Finset.univ.image P.guard:=sur ▸ Finset.mem_univ _
  simpa only [Finset.mem_image,Finset.mem_univ,true_and] using mem

include V in
theorem matched (a : Action) (g : Core) (hit : (family D C L).image vertices=pattern g a)
    (good : g∈eligible) (hr : R≤comparisonRadius) (hb : D.B=15) (six : (B14.SupportCircle.used D C.rim).card=6) :
    ∃ (q : Action) (X : Priced D C H L g (Rings.UniformPrice.compose a q)) (m : Mark) (σ : Fin 6≃Fin 6),
      pattern g q=pattern g 0 ∧ tag m=g ∧ σ ∘ DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m=X.physical.guard := by
  classical
  let S:=slot D C H V a
  let Z:=(zeros D C V).image S.symm
  have zcard : Z.card=2 := by
    rw [Finset.card_image_of_injective _ S.symm.injective]
    have count:=zero_count D C H V;omega
  obtain ⟨u,v,ne,uv⟩:=Finset.card_eq_two.mp zcard
  have mask (j : Port) : S j∈zeros D C V ↔ j=u ∨ j=v := by
    have eq : j∈Z ↔ S j∈zeros D C V := by
      simp only [Z,Finset.mem_image]
      exact ⟨fun ⟨k,h,e⟩=>S.symm_apply_eq.mp e ▸ h,fun h=>⟨S j,h,S.symm_apply_apply j⟩⟩
    rw [←eq,uv];simp
  have nz (j k : Port) (jz : S j∈zeros D C V) (kz : S k∈zeros D C V) : rot j≠k := by
    rintro rfl
    have next:=direction D C H V a j
    by_cases f:a.val<8
    · rw [ite_eq_left f] at next
      exact DiskCovering.N24.Lower.B15.ZeroFans.separated D C H hr hb six V _ jz (next ▸ kz)
    · rw [ite_eq_right f] at next
      exact DiskCovering.N24.Lower.B15.ZeroFans.separated D C H hr hb six V _ kz (next ▸ jz)
  have iz:=(mask u).mpr (Or.inl rfl)
  have jz:=(mask v).mpr (Or.inr rfl)
  have degree (k) (h : S k∈zeros D C V) := Rings.Admissible.zero_core D C H L a g hit k ((zero_iff D C H V a k).mp h)
  have chordOK' : chordOK g u v := by
    intro f j k neq n p x y
    have edge:=adjacency D C H L a g hit neq x y
    have ed : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center (C.rim.vertex (V.site (S j))) (C.rim.vertex (V.site (S k))) := by
      simpa only [S,slot,Equiv.trans_apply,Equiv.apply_symm_apply] using edge
    have neq' (j k : Port) (n : rot j≠k) (p : rot k≠j) : rot (S j)≠S k := by
      have d:=direction D C H V a j
      have e:=direction D C H V a k
      by_cases z:a.val<8
      · rw [ite_eq_left z] at d
        exact fun eq=>n (S.injective (d.trans eq))
      · rw [ite_eq_right z] at e
        exact fun eq=>p (S.injective (rot.injective (e.symm.trans eq.symm)))
    rcases DiskCovering.N24.Lower.B15.Circle.SixBlock.chord D C V H hr hb six (S j) (S k) ed (neq' j k n p) (neq' k j p n) with l|r
    · exact ((mask j).mp l).elim Or.inl (fun h=>Or.inr (Or.inl h))
    · exact Or.inr (Or.inr ((mask k).mp r))
  obtain ⟨tagged,aut,whereZero⟩:=routes g u v good ne (nz u v iz jz) (nz v u jz iz) (degree u iz) (degree v jz) chordOK'
  let q:=action g u v
  let m:=selected g u v
  let a':=Rings.UniformPrice.compose a q
  have original : (family D C L).image vertices=pattern g a':=hit.trans (Rings.UniformPrice.invariant g a q aut).symm
  obtain ⟨P⟩:=DiskCovering.N24.Lower.B15.Circle.SixGuardRods.actual D C H L g a' original hb (D.rho_lt.le.trans hr) six
  obtain ⟨X⟩:=DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.actual D C H L g a' P hr hb six
  have same (k) (e : DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m (rot.symm k)=DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m k) :
      X.physical.guard (rot.symm k)=X.physical.guard k := by
    apply (physical_adjacent D C H V L a' g X.physical k).mpr
    have z:=(mask (sitePort q k)).mpr ((whereZero k).mp e)
    change V.site.symm (Rings.Wedges.order D C H (Rings.UniformPrice.compose a q) k)∈_
    rw [Rings.UniformPrice.ray_order];exact z
  let relabel (p : Fin 6):=X.physical.guard (representative m p)
  have alignment (k) : relabel (DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m k)=X.physical.guard k := by
    change X.physical.guard (representative m (DiskCovering.N24.Lower.B15.Circle.SixGuardEnergy.guard m k))=_
    rcases near m k with id|⟨e,h⟩|⟨e,h⟩
    · rw [id]
    · rw [e];exact same k h
    · exact (same _ h).symm.trans (congrArg X.physical.guard e.symm)
  have onto : Function.Surjective relabel := by
    intro y
    obtain ⟨k,rfl⟩:=physical_onto D C H L a' g X.physical six y
    exact ⟨_,alignment k⟩
  exact ⟨q,X,m,Equiv.ofBijective relabel onto.bijective_of_finite,aut,tagged,funext alignment⟩

private theorem trial_for : ∀ m : Mark,∃ t : DiskCovering.N24.Lower.B15.Circle.SixPrice.Trial,DiskCovering.N24.Lower.B15.Circle.SixPrice.mark t=m := by native_decide

include H V in
theorem excludes (a : Action) (g : Core) (hit : (family D C L).image vertices=pattern g a)
    (good : g∈eligible) (hr : R≤comparisonRadius) (hb : D.B=15) (six : (B14.SupportCircle.used D C.rim).card=6) : False := by
  obtain ⟨_,X,m,σ,_,tag,align⟩:=matched D C H V L a g hit good hr hb six
  obtain ⟨t,e⟩:=trial_for m
  exact DiskCovering.N24.Lower.B15.Circle.SixPrice.excluded X (D.rho_lt.le.trans hr) t σ (by simpa only [e] using tag) (by simpa only [e] using align)

end
end DiskCovering.N24.Lower.B15.Circle.SixRoute
