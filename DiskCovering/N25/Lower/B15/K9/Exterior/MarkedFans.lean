module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K9.Exterior.SectorWord
public import DiskCovering.N25.Lower.B15.TwoEars.Actual

@[expose] public section

/-! All sectors of a nine-shell patch use one globally consistent omitted
owner. Every ordinary OOS, the OOO ear and its OOS chord face have actual
Voronoi witnesses. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.MarkedFans

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths SupportOrder.NineExterior DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (hB : C.boundary.count=15)

include hB in
private theorem coordinate (a : Fin C.boundary.count) (k : Nat) (hk : k≤4) :
    Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a k)=(k : ℤ) := by
  have := a.isLt
  simp only [Classification.Annulus.coordinate,SupportOrder.NineExterior.Arc.point,Fin.val_mk,hB]
  split_ifs <;> omega

include hB in
theorem paid (full : C.centralBlock=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center)
    {i : Fin D.size} (s : Sector C D i) (k : Nat) (hk : k≤s.steps) :
    let p := SupportOrder.NineExterior.Arc.point s.start k
    Classification.Annulus.OnFan C D i p ∨
      K8.Annulus.EightAnnulus.Ordered.Ear C p ∧ Classification.Annulus.OnFan C D i ((finRotate C.boundary.count).symm p) ∧
        Classification.Annulus.OnFan C D i (C.boundary.next p) := by
  let a := s.start
  let p := SupportOrder.NineExterior.Arc.point a k
  have ends := Classification.Annulus.endpoints_on C D i s.ends
  by_cases atStart : k=0
  · left
    simpa only [atStart,SupportOrder.NineExterior.Arc.point_zero] using ends.1
  by_cases atEnd : k=s.steps
  · left
    simpa only [atEnd] using ends.2
  have budget := s.short
  have middle := coordinate C hB a k (by omega)
  have finish := coordinate C hB a s.steps budget
  rcases Classification.Annulus.intermediate_or_ear C D i full (by omega) (by omega) s.ends
    (show 0<Classification.Annulus.coordinate a p by dsimp only [p]; rw [middle]; omega)
    (show Classification.Annulus.coordinate a p<Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a s.steps) by
      dsimp only [p]; rw [middle,finish]; omega)
    (fun _ _ _ _ e => DiskCovering.N25.Lower.B15.OwnerChord.span_two C hB e) with here|⟨l,r,hl,hr,skip,low,high⟩
  · exact Or.inl here
  · have leftpoint := coordinate C hB a (k-1) (by omega)
    have rightpoint := coordinate C hB a (k+1) (by omega)
    have dl : l=SupportOrder.NineExterior.Arc.point a (k-1) := Classification.Annulus.coordinate_inj a (by
      change Classification.Annulus.coordinate a l+1=Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a k) at low
      omega)
    have dr : r=SupportOrder.NineExterior.Arc.point a (k+1) := Classification.Annulus.coordinate_inj a (by
      change Classification.Annulus.coordinate a (SupportOrder.NineExterior.Arc.point a k)+1=Classification.Annulus.coordinate a r at high
      omega)
    have pl : (finRotate C.boundary.count).symm p=l := by
      apply (finRotate C.boundary.count).injective
      rw [Equiv.apply_symm_apply,dl,←SupportOrder.NineExterior.Arc.point_succ,show k-1+1=k by omega]
    have pr : C.boundary.next p=r := by rw [dr,C.boundary_next_eq_rotate,SupportOrder.NineExterior.Arc.point_succ]
    exact Or.inr ⟨by change VoronoiAdjacent C.center _ _; rwa [pl,pr],by rwa [pl],by rwa [pr]⟩

def adjacent (a b : Fin C.boundary.count) := VoronoiAdjacent C.center (C.boundary.owner a) (C.boundary.owner b)

structure Source (s : ∀i : Fin D.size,Sector C D i) where
  mark : Option (Fin C.boundary.count)
  unmarked : ∀ i k, k≤(s i).steps → mark≠some (SupportOrder.NineExterior.Arc.point (s i).start k) →
    Classification.Annulus.OnFan C D i (SupportOrder.NineExterior.Arc.point (s i).start k)
  ordinary : ∀ i k, k<(s i).steps →
    let a := SupportOrder.NineExterior.Arc.point (s i).start k
    let b := C.boundary.next a
    mark≠some a → mark≠some b → Common C {C.boundary.owner a,C.boundary.owner b,D.vertex i}
  markedEdge : ∀p,mark=some p → K8.Annulus.EightAnnulus.Ordered.Ear C p
  ear : ∀ p,mark=some p → Common C {C.boundary.owner ((finRotate C.boundary.count).symm p),
    C.boundary.owner p,C.boundary.owner (C.boundary.next p)}
  missing : ∀ p,mark=some p → ∃ i k,0<k ∧ k<(s i).steps ∧ SupportOrder.NineExterior.Arc.point (s i).start k=p ∧
    Common C {C.boundary.owner ((finRotate C.boundary.count).symm p),
      C.boundary.owner (C.boundary.next p),D.vertex i}

include hB in
theorem original (full : C.centralBlock=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center)
    (s : ∀i : Fin D.size,Sector C D i) : Nonempty (Source C D s) := by
  classical
  let absent (p : Fin C.boundary.count) :=
    ∃ (i : Fin D.size) (k : Nat), k≤(s i).steps ∧ SupportOrder.NineExterior.Arc.point (s i).start k=p ∧ ¬ Classification.Annulus.OnFan C D i p
  have data (p : Fin C.boundary.count) (hp : absent p) :
      K8.Annulus.EightAnnulus.Ordered.Ear C p ∧ ∃ i k,0<k ∧ k<(s i).steps ∧ SupportOrder.NineExterior.Arc.point (s i).start k=p ∧
        Common C {C.boundary.owner ((finRotate C.boundary.count).symm p),
          C.boundary.owner (C.boundary.next p),D.vertex i} := by
    obtain ⟨i,k,small,eqn,missing⟩ := hp
    have proof := paid C D hB full (s i) k small
    dsimp only at proof
    rw [eqn] at proof
    obtain ⟨ear,left,right⟩ := proof.resolve_left missing
    have limits := Classification.Annulus.endpoints_on C D i (s i).ends
    have lo : k≠0 := by
      intro e
      exact missing (by rw [←eqn,e,SupportOrder.NineExterior.Arc.point_zero]; exact limits.1)
    have hi : k≠(s i).steps := by
      intro e
      exact missing (by rw [←eqn,e]; exact limits.2)
    exact ⟨ear,i,k,by omega,by omega,eqn,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle ear right left.symm⟩
  obtain ⟨m,chosen⟩ : ∃ m : Option (Fin C.boundary.count), ∀ p,m=some p ↔ absent p := by
    by_cases any : ∃p, absent p
    · obtain ⟨p,hp⟩ := any
      refine ⟨some p,fun q => ⟨fun h => (Option.some.inj h) ▸ hp,fun hq => ?_⟩⟩
      exact congrArg some (DiskCovering.N25.Lower.B15.TwoEars.unique C hB (data p hp).1 (data q hq).1)
    · exact ⟨none,fun p => ⟨(fun h => nomatch h),fun hp => (any ⟨p,hp⟩).elim⟩⟩
  have retained (i : Fin D.size) (k : Nat) (bound : k≤(s i).steps)
      (available : m≠some (SupportOrder.NineExterior.Arc.point (s i).start k)) :
      Classification.Annulus.OnFan C D i (SupportOrder.NineExterior.Arc.point (s i).start k) := by
    by_contra loss
    exact available ((chosen _).mpr ⟨i,k,bound,rfl,loss⟩)
  refine ⟨⟨m,retained,?_,fun p mp => (data p ((chosen p).mp mp)).1,?_,fun p mp => (data p ((chosen p).mp mp)).2⟩⟩
  · intro i k bound a b left right
    have next : b=SupportOrder.NineExterior.Arc.point (s i).start (k+1) := by
      dsimp only [b,a]
      rw [C.boundary_next_eq_rotate,SupportOrder.NineExterior.Arc.point_succ]
    have ha := retained i k bound.le left
    have hb := retained i (k+1) (by omega) (by rwa [←next])
    have step : VoronoiAdjacent C.center (C.boundary.owner a) (C.boundary.owner b) :=
      C.boundary_step_adjacent a
    exact DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.triangle step (by rwa [next]) ha.symm
  · intro p mp
    exact DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Common.face C ⟨_,K8.Annulus.EightAnnulus.Ordered.marked_face C (data p ((chosen p).mp mp)).1⟩

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.MarkedFans
