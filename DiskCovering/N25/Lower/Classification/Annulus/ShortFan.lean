module

public import DiskCovering.N25.Lower.Classification.Annulus.OuterLink

@[expose] public section

/-! A missing intermediate owner in an actual short exterior fan forces an
original owner-owner chord across that position. All owners involved touch
the same shell site and hence use one common short coordinate chart. -/

namespace DiskCovering.N25.Lower.Classification.Annulus

open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
open scoped Classical

def coordinate {n : Nat} (a x : Fin n) : ℤ :=
  let d : ℤ := (x.val : ℤ)-(a.val : ℤ)
  if (n : ℤ)<2*d then d-n else if 2*d< -(n : ℤ) then d+n else d

theorem coordinate_cast {n m : Nat} (h : n=m) (a b : Fin n) :
    coordinate (Fin.cast h a) (Fin.cast h b)=coordinate a b := by subst m; rfl

theorem coordinate_zero {n : Nat} (a : Fin n) : coordinate a a=0 := by
  have hn : ¬ (n : ℤ) < 0 := by omega
  simp [coordinate, hn]

theorem coordinate_inj {n : Nat} (a : Fin n) : Function.Injective (coordinate a) := by
  intro i j he
  have := a.isLt
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  simp only [coordinate] at he
  split_ifs at he <;> omega

private theorem local_step {n : Nat} (hn : 14≤n) (hu : n≤16) (a x y : Fin n)
    (hx : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a x≤n-11) (hy : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a y≤n-11)
    {k : Nat} (hk : k≤2) (h : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan x y≤k) :
    coordinate a x ≤ coordinate a y + k ∧ coordinate a y ≤ coordinate a x + k := by
  have := a.isLt
  have := x.isLt
  have := y.isLt
  simp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan] at hx hy h
  simp only [coordinate]
  split_ifs <;> omega

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (i : Fin D.size)

def OnFan (a : Fin C.boundary.count) : Prop :=
  VoronoiAdjacent C.center (C.boundary.owner a) (D.vertex i)

def Endpoints (a b : Fin C.boundary.count) : Prop :=
  let p := C.centralSupporter D (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)
  let q := C.centralSupporter D i
  (a=p ∧ b=q) ∨ (a=q ∧ b=p)

theorem endpoints_on {a b : Fin C.boundary.count} (ends : Endpoints C D i a b) :
    OnFan C D i a ∧ OnFan C D i b := by
  have left : OnFan C D i (C.centralSupporter D (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)) := by
    change VoronoiAdjacent C.center _ _
    rw [C.centralSupporter_owner]
    simpa only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous] using
      C.central_support_right_adj D (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D i)
  have right : OnFan C D i (C.centralSupporter D i) := by
    change VoronoiAdjacent C.center _ _
    rw [C.centralSupporter_owner]
    exact C.central_support_left_adj D i
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨left,right⟩
  · exact ⟨right,left⟩

theorem common_span {a b : Fin C.boundary.count} (left : OnFan C D i a) (right : OnFan C D i b) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b ≤ C.boundary.count-11 := by
  let G := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center
  let p : G.Walk (C.boundary.owner a) (C.boundary.owner b) := .cons left (.cons right.symm .nil)
  have h := DiskCovering.N25.Lower.Classification.BoundaryArcBounds.two_step_owner_span C p (by change 2 ≤ 2; decide)
  omega

theorem intermediate_or_crossing (full : C.centralBlock=interiorSites C.center)
    {a b t : Fin C.boundary.count} (ends : Endpoints C D i a b)
    (ht : 0<coordinate a t) (hb : coordinate a t<coordinate a b) :
    OnFan C D i t ∨ ∃ u v : Fin C.boundary.count, OnFan C D i u ∧ OnFan C D i v ∧
      VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) ∧
      coordinate a u < coordinate a t ∧ coordinate a t < coordinate a v := by
  classical
  by_cases here : OnFan C D i t
  · exact Or.inl here
  right
  by_contra missing
  let color (z : Fin C.m) : Bool := decide (∃ j, C.boundary.owner j=z ∧ coordinate a j<coordinate a t)
  have atOwner (j : Fin C.boundary.count) :
      color (C.boundary.owner j) = decide (coordinate a j<coordinate a t) := by
    by_cases h : coordinate a j<coordinate a t
    · have ex : ∃ l, C.boundary.owner l=C.boundary.owner j ∧ coordinate a l<coordinate a t := ⟨j,rfl,h⟩
      simp [color,ex,h]
    · have hn : ¬ ∃ l, C.boundary.owner l=C.boundary.owner j ∧ coordinate a l<coordinate a t := by
        rintro ⟨l,hl,hlt⟩
        exact h ((C.boundary.owner_injective hl) ▸ hlt)
      simp [color,hn,h]
  have outer {x : Neighbor C D i} (hx : x.val∉C.centralBlock) : ∃ j, C.boundary.owner j=x.val := by
    apply (C.boundary.owner_range _).mp
    by_contra h
    apply hx
    exact (Finset.ext_iff.mp full x.val).mpr (mem_interiorSites.mpr h)
  have paint := supporter_colors C D i color (by
    intro x y hx hy xy
    obtain ⟨u,hu⟩ := outer hx
    obtain ⟨v,hv⟩ := outer hy
    have ux : OnFan C D i u := by
      change VoronoiAdjacent C.center _ _
      rw [hu]
      exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.adjacent_original C.normalizedCover x.property).symm
    have vy : OnFan C D i v := by
      change VoronoiAdjacent C.center _ _
      rw [hv]
      exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.adjacent_original C.normalizedCover y.property).symm
    have uv : VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) := by rwa [hu,hv]
    have nu : coordinate a u ≠ coordinate a t := fun h => here ((coordinate_inj a h) ▸ ux)
    have nv : coordinate a v ≠ coordinate a t := fun h => here ((coordinate_inj a h) ▸ vy)
    rw [←hu,←hv,atOwner,atOwner]
    by_cases h1 : coordinate a u < coordinate a t
    · by_cases h2 : coordinate a v < coordinate a t
      · simp [h1,h2]
      · exact False.elim (missing ⟨u,v,ux,vy,uv,h1,by omega⟩)
    · by_cases h2 : coordinate a v < coordinate a t
      · exact False.elim (missing ⟨v,u,vy,ux,uv.symm,h2,by omega⟩)
      · simp [h1,h2])
  have diff : color (C.boundary.owner a) ≠ color (C.boundary.owner b) := by
    rw [atOwner,atOwner,coordinate_zero]
    simp [ht,not_lt.mpr hb.le]
  apply diff
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa only [C.centralSupporter_owner] using paint
  · simpa only [C.centralSupporter_owner] using paint.symm

theorem intermediate (full : C.centralBlock=interiorSites C.center)
    (lower : 14≤C.boundary.count) (upper : C.boundary.count≤16)
    {a b t : Fin C.boundary.count} (ends : Endpoints C D i a b)
    (ht : 0<coordinate a t) (hb : coordinate a t<coordinate a b)
    (step : ∀ u v, OnFan C D i u → OnFan C D i v →
      VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan u v≤1) : OnFan C D i t := by
  rcases intermediate_or_crossing C D i full ends ht hb with h | ⟨u,v,hu,hv,edge,lo,hi⟩
  · exact h
  · have start := (endpoints_on C D i ends).1
    have h := local_step lower upper a u v (common_span C D i start hu) (common_span C D i start hv)
      (by decide : 1≤2) (step u v hu hv edge)
    omega

theorem intermediate_or_ear (full : C.centralBlock=interiorSites C.center)
    (lower : 14≤C.boundary.count) (upper : C.boundary.count≤16)
    {a b t : Fin C.boundary.count} (ends : Endpoints C D i a b)
    (ht : 0<coordinate a t) (hb : coordinate a t<coordinate a b)
    (step : ∀ u v, OnFan C D i u → OnFan C D i v →
      VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan u v≤2) :
    OnFan C D i t ∨ ∃ u v, OnFan C D i u ∧ OnFan C D i v ∧
      VoronoiAdjacent C.center (C.boundary.owner u) (C.boundary.owner v) ∧
      coordinate a u+1=coordinate a t ∧ coordinate a t+1=coordinate a v := by
  rcases intermediate_or_crossing C D i full ends ht hb with h | ⟨u,v,hu,hv,edge,lo,hi⟩
  · exact Or.inl h
  · have start := (endpoints_on C D i ends).1
    have h := local_step lower upper a u v (common_span C D i start hu) (common_span C D i start hv)
      (by decide : 2≤2) (step u v hu hv edge)
    exact Or.inr ⟨u,v,hu,hv,edge,by omega,by omega⟩

def SingleSteps {r : ℝ} (P : Prepared25 r) : Prop :=
  ∀ u v, VoronoiAdjacent P.center (P.boundary.owner u) (P.boundary.owner v) →
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan u v≤1

theorem intermediate_either (full : C.centralBlock=interiorSites C.center)
    (lower : 14≤C.boundary.count) (upper : C.boundary.count≤16)
    {a b t : Fin C.boundary.count} (ends : Endpoints C D i a b)
    (order : (0<coordinate a t ∧ coordinate a t<coordinate a b) ∨
      (0<coordinate b t ∧ coordinate b t<coordinate b a)) (simple : SingleSteps C) : OnFan C D i t := by
  rcases order with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact intermediate C D i full lower upper ends h1 h2 (fun u v _ _ => simple u v)
  · have opposite : Endpoints C D i b a := by
      rcases ends with ⟨h,k⟩ | ⟨h,k⟩
      · exact Or.inr ⟨k,h⟩
      · exact Or.inl ⟨k,h⟩
    exact intermediate C D i full lower upper opposite h1 h2 (fun u v _ _ => simple u v)

end
end DiskCovering.N25.Lower.Classification.Annulus
