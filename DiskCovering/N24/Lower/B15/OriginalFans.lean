module

public import DiskCovering.N24.Lower.B14.SupportWords
public import DiskCovering.N24.Lower.B15.ActualLayers
public import DiskCovering.N24.Lower.Geometry.GuardPocket

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OriginalFans
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Radial.BoundaryPathSpan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open Minimality.SupportPrices Minimality.TangentData.SupportPrices DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

def frame (C : CentralGeometry D) (H : ActualLayer D C) : DiskCovering.N24.Lower.Geometry.GuardPocket.Frame D where
  root := C.root
  rim := C.rim
  unique_deep := by
    obtain ⟨v,e⟩ := Finset.card_eq_one.mp H.one_deep
    have deep : C.root.val∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center := Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩
    rw [e,Finset.mem_singleton] at deep
    exact deep ▸ e
  all_interior := H.full_patch
  guardCount := (B14.SupportCircle.used D C.rim).card
  six_le := H.guards
  unused := by
    intro S few
    by_contra! cover
    have incl : Finset.univ.image C.rim.support⊆S := by
      intro v hv
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
      exact cover i
    have get (i) : D.boundary.owner (B14.SupportCircle.owner D C.rim i)=C.rim.support i := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _
    have eq : (B14.SupportCircle.used D C.rim).image D.boundary.owner=Finset.univ.image C.rim.support := by
      unfold B14.SupportCircle.used
      rw [Finset.image_image]
      exact Finset.image_congr (fun j _=>get j)
    have le := Finset.card_le_card incl
    rw [←eq,Finset.card_image_of_injective _ D.owner_injective] at le
    omega

theorem edge_span (hR : R≤comparisonRadius) (hb : D.B=15) {i j : Fin D.B}
    (e : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    cyclicSpan i j≤3 := by
  let w : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) := .cons e .nil
  have h := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=10) (ℓ:=1) (θ:=Real.pi/3) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by positivity) (by linarith only [Real.pi_pos])
    (by rw [show Real.pi/3/2=Real.pi/6 by ring,Real.sin_pi_div_six]; norm_num [comparisonRadius,comparisonQ])
    (by norm_num [capQ]; linarith only [Real.pi_pos])
    (by change 10+2≤D.B; omega) (by change D.B≤2*10; omega) w (by change 1 ≤ 1; exact le_rfl)
  change cyclicSpan i j≤D.B-10-2 at h
  exact h.trans (by omega)

theorem two_edge_span (hR : R≤comparisonRadius) (hb : D.B=15) {v : Fin D.m} {i j : Fin D.B}
    (hi : VoronoiAdjacent D.center v (D.boundary.owner i))
    (hj : VoronoiAdjacent D.center v (D.boundary.owner j)) : cyclicSpan i j≤4 := by
  let w : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons ((siteGraph D.center).adj_symm hi) (.cons hj .nil)
  have h := DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=9) (ℓ:=2) (θ:=17/10) (A:=(capQ:ℝ)) (D.rho_lt.le.trans hR) (by norm_num [capQ])
    (fun i => (actual_arc_domain D (D.rho_lt.le.trans hR) i).2.trans coarse_arc_bound)
    (by norm_num) (by linarith only [Real.pi_gt_three])
    (by have hsin := Real.sin_ge_sub_cube (by norm_num : (0:ℝ)≤17/10/2)
        norm_num [comparisonRadius,comparisonQ] at hsin ⊢
        linarith only [hsin])
    (by norm_num [capQ]; linarith only [Real.pi_gt_three])
    (by change 9+2≤D.B; omega) (by change D.B≤2*9; omega) w (by change 2 ≤ 2; exact le_rfl)
  change cyclicSpan i j≤D.B-9-2 at h
  exact h.trans (by omega)

private theorem window_check : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check 15 4=true := by decide +kernel

/-- The entire set of owners adjacent to one original site fits in one
five-position window. The placement is simultaneous even across the seam. -/
theorem all_neighbors_window (hR : R≤comparisonRadius) (hb : D.B=15) (v : Fin D.m) :
    ∃ b : Fin D.B, ∀ i, VoronoiAdjacent D.center v (D.boundary.owner i) →
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward b i≤4 := by
  let S := Finset.univ.filter (fun i : Fin D.B => VoronoiAdjacent D.center v (D.boundary.owner i))
  have hc : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check D.B 4=true := by rw [hb]; exact window_check
  obtain ⟨b,h⟩ := DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.common_window hc D.boundary.count_pos S (by
    intro i hi j hj
    exact two_edge_span D hR hb (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  exact ⟨b,fun i hi => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩

/-- The positive orientation on an actual face meeting the shell forbids
the short backwards arc. This uses the filling of the actual owner pocket. -/
theorem directed (C : CentralGeometry D) (H : ActualLayer D C) (hR : R≤comparisonRadius)
    (hb : D.B=15) {i j : Fin D.B} (f : D.Face) (shell : ∃ v∈f.val,v∉unitBoundaryCells D.center)
    (arrow : (D.boundary.owner i,D.boundary.owner j)∈DiskCovering.N24.Lower.Geometry.GuardPocket.sides D f) :
    1≤forward i j ∧ forward i j≤3 := by
  obtain ⟨_,_,fi,fj,ne,_⟩:=directed_edge_owners D.normalizedCover f arrow
  have adj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j) :=
    ⟨ne,D.witness f,D.witness_nearest f fi,D.witness_nearest f fj⟩
  have ij : i.val≠j.val := fun e=>ne (congrArg D.boundary.owner (Fin.ext e))
  have a := edge_span D hR hb adj
  have bi : i.val<15 := hb ▸ i.isLt
  have bj : j.val<15 := hb ▸ j.isLt
  let k := forward j i
  have alt : (1≤forward i j ∧ forward i j≤3) ∨ (1≤k ∧ k≤3) := by
    unfold cyclicSpan at a
    dsimp only [k,forward]
    simp only [hb] at a ⊢
    split_ifs <;> omega
  rcases alt with yes|bad
  · exact yes
  exfalso
  have last : DiskCovering.N24.Lower.Geometry.GuardPocket.site D j k=D.boundary.owner i := by
    apply congrArg D.boundary.owner
    apply Fin.ext
    rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val]
    simp only [hb]
    dsimp only [k,forward]; simp only [hb]; split_ifs <;> omega
  have back : (DiskCovering.N24.Lower.Geometry.GuardPocket.site D j k,DiskCovering.N24.Lower.Geometry.GuardPocket.site D j 0)∈DiskCovering.N24.Lower.Geometry.GuardPocket.sides D f := by
    rw [last]; exact arrow
  by_cases single : k=1
  · have en : D.boundary.owner (D.boundary.next j)=D.boundary.owner i := by simpa [single,DiskCovering.N24.Lower.Geometry.GuardPocket.site] using last
    have rev := boundary_face_directed D.boundary D.normalizedCover D.rho_half j f fj (en.symm ▸ fi)
    rw [en] at rev
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f arrow rev
  · exact DiskCovering.N24.Lower.Geometry.GuardPocket.no_backward D (frame D C H) (Or.inl hb) j k (by omega) (by omega) f shell back

theorem star_step (hR : R≤comparisonRadius) (hb : D.B=15) (C : CentralGeometry D) (H : ActualLayer D C)
    (s : Fin C.rim.size) (l : Fin ((star D C s).length-1)) {i j : Fin D.B}
    (a : (star D C s).vertex ⟨l.val,by have := l.isLt; omega⟩=D.boundary.owner i)
    (b : (star D C s).vertex ⟨l.val+1,by have := l.isLt; omega⟩=D.boundary.owner j) :
    1≤forward i j ∧ forward i j≤3 := by
  let P := star D C s
  have F := P.face_vertices l
  rw [a,b] at F
  have pin := P.face_direction l
  rw [a] at pin
  have mem : D.boundary.owner j∈(positiveTriangle (P.face l)).vertices := by rw [positiveTriangle_vertices,F]; simp
  have ns : D.boundary.owner j≠C.rim.vertex s := by
    rw [←b]; exact P.vertex_ne _
  have nj : D.boundary.owner j≠D.boundary.owner i := by
    rw [←b,←a]
    exact P.vertex.injective.ne (fun h=>by have e:=congrArg Fin.val h; change l.val+1=l.val at e; omega)
  exact directed D C H hR hb (P.face l)
    ⟨_,by rw [F]; simp,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim s⟩
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _) pin mem ns nj).1

private theorem lift_next (hb : D.B=15) {b i j : Fin D.B} (li : forward b i≤4) (lj : forward b j≤4)
    (step : 1≤forward i j ∧ forward i j≤3) : forward b i<forward b j := by
  have bi : b.val<15 := hb ▸ b.isLt
  have ii : i.val<15 := hb ▸ i.isLt
  have ji : j.val<15 := hb ▸ j.isLt
  dsimp only [forward] at *
  simp only [hb] at li lj step ⊢; split_ifs at * <;> omega

theorem lift_difference (hb : D.B=15) {b i j : Fin D.B}
    (li : forward b i≤4) (_lj : forward b j≤4) (ord : forward b i≤forward b j) :
    forward i j=forward b j-forward b i := by
  have bi : b.val<15 := hb ▸ b.isLt
  have ii : i.val<15 := hb ▸ i.isLt
  have ji : j.val<15 := hb ▸ j.isLt
  dsimp only [forward] at *
  simp only [hb] at li _lj ord ⊢
  split_ifs at * <;> omega

def OrderedFan (C : CentralGeometry D) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B) : Prop :=
    let d := (star D C s).length-2
    ∃ b : Fin D.B, (∀ j,forward b (o j)≤4) ∧ StrictMono (fun j=>forward b (o j)) ∧
      (∀ (j k : Fin d),j.val+1=k.val →
        (1≤forward (o j) (o k) ∧ forward (o j) (o k)≤3)) ∧
      (∀ j : Fin d,j.val=0 → o j=guard D C (previous C.rim s)) ∧
      (∀ j : Fin d,j.val+1=d → o j=guard D C s)

/-- All positions of this particular shell fan are original owners, even
when there is a nonowner attachment at a different shell vertex. -/
theorem increasing_fan_of_labels (hR : R≤comparisonRadius) (hb : D.B=15)
    (C : CentralGeometry D) (H : ActualLayer D C) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B)
    (label : ∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j)) :
    OrderedFan D C s o := by
  let P := star D C s
  let d := P.length-2
  have ends := end_supports D C s
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb (C.rim.vertex s)
  have positions (j : Fin d) : forward b (o j)≤4 := by
    apply win
    rw [label]
    exact adjacent_original D.normalizedCover (adjacent_star D C s (midIndex D C s j) (by dsimp [midIndex]; omega))
  have adjacent (j k : Fin d) (eq : j.val+1=k.val) :
      1≤forward (o j) (o k) ∧ forward (o j) (o k)≤3 := by
    let l : Fin (P.length-1) := ⟨j.val+1,by have h:=k.isLt; dsimp [d] at h; omega⟩
    apply star_step D hR hb C H s l
    · exact (label j).symm
    · have kEq : (⟨l.val+1,by have := l.isLt; omega⟩:Fin P.length)=midIndex D C s k :=
        Fin.ext (by change j.val+1+1=k.val+1; omega)
      rw [kEq]; exact (label k).symm
  have asc (i k : Fin d) (h : i.val≤k.val) : forward b (o i) ≤ forward b (o k) := by
    have advance (t : ℕ) (tlt : i.val+t<d) : forward b (o i)≤forward b (o ⟨i.val+t,tlt⟩) := by
      induction t with
      | zero => exact le_rfl
      | succ u ih =>
        let a : Fin d := ⟨i.val+u,by omega⟩
        let z : Fin d := ⟨i.val+(u+1),tlt⟩
        have adj := adjacent a z (by dsimp [a,z]; omega)
        have near := lift_next D hb (positions a) (positions z) adj
        exact (ih (by omega)).trans near.le
    have kl := k.isLt
    have e : (⟨i.val+(k.val-i.val),by omega⟩:Fin d)=k := Fin.ext (by
      change i.val + (k.val - i.val) = k.val
      omega)
    rw [←e]
    exact advance _ _
  have mono : StrictMono (fun j=>forward b (o j)) := by
    intro i k ord
    have hv : i.val<k.val := ord
    let a : Fin d := ⟨i.val+1,by
      have hk : k.val < d := k.isLt
      omega⟩
    have adj := adjacent i a rfl
    exact (lift_next D hb (positions i) (positions a) adj).trans_le
      (asc a k (by change i.val+1≤k.val; omega))
  refine ⟨b,positions,mono,adjacent,?_,?_⟩
  · intro j hj
    apply D.owner_injective
    rw [label,guard_label,←ends.2.1]
    exact congrArg P.vertex (Fin.ext (by change j.val+1=1; omega))
  · intro j hj
    apply D.owner_injective
    rw [label,guard_label,←ends.2.2]
    exact congrArg P.vertex (Fin.ext (by change j.val+1=P.length-2; exact hj))

theorem increasing_fan (hR : R≤comparisonRadius) (hb : D.B=15) (C : CentralGeometry D) (H : ActualLayer D C)
    (s : Fin C.rim.size) (h₀ : (outerNonowners C).card=0) :
    OrderedFan D C s (ownerAt D C s h₀) :=
  increasing_fan_of_labels D hR hb C H s _ (ownerAt_label D C s h₀)

theorem span_le_of_ordered (hb : D.B=15) (C : CentralGeometry D) (s : Fin C.rim.size)
    {o : Fin ((star D C s).length-2) → Fin D.B} (ordered : OrderedFan D C s o) :
    span D C s≤4 := by
  let d := (star D C s).length-2
  have dl : 0<d := by have h := (end_supports D C s).1; dsimp [d]; omega
  let a : Fin d := ⟨0,dl⟩
  let z : Fin d := ⟨d-1,by omega⟩
  obtain ⟨b,win,mono,_,ha,hz⟩ := ordered
  dsimp only [span]
  rw [←ha a rfl,←hz z (by change d-1+1=d; omega)]
  rw [lift_difference D hb (win a) (win z) (mono.monotone (by change 0≤_; omega))]
  exact (Nat.sub_le _ _).trans (win z)

theorem span_le (hR : R≤comparisonRadius) (hb : D.B=15) (C : CentralGeometry D) (H : ActualLayer D C)
    (h₀ : (outerNonowners C).card=0) (s : Fin C.rim.size) : span D C s≤4 :=
  span_le_of_ordered D hb C s (increasing_fan D hR hb C H s h₀)

theorem no_attachment (C : CentralGeometry D) (H : ActualLayer D C) : (outerNonowners C).card=0 := by
  simp [outerNonowners,H.full_patch]

end
end DiskCovering.N24.Lower.B15.OriginalFans
