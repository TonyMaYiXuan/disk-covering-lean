module

public import DiskCovering.N30.Lower.Classification.OwnerOpening.Trace
public import DiskCovering.N30.Lower.Geometry.RadialBoundaryIncidence
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerOpening
open DiskCovering.Geometry.Basic (sqDist_eq sqDist_pos sqNorm vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (StrictNearest unitBoundaryCells)
open Filter DiskCovering.N30.Lower.Classification.LimitDiagram DiskCovering.N30.Lower.Classification.MinimumStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped Topology Classical
noncomputable section

variable {m : ℕ} {R : ℝ}

def labelsOnCircle (D : Diagram m R) :=
  Finset.univ.image (fun i : Fin D.val.B=>Fin.cast D.property (D.val.boundary.owner i))

private theorem in_labels (D : Diagram m R) (j : Fin m) :
    j∈labelsOnCircle D ↔ ∃ i k,(shape D).2 i=some (j,k) := by
  constructor
  · intro mem
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp mem
    refine ⟨idx (ownerCount D) i,Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next i)),?_⟩
    simp [shape,ownerPair,idx,ownerCount,i.isLt,eq]
  · rintro ⟨i,k,eq⟩
    change ownerPair D i=some (j,k) at eq
    unfold ownerPair at eq
    split at eq
    next h =>
      obtain ⟨a,_⟩:=Prod.mk.inj (Option.some.inj eq)
      exact Finset.mem_image.mpr ⟨⟨i.val,h⟩,Finset.mem_univ _,a⟩
    next => contradiction

private theorem persist {ρ : ℝ} (M : StrictModel ρ) {p : Point} {j : Fin M.count}
    (h : StrictNearest M.minimizer j p) : ∀ᶠ k in atTop,StrictNearest (sites (points (M.trace k))) j p := by
  have lim (v : Fin M.count) : Tendsto (fun k=>sqDist p (sites (points (M.trace k)) v)) atTop
      (𝓝 (sqDist p (M.minimizer v))):=by
    rw [←M.trace_sites]
    exact ((show Continuous (fun q : Slot M.count→Point=>sqDist p (sites q v)) by fun_prop [sites,sqDist]).tendsto _).comp M.trace_points
  have prices (v : Fin M.count) : ∀ᶠ k in atTop,v≠j →
      sqDist p (sites (points (M.trace k)) j)<sqDist p (sites (points (M.trace k)) v):=by
    by_cases eq : v=j
    · exact Eventually.of_forall fun _ ne=>(ne eq).elim
    · exact ((lim j).eventually_lt (lim v) (h.2 v eq)).mono (fun _ lt _=>lt)
  filter_upwards [eventually_all.mpr prices] with k hk
  exact ⟨h.1,hk⟩

private theorem original_strict (D : Diagram m R) (p : Point) (j : Fin m) (h : StrictNearest (sites (points D)) j p) :
    StrictNearest D.val.center (Fin.cast D.property.symm j) p := by
  refine ⟨h.1,fun i ne=>?_⟩
  have diff : Fin.cast D.property i≠j:=by
    intro e;apply ne;exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val e)
  simpa only [sites,points,Fin.cast_cast,Fin.cast_refl,id_eq] using h.2 _ diff

theorem original_subset {ρ : ℝ} (M : StrictModel ρ) : strictOwners M.minimizer⊆labelsOnCircle (original M) := by
  intro j mem
  obtain ⟨p,u,near⟩:=(Finset.mem_filter.mp mem).2
  obtain ⟨k,h⟩:=(persist M near).exists
  let D:=M.trace k
  have strict:=original_strict D p j h
  have weak : (Fin.cast D.property.symm j)∈unitBoundaryCells D.val.center:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,u,strict.1,fun l=>?_⟩
    by_cases e : l=Fin.cast D.property.symm j
    · rw [e]
    · exact (strict.2 l e).le
  obtain ⟨i,hi⟩:=(D.val.boundary.owner_range _).mp weak
  have inD : j∈labelsOnCircle D:=Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,by rw [hi]; rfl⟩
  obtain ⟨v,l,eq⟩:=(in_labels D j).mp inD
  exact (in_labels (original M) j).mpr ⟨v,l,by simpa only [D,M.frozen k] using eq⟩

theorem sixteen_labels {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16) (hn : M.count≤30) :
    strictOwners M.minimizer=labelsOnCircle (original M) := by
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  have upper : (labelsOnCircle (original M)).card≤16:=by
    simpa only [labelsOnCircle,Finset.card_univ,Fintype.card_fin,count] using
      (Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin (original M).val.B=>Fin.cast (original M).property ((original M).val.boundary.owner i)))
  exact Finset.eq_of_subset_of_card_le (original_subset M) (upper.trans (sixteen_strict M hn))

private theorem chord_on_arc (D : RadialStrictVoronoiCover m R) (i : Fin D.B) (p : Point)
    (u : sqNorm p=1) (s : StrictNearest D.center (D.boundary.owner (D.boundary.next i)) p) :
    sqDist p (D.boundary.switch i)≤sqDist (D.boundary.switch (D.boundary.next i)) (D.boundary.switch i) := by
  let C:=D.boundary
  let j:=C.next i
  obtain ⟨v,lo,hi,val⟩:=exists_boundary_turn_in_period u (C.turns ⟨0,by omega⟩)
  obtain ⟨l,win⟩:=DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.exists_owning_closed_arc C lo.le (by rwa [C.period])
  have same : l=j:=by
    apply C.owner_injective
    by_contra ne
    have strict:=s.2 (C.owner l) ne
    have weak:=(C.owns_arc l v win).2 (C.owner j)
    rw [val] at weak
    exact strict.not_ge weak
  subst l
  let a:=C.turns j.castSucc
  let b:=C.turns j.succ
  have cap:=C.arc_span_lt_one_sixth D.normalizedCover D.rho_half j
  change b-a<1/6 at cap
  have low : 0≤2*Real.pi*(v-a):=mul_nonneg (by positivity) (sub_nonneg.mpr win.1)
  have h : 2*Real.pi*(b-a)≤Real.pi:=by nlinarith only [mul_lt_mul_of_pos_left cap Real.pi_pos,Real.pi_pos]
  have le : 2*Real.pi*(v-a)≤2*Real.pi*(b-a):=mul_le_mul_of_nonneg_left (by linarith only [win.2]) (by positivity)
  have cos:=Real.cos_le_cos_of_nonneg_of_le_pi low h le
  rw [D.boundary.switch_eq_next_start i,←val]
  change sqDist (boundaryPoint v) (boundaryPoint a)≤sqDist (boundaryPoint b) (boundaryPoint a)
  simp only [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_dot]
  linarith only [cos]

private theorem chord_tag (D : Diagram m R) (b : Fin (m+1)) (i : Fin b.val) (a j : Fin m) (p : Point)
    (same : b=ownerCount D) (tag : (shape D).2 (idx b i)=some (a,j))
    (u : sqNorm p=1) (near : StrictNearest (sites (points D)) j p) :
    sqDist p (pin (points D) (idx b i))≤sqDist (pin (points D) (idx b ((finRotate b.val) i))) (pin (points D) (idx b i)) := by
  subst b
  have pair : Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next i))=j:=by
    have hp : ∃ (h : i.val < D.val.B),
        Fin.cast D.property (D.val.boundary.owner ⟨i.val,h⟩)=a ∧
        Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next ⟨i.val,h⟩))=j:=by
      simpa [shape,ownerPair,idx,ownerCount] using tag
    exact hp.choose_spec.2
  have near':=original_strict D p j near
  have fixed : Fin.cast D.property.symm j=D.val.boundary.owner (D.val.boundary.next i):=
    Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val pair.symm)
  rw [fixed] at near'
  have atpin (k : Fin (ownerCount D).val) : pin (points D) (idx (ownerCount D) k)=D.val.boundary.switch k:=by
    have hk : k.val<D.val.B:=k.isLt
    simp [pin,points,idx,ownerCount,hk]; rfl
  have nxt : (finRotate (ownerCount D).val) i=D.val.boundary.next i:=
    (DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.val.boundary i).symm
  rw [atpin i,atpin ((finRotate (ownerCount D).val) i),nxt]
  exact chord_on_arc D.val i p u near'

theorem separated_of_strict {ρ : ℝ} (M : StrictModel ρ) (two : 2≤(original M).val.B)
    (i : Fin (original M).val.B) (mem : Fin.cast (original M).property
      ((original M).val.boundary.owner ((original M).val.boundary.next i))∈strictOwners M.minimizer) :
    (scaled M).q i≠(scaled M).q ((original M).val.boundary.next i) := by
  let D:=original M
  let b:=ownerCount D
  let l:=Fin.cast D.property (D.val.boundary.owner i)
  let j:=Fin.cast D.property (D.val.boundary.owner (D.val.boundary.next i))
  have lj : l≠j:=by
    intro eq
    have he:=D.val.boundary.owner_injective (Fin.ext (by simpa only [l,j,Fin.val_cast] using congrArg Fin.val eq))
    exact (D.val.boundary.next_ne_self two i) he.symm
  change j∈strictOwners M.minimizer at mem
  obtain ⟨p,unit,win⟩:=(Finset.mem_filter.mp mem).2
  have tag : (shape D).2 (idx b i)=some (l,j):=original_switch M i
  let I:=idx b i
  let J:=idx b ((finRotate b.val) i)
  have sep : sqDist p (pin M.positions I)≤sqDist (pin M.positions J) (pin M.positions I):=by
    apply le_of_tendsto_of_tendsto
      (((show Continuous (fun f : Slot M.count→Point=>sqDist p (pin f I)) by fun_prop [pin,sqDist]).tendsto _).comp M.trace_points)
      (((show Continuous (fun f : Slot M.count→Point=>sqDist (pin f J) (pin f I)) by fun_prop [pin,sqDist]).tendsto _).comp M.trace_points)
    filter_upwards [persist M win] with k near
    exact chord_tag (M.trace k) b i l j p (ownerCount_eq (M.frozen k)).symm
      (by rw [M.frozen k];exact tag) unit near
  have left:=((limit_switch M I l j tag).2 l (by simp)).2.2 j
  intro collision
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.val.boundary] at collision
  have Qpos : 0<Q M:=zero_lt_one.trans (admissible M).1
  have eqpin : pin M.positions I=pin M.positions J:=by
    change vsmul (Q M) (pin M.positions I)=vsmul (Q M) (pin M.positions J) at collision
    apply Prod.ext
    · exact mul_left_cancel₀ Qpos.ne' (congrArg Prod.fst collision)
    · exact mul_left_cancel₀ Qpos.ne' (congrArg Prod.snd collision)
  rw [←eqpin,show sqDist (pin M.positions I) (pin M.positions I)=0 by simp [sqDist]] at sep
  have diff : p≠pin M.positions I:=by
    rintro rfl
    exact (win.2 l lj).not_ge left
  exact sep.not_gt (sqDist_pos diff)

theorem separated {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16) (hn : M.count≤30)
    (i : Fin (original M).val.B) : (scaled M).q i≠(scaled M).q ((original M).val.boundary.next i) := by
  have count : (original M).val.B=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hb]
  apply separated_of_strict M (by omega) i
  rw [sixteen_labels M hb hn]
  exact Finset.mem_image.mpr ⟨(original M).val.boundary.next i,Finset.mem_univ _,rfl⟩

end
end DiskCovering.N30.Lower.Classification.OwnerOpening
