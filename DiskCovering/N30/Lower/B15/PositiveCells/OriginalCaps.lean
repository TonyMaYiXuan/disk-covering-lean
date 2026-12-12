module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Complete
public import DiskCovering.N30.Lower.B15.FourPointCap
public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance Classification.LimitDiagram
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Each positive original triangle keeps its original cyclic orientation at
the minimizer. Its three labels and its empty-circle witness are frozen by
the trace, which also rules out a flat limiting face. -/
theorem original_face_left (f : (original M).val.Face) {a b x : Fin (original M).val.m}
    (edge : (a,b)∈directedEdges (positiveTriangle f)) (hx : x∈f.val) (xa : x≠a) (xb : x≠b) :
    0<orient ((scaled M).c a) ((scaled M).c b) ((scaled M).c x) := by
  let D:=original M
  let t:=positiveTriangle f
  have mem : labels D f∈(shape D).1:=Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  have lim:=(limit_contacts M _ mem).1
  have scale (u v z : Point) :
      orient (vsmul (Q M) u) (vsmul (Q M) v) (vsmul (Q M) z)=(Q M)^2*orient u v z := by
    dsimp [orient,cross,vsub,vsmul]; ring
  have hQ : 0<Q M:=zero_lt_one.trans (admissible M).1
  have pos : 0<orient ((scaled M).c t.a) ((scaled M).c t.b) ((scaled M).c t.c) := by
    change 0<orient (vsmul (Q M) _) (vsmul (Q M) _) (vsmul (Q M) _)
    rw [scale]
    exact mul_pos (sq_pos_of_pos hQ) lim
  rw [←positiveTriangle_vertices f] at hx
  change x∈t.vertices at hx
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hx
  change (a,b)∈directedEdges t at edge
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eqn : x=t.c:=(hx.resolve_left xa).resolve_left xb
    simpa only [eqn] using pos
  · have eqn : x=t.a:=by grind
    rw [eqn,←orient_cyclic]
    exact pos
  · have eqn : x=t.b:=by grind
    rw [eqn,orient_cyclic]
    exact pos

variable (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)

include H in
theorem outside_of_load (i : Fin (original M).val.B) (two : 2≤(original M).val.B)
    (uniq : ∀ j,(scaled M).q j=(scaled M).q i → j=i) (pos : 0<radialWeight (scaled M) w i) :
    let s:=scaled M
    orient (s.c (site (.inr (i,false)))) (s.c (site (.inr (i,true)))) (s.q i)<0 := by
  let s:=scaled M
  let p:=s.q i
  let a:=s.c (site (.inr (i,false)))
  let b:=s.c (site (.inr (i,true)))
  have ah : 0<dot p (vsub p a):=pin_inward M i false
  have bh : 0<dot p (vsub p b):=pin_inward M i true
  obtain ⟨_,_,neg,pos,_,_⟩:=end_sides_of_unique M H i pos two uniq
  have hi : sqNorm p*orient a b p =
      dot p (vsub p b)*cross p a-dot p (vsub p a)*cross p b := by
    dsimp [sqNorm,orient,dot,vsub,cross];ring
  have pp : 0<sqNorm p := by
    change 0<sqNorm (s.q i)
    rw [(admissible M).2.1]
    exact sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have d : sqNorm p*orient a b p<0 := by
    rw [hi]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg bh neg).trans (mul_pos ah pos))
  change orient a b p<0
  by_contra! bad
  exact (not_lt_of_ge (mul_nonneg pp.le bad)) d

include hB H in
theorem limiting_outside (i : Fin (original M).val.B) :
    let s:=scaled M
    orient (s.c (site (.inr (i,false)))) (s.c (site (.inr (i,true)))) (s.q i)<0 :=
  outside_of_load M H i (by rw [show (original M).val=M.diagram from M.trace_initial,hB];decide)
    (fun _ eq=>positive_switch_injective M hB eq) (Sweep.all_pins M hB H i)

include H in
/-- The cap across the boundary edge of any positively loaded, isolated original switch. -/
theorem cap_of_load (i : Fin (original M).val.B) (two : 2≤(original M).val.B)
    (uniq : ∀ j,(scaled M).q j=(scaled M).q i → j=i) (pos : 0<radialWeight (scaled M) w i)
    (f : (original M).val.Face)
    (x : Fin (original M).val.m) (ha : (original M).val.boundary.owner i∈f.val)
    (hb : (original M).val.boundary.owner ((original M).val.boundary.next i)∈f.val)
    (hx : x∈f.val) (xa : x≠(original M).val.boundary.owner i)
    (xb : x≠(original M).val.boundary.owner ((original M).val.boundary.next i)) :
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.c x) (b.1+a.1-(s.q i).1,b.2+a.2-(s.q i).2)≤1 := by
  let D:=(original M).val
  let s:=scaled M
  let p:=s.q i
  let a:=D.boundary.owner i
  let b:=D.boundary.owner (D.boundary.next i)
  let c:=s.w f
  have dist (u v : Point) : sqDist u v=sqDist v u := by dsimp [sqDist];ring
  have tie (u v : Fin D.m) (hu : u∈f.val) (hv : v∈f.val) :
      sqDist (s.c u) c=sqDist (s.c v) c := by
    rw [dist (s.c u) c,dist (s.c v) c]
    exact le_antisymm (tip_nearest M (.inl ⟨f,⟨u,hu⟩⟩) v) (tip_nearest M (.inl ⟨f,⟨v,hv⟩⟩) u)
  have ab : a≠b:=D.boundary.neighbor_labels_ne
    (by have bnd:=D.boundary.seven_le_count D.normalizedCover D.rho_half;omega) i
  have faceLeft:=original_face_left M f (boundary_face_directed D.boundary D.normalizedCover D.rho_half i f ha hb) hx xa xb
  have fp : 0<orient (s.c b) (s.c x) (s.c a):=by rwa [←orient_cyclic]
  have sp : orient (s.c b) p (s.c a)≤0:=by rw [←orient_cyclic]; exact (outside_of_load M H i two uniq pos).le
  have caps := end_sides_of_unique M H i pos two uniq
  have aa : sqDist (s.c a) p=(1:ℝ)^2:=by rw [dist]; exact caps.1.trans (by norm_num)
  have bb : sqDist (s.c b) p=(1:ℝ)^2:=by rw [dist]; exact caps.2.1.trans (by norm_num)
  have bound : sqDist (s.c b) c≤(1:ℝ)^2:=by
    rw [dist,one_pow]
    exact sub_nonpos.mp (rods M (.inl ⟨f,⟨b,hb⟩⟩))
  change sqDist (s.c x) ((s.c b).1+(s.c a).1-p.1,(s.c b).2+(s.c a).2-p.2)≤1
  simpa only [one_pow] using four_point_cap
    (sqDist_pos ((distinct_sites M).ne ab)) bb aa (tie b a hb ha) (tie b x hb hx)
    bound fp.le sp

include hB H in
/-- The physical SOO cap for any original boundary face, in the same
limiting coordinates as the fifteen strictly positive original switches.
The witness of this face can have slack and needs no positive multiplier. -/
theorem original_four_cap (i : Fin (original M).val.B) (f : (original M).val.Face)
    (x : Fin (original M).val.m) (ha : (original M).val.boundary.owner i∈f.val)
    (hb : (original M).val.boundary.owner ((original M).val.boundary.next i)∈f.val)
    (hx : x∈f.val) (xa : x≠(original M).val.boundary.owner i)
    (xb : x≠(original M).val.boundary.owner ((original M).val.boundary.next i)) :
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.c x) (b.1+a.1-(s.q i).1,b.2+a.2-(s.q i).2)≤1 :=
  cap_of_load M H i (by rw [show (original M).val=M.diagram from M.trace_initial,hB];decide)
    (fun _ eq=>positive_switch_injective M hB eq) (Sweep.all_pins M hB H i) f x ha hb hx xa xb

end
end DiskCovering.N30.Lower.B15.PositiveCells
