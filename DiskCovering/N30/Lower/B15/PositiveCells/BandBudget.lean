module

public import DiskCovering.N30.Lower.B15.PositiveCells.HighLabels

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation DiskCovering.N30.Lower.B15.Annulus
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def originalArea (f : (original M).val.Face) : ℝ :=
  let t:=positiveTriangle f
  orient (originalCenter M t.a) (originalCenter M t.b) (originalCenter M t.c)/2

theorem face_upper_precise (f : (original M).val.Face) :
    originalArea M f≤(DiskCovering.N30.Lower.B15.Annulus.tri:ℝ)*(optimalRadius M.count)^2 := by
  let t:=positiveTriangle f
  have mem (v : Fin (original M).val.m) (h : v∈t.vertices) : v∈f.val:=positiveTriangle_vertices f ▸ h
  have hit (v : Fin (original M).val.m) (h : v∈t.vertices) :=
    physical_face_rod M f ⟨v,mem v h⟩
  have h:=triangle_charge_precise _ _ _ _ _ (hit t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
    (hit t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])) (hit t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]))
  change orient _ _ _/2≤_
  linarith only [h]

theorem face_upper (f : (original M).val.Face) :
    originalArea M f≤(DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit:ℝ)*(optimalRadius M.count)^2 :=
  (face_upper_precise M f).trans (mul_le_mul_of_nonneg_right
    (by norm_num [DiskCovering.N30.Lower.B15.Annulus.tri,DiskCovering.N30.Lower.B15.PositiveCells.LooseRows.triangleLimit]) (sq_nonneg _))

theorem face_flux (f : (original M).val.Face) :
    (∑ e∈directedEdges (positiveTriangle f),cross (originalCenter M e.1) (originalCenter M e.2))=2*originalArea M f:=by
    let D:=(original M).val
    let c:=originalCenter M
    let weight (e : Fin D.m×Fin D.m):=cross (c e.1) (c e.2)
    let t:=positiveTriangle f
    have valid:=positiveTriangle_valid D.normalizedCover f
    have ab : (t.a,t.b)≠(t.b,t.c):=fun e=>valid.1.1 (congrArg Prod.fst e)
    have ac : (t.a,t.b)≠(t.c,t.a):=fun e=>valid.2.2.1 (congrArg Prod.fst e).symm
    have bc : (t.b,t.c)≠(t.c,t.a):=fun e=>valid.2.1.1 (congrArg Prod.fst e)
    change (∑ e∈directedEdges t,weight e)=2*(orient (c t.a) (c t.b) (c t.c)/2)
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      ab,ac,bc,or_self,not_false_eq_true,Finset.sum_singleton]
    dsimp [weight,orient,cross,vsub]; ring

theorem all_face_area :
    (1/2)*∑ i,cross (originalCenter M ((original M).val.boundary.owner i))
      (originalCenter M ((original M).val.boundary.owner ((original M).val.boundary.next i))) =
    ∑ f,originalArea M f := by
  let D:=(original M).val
  let c:=originalCenter M
  let weight (e : Fin D.m×Fin D.m):=cross (c e.1) (c e.2)
  have localSum (f : D.Face) : (∑ e∈directedEdges (positiveTriangle f),weight e)=2*originalArea M f:=face_flux M f
  have sum:=sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f=>directedEdges (positiveTriangle f)) weight
    (fun f _ g _ e he hg=>directed_edge_unique D.normalizedCover f g e he hg)
    (fun e _=>by dsimp [weight,cross]; ring)
  rw [(diagram_faces D).1,outerEdges,Finset.sum_image] at sum
  · simp only [localSum,←Finset.mul_sum] at sum
    change _=(∑ f : D.Face,originalArea M f)
    change 2*(∑ f : D.Face,originalArea M f)=(∑ i,weight (D.boundary.owner i,D.boundary.owner (D.boundary.next i))) at sum
    change (1/2)*(∑ i,weight (D.boundary.owner i,D.boundary.owner (D.boundary.next i)))=_
    linarith only [sum]
  · intro i _ j _ he;exact D.boundary.owner_injective (congrArg Prod.fst he)

theorem directed_area (f : (original M).val.Face) {a b c : Fin (original M).val.m}
    (edge : (a,b)∈directedEdges (positiveTriangle f)) (hc : c∈f.val) (ha : c≠a) (hb : c≠b) :
    orient (originalCenter M a) (originalCenter M b) (originalCenter M c)/2=originalArea M f := by
  let t:=positiveTriangle f
  rw [←positiveTriangle_vertices f] at hc
  change c∈t.vertices at hc
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hc
  change (a,b)∈directedEdges t at edge
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at edge
  change _=orient (originalCenter M t.a) (originalCenter M t.b) (originalCenter M t.c)/2
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [(hc.resolve_left ha).resolve_left hb]
  · have he : c=t.a:=by grind
    rw [he,←orient_cyclic (originalCenter M t.a) (originalCenter M t.b) (originalCenter M t.c)]
  · have he : c=t.b:=by grind
    rw [he,orient_cyclic (originalCenter M t.c) (originalCenter M t.a) (originalCenter M t.b)]

def OrientedAt (rev : Bool) (I : Site→N M) (t : Tri) (f : (original M).val.Face) : Prop :=
  ∃ a b c : Fin (original M).val.m,I t.1=.site a ∧ I t.2.1=.site b ∧ I t.2.2=.site c ∧
    c∈f.val ∧ c≠a ∧ c≠b ∧ (if rev then (b,a) else (a,b))∈directedEdges (positiveTriangle f)

theorem placed_area (rev : Bool) (I : Site→N M) (t : Tri) (f : (original M).val.Face) (h : OrientedAt M rev I t f) :
    area (boundary t) (Z M rev I)=originalArea M f := by
  obtain ⟨a,b,c,ha,hb,hc,mem,ca,cb,edge⟩:=h
  let C:=originalCenter M
  cases rev with
  | false =>
    rw [←directed_area M f edge mem ca cb]
    simp [area,boundary,Z,ha,hb,hc,position,reflect,orient,cross,vsub]; ring
  | true =>
    rw [←directed_area M f edge mem cb ca]
    simp [area,boundary,Z,ha,hb,hc,position,reflect,orient,cross,vsub]; ring

/-- The interval triangles are original oriented faces; choosing a named
face twice is excluded by the embedded face indexing. -/
structure BandFaces (rev : Bool) (I : Site→N M) (w : List ℕ) where
  index : Fin (band w).length ↪ (original M).val.Face
  labelled : ∀ k, OrientedAt M rev I ((band w)[k.val]) (index k)

private theorem area_flat (ts : List Tri) (z : Site→Point) :
    area (ts.flatMap boundary) z=(ts.map (fun t=>area (boundary t) z)).sum := by
  induction ts with
  | nil => simp [area]
  | cons t ts ih =>
    simp only [List.flatMap_cons,area_add,List.map_cons,List.sum_cons,ih]

theorem band_sum {rev : Bool} {I : Site→N M} {w : List ℕ} (F : BandFaces M rev I w) :
    area ((band w).flatMap boundary) (Z M rev I)=∑ k,originalArea M (F.index k) := by
  let T:=band w
  let z:=Z M rev I
  have lists : ((List.finRange T.length).map (fun i=>T[i.val]))=T:=List.map_getElem_finRange _
  rw [area_flat,Fin.sum_univ_def]
  apply congrArg List.sum
  calc
    T.map (fun t=>area (boundary t) z)=
        (List.finRange T.length).map (fun k=>area (boundary (T[k.val])) z) := by
          have h:=congrArg (List.map (fun t=>area (boundary t) z)) lists
          simpa only [List.map_map,Function.comp_def] using h.symm
    _ = _ := List.map_congr_left (fun k _=>placed_area M rev I _ _ (F.labelled k))

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
