module

public import DiskCovering.N24.Lower.B16.CapBoundary
public import DiskCovering.N24.Lower.B16.ShortOwnerPocket

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OwnerSpans
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N24.Lower.B16.CapBoundary DiskCovering.N24.Lower.B16.FanCount
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D) (hb : D.B=16)

def step (i j : Fin 16) : ℤ :=
  (j.val:ℤ)-i.val + (if j.val + 8 < i.val then 16 else if i.val + 8 < j.val then -16 else 0)

private theorem antisymm (i j : Fin 16) : step i j+step j i=0 := by
  unfold step;split_ifs <;> omega

private theorem triangle (a b c : Fin 16)
    (ab : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤4) (bc : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan b c≤4)
    (ca : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan c a≤4) : step a b+step b c+step c a=0 := by
  have ha:=a.isLt
  have hb':=b.isLt
  have hc:=c.isLt
  dsimp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan] at ab bc ca
  unfold step
  split_ifs <;> omega

/-- Every pair of owner vertices of an original face is within four original
steps (up to reversal), by applying the two endpoint responsibility arcs. -/
theorem face_span (hb : D.B=16) (hr : R≤comparisonRadius) (f : D.Face) (i j : Fin D.B)
    (fi : D.boundary.owner i∈f.val) (fj : D.boundary.owner j∈f.val) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤4 := by
  by_cases ij : i=j
  · subst j;simp [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan]
  have edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j) :=
    ⟨D.owner_injective.ne ij,D.witness f,D.witness_nearest f fi,D.witness_nearest f fj⟩
  let w : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center).Walk
      (D.boundary.owner i) (D.boundary.owner j) := .cons edge .nil
  have H:=DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (M:=10) (ℓ:=1) (θ:=Real.pi/3) (A:=(Minimality.SupportPrices.capQ:ℝ))
    (D.rho_lt.le.trans hr) (by norm_num [Minimality.SupportPrices.capQ])
    (fun k=>(Minimality.SupportPrices.actual_arc_domain D (D.rho_lt.le.trans hr) k).2.trans
      Minimality.SupportPrices.coarse_arc_bound)
    (by positivity) (by linarith only [Real.pi_pos])
    (by rw [show Real.pi/3/2=Real.pi/6 by ring,Real.sin_pi_div_six];norm_num [comparisonRadius,comparisonQ])
    (by norm_num [Minimality.SupportPrices.capQ];linarith only [Real.pi_pos])
    (by change 10+2≤D.B;omega) (by change D.B≤2*10;omega) w (by simp [w, SimpleGraph.Walk.length])
  change DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤D.B-10-2 at H
  exact H.trans (by omega)

def span (p : Position D C hb) : ℤ :=
  step ((owners D C hb p).1.cast hb) ((owners D C hb p).2.cast hb)

private def index (v : Fin D.m) : Fin 16 :=
  if h : v∈unitBoundaryCells D.center then ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨v,h⟩).cast hb else 0

private theorem index_owner (i : Fin D.B) : index D hb (D.boundary.owner i)=i.cast hb := by
  rw [index,dite_eq_left (D.boundary.owner_boundary i)]
  have eq : (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨D.boundary.owner i,D.boundary.owner_boundary i⟩=i :=
    D.owner_injective ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _)
  rw [eq]

private theorem cast_span (i j : Fin D.B) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (i.cast hb) (j.cast hb)=DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j := by
  unfold DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan
  simp only [Fin.val_cast,hb]

theorem abs_span (hr : R≤comparisonRadius) (p : Position D C hb) : |span D C hb p|≤4 := by
  obtain ⟨_,sh,_⟩:=owners_spec D C hb p
  have H:=face_span D hb hr (middle D C hb p) (owners D C hb p).1 (owners D C hb p).2
    (by rw [sh];simp) (by rw [sh];simp)
  rw [←cast_span D hb] at H
  let i:=(owners D C hb p).1.cast hb
  let j:=(owners D C hb p).2.cast hb
  change DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤4 at H
  have hi:=i.isLt
  have hj:=j.isLt
  change |step i j|≤4
  dsimp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan] at H
  rw [abs_le]
  unfold step;split_ifs <;> omega

/-- The short signed advance on each physical shell side is forward. The
seven distinct rim supports keep all nonowners outside the short pocket. -/
theorem positive (hr : R≤comparisonRadius) (p : Position D C hb) : 0<span D C hb p := by
  let e:=owners D C hb p
  let f:=middle D C hb p
  obtain ⟨ne,sh,arrow⟩:=owners_spec D C hb p
  have small:=abs_span D C hb hr p
  change |step (e.1.cast hb) (e.2.cast hb)|≤4 at small
  change 0<step (e.1.cast hb) (e.2.cast hb)
  by_contra! neg
  let k:=(e.1.val+16-e.2.val)%16
  have ir : e.1.val<16 := hb ▸ e.1.isLt
  have jr : e.2.val<16 := hb ▸ e.2.isLt
  have distinct : e.1.val≠e.2.val := fun eq=>ne (Fin.ext eq)
  have bounds : 1≤k ∧ k≤4 := by
    rw [abs_le] at small
    simp only [step,Fin.val_cast] at neg small
    dsimp only [k]
    split_ifs at neg <;> split_ifs at small <;> omega
  have last : DiskCovering.N24.Lower.B16.ShortOwnerPocket.site D e.2 k=D.boundary.owner e.1 := by
    apply congrArg D.boundary.owner
    apply Fin.ext
    simp only [DiskCovering.N24.Lower.B16.ShortOwnerPocket.step_val, hb]
    dsimp only [k];omega
  have backward : (DiskCovering.N24.Lower.B16.ShortOwnerPocket.site D e.2 k,DiskCovering.N24.Lower.B16.ShortOwnerPocket.site D e.2 0)∈sides D f := by
    rw [last];exact arrow
  by_cases single : k=1
  · have last1 : D.boundary.owner (D.boundary.next e.2)=D.boundary.owner e.1 := by simpa [single,DiskCovering.N24.Lower.B16.ShortOwnerPocket.site] using last
    have left : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
    have right : D.boundary.owner (D.boundary.next e.2)∈f.val := by rw [last1,show f.val=_ from sh];simp [e]
    have forward := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half e.2 f left right
    rw [last1] at forward
    exact DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f arrow forward
  · apply DiskCovering.N24.Lower.B16.ShortOwnerPocket.no_backward D C hb e.2 k (by omega) bounds.2 f _ backward
    refine ⟨C.rim.vertex p.1,?_,?_⟩
    · rw [show f.val=_ from sh];simp
    · exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset C.root
        (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1)

/-- The canonical advance recovers the very same endpoint on the original
boundary cycle, including for a step that crosses label zero. -/
theorem endpoint (p : Position D C hb) (pos : 0<span D C hb p) :
    DiskCovering.N24.Lower.B16.ShortOwnerPocket.site D (owners D C hb p).1 (span D C hb p).toNat=
      D.boundary.owner (owners D C hb p).2 := by
  let e:=owners D C hb p
  apply congrArg D.boundary.owner
  apply Fin.ext
  simp only [DiskCovering.N24.Lower.B16.ShortOwnerPocket.step_val, hb]
  have ir : e.1.val<16 := hb ▸ e.1.isLt
  have jr : e.2.val<16 := hb ▸ e.2.isLt
  change (e.1.val+(step (e.1.cast hb) (e.2.cast hb)).toNat)%16=e.2.val
  change 0<step (e.1.cast hb) (e.2.cast hb) at pos
  simp only [step,Fin.val_cast] at pos ⊢
  split_ifs at * <;> omega

/-- The canonical signed spans of the actual retained SOO edges sum to
sixteen. A pure three-owner face cannot itself wind in the label cycle:
all three of its edges have at most four steps and twelve is below sixteen. -/
theorem span_sum (hr : R≤comparisonRadius) : (∑ p : Position D C hb,span D C hb p)=16 := by
  let value (e : Fin D.m × Fin D.m) : ℝ := (step (index D hb e.1) (index D hb e.2):ℤ)
  have rev (f : D.Face) (e : Fin D.m × Fin D.m) (_ : e∈sides D f) (_ : outerSide D e) :
      value e+value e.swap=0 := by
    change (step (index D hb e.1) (index D hb e.2) : ℝ) +
      (step (index D hb e.2) (index D hb e.1) : ℝ) = 0
    exact_mod_cast antisymm (index D hb e.1) (index D hb e.2)
  have closed (f : D.Face) (fp : f∈DiskCovering.N24.Lower.B16.FanCount.pure D) : (∑ e∈sides D f,value e)=0 := by
    let t:=positiveTriangle f
    have valid:=positiveTriangle_valid D.normalizedCover f
    have az : t.a∈f.val := by rw [←positiveTriangle_vertices f];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have bz : t.b∈f.val := by rw [←positiveTriangle_vertices f];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have cz : t.c∈f.val := by rw [←positiveTriangle_vertices f];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have short (a b : Fin D.m) (ha : a∈f.val) (hb' : b∈f.val) :
        DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan (index D hb a) (index D hb b)≤4 := by
      obtain ⟨i,hi⟩:=(D.owner_iff a).mp (pure_vertex D fp a ha)
      obtain ⟨j,hj⟩:=(D.owner_iff b).mp (pure_vertex D fp b hb')
      rw [←hi,←hj,index_owner,index_owner,cast_span D hb]
      exact face_span D hb hr f i j (hi.symm ▸ ha) (hj.symm ▸ hb')
    have noab : (t.a,t.b)≠(t.b,t.c) := fun eq=>valid.1.1 (congrArg Prod.fst eq)
    have noac : (t.a,t.b)≠(t.c,t.a) := fun eq=>valid.2.2.1 (congrArg Prod.fst eq).symm
    have nobc : (t.b,t.c)≠(t.c,t.a) := fun eq=>valid.2.1.1 (congrArg Prod.fst eq)
    have T:=triangle _ _ _ (short _ _ az bz) (short _ _ bz cz) (short _ _ cz az)
    change (∑ e∈directedEdges t,value e)=0
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      noab,noac,nobc,or_self,not_false_eq_true,Finset.sum_singleton,value]
    exact_mod_cast (by simpa only [add_assoc] using T :
      step (index D hb t.a) (index D hb t.b)+(step (index D hb t.b) (index D hb t.c)+
        step (index D hb t.c) (index D hb t.a))=0)
  have H:=owner_integral D C hb value rev closed
  have border : (∑ e∈DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary,value e)=16 := by
    rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image
      (fun _ _ _ _ eq=>D.owner_injective (congrArg Prod.fst eq))]
    have one (i : Fin D.B) : value (D.boundary.owner i,D.boundary.owner (D.boundary.next i))=1 := by
      simp only [value,index_owner]
      have hval : (D.boundary.next i).val=(i.val+1)%16 := by change _ % D.B = _; simp only [hb]
      have il : i.val<16 := hb ▸ i.isLt
      have s : step (i.cast hb) ((D.boundary.next i).cast hb)=1 := by
        unfold step;simp only [Fin.val_cast,hval];split_ifs <;> omega
      exact_mod_cast s
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hb,nsmul_eq_mul]; norm_num
  rw [border] at H
  simp only [value,index_owner] at H
  exact_mod_cast H

end
end DiskCovering.N24.Lower.B16.OwnerSpans
