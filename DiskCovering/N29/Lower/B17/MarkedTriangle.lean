module

public import DiskCovering.N29.Lower.B17.MarkedChartExit
public import DiskCovering.N29.Lower.B17.Fan.Faces
public import DiskCovering.N29.Lower.Classification.OriginalFaces
meta import DiskCovering.N29.Lower.B17.MarkedChartExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Radial (sqDist_vsmul)
open Geometry.Basic (cross length vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra Geometry.UnitDiskVoronoi.VoronoiFaceOrientation

structure Corners where
  h : Fin 29
  v : Fin 29
  y : Fin 29
  deriving DecidableEq

def positiveOrder (w : List Int) (j : Slot) : Corners :=
  let u := sourceState w j
  let v := targetState w j
  if j.val<16 then ⟨u.1,u.2,v.2⟩ else ⟨u.2,v.1,u.1⟩
def cyclic (t : Corners) (k : Fin 3) : Corners := if k=0 then t else if k=1 then ⟨t.v,t.y,t.h⟩ else ⟨t.y,t.h,t.v⟩
def vertexSet (t : Corners) : Finset (Fin 29) := {t.h,t.v,t.y}

def triangles (w : List Int) := decide (∀ j : Slot,
  let t := positiveOrder w j
  vertexSet t=(fs w (j.val+1)).toFinset.image site ∧ t.h≠t.v ∧ t.h≠t.y ∧ t.v≠t.y ∧
  (16≤j.val → ∃ k : Slot,k.val<16 ∧ ∃ u v : Fin 3,
    let src := cyclic (positiveOrder w k) u
    let dst := cyclic t v
    src.h=dst.v ∧ src.v=dst.h ∧ src.y≠dst.y))
theorem actual_routing : Fan.B17Unit22.FanFine.radialWords.all (fun r => Fan.B17Unit22.FanOuter.outerRows r.word && triangles r.word)=true := by native_decide

noncomputable section
def volume (z : Fin 29→Point) (t : Corners) := orient (z t.h) (z t.v) (z t.y)
theorem cyclic_volume (z : Fin 29→Point) (t : Corners) (k : Fin 3) : volume z (cyclic t k)=volume z t := by
  fin_cases k
  · rfl
  · exact orient_rotate _ _ _
  · exact (orient_rotate (z t.v) (z t.y) (z t.h)).trans (orient_rotate _ _ _)
theorem cyclic_set (t : Corners) (k : Fin 3) : vertexSet (cyclic t k)=vertexSet t := by
  ext x;fin_cases k <;> simp [cyclic,vertexSet,or_left_comm,or_comm]
private theorem cyclic_distinct (t : Corners) (k : Fin 3)
    (x : t.h≠t.v) (y : t.h≠t.y) (z : t.v≠t.y) :
    (cyclic t k).h≠(cyclic t k).v ∧ (cyclic t k).h≠(cyclic t k).y ∧ (cyclic t k).v≠(cyclic t k).y := by
  fin_cases k
  · exact ⟨x,y,z⟩
  · exact ⟨z,x.symm,y.symm⟩
  · exact ⟨y.symm,z.symm,x⟩

private theorem actual_face {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) {j : Slot} {t : Corners} (shape : vertexSet t=(fs T.word (j.val+1)).toFinset.image site) :
    (vertexSet t).image T.label∈D.labels.1 := by
  have f := T.faces_mem ⟨j.val+1,by omega⟩
  simpa only [shape,Finset.image_image,labelledTriangle,fs,Function.comp_def] using f

/-- Cancelling the common directed side with an actual rim triangle forces the
physical orientation of a seam even when two consecutive cuts coincide. -/
theorem all_positive {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) {i : Nat} (sp : Fan.B17Unit22.FanFine.isRadial T.word i=true)
    (j : Slot) : 0<volume (scaledSite d T.label) (positiveOrder T.word j) := by
  let w := T.word
  let z := scaledSite d T.label
  let c := fun x => d (T.label x)
  obtain ⟨row,mem,m⟩ := List.any_eq_true.mp sp
  obtain ⟨_,e,_⟩ := of_decide_eq_true m
  have test : (Fan.B17Unit22.FanOuter.outerRows w && triangles w)=true := by
    change (Fan.B17Unit22.FanOuter.outerRows T.word && triangles T.word)=true
    rw [←e]
    exact List.all_eq_true.mp actual_routing row mem
  obtain ⟨outer,rt⟩ := Bool.and_eq_true_iff.mp test
  unfold triangles at rt
  have sc (t : Corners) : volume z t=Q^2*volume c t := by dsimp [volume,z,c,scaledSite,orient,vsmul,vsub,cross];ring
  have pos (k : Slot) (hk : k.val<16) : 0<volume z (positiveOrder w k) := by
    have list : k.val+1∈1::ordinary := by
      have listcheck : ∀ e : Fin 16,e.val+1∈1::ordinary := by native_decide
      exact listcheck ⟨k.val,hk⟩
    simpa [positiveOrder,hk,volume,sourceState,targetState,Fan.B17Unit22.FanOuter.rowFor,orient,z,scaledSite,scaled,w,scale_eq]
      using Fan.B17Unit22.FanOuter.orientation_of_word outer L D.incidences.recurs T.order T.faces_mem list
  by_cases oj : j.val<16
  · exact pos j oj
  obtain ⟨sj,_,_,_,link⟩ := of_decide_eq_true rt j
  obtain ⟨k,hk,ru,rv,se,te,apart⟩ := link (by omega)
  let U := cyclic (positiveOrder w k) ru
  let V := cyclic (positiveOrder w j) rv
  change U.h=V.v at se
  change U.v=V.h at te
  change U.y≠V.y at apart
  have Upos : 0<volume c U := by
    have hz : 0<volume z U := by simpa only [U,cyclic_volume] using pos k hk
    rw [sc] at hz
    exact pos_of_mul_pos_right hz (by positivity)
  have us := (cyclic_set (positiveOrder w k) ru).trans (of_decide_eq_true rt k).1
  have vs := (cyclic_set (positiveOrder w j) rv).trans sj
  have f := actual_face T us
  have g := actual_face T vs
  change (vertexSet U).image T.label∈_ at f
  change (vertexSet V).image T.label∈_ at g
  have distinct (j : Slot) (k : Fin 3) : let t := cyclic (positiveOrder w j) k
      t.h≠t.v ∧ t.h≠t.y ∧ t.v≠t.y := by
    obtain ⟨_,x,y,z,_⟩ := of_decide_eq_true rt j
    exact cyclic_distinct _ k x y z
  obtain ⟨uv,uy,vy⟩ := distinct k ru
  obtain ⟨_,un,vn⟩ := distinct j rv
  change U.h≠U.v at uv
  change U.h≠U.y at uy
  change U.v≠U.y at vy
  change V.h≠V.y at un
  change V.v≠V.y at vn
  have sets (t : Corners) : (vertexSet t).image T.label={T.label t.h,T.label t.v,T.label t.y} := by simp [vertexSet]
  rw [sets] at f g
  have neqF : ({T.label U.h,T.label U.v,T.label U.y}:Finset (Fin n))≠{T.label V.h,T.label V.v,T.label V.y} := by
    intro h
    have bad : T.label U.y∈({T.label V.h,T.label V.v,T.label V.y}:Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad
    rcases bad with p|p|p
    · exact vy ((T.label.injective p).trans te.symm).symm
    · exact uy ((T.label.injective p).trans se.symm).symm
    · exact apart (T.label.injective p)
  have edge := D.incidences.recurs.original_opposite L f g neqF
    (i:=T.label U.h) (j:=T.label U.v) (k:=T.label U.y) (l:=T.label V.y)
    (T.label.injective.ne uv) (T.label.injective.ne uy) (T.label.injective.ne vy)
    (T.label.injective.ne (by rwa [se])) (T.label.injective.ne (by rwa [te]))
    (by simp) (by simp) (by simp) (by simp [se]) (by simp [te]) (by simp)
  change volume c U*orient (c U.h) (c U.v) (c V.y)<0 at edge
  have neg := neg_of_mul_neg_right edge Upos.le
  have orig : 0<volume c V := by
    rw [se,te] at neg
    dsimp [volume,orient,vsub,cross] at neg ⊢
    linarith only [neg]
  have ok : 0<volume z V := by rw [sc];exact mul_pos (by norm_num) orig
  simpa only [V,cyclic_volume] using ok

/-- The circumradius test is applied to the three sites of the indicated
face and its genuine empty-circle witness. -/
theorem radius_inequality {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {i : Nat} (sp : Fan.B17Unit22.FanFine.isRadial T.word i=true) (j : Slot) :
    let z := scaledSite d T.label
    let t := positiveOrder T.word j
    sqDist (z t.h) (z t.v)*sqDist (z t.h) (z t.y)*sqDist (z t.v) (z t.y)≤4*(volume z t)^2 := by
  let t := positiveOrder T.word j
  let z := scaledSite d T.label
  obtain ⟨row,mem,m⟩ := List.any_eq_true.mp sp
  obtain ⟨_,e,_⟩ := of_decide_eq_true m
  have test : (Fan.B17Unit22.FanOuter.outerRows T.word && triangles T.word)=true := by
    rw [←e]
    exact List.all_eq_true.mp actual_routing row mem
  have rt := (Bool.and_eq_true_iff.mp test).2
  unfold triangles at rt
  obtain ⟨shape,hv,hy,vy,_⟩ := (of_decide_eq_true rt) j
  have f := actual_face T shape
  obtain ⟨o,_,_,ev,ey,rad,_⟩ := D.incidences.recurs.physical_triangle L f
    (i:=T.label t.h) (j:=T.label t.v) (k:=T.label t.y) (by simp [t,vertexSet])
    (by simp [t,vertexSet]) (by simp [t,vertexSet]) (T.label.injective.ne hv) (T.label.injective.ne hy) (T.label.injective.ne vy)
  let o' := vsmul Q o
  have eq (v : Fin 29) : sqDist o' (z v)=Q^2*sqDist o (d (T.label v)) := sqDist_vsmul _ _ _
  have vv := empty_circle_identity (o:=o') (a:=z t.h) (b:=z t.v) (c:=z t.y) (by rw [eq,eq,ev]) (by rw [eq,eq,ey])
  have qr : Q*r≤1 := (mul_le_mul_of_nonneg_left hu (by norm_num : 0≤Q)).trans (by norm_num [Root.cap])
  have sq : (Q*r)^2≤1^2 := (sq_le_sq₀ (mul_nonneg (by norm_num) L.covering.1) (by norm_num)).mpr qr
  have small : sqDist o' (z t.h)≤1 := by
    rw [eq]
    nlinarith only [sq,mul_le_mul_of_nonneg_left rad (sq_nonneg Q)]
  change _≤4*(cross (vsub (z t.v) (z t.h)) (vsub (z t.y) (z t.h)))^2
  rw [←vv]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left small (by positivity :
    0≤4*(cross (vsub (z t.v) (z t.h)) (vsub (z t.y) (z t.h)))^2)

def feasible (w : List Int) (z : Fin 29→Point) (j : Slot) : Prop :=
  let t := positiveOrder w j
  0<volume z t ∧ sqDist (z t.h) (z t.v)*sqDist (z t.h) (z t.y)*sqDist (z t.v) (z t.y)≤4*(volume z t)^2

def feasibleResidual {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) :=
  let z := scaledSite d l
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d l a)≤E ∧ A<length (pairAt d l b) ∧
    ∃ j : Slot,ChartDomain w z a b j ∧ feasible w z j ∧ unpaid w z a b j ∧ ∀ u∈samples,¬fits w z a b j u

theorem feasible_original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (H : residual T.word d T.label) :
    feasibleResidual T.word d T.label := by
  obtain ⟨a,b,ne,x,y,j,domain,debt,remaining⟩ := H
  exact ⟨a,b,ne,x,y,j,domain,⟨all_positive T L special j,radius_inequality T L hu special j⟩,debt,remaining⟩

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
