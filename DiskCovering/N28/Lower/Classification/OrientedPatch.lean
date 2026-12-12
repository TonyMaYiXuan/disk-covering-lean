module

public import DiskCovering.N28.Lower.Classification.OneDeepPatch
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OrientedPatch
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N28.Lower.Classification.OneDeepPatch Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N28.Lower.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N28.Lower.Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open scoped BigOperators

variable {k : Nat} [NeZero k]
abbrev Triangle (k : Nat):=Node k×Node k×Node k
def corners (t : Triangle k) : Tile k:={t.1,t.2.1,t.2.2}
def edges (t : Triangle k) : Finset (Node k×Node k):={(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}
def boundary (i : Fin k):Node k×Node k:=(shell i,shell (i+1))
def Balanced (X : Finset (Tile k)) (form : Tile k→Triangle k) : Prop :=
  (∀ f∈X,corners (form f)=f ∧ (form f).1≠(form f).2.1 ∧
    (form f).1≠(form f).2.2 ∧ (form f).2.1≠(form f).2.2) ∧
  (∀ f∈X,∀ g∈X,∀ e∈edges (form f),e∈edges (form g) → f=g) ∧
  boundaryEdges X (edges ∘ form)=Finset.univ.image boundary
instance (X : Finset (Tile k)) (form : Tile k → Triangle k) : Decidable (Balanced X form) := by
  unfold Balanced
  exact @instDecidableAnd _ _ Finset.decidableDforallFinset
    (@instDecidableAnd _ _ (@Finset.decidableDforallFinset _ _ _ (fun f _ =>
      @Finset.decidableDforallFinset _ _ _ (fun g _ =>
        @Finset.decidableDforallFinset _ _ _ (fun e _ => inferInstance)))) inferInstance)

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {r : Bool} (S : Reading k A.rim.size r) (D : deepSites d={A.root.val})

def patch (A : Frame d σ C) := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)

def outerArea (A : Frame d σ C) :=
  (∑ i,cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2

theorem patch_sum (A : Frame d σ C) : ∑ f∈patch A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f=outerArea A := by
  let v : Fin 28 × Fin 28 → ℝ := fun e => cross (d e.1) (d e.2)
  have h := sum_faces_eq_boundary (patch A) (fun f => directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  change _=∑ e∈Geometry.CentralPatch.CentralPatchBoundary.rim d (originalBlock A.root),v e at h
  rw [A.rim.rim_complete,Finset.sum_image (by intro i _ j _ he; exact A.rim.vertex.injective (congrArg Prod.fst he))] at h
  simpa only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area,outerArea,←Finset.sum_div] using congrArg (·/2) h

def point (i : Node k):Point:=reflected r (d ((chart S D).node i))
def integral (form : Tile k→Triangle k) (f : Tile k) :=(∑ e∈edges (form f),cross (point S D e.1) (point S D e.2))/2
def original {f : Tile k} (h : f∈(chart S D).patch) : VoronoiFace d:=
  ⟨(chart S D).push f,(Finset.mem_filter.mp (Finset.mem_filter.mp h).2).1⟩

include A in
private theorem triArea (f : VoronoiFace d) {a b c : Fin 28} (verts : f.val={a,b,c}) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f=|cross (d a) (d b)+cross (d b) (d c)+cross (d c) (d a)|/2:=by
  let t:=positiveTriangle f
  have ok:=positiveTriangle_valid A.diagram.normalized f
  have pos:=positiveTriangle_positive A.diagram.normalized f
  have ab : (t.a,t.b)≠(t.b,t.c):=fun eq=>ok.1.1 (congrArg Prod.fst eq)
  have ac : (t.a,t.b)≠(t.c,t.a):=fun eq=>ok.2.2.1 (congrArg Prod.fst eq).symm
  have bc : (t.b,t.c)≠(t.c,t.a):=fun eq=>ok.2.1.1 (congrArg Prod.fst eq)
  have vt : t.vertices={a,b,c}:=(positiveTriangle_vertices f).trans verts
  have mem (j : Fin 28) (hj:j∈t.vertices):j=a ∨ j=b ∨ j=c:=by simpa [vt] using hj
  have a0:=mem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have b0:=mem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have c0:=mem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have nonzero : t.a≠t.b ∧ t.b≠t.c ∧ t.c≠t.a:=⟨ok.1.1,ok.2.1.1,ok.2.2.1⟩
  change 0<orient (d t.a) (d t.b) (d t.c) at pos
  change (∑ e∈directedEdges t,cross (d e.1) (d e.2))/2=_
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,
    or_self,not_false_eq_true,Finset.sum_singleton]
  rcases a0 with a0|a0|a0 <;> rcases b0 with b0|b0|b0 <;> rcases c0 with c0|c0|c0 <;>
    simp only [a0,b0,c0] at nonzero pos ⊢
  all_goals try
    first
    | exact (nonzero.1 rfl).elim
    | exact (nonzero.2.1 rfl).elim
    | exact (nonzero.2.2 rfl).elim
  all_goals
    dsimp [orient,cross,vsub] at pos ⊢
    first
    | rw [abs_of_nonneg (by nlinarith only [pos])]; ring
    | rw [abs_of_nonpos (by nlinarith only [pos])]; ring

variable (form : Tile k→Triangle k)

private theorem le_face (B : Balanced (chart S D).patch form) {f : Tile k} (h : f∈(chart S D).patch) :
    integral S D form f≤Geometry.UnitDiskVoronoi.VoronoiStarArea.area (original S D h) :=by
  let T:=chart S D
  let t:=form f
  obtain ⟨verts,ab,ac,bc⟩:=B.1 f h
  have v : (original S D h).val={T.node t.1,T.node t.2.1,T.node t.2.2}:=by
    change T.push f=_
    rw [←verts]; simp [OneDeepPatch.Chart.push,corners,t]
  rw [triArea (A:=A) _ v]
  have h1 : (t.1,t.2.1)≠(t.2.1,t.2.2):=fun e=>ab (congrArg Prod.fst e)
  have h2 : (t.1,t.2.1)≠(t.2.2,t.1):=fun e=>ac (congrArg Prod.fst e)
  have h3 : (t.2.1,t.2.2)≠(t.2.2,t.1):=fun e=>bc (congrArg Prod.fst e)
  change (∑ e∈edges t,cross (point S D e.1) (point S D e.2))/2≤_
  simp only [edges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,or_self,not_false_eq_true,Finset.sum_singleton]
  let total : ℝ := cross (d ((chart S D).node t.1)) (d ((chart S D).node t.2.1)) +
        cross (d ((chart S D).node t.2.1)) (d ((chart S D).node t.2.2)) +
        cross (d ((chart S D).node t.2.2)) (d ((chart S D).node t.1))
  cases r <;> simp only [point,T,reflected,Bool.false_eq_true,ite_false,ite_true,reflect_cross]
  · have hb : total ≤ |total| := le_abs_self total
    dsimp only [total] at hb
    linarith only [hb]
  · have hb : -total ≤ |total| := neg_le_abs total
    dsimp only [total] at hb
    linarith only [hb]

def correspond : {f//f∈(chart S D).patch} ≃ {q//q∈patch A}:=by
  let T:=chart S D
  let X:=T.patch
  let source:=patch A
  let lift (f : {f//f∈X}) : {q//q∈source}:=⟨original S D f.property,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp f.property).2).2⟩⟩
  have bij : Function.Bijective lift:=by
    refine ⟨fun a b eq=>Subtype.ext (T.push_inj (congrArg (fun q=>q.val.val) eq)),?_⟩
    intro q
    have qmem : q.val.val∈faceSets d (originalBlock A.root):=Finset.mem_filter.mpr ⟨q.val.property,(Finset.mem_filter.mp q.property).2⟩
    obtain ⟨g,hg,eq⟩:=Finset.mem_image.mp (T.push_patch.symm ▸ qmem)
    exact ⟨⟨g,hg⟩,Subtype.ext (Subtype.ext eq)⟩
  exact Equiv.ofBijective lift bij

theorem correspond_val (i : {f//f∈(chart S D).patch}) :
    (correspond S D i).val=original S D i.property:=rfl

/-- Every triangle in this directed filling has the actual positive
area. Signed triangle sums and actual face sums have the same boundary, and
the signed area of each individual triangle is at most its actual area. -/
theorem positive (B : Balanced (chart S D).patch form) {f : Tile k} (h : f∈(chart S D).patch) :
    integral S D form f=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (original S D h) :=by
  let T:=chart S D
  let X:=T.patch
  let vals (e : Node k×Node k):=cross (point S D e.1) (point S D e.2)
  have can:=sum_faces_eq_boundary X (edges ∘ form) vals (fun f hf g hg e a b=>B.2.1 f hf g hg e a b)
    (fun e _=>by dsimp [vals,cross]; ring)
  have boundary_injective : Function.Injective (boundary (k := k)) :=
    fun _ _ eq => Fin.ext (congrArg (fun e : Node k × Node k => e.1.val) eq)
  rw [B.2.2, Finset.sum_image boundary_injective.injOn] at can
  have orient (i : Fin k):vals (boundary i)=cross (reflected r (d (A.rim.vertex (S.map i))))
      (reflected r (d (A.rim.vertex (S.map (finRotate _ i))))) :=by
    simp only [vals,boundary,point,DiskCovering.N28.Lower.Classification.OneDeepPatch.onShell,DiskCovering.N28.Lower.Classification.OneDeepPatch.label,finRotate_apply]
  simp_rw [orient] at can
  rw [area_read S (fun j => d (A.rim.vertex j))] at can
  let e:=correspond S D
  have phys: (∑ i:{f//f∈X},Geometry.UnitDiskVoronoi.VoronoiStarArea.area (original S D i.property))=outerArea A:=by
    calc
      _ = ∑ q : ↥(patch A),Geometry.UnitDiskVoronoi.VoronoiStarArea.area q.val :=
        e.sum_comp (fun v=>Geometry.UnitDiskVoronoi.VoronoiStarArea.area v.val)
      _ = ∑ q∈patch A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area q:=Finset.sum_coe_sort _ _
      _ = _:=patch_sum A
  have read : (∑ i:{f//f∈X},integral S D form i.val)=outerArea A:=by
    calc
      _ = ∑ i∈X,integral S D form i :=Finset.sum_coe_sort _ _
      _ = _:=by
        change (∑ i∈X,(∑ e∈edges (form i),vals e)/2)=_
        rw [← Finset.sum_div]
        exact congrArg (· / (2 : ℝ)) can
  apply le_antisymm (le_face S D form B h)
  by_contra! less
  have lt:=Finset.sum_lt_sum (s:=Finset.univ) (fun (i : {f//f∈X}) _=>le_face S D form B i.property)
    ⟨⟨f,h⟩,Finset.mem_univ _,less⟩
  linarith only [phys,read,lt]

end
end DiskCovering.N28.Lower.Classification.OrientedPatch
