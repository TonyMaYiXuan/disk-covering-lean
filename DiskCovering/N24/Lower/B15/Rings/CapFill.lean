module

public import DiskCovering.N24.Lower.B15.Rings.SignedTerminal

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open DiskCovering.N24.Lower.Exact.Kernels.SignedBudget B14.PlacedStress
open scoped BigOperators

abbrev Edge80 := Fin 80 × Fin 80
def v80 (v : Fin 24) := v.castLE (by decide : 24≤80)
def edges (f : RingFace) : List Edge80 :=
  [(v80 f.1,v80 f.2.1),(v80 f.2.1,v80 f.2.2),(v80 f.2.2,v80 f.1)]

structure Fill where
  faces : List RingFace
  pairs : List Edge80
  deriving Inhabited

def readTriple : Exact.Certificate.CompactStream.Reader RingFace := fun c=>do
  let (a,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 24 c
  let (b,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 24 c
  let (d,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 24 c
  return ((a,b,d),c)
def readFill : Exact.Certificate.CompactStream.Reader Fill := fun c=>do
  let (fs,c) ← Exact.Certificate.CompactStream.readList readTriple c
  let (ps,c) ← Exact.Certificate.CompactStream.readList DiskCovering.N24.Lower.B15.Packet.readEdge c
  return (⟨fs,ps⟩,c)

def Fill.check (f : Fill) (graph : List ℕ) (c : Cap 80) :=
  f.faces.all (fun t=>graph.contains (faceCode t.1 t.2.1 t.2.2)) &&
    decide (f.faces.length≤c.faceCount ∧
      (f.faces.flatMap edges).Perm (c.edges++f.pairs.flatMap (fun e=>[e,e.swap])))

def turnover (a b c : Point) := cross a b+cross b c+cross c a
def valEdge (z : Fin 80→Point) (e : Edge80) := cross (z e.1) (z e.2)

private theorem canceled (z : Fin 80→Point) (es : List Edge80) :
    ((es.flatMap (fun e=>[e,e.swap])).map (valEdge z)).sum=0 := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,add_zero]
    rcases e with ⟨a,b⟩
    simp [valEdge,cross];ring

private theorem flat_turns (z : Fin 80→Point) (ts : List RingFace) :
    ((ts.flatMap edges).map (valEdge z)).sum=
       (ts.map (fun t=>turnover (z (v80 t.1)) (z (v80 t.2.1)) (z (v80 t.2.2)))).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      valEdge, turnover, add_zero]
    ring

/-- Any three named corners on one original triangle have signed area at
most its positive area, including coinciding names and reflected charts. -/
theorem original_corner_bound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b c : Fin D.m} (ha : a∈f.val) (hb : b∈f.val) (hc : c∈f.val)
    (rev : Bool) : turnover (view rev (D.center a)) (view rev (D.center b)) (view rev (D.center c))
      ≤ 2*area f := by
  let t:=positiveTriangle f
  have v:=positiveTriangle_valid D.normalizedCover f
  have ab : (t.a,t.b)≠(t.b,t.c) := fun h=>v.1.1 (congrArg Prod.fst h)
  have ac : (t.a,t.b)≠(t.c,t.a) := fun h=>v.2.2.1 (congrArg Prod.fst h).symm
  have bc : (t.b,t.c)≠(t.c,t.a) := fun h=>v.2.1.1 (congrArg Prod.fst h)
  have orient : 2*area f=turnover (D.center t.a) (D.center t.b) (D.center t.c) := by
    unfold area
    change 2*((∑ e∈directedEdges t,cross (D.center e.1) (D.center e.2))/2)=_
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,
      or_self,not_false_eq_true,Finset.sum_singleton]
    unfold turnover
    ring
  have positive : 0<turnover (D.center t.a) (D.center t.b) (D.center t.c) := by
    rw [←orient]
    dsimp only [area]
    linarith [directed_area_positive D.normalizedCover f]
  have member {j} (h : j∈f.val) : j=t.a ∨ j=t.b ∨ j=t.c := by
    rw [←positiveTriangle_vertices f] at h
    simpa [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using h
  rw [orient]
  rcases member ha with rfl|rfl|rfl <;> rcases member hb with rfl|rfl|rfl <;>
    rcases member hc with rfl|rfl|rfl <;> cases rev <;>
    dsimp [turnover,view,cross] at positive ⊢ <;> linarith only [positive]

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}
variable {g : Graph} (P : Placed D hb g.faces) (i : Fin 970)

theorem fill_bound (hu : D.rho≤comparisonRadius) (c : Cap 80) (f : Fill)
    (ok : f.check g.faces c=true) (priced : 0≤c.price) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval (placedCoords P i) (DiskCovering.N24.Lower.B14.rimAtoms c.price c.edges)≤(c.cost:ℝ) := by
  obtain ⟨members,closure⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨count,perm⟩:=of_decide_eq_true closure
  let z:=placedCoords P i
  let cap : ℝ := (1299038106/1000000000)*(comparisonQ:ℝ)^2
  have onFace (t : RingFace) (m : t∈f.faces) :
      turnover (z (v80 t.1)) (z (v80 t.2.1)) (z (v80 t.2.2)) ≤ 2*cap := by
    obtain ⟨a,ha,hb,hc⟩:=P.faces _ _ _ (List.contains_iff_mem.mp (List.all_eq_true.mp members t m))
    have x:=original_corner_bound D a ha hb hc P.reversed
    have center (j : Fin 24) : z (v80 j)=view P.reversed (D.center (P.site j)) := by
      simp [z,placedCoords,coords,v80,pointId,label24,j.isLt,Nat.mod_eq_of_lt]
    simp only [center]
    apply le_trans x
    have small:=DiskCovering.N24.Lower.B14.original_face_area_le D.normalizedCover a
    have h:=mul_le_mul_of_nonneg_right DiskCovering.N24.Lower.B14.coarse_A (sq_nonneg D.rho)
    have U : D.rho^2≤(comparisonQ:ℝ)^2:=pow_le_pow_left₀ D.radius_nonneg hu 2
    have q:=mul_le_mul_of_nonneg_left U (by norm_num : (0:ℝ)≤1299038106/1000000000)
    change _≤2*((1299038106/1000000000)*(comparisonQ:ℝ)^2)
    linarith only [small,h,q]
  have boundary:= (perm.map (valEdge z)).sum_eq
  rw [List.map_append,List.sum_append,canceled,add_zero,flat_turns] at boundary
  have terms:=sum_bound f.faces _ (fun _=>2*cap) onFace
  rw [boundary] at terms
  simp [nsmul_eq_mul] at terms
  have count' : (f.faces.length:ℝ)≤c.faceCount := by exact_mod_cast count
  have area : ((c.edges.map (valEdge z)).sum)/2≤c.faceCount*cap := by
    have hc:=mul_le_mul_of_nonneg_right count' (by dsimp [cap];positivity : 0≤cap)
    linarith
  rw [DiskCovering.N24.Lower.B14.rimAtoms_eval]
  have h:=mul_le_mul_of_nonneg_left area (show (0:ℝ)≤c.price by exact_mod_cast priced)
  unfold DiskCovering.N24.Lower.B15.Cap.cost
  push_cast
  dsimp only [z, cap] at h
  unfold valEdge at h
  convert h using 1
  ring

end
end DiskCovering.N24.Lower.B15.Rings
