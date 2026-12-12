module

public import DiskCovering.N24.Lower.B14.AnnularLabels
public import DiskCovering.N24.Lower.B14.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.PlacedStress
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section

/-- Reverse the plane orientation when the integer labels reverse both
the shell and the owner ring. This keeps every shared rod length exact. -/
def view (rev : Bool) (p : Point) : Point := if rev then (p.1,-p.2) else p

theorem view_dist (rev : Bool) (a b : Point) : sqDist (view rev a) (view rev b)=sqDist a b := by
  cases rev <;> simp [view, sqDist]
  ring

theorem view_norm (rev : Bool) (p : Point) : sqNorm (view rev p)=sqNorm p := by
  cases rev <;> simp [view,sqNorm]

def Matches (rev : Bool) (a b x y : Point) : Prop := if rev then a=y ∧ b=x else a=x ∧ b=y

private theorem cross_match {rev : Bool} {a b x y : Point} (h : Matches rev a b x y) :
    cross (view rev a) (view rev b)=cross x y := by
  cases rev <;> simp only [Matches,Bool.false_eq_true,ite_true,ite_false] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp [view,cross]
  ring

private theorem energy_match {rev : Bool} {a b x y : Point} (h : Matches rev a b x y) :
    cross (view rev a) (view rev b)/2 + sqDist (view rev a) (view rev b)/5 =
      cross x y/2 +sqDist x y/5 := by
  rw [cross_match h,view_dist]
  cases rev <;> simp [Matches] at h <;> obtain ⟨rfl,rfl⟩ := h
  · rfl
  · rw [sqDist_swap]

/-- The sites of any complete oriented cycle can be cyclically relabelled
before lookup. The bijection records which actual edge is charged. -/
def Cycle {k N : ℕ} (rev : Bool) (z : Fin k→Point) (edges : List (Fin k×Fin k))
    (left right : Fin N→Point) : Prop :=
  ∃ e : Fin N ≃ Fin N,∃ edge : Fin N→Fin k×Fin k,edges=List.ofFn edge ∧
    ∀ i,Matches rev (z (edge i).1) (z (edge i).2) (left (e i)) (right (e i))

theorem cross_cycle {k N : ℕ} {r : Bool} {z : Fin k→Point} {es} {l u : Fin N→Point}
    (h : Cycle r z es l u) :
    (es.map (fun edge=>cross (view r (z edge.1)) (view r (z edge.2)))).sum=∑ i,cross (l i) (u i) := by
  obtain ⟨e,edge,rfl,m⟩ := h
  rw [List.map_ofFn,List.sum_ofFn,←Equiv.sum_comp e (fun i=>cross (l i) (u i))]
  exact Finset.sum_congr rfl (fun i _=>cross_match (m i))

theorem energy_cycle {k N : ℕ} {r : Bool} {z : Fin k→Point} {es} {l u : Fin N→Point}
    (h : Cycle r z es l u) :
    (es.map (edgeEnergy (fun i=>view r (z i)))).sum=
      ∑ i, (cross (l i) (u i)/2+sqDist (l i) (u i)/5) := by
  obtain ⟨e,edge,rfl,m⟩ := h
  rw [List.map_ofFn,List.sum_ofFn,←Equiv.sum_comp e (fun i=>cross (l i) (u i)/2+sqDist (l i) (u i)/5)]
  exact Finset.sum_congr rfl (fun i _=>energy_match (m i))

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem refute {k : ℕ} (s : ShellStress k) (ok : s.check=true) (hb : D.B=14)
    (hm : D.m=24) (ha : (outerNonowners C).card=0) (hr : D.rho≤comparisonRadius)
    (rev : Bool) (z : Fin k→Point)
    (rods : ∀ g∈s.base.rods,DiskCovering.N24.Lower.B16.PinsOnCover D z g)
    (units : ∀ e∈s.base.units,∃ i,z e.1=D.boundary.switch i)
    (inner : ∀ e∈s.base.inner,∃ v,z e.1=D.center v ∧ sqNorm (D.center v)≤D.rho^2)
    (axis : ∀ a∈s.base.spans,(a.lower:ℝ)≤projection (fun i=>view rev (z i)) a)
    (rim : Cycle rev z s.rim (fun i=>D.center (C.rim.vertex i))
      (fun i=>D.center (C.rim.vertex (finRotate C.rim.size i))))
    (count : s.faceCount=18-C.rim.size)
    (outer : Cycle rev z s.base.polygon (fun i=>boundaryPoint (D.boundary.turns i.castSucc)) D.boundary.switch) : False := by
  obtain ⟨num,psd⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,g,h,t,b⟩ := of_decide_eq_true num
  have U : D.rho^2≤(comparisonQ:ℝ)^2 := pow_le_pow_left₀ D.radius_nonneg hr 2
  let Z (i) := view rev (z i)
  have base := physical_budget s.base (u:=comparisonQ) g h t Z (by
    intro a mem
    obtain ⟨r,b,orig⟩ := DiskCovering.N24.Lower.B16.pins_have_one_radius D z a (rods a mem)
    exact ⟨r,b.trans U,fun i p hp=>by dsimp only [Z]; rw [view_dist]; exact orig i p hp⟩)
    (fun e m=>by obtain ⟨i,eq⟩:=units e m; dsimp only [Z]; rw [view_norm,eq]; exact D.boundary.switch_unit _)
    (fun e m=>by obtain ⟨i,eq,h⟩:=inner e m; dsimp only [Z]; rw [view_norm,eq]; exact h.trans U) axis
  have S := complete_shell_budget D.normalizedCover C.root C.rootDeep C.allDeep
    (ten_of_no_attachment C hb hm ha) C.rim
  have shell : eval Z (rimAtoms s.price s.rim) ≤
      (s.price:ℝ)*s.faceCount*(1299038106/1000000000)*(comparisonQ:ℝ)^2 := by
    rw [rimAtoms_eval,cross_cycle rim,count]
    have hu := mul_le_mul_of_nonneg_left U (show 0≤((18-C.rim.size:ℕ):ℝ)*(1299038106/1000000000) by positivity)
    have pr := mul_le_mul_of_nonneg_left (S.trans hu) (show 0≤(s.price:ℝ) by exact_mod_cast p)
    linarith only [pr]
  have floor : (energyFloor:ℝ)≤(s.base.polygon.map (edgeEnergy Z)).sum := by
    rw [energy_cycle outer]
    apply (arc_floor D hr hb).trans_eq
    apply Finset.sum_congr rfl
    intro i _
    change DiskCovering.N24.Lower.B16.arcEnergy (2*D.halfArc i) =
      cross (boundaryPoint (D.boundary.turns i.castSucc)) (boundaryPoint (D.boundary.turns i.succ))/2+
      sqDist (boundaryPoint (D.boundary.turns i.castSucc)) (boundaryPoint (D.boundary.turns i.succ))/5
    rw [DiskCovering.N24.Lower.B16.consecutive_energy,(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
    dsimp only [Energy.Analytic.RadialStrictVoronoiCover.arc]; ring_nf
  apply schur_refutes s.terms Z psd (cost:=(s.cost:ℝ)) (limit:=(energyFloor:ℝ)) ?_ floor (by exact_mod_cast b)
  rw [DiskCovering.N24.Lower.B14.ShellStress.terms,eval_append]
  dsimp only [DiskCovering.N24.Lower.B14.ShellStress.cost]
  push_cast; linarith only [base,shell]

/-- Only the physical forward turn difference remains to bind. The two
integer half-plane coefficients and its offset all come from the same
checked axis certificate. -/
theorem axis_sound {r : Bool} {z : Fin 80→Point} (a : B16.StressPacket.Axis)
    (ok : a.check=true) {u v : ℝ}
    (l : view r (z a.span.left)=boundaryPoint u) (h : view r (z a.span.right)=boundaryPoint v)
    (bounds : v-u∈Set.Icc (a.bounds.lo:ℝ) a.bounds.hi) :
    (a.span.lower:ℝ)≤projection (fun i=>view r (z i)) a.span := by
  obtain ⟨p,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,y,b⟩ := of_decide_eq_true p
  rw [projection,l,h,x,y,b]
  exact DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.on_boundary _ c bounds

end
end DiskCovering.N24.Lower.B14.PlacedStress
