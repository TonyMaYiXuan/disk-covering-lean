module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.Schur.Exact.HermitianSchur B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem third_left {f : D.Face} {a b c : Fin D.m} (edge : (a,b)∈directedEdges (positiveTriangle f))
    (cf : c∈f.val) (ca : c≠a) (cb : c≠b) : 0<orient (D.center a) (D.center b) (D.center c) := by
  obtain ⟨w,wf,af,bf,ab,bw,aw,pos⟩:=directed_edge_owners D.normalizedCover f edge
  have all:=face_vertices_of_three D.normalizedCover f ab aw bw af bf wf
  rw [all,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at cf
  exact ((cf.resolve_left ca).resolve_left cb).symm ▸ pos

theorem one (z : Fin 88→Point) (t : Triangle) (p : ℚ) :
    eval z (faceCycle p t)=(p:ℝ)/2*orient (z (node t.1)) (z (node t.2.1)) (z (node t.2.2)) := by
  obtain ⟨a,b,c⟩:=t
  simp [faceCycle,cycle,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,orient,cross,vsub]
  ring

variable (hb : D.B=17) {s : Source} (C : Chart D hb s)

def order (t : Triangle) : Fin D.m×Fin D.m :=
  if C.back then (C.site t.2.1,C.site t.1) else (C.site t.1,C.site t.2.1)

theorem triangle (p : ℚ) {t : Triangle} {i : ℕ} (hit : (t,i)∈s.faces.zipIdx)
    (dir : order D hb C t∈directedEdges (positiveTriangle (C.face i)))
    (ca : C.site t.2.2≠C.site t.1) (cb : C.site t.2.2≠C.site t.2.1) :
    eval (point D hb C) (faceCycle p t)=(p:ℝ)*D.rho^2*area (C.face i) D.rho := by
  obtain ⟨al,au,af⟩:=C.corners t i hit t.1 (by simp)
  obtain ⟨bl,bu,bf⟩:=C.corners t i hit t.2.1 (by simp)
  obtain ⟨cl,cu,cf⟩:=C.corners t i hit t.2.2 (by simp)
  let a:=C.site t.1
  let b:=C.site t.2.1
  let c:=C.site t.2.2
  rw [one,site D hb C _ al au,site D hb C _ bl bu,site D hb C _ cl cu]
  have r:=Classification.OwnerAreaBudget.positive_radius D
  cases back:C.back
  · have uv : (a,b)∈directedEdges (positiveTriangle (C.face i)):=by simpa [order,back,a,b] using dir
    have ab:=(directed_edge_owners D.normalizedCover _ uv).choose_spec.2.2.2.1
    have pos:=third_left D uv cf ca cb
    rw [named_area af bf cf ab ca.symm cb.symm,abs_of_pos pos]
    dsimp [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror]
    field_simp [r.ne']; ring
  · have uv : (b,a)∈directedEdges (positiveTriangle (C.face i)):=by simpa [order,back,a,b] using dir
    have ba:=(directed_edge_owners D.normalizedCover _ uv).choose_spec.2.2.2.1
    have pos:=third_left D uv cf cb ca
    rw [named_area bf af cf ba cb.symm ca.symm,abs_of_pos pos]
    have swap : orient (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror true (D.center a)) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror true (D.center b)) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror true (D.center c))=
        orient (D.center b) (D.center a) (D.center c):=by dsimp [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror,orient,cross,vsub];ring
    rw [swap]
    field_simp [r.ne']; ring

theorem total {s : Source} (C : Chart D hb s) (p : ℚ)
    (dir : ∀t i,(t,i)∈s.faces.zipIdx →
      order D hb C t∈directedEdges (positiveTriangle (C.face i)) ∧
      C.site t.2.2≠C.site t.1 ∧ C.site t.2.2≠C.site t.2.1) :
    eval (point D hb C) (s.faces.flatMap (faceCycle p))=
      (p:ℝ)*D.rho^2*(∑i : Fin s.faces.length,area (C.face i.val) D.rho) := by
  let z:=point D hb C
  have flat (ts : List Triangle) : eval z (ts.flatMap (faceCycle p))=(ts.map (fun t=>eval z (faceCycle p t))).sum:=by
    induction ts with
    | nil=>rfl
    | cons t ts ih=>simp [ih]
  rw [flat,←List.ofFn_getElem_eq_map s.faces (fun t=>eval z (faceCycle p t)),List.sum_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hit : (s.faces.get i,i.val)∈s.faces.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [i.isLt])
  obtain ⟨edge,ca,cb⟩:=dir _ _ hit
  exact triangle D hb C p hit edge ca cb

def complement {s : Source} (C : Chart D hb s) (hm : D.m=30) (hu : D.rho<upperRadius)
    (outer : s.outer=(List.range 17).map (17+·)) (sub : s.subtractFaces=true)
    (cap : s.capacity=41-s.faces.length)
    (embed : Function.Injective (fun j : Fin s.faces.length=>C.face j.val))
    (dir : ∀t i,(t,i)∈s.faces.zipIdx →
      order D hb C t∈directedEdges (positiveTriangle (C.face i)) ∧
      C.site t.2.2≠C.site t.1 ∧ C.site t.2.2≠C.site t.2.1) : Mount s := by
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePay.short D hb C hm hu outer sub cap ⟨_,embed⟩
  simpa using total D hb C (-1) dir

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented
