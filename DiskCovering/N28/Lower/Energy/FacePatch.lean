module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.Energy.Annulus
public import DiskCovering.N28.Lower.Classification.FaceBudget
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces

@[expose] public section

/-! A signed boundary is paid by original triangle witnesses. A filling
records the two opposite copies of each interior edge by an ordinary list
permutation, which also handles holes and oriented ear subtraction. -/

namespace DiskCovering.N28.Lower.Energy.Area.FacePatch
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Energy.Area.Network Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization
open scoped BigOperators

abbrev Edge := Site × Site

structure Face where
  a : Site
  b : Site
  c : Site
  deriving DecidableEq

def Face.edges (f : Face) : List Edge := [(f.a,f.b),(f.b,f.c),(f.c,f.a)]

def directed (a : Arc) : Edge := if a.sign = -1 then (a.j,a.i) else (a.i,a.j)

structure Filling (arcs : List Arc) where
  faces : List Face
  internal : List Edge
  signs : ∀ a ∈ arcs, a.sign = 1 ∨ a.sign = -1
  edges : (faces.flatMap Face.edges).Perm
    ((arcs.map directed ++ internal) ++ internal.map Prod.swap)

abbrev triangleCap := Annulus.Weak.triangleCap
theorem rational_cap : 3*Real.sqrt 3/4 ≤ (triangleCap:ℝ) :=
  B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap

private noncomputable def edgeValue (z : Site → Point) (e : Edge) : ℝ := cross (z e.1) (z e.2)

private theorem reverse_sum (z : Site → Point) (es : List Edge) :
    ((es.map Prod.swap).map (edgeValue z)).sum = -(es.map (edgeValue z)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp [edgeValue,cross]
    ring

private theorem boundary_sum {arcs : List Arc}
    (h : ∀ a ∈ arcs, a.sign = 1 ∨ a.sign = -1) (z : Site → Point) :
    ((arcs.map directed).map (edgeValue z)).sum =
    (arcs.map (fun a => (a.sign:ℝ)*cross (z a.i) (z a.j))).sum := by
  induction arcs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    rcases h a List.mem_cons_self with hp|hm
    · simp [directed,edgeValue,hp]
    · simp [directed,edgeValue,hm,cross]
      ring

theorem witness_bound {arcs : List Arc} (f : Filling arcs) (z : Site → Point)
    {r : ℝ} (rod : ∀ t ∈ f.faces, ∃ w : Point,
      sqDist w (z t.a) ≤ r^2 ∧ sqDist w (z t.b) ≤ r^2 ∧ sqDist w (z t.c) ≤ r^2) :
    area arcs z ≤ f.faces.length*(triangleCap:ℝ)*r^2 := by
  let v := edgeValue z
  have one (t : Face) (ht : t ∈ f.faces) :
      (t.edges.map v).sum ≤ 2*(triangleCap:ℝ)*r^2 := by
    obtain ⟨w,ha,hb,hc⟩ := rod t ht
    have hh := Classification.FaceBudget.triangle_bound ha hb hc
    have hx := mul_le_mul_of_nonneg_right rational_cap (sq_nonneg r)
    simp only [Face.edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,v,edgeValue]
    linarith
  have total (fs : List Face) (ht : ∀ t ∈ fs, t ∈ f.faces) :
      ((fs.flatMap Face.edges).map v).sum ≤ fs.length*(2*(triangleCap:ℝ)*r^2) := by
    induction fs with
    | nil => simp
    | cons t fs ih =>
      have hs := ih (fun s hs => ht s (List.mem_cons_of_mem t hs))
      have hb := one t (ht t List.mem_cons_self)
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hp := (f.edges.map v).sum_eq
  simp only [List.map_append,List.sum_append] at hp
  rw [show ((f.internal.map Prod.swap).map v).sum = -(f.internal.map v).sum from reverse_sum z _,
    show ((arcs.map directed).map v).sum = _ from boundary_sum f.signs z] at hp
  have ht := total f.faces (fun _ h => h)
  unfold area
  linarith

/-- Original Voronoi membership gives the three metric hypotheses at the
same circumcenter of each true face, including for a complementary patch. -/
theorem voronoi_bound {n : Nat} {c : Fin n → Point} {r : ℝ} (hc : NormalizedCover c r)
    {arcs : List Arc} (patch : Filling arcs) (z : Site → Point) (label : Site → Fin n)
    (support : ∀ t ∈ patch.faces, ∃ f : VoronoiFace c, ∀ i ∈ [t.a,t.b,t.c],
      z i = c (label i) ∧ label i ∈ f.val) :
    area arcs z ≤ patch.faces.length*(triangleCap:ℝ)*r^2 := by
  apply witness_bound
  intro t ht
  obtain ⟨f,hs⟩ := support t ht
  have hrod (i : Site) (hi : i ∈ [t.a,t.b,t.c]) : sqDist f.witness (z i) ≤ r^2 := by
    rw [(hs i hi).1]
    exact cell_distance_le hc.covering (f.witness_mem hc.no_three_collinear _ (hs i hi).2)
  exact ⟨f.witness,hrod t.a (by simp),hrod t.b (by simp),hrod t.c (by simp)⟩

end DiskCovering.N28.Lower.Energy.Area.FacePatch
