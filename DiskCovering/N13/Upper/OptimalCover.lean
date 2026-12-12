module

public import DiskCovering.N13.Configuration
public import DiskCovering.N13.Upper.Bounds
public import DiskCovering.N13.Root.Equations
meta import DiskCovering.N13.Upper.Bounds
meta import DiskCovering.N13.Upper.Mesh
meta import DiskCovering.N13.Root.Equations
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Geometry.Rod.MeshCertificate
meta import DiskCovering.N13.Configuration

@[expose] public section

namespace DiskCovering.N13.Upper
open Root (anchor_sqNorm covers_frame_iff_source rod_sqDist sourceCenter)
open Geometry.Basic (InTriangle cross disk_contains_barycentric sqNorm switching_triangle_covered)
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
open Geometry.Circle (CircularCap)

open Geometry.Rod.MeshCertificate

set_option maxRecDepth 4096

theorem mesh_valid : ∀ s ∈ steps, s.Valid vertex := by
  have h : steps.all stepCheck = true := by native_decide
  exact fun s hs => step_sound (List.all_eq_true.mp h s hs)

theorem terminal_mem {f : Face} (hf : f ∈ run steps fan) : f ∈ terminalFaces := by
  have h : (run steps fan).all (fun t => decide (t ∈ terminalFaces)) = true := by decide +kernel
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp h f hf

def rimCheck (i : Fin 10) : Bool :=
  decide (0 < (crossBox (box i.val) (box ((i.val+1)%10))).lo)

theorem rim {i : Fin 10} : 0 < cross (vertex i.val) (vertex ((i.val+1)%10)) := by
  have allOk : ∀ j : Fin 10, rimCheck j = true := by native_decide
  have hi := allOk i
  unfold rimCheck at hi
  have hq : 0 < (crossBox (box i.val) (box ((i.val+1)%10))).lo := of_decide_eq_true hi
  exact (show (0 : ℝ) < ((crossBox (box i.val) (box ((i.val+1)%10))).lo : ℝ) by
    exact_mod_cast hq).trans_le (cross_mem (vertex_mem _) (vertex_mem _)).1

theorem regions (p : Point) (hp : inUnitDisk p) :
    Geometry.Rod.MeshCertificate.Contains vertex fan p ∨
      ∃ i : Fin 10, CircularCap (vertex i.val) (vertex ((i.val+1)%10)) p := by
  classical
  by_cases hi : ∀ i : Fin 10, 0 ≤ orient (vertex i.val) (vertex ((i.val+1)%10)) p
  · left
    have allPos : fan.all (fun f => positive f.a f.b f.c) = true := by native_decide
    have inFan (j k : Nat) (hm : (⟨0,j,k⟩ : Face) ∈ fan)
        (h1 : 0 ≤ orient (vertex 0) (vertex j) p)
        (h2 : 0 ≤ orient (vertex j) (vertex k) p)
        (h3 : orient (vertex 0) (vertex k) p ≤ 0) : Geometry.Rod.MeshCertificate.Contains vertex fan p := by
      have ha := positive_sound (List.all_eq_true.mp allPos ⟨0,j,k⟩ hm)
      exact ⟨⟨0,j,k⟩,hm,triangle_of_halfplanes ha h1 h2 (by rw [orient_reverse]; linarith)⟩
    have h1 : 0 ≤ orient (vertex 0) (vertex 1) p := hi 0
    by_cases s2 : orient (vertex 0) (vertex 2) p ≤ 0
    · exact inFan 1 2 (by decide) h1 (hi 1) s2
    have h2 := (lt_of_not_ge s2).le
    by_cases s3 : orient (vertex 0) (vertex 3) p ≤ 0
    · exact inFan 2 3 (by decide) h2 (hi 2) s3
    have h3 := (lt_of_not_ge s3).le
    by_cases s4 : orient (vertex 0) (vertex 4) p ≤ 0
    · exact inFan 3 4 (by decide) h3 (hi 3) s4
    have h4 := (lt_of_not_ge s4).le
    by_cases s5 : orient (vertex 0) (vertex 5) p ≤ 0
    · exact inFan 4 5 (by decide) h4 (hi 4) s5
    have h5 := (lt_of_not_ge s5).le
    by_cases s6 : orient (vertex 0) (vertex 6) p ≤ 0
    · exact inFan 5 6 (by decide) h5 (hi 5) s6
    have h6 := (lt_of_not_ge s6).le
    by_cases s7 : orient (vertex 0) (vertex 7) p ≤ 0
    · exact inFan 6 7 (by decide) h6 (hi 6) s7
    have h7 := (lt_of_not_ge s7).le
    by_cases s8 : orient (vertex 0) (vertex 8) p ≤ 0
    · exact inFan 7 8 (by decide) h7 (hi 7) s8
    have h8 := (lt_of_not_ge s8).le
    have last : 0 ≤ orient (vertex 9) (vertex 0) p := hi 9
    rw [orient_reverse] at last
    exact inFan 8 9 (by decide) h8 (hi 8) (by linarith)
  · right
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    have unit (j : Fin 10) : sqNorm (vertex j.val) = 1 := by
      simpa [vertex, nodeIndex, Nat.mod_eq_of_lt (show j.val < 32 by omega)] using anchor_sqNorm j
    exact ⟨i, cap_of_side (unit i) (unit ⟨(i.val+1)%10, Nat.mod_lt _ (by decide)⟩)
      rim hp hi.le⟩

theorem cap_covered (i : Fin 10) (p : Point)
    (h : CircularCap (vertex i.val) (vertex ((i.val+1)%10)) p) :
    ∃ j, sqDist p (sourceCenter j) ≤ radius^2 := by
  have small : radius^2 < 1 := by
    nlinarith [radius_bounds.1,radius_bounds.2,
      mul_pos (sub_pos.mpr (show radius < 1 by linarith [radius_bounds.2]))
        (show 0 < 1+radius by linarith [radius_bounds.1])]
  fin_cases i
  · exact ⟨1, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 0) (anchor_sqNorm 1) small
      (rod_sqDist 1).le (rod_sqDist 2).le h⟩
  · exact ⟨2, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 1) (anchor_sqNorm 2) small
      (rod_sqDist 3).le (rod_sqDist 4).le h⟩
  · exact ⟨3, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 2) (anchor_sqNorm 3) small
      (rod_sqDist 5).le (rod_sqDist 6).le h⟩
  · exact ⟨4, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 3) (anchor_sqNorm 4) small
      (rod_sqDist 7).le (rod_sqDist 8).le h⟩
  · exact ⟨5, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 4) (anchor_sqNorm 5) small
      (rod_sqDist 9).le (rod_sqDist 10).le h⟩
  · exact ⟨6, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 5) (anchor_sqNorm 6) small
      (rod_sqDist 11).le (rod_sqDist 12).le h⟩
  · exact ⟨7, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 6) (anchor_sqNorm 7) small
      (rod_sqDist 13).le (rod_sqDist 14).le h⟩
  · exact ⟨8, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 7) (anchor_sqNorm 8) small
      (rod_sqDist 15).le (rod_sqDist 16).le h⟩
  · exact ⟨9, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 8) (anchor_sqNorm 9) small
      (rod_sqDist 17).le (rod_sqDist 18).le h⟩
  · exact ⟨0, Geometry.Circle.CircularCap.distance_le (anchor_sqNorm 9) (anchor_sqNorm 0) small
      (rod_sqDist 19).le (rod_sqDist 0).le h⟩

def CoveredFace (f : Face) : Prop := ∀ p, f.Contains vertex p →
  ∃ i, sqDist p (sourceCenter i) ≤ radius^2

private theorem face0 : CoveredFace ⟨0, 1, 11⟩ := by
  intro p hp
  change InTriangle (vertex 0) (vertex 1) (vertex 11) p at hp
  refine ⟨1, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 0,vertex 1,vertex 11] p (sourceCenter 1) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 1).le
  · exact (rod_sqDist 2).le
  · change sqDist (sourceCenter 1) (sourceCenter 1) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face1 : CoveredFace ⟨0, 10, 9⟩ := by
  intro p hp
  change InTriangle (vertex 0) (vertex 10) (vertex 9) p at hp
  refine ⟨0, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 0,vertex 10,vertex 9] p (sourceCenter 0) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 0).le
  · change sqDist (sourceCenter 0) (sourceCenter 0) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius
  · exact (rod_sqDist 19).le

private theorem face2 : CoveredFace ⟨0, 11, 10⟩ := by
  intro p hp
  change InTriangle (vertex 0) (vertex 11) (vertex 10) p at hp
  have ht := switching_triangle_covered (rod_sqDist 1).le
    (rod_sqDist 0).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨1,h⟩) (fun h => ⟨0,h⟩)

private theorem face3 : CoveredFace ⟨1, 2, 12⟩ := by
  intro p hp
  change InTriangle (vertex 1) (vertex 2) (vertex 12) p at hp
  refine ⟨2, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 1,vertex 2,vertex 12] p (sourceCenter 2) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 3).le
  · exact (rod_sqDist 4).le
  · change sqDist (sourceCenter 2) (sourceCenter 2) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face4 : CoveredFace ⟨1, 12, 11⟩ := by
  intro p hp
  change InTriangle (vertex 1) (vertex 12) (vertex 11) p at hp
  have ht := switching_triangle_covered (rod_sqDist 3).le
    (rod_sqDist 2).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨2,h⟩) (fun h => ⟨1,h⟩)

private theorem face5 : CoveredFace ⟨2, 3, 13⟩ := by
  intro p hp
  change InTriangle (vertex 2) (vertex 3) (vertex 13) p at hp
  refine ⟨3, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 2,vertex 3,vertex 13] p (sourceCenter 3) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 5).le
  · exact (rod_sqDist 6).le
  · change sqDist (sourceCenter 3) (sourceCenter 3) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face6 : CoveredFace ⟨2, 13, 12⟩ := by
  intro p hp
  change InTriangle (vertex 2) (vertex 13) (vertex 12) p at hp
  have ht := switching_triangle_covered (rod_sqDist 5).le
    (rod_sqDist 4).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨3,h⟩) (fun h => ⟨2,h⟩)

private theorem face7 : CoveredFace ⟨3, 4, 14⟩ := by
  intro p hp
  change InTriangle (vertex 3) (vertex 4) (vertex 14) p at hp
  refine ⟨4, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 3,vertex 4,vertex 14] p (sourceCenter 4) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 7).le
  · exact (rod_sqDist 8).le
  · change sqDist (sourceCenter 4) (sourceCenter 4) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face8 : CoveredFace ⟨3, 14, 13⟩ := by
  intro p hp
  change InTriangle (vertex 3) (vertex 14) (vertex 13) p at hp
  have ht := switching_triangle_covered (rod_sqDist 7).le
    (rod_sqDist 6).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨4,h⟩) (fun h => ⟨3,h⟩)

private theorem face9 : CoveredFace ⟨4, 5, 15⟩ := by
  intro p hp
  change InTriangle (vertex 4) (vertex 5) (vertex 15) p at hp
  refine ⟨5, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 4,vertex 5,vertex 15] p (sourceCenter 5) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 9).le
  · exact (rod_sqDist 10).le
  · change sqDist (sourceCenter 5) (sourceCenter 5) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face10 : CoveredFace ⟨4, 15, 14⟩ := by
  intro p hp
  change InTriangle (vertex 4) (vertex 15) (vertex 14) p at hp
  have ht := switching_triangle_covered (rod_sqDist 9).le
    (rod_sqDist 8).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨5,h⟩) (fun h => ⟨4,h⟩)

private theorem face11 : CoveredFace ⟨5, 6, 16⟩ := by
  intro p hp
  change InTriangle (vertex 5) (vertex 6) (vertex 16) p at hp
  refine ⟨6, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 5,vertex 6,vertex 16] p (sourceCenter 6) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 11).le
  · exact (rod_sqDist 12).le
  · change sqDist (sourceCenter 6) (sourceCenter 6) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face12 : CoveredFace ⟨5, 16, 15⟩ := by
  intro p hp
  change InTriangle (vertex 5) (vertex 16) (vertex 15) p at hp
  have ht := switching_triangle_covered (rod_sqDist 11).le
    (rod_sqDist 10).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨6,h⟩) (fun h => ⟨5,h⟩)

private theorem face13 : CoveredFace ⟨6, 7, 17⟩ := by
  intro p hp
  change InTriangle (vertex 6) (vertex 7) (vertex 17) p at hp
  refine ⟨7, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 6,vertex 7,vertex 17] p (sourceCenter 7) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 13).le
  · exact (rod_sqDist 14).le
  · change sqDist (sourceCenter 7) (sourceCenter 7) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face14 : CoveredFace ⟨6, 17, 16⟩ := by
  intro p hp
  change InTriangle (vertex 6) (vertex 17) (vertex 16) p at hp
  have ht := switching_triangle_covered (rod_sqDist 13).le
    (rod_sqDist 12).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨7,h⟩) (fun h => ⟨6,h⟩)

private theorem face15 : CoveredFace ⟨7, 8, 18⟩ := by
  intro p hp
  change InTriangle (vertex 7) (vertex 8) (vertex 18) p at hp
  refine ⟨8, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 7,vertex 8,vertex 18] p (sourceCenter 8) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 15).le
  · exact (rod_sqDist 16).le
  · change sqDist (sourceCenter 8) (sourceCenter 8) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face16 : CoveredFace ⟨7, 18, 17⟩ := by
  intro p hp
  change InTriangle (vertex 7) (vertex 18) (vertex 17) p at hp
  have ht := switching_triangle_covered (rod_sqDist 15).le
    (rod_sqDist 14).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨8,h⟩) (fun h => ⟨7,h⟩)

private theorem face17 : CoveredFace ⟨8, 9, 19⟩ := by
  intro p hp
  change InTriangle (vertex 8) (vertex 9) (vertex 19) p at hp
  refine ⟨9, ?_⟩
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  apply disk_contains_barycentric w ![vertex 8,vertex 9,vertex 19] p (sourceCenter 9) radius hw hs hx hy
  intro i
  fin_cases i
  · exact (rod_sqDist 17).le
  · exact (rod_sqDist 18).le
  · change sqDist (sourceCenter 9) (sourceCenter 9) ≤ radius^2
    simpa only [sqDist, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] using sq_nonneg radius

private theorem face18 : CoveredFace ⟨8, 19, 18⟩ := by
  intro p hp
  change InTriangle (vertex 8) (vertex 19) (vertex 18) p at hp
  have ht := switching_triangle_covered (rod_sqDist 17).le
    (rod_sqDist 16).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨9,h⟩) (fun h => ⟨8,h⟩)

private theorem face19 : CoveredFace ⟨9, 10, 19⟩ := by
  intro p hp
  change InTriangle (vertex 9) (vertex 10) (vertex 19) p at hp
  have ht := switching_triangle_covered (rod_sqDist 19).le
    (rod_sqDist 18).le (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp)
  exact ht.elim (fun h => ⟨0,h⟩) (fun h => ⟨9,h⟩)

private theorem face20 : CoveredFace ⟨10, 11, 20⟩ := by
  intro p hp
  change InTriangle (vertex 10) (vertex 11) (vertex 20) p at hp
  have h0 := distance_sound (wx := 0.56878191710999470576) (wy := 0.06679623442179143111) (j := 10) (by native_decide)
  have h1 := distance_sound (wx := 0.56878191710999470576) (wy := 0.06679623442179143111) (j := 11) (by native_decide)
  have h2 := distance_sound (wx := 0.56878191710999470576) (wy := 0.06679623442179143111) (j := 20) (by native_decide)
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness h0 h1 h2 hp with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨10, h⟩

private theorem face21 : CoveredFace ⟨10, 20, 22⟩ := by
  intro p hp
  change InTriangle (vertex 10) (vertex 20) (vertex 22) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 20).le (rod_sqDist 21).le (rod_sqDist 22).le hp with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨10, h⟩
  · exact ⟨12, h⟩

private theorem face22 : CoveredFace ⟨10, 22, 19⟩ := by
  intro p hp
  change InTriangle (vertex 10) (vertex 22) (vertex 19) p at hp
  have h0 := distance_sound (wx := 0.43033539731774933523) (wy := -0.37787041691514644537) (j := 10) (by native_decide)
  have h1 := distance_sound (wx := 0.43033539731774933523) (wy := -0.37787041691514644537) (j := 22) (by native_decide)
  have h2 := distance_sound (wx := 0.43033539731774933523) (wy := -0.37787041691514644537) (j := 19) (by native_decide)
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness h0 h1 h2 hp with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨12, h⟩
  · exact ⟨9, h⟩

private theorem face23 : CoveredFace ⟨11, 12, 20⟩ := by
  intro p hp
  change InTriangle (vertex 11) (vertex 12) (vertex 20) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 23).le (rod_sqDist 24).le (rod_sqDist 25).le hp with h | h | h
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨10, h⟩

private theorem face24 : CoveredFace ⟨12, 13, 20⟩ := by
  intro p hp
  change InTriangle (vertex 12) (vertex 13) (vertex 20) p at hp
  have h0 := distance_sound (wx := 0.22304103736749614217) (wy := 0.50521772187193447756) (j := 12) (by native_decide)
  have h1 := distance_sound (wx := 0.22304103736749614217) (wy := 0.50521772187193447756) (j := 13) (by native_decide)
  have h2 := distance_sound (wx := 0.22304103736749614217) (wy := 0.50521772187193447756) (j := 20) (by native_decide)
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness h0 h1 h2 hp with h | h | h
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨10, h⟩

private theorem face25 : CoveredFace ⟨13, 14, 21⟩ := by
  intro p hp
  change InTriangle (vertex 13) (vertex 14) (vertex 21) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 26).le (rod_sqDist 27).le (rod_sqDist 28).le hp with h | h | h
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨11, h⟩

private theorem face26 : CoveredFace ⟨13, 21, 20⟩ := by
  intro p hp
  change InTriangle (vertex 13) (vertex 21) (vertex 20) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 29).le (rod_sqDist 31).le (rod_sqDist 30).le hp with h | h | h
  · exact ⟨3, h⟩
  · exact ⟨11, h⟩
  · exact ⟨10, h⟩

private theorem face27 : CoveredFace ⟨14, 15, 21⟩ := by
  intro p hp
  change InTriangle (vertex 14) (vertex 15) (vertex 21) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 32).le (rod_sqDist 33).le (rod_sqDist 34).le hp with h | h | h
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩
  · exact ⟨11, h⟩

private theorem face28 : CoveredFace ⟨15, 16, 21⟩ := by
  intro p hp
  change InTriangle (vertex 15) (vertex 16) (vertex 21) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 35).le (rod_sqDist 36).le (rod_sqDist 37).le hp with h | h | h
  · exact ⟨5, h⟩
  · exact ⟨6, h⟩
  · exact ⟨11, h⟩

private theorem face29 : CoveredFace ⟨16, 17, 21⟩ := by
  intro p hp
  change InTriangle (vertex 16) (vertex 17) (vertex 21) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 38).le (rod_sqDist 39).le (rod_sqDist 40).le hp with h | h | h
  · exact ⟨6, h⟩
  · exact ⟨7, h⟩
  · exact ⟨11, h⟩

private theorem face30 : CoveredFace ⟨17, 18, 22⟩ := by
  intro p hp
  change InTriangle (vertex 17) (vertex 18) (vertex 22) p at hp
  have h0 := distance_sound (wx := -0.10317648754583604032) (wy := -0.54253743028581913332) (j := 17) (by native_decide)
  have h1 := distance_sound (wx := -0.10317648754583604032) (wy := -0.54253743028581913332) (j := 18) (by native_decide)
  have h2 := distance_sound (wx := -0.10317648754583604032) (wy := -0.54253743028581913332) (j := 22) (by native_decide)
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness h0 h1 h2 hp with h | h | h
  · exact ⟨7, h⟩
  · exact ⟨8, h⟩
  · exact ⟨12, h⟩

private theorem face31 : CoveredFace ⟨17, 22, 21⟩ := by
  intro p hp
  change InTriangle (vertex 17) (vertex 22) (vertex 21) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 41).le (rod_sqDist 43).le (rod_sqDist 42).le hp with h | h | h
  · exact ⟨7, h⟩
  · exact ⟨12, h⟩
  · exact ⟨11, h⟩

private theorem face32 : CoveredFace ⟨18, 19, 22⟩ := by
  intro p hp
  change InTriangle (vertex 18) (vertex 19) (vertex 22) p at hp
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness (rod_sqDist 44).le (rod_sqDist 45).le (rod_sqDist 46).le hp with h | h | h
  · exact ⟨8, h⟩
  · exact ⟨9, h⟩
  · exact ⟨12, h⟩

private theorem face33 : CoveredFace ⟨20, 21, 22⟩ := by
  intro p hp
  change InTriangle (vertex 20) (vertex 21) (vertex 22) p at hp
  have h0 := distance_sound (wx := 0.03404965701116063198) (wy := -0.01060132685718953756) (j := 20) (by native_decide)
  have h1 := distance_sound (wx := 0.03404965701116063198) (wy := -0.01060132685718953756) (j := 21) (by native_decide)
  have h2 := distance_sound (wx := 0.03404965701116063198) (wy := -0.01060132685718953756) (j := 22) (by native_decide)
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness h0 h1 h2 hp with h | h | h
  · exact ⟨10, h⟩
  · exact ⟨11, h⟩
  · exact ⟨12, h⟩

theorem terminal_covered {f : Face} (hf : f ∈ run steps fan) : CoveredFace f := by
  have hm := terminal_mem hf
  simp only [terminalFaces,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact face0
  · exact face1
  · exact face2
  · exact face3
  · exact face4
  · exact face5
  · exact face6
  · exact face7
  · exact face8
  · exact face9
  · exact face10
  · exact face11
  · exact face12
  · exact face13
  · exact face14
  · exact face15
  · exact face16
  · exact face17
  · exact face18
  · exact face19
  · exact face20
  · exact face21
  · exact face22
  · exact face23
  · exact face24
  · exact face25
  · exact face26
  · exact face27
  · exact face28
  · exact face29
  · exact face30
  · exact face31
  · exact face32
  · exact face33

end DiskCovering.N13.Upper

namespace DiskCovering.N13.Upper

/-- The publicly oriented centers cover the unit disk at the isolated radius. -/
theorem covers_optimal : covers 13 centers radius := by
  apply Root.covers_frame_iff_source.mpr
  exact Geometry.Rod.MeshCertificate.covers_of_regions (Real.sqrt_nonneg _) Upper.regions Upper.mesh_valid
    (fun _ hf => Upper.terminal_covered hf) Upper.cap_covered

end DiskCovering.N13.Upper
