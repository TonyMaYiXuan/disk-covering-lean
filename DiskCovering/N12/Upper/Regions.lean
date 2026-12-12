module

public import DiskCovering.N12.Upper.Facts

@[expose] public section

/-! The actual finite mesh covers the anchor polygon. The auxiliary origin
vertex subdivides only the central face and is never used as a disk center. -/

namespace DiskCovering.N12.Upper
open Root (KKT Params RootBox anchors boundaryCenter boundary_contacts_left boundary_contacts_right centersAt faceIndices next9 next9_prev9 prev9)
open Geometry.Rod (orient triangle_of_halfplanes)
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
open Geometry.Rod.MeshCertificate
noncomputable section

attribute [local simp] Exact.Certificate.vecCons_eq_fastVecCons Exact.Certificate.fastVecCons

private theorem triangle_covered (x : Params) (a : Fin 3 → Fin 12)
    (q p : Point)
    (hc : ∀ j, sqDist q (centersAt x (a j)) ≤ (x 0)^2)
    (hp : InTriangle (centersAt x (a 0)) (centersAt x (a 1))
      (centersAt x (a 2)) p) :
    ∃ i, sqDist p (centersAt x i) ≤ (x 0)^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have he : (![centersAt x (a 0),centersAt x (a 1),centersAt x (a 2)] : Fin 3 → Point) =
      fun j => centersAt x (a j) := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hx hy
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w
    (fun j => centersAt x (a j)) q p (x 0)
    (fun j _ => hw j) hs hx hy (fun j _ => hc j)
  exact ⟨a j,hj⟩

theorem core_triangle_cover (x : Params) (hk : KKT x) (hx : RootBox x)
    (k : Fin 13) {p : Point}
    (hp : InTriangle (centersAt x (faceIndices k 0))
      (centersAt x (faceIndices k 1)) (centersAt x (faceIndices k 2)) p) :
    ∃ i, sqDist p (centersAt x i) ≤ (x 0)^2 :=
  triangle_covered x (faceIndices k) (coreWitnesses x k) p
    (core_contacts x hk hx k) hp

private theorem radial_face_cover (x : Params) (hk : KKT x) (i : Fin 9)
    {p : Point} (hp : (radialFace i).Contains (vertices x) p) :
    ∃ j, sqDist p (centersAt x j) ≤ (x 0)^2 := by
  rw [radialFace,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices x (12+(prev9 i).val))
    (vertices x (12+i.val)) (vertices x i.val) p at hp
  have hcenter : vertices x i.val = centersAt x (boundaryCenter i) :=
    vertices_center x (boundaryCenter i)
  rw [vertices_anchor,vertices_anchor,hcenter] at hp
  obtain ⟨w,hw,hs,hpx,hpy⟩ := hp
  refine ⟨boundaryCenter i,?_⟩
  apply disk_contains_barycentric w
    ![anchors x (prev9 i),anchors x i,centersAt x (boundaryCenter i)]
    p (centersAt x (boundaryCenter i)) (x 0) hw hs hpx hpy
  intro j
  fin_cases j
  · change sqDist (anchors x (prev9 i)) (centersAt x (boundaryCenter i)) ≤ (x 0)^2
    simpa only [next9_prev9] using (boundary_contacts_right x hk (prev9 i)).le
  · exact (boundary_contacts_left x hk i).le
  · simpa [sqDist] using (sq_nonneg (x 0))

private theorem switch_face_cover (x : Params) (hk : KKT x) (i : Fin 9)
    {p : Point} (hp : (switchFace i).Contains (vertices x) p) :
    ∃ j, sqDist p (centersAt x j) ≤ (x 0)^2 := by
  rw [switchFace,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (vertices x (12+i.val)) (vertices x (next9 i).val)
    (vertices x i.val) p at hp
  have hleft : vertices x i.val = centersAt x (boundaryCenter i) :=
    vertices_center x (boundaryCenter i)
  have hright : vertices x (next9 i).val = centersAt x (boundaryCenter (next9 i)) :=
    vertices_center x (boundaryCenter (next9 i))
  rw [vertices_anchor,hleft,hright] at hp
  have hp' := triangle_reverse.mp hp
  rcases switching_triangle_covered (boundary_contacts_left x hk i).le
      (boundary_contacts_right x hk i).le hp' with h | h
  · exact ⟨boundaryCenter i,h⟩
  · exact ⟨boundaryCenter (next9 i),h⟩

private theorem triangle_vertex (a b c : Point) (j : Fin 3) :
    InTriangle a b c (![a,b,c] j) := by
  classical
  refine ⟨fun i => if i=j then 1 else 0,?_,?_,?_,?_⟩
  · intro i
    change 0 ≤ (if i = j then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · simp
  · simp
  · simp

private theorem triangle_subtriangle {a b c u v w p : Point}
    (ha : 0 < orient a b c)
    (hu : InTriangle a b c u) (hv : InTriangle a b c v)
    (hw : InTriangle a b c w) (hp : InTriangle u v w p) :
    InTriangle a b c p := by
  have hu' := (Geometry.Rod.InTriangle.halfplanes (hp := hu)) ha
  have hv' := (Geometry.Rod.InTriangle.halfplanes (hp := hv)) ha
  have hw' := (Geometry.Rod.InTriangle.halfplanes (hp := hw)) ha
  exact triangle_of_halfplanes ha
    ((Geometry.Rod.InTriangle.orient_nonneg hp) hu'.1 hv'.1 hw'.1)
    ((Geometry.Rod.InTriangle.orient_nonneg hp) hu'.2.1 hv'.2.1 hw'.2.1)
    ((Geometry.Rod.InTriangle.orient_nonneg hp) hu'.2.2 hv'.2.2 hw'.2.2)

private theorem origin_in_central (x : Params) :
    InTriangle (centersAt x 9) (centersAt x 10) (centersAt x 11) (0,0) := by
  refine ⟨fun _ : Fin 3 => 1/3,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three,centersAt]; ring
  · norm_num [Fin.sum_univ_three,centersAt]

private theorem central_piece_cover (x : Params) (hk : KKT x) (hx : RootBox x)
    (i : Fin 3) {p : Point}
    (hp : (centralPiece i).Contains (vertices x) p) :
    ∃ j, sqDist p (centersAt x j) ≤ (x 0)^2 := by
  have harea := central_positive x hx
  have ho := origin_in_central x
  have h9 := triangle_vertex (centersAt x 9) (centersAt x 10) (centersAt x 11) 0
  have h10 := triangle_vertex (centersAt x 9) (centersAt x 10) (centersAt x 11) 1
  have h11 := triangle_vertex (centersAt x 9) (centersAt x 10) (centersAt x 11) 2
  apply core_triangle_cover x hk hx 12
  change InTriangle (centersAt x 9) (centersAt x 10) (centersAt x 11) p
  fin_cases i
  · change (Geometry.Rod.MeshCertificate.Face.mk 21 9 10).normalize.Contains (vertices x) p at hp
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
    apply triangle_subtriangle harea ho h9 h10
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp
  · change (Geometry.Rod.MeshCertificate.Face.mk 21 10 11).normalize.Contains (vertices x) p at hp
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
    apply triangle_subtriangle harea ho h10 h11
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp
  · change (Geometry.Rod.MeshCertificate.Face.mk 21 11 9).normalize.Contains (vertices x) p at hp
    rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
    apply triangle_subtriangle harea ho h11 h9
    simpa [Geometry.Rod.MeshCertificate.Face.Contains,vertices] using hp

theorem final_regions_cover (x : Params) (hk : KKT x) (hx : RootBox x)
    {p : Point} (hp : Geometry.Rod.MeshCertificate.Contains (vertices x) final p) :
    ∃ i, sqDist p (centersAt x i) ≤ (x 0)^2 := by
  obtain ⟨f,hf,hp⟩ := hp
  simp only [final,List.mem_append,coreFaces,List.mem_ofFn] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
    change InTriangle (vertices x (faceIndices k.castSucc 0).val)
      (vertices x (faceIndices k.castSucc 1).val)
      (vertices x (faceIndices k.castSucc 2).val) p at hp
    simp only [vertices_center] at hp
    exact core_triangle_cover x hk hx k.castSucc hp
  · exact radial_face_cover x hk i hp
  · exact switch_face_cover x hk i hp
  · exact central_piece_cover x hk hx i hp

theorem fan_triangle_cover (x : Params) (hk : KKT x) (hx : RootBox x)
    (i : Fin 9) {p : Point}
    (hp : InTriangle (0,0) (anchors x i) (anchors x (next9 i)) p) :
    ∃ j, sqDist p (centersAt x j) ≤ (x 0)^2 := by
  have hi : Geometry.Rod.MeshCertificate.Contains (vertices x) initial p := by
    refine ⟨initialFace i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    rw [initialFace,Geometry.Rod.MeshCertificate.Face.contains_normalize]
    change InTriangle (vertices x 21) (vertices x (12+i.val))
      (vertices x (12+(next9 i).val)) p
    simpa only [vertices_origin,vertices_anchor] using hp
  obtain ⟨f,hf,hp⟩ := run_sound steps (vertices x) (mesh_valid x hx) initial hi
  exact final_regions_cover x hk hx ⟨f,trace_endpoint.mem_iff.mp hf,hp⟩

end
end DiskCovering.N12.Upper
