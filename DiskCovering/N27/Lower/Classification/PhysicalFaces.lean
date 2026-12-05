module

public import DiskCovering.N27.Lower.Classification.ActualFaces
public import DiskCovering.N27.Lower.Classification.CompleteBoundary
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open UnitDiskVoronoi RadialNormalization VoronoiFaceOrientation
open CentralPatchBoundary FiniteBoundaryIntegral BoundaryFaceOrientation
open scoped BigOperators

noncomputable section

/-- The original outward rounding of the area of an equilateral face
in a unit circumdisk. -/
def faceCap : ℝ := 12990381057 / 10000000000

/-- Upper bound for the signed area of three arbitrary points in one
closed disk.  The center of the disk need not be the centroid. -/
theorem triangle_le {a b c w : Point} {s : ℝ}
    (ha : sqDist w a ≤ s^2) (hb : sqDist w b ≤ s^2) (hc : sqDist w c ≤ s^2) :
    orient a b c / 2 ≤ faceCap * s^2 := by
  let x := sqDist a b
  let y := sqDist b c
  let z := sqDist c a
  let e := x+y+z
  let v := orient a b c
  have he0 : 0 ≤ e := by dsimp [e,x,y,z,sqDist]; positivity
  have he : e ≤ 9*s^2 := by
    have ident : e + (a.1+b.1+c.1-3*w.1)^2 + (a.2+b.2+c.2-3*w.2)^2 =
        3*(sqDist w a+sqDist w b+sqDist w c) := by
      dsimp [e,x,y,z,sqDist]
      ring
    nlinarith only [ha,hb,hc,ident,
      sq_nonneg (a.1+b.1+c.1-3*w.1),sq_nonneg (a.2+b.2+c.2-3*w.2)]
  have heron : e^2-12*v^2 = 2*((x-y)^2+(y-z)^2+(z-x)^2) := by
    dsimp [e,x,y,z,v,sqDist,orient,cross,vsub]
    ring
  have hv : 12*v^2 ≤ e^2 := by
    nlinarith only [heron,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have he2 := mul_nonneg (sub_nonneg.mpr he) (add_nonneg
    (show 0 ≤ 9*s^2 by positivity) he0)
  have ht : 0 ≤ faceCap := by norm_num [faceCap]
  have ht2 : 0 ≤ 48*faceCap^2-81 := by norm_num [faceCap]
  change v / 2 ≤ faceCap*s^2
  by_contra! hbad
  have hd : 0 < v-2*faceCap*s^2 := by linarith
  have hvpos : 0 < v := by nlinarith only [hbad,mul_nonneg ht (sq_nonneg s)]
  have hs : 0 < v+2*faceCap*s^2 := by
    linarith only [hvpos,mul_nonneg ht (sq_nonneg s)]
  nlinarith only [hv,he2,mul_pos hd hs,mul_nonneg ht2 (sq_nonneg (s^2))]

variable {R : ℝ} (C : ActualCompetitor R)

def edgeArea (edge : Fin C.siteCount × Fin C.siteCount) : ℝ :=
  cross (C.centers edge.1) (C.centers edge.2) / 2

def faceArea (f : VoronoiFace C.centers) : ℝ :=
  ∑ e ∈ directedEdges (positiveTriangle f), edgeArea C e

theorem faceArea_eq (f : VoronoiFace C.centers) :
    faceArea C f = orient (C.centers (positiveTriangle f).a)
        (C.centers (positiveTriangle f).b) (C.centers (positiveTriangle f).c) / 2 := by
  classical
  let t := positiveTriangle f
  have h := positiveTriangle_valid C.prepared.normalizedCover f
  have hab : t.a ≠ t.b := h.1.ne
  have hbc : t.b ≠ t.c := h.2.1.ne
  have hca : t.c ≠ t.a := h.2.2.ne
  have h₁ : (t.a,t.b) ≠ (t.b,t.c) := fun eq => hab (congrArg Prod.fst eq)
  have h₂ : (t.a,t.b) ≠ (t.c,t.a) := fun eq => hca (congrArg Prod.fst eq).symm
  have h₃ : (t.b,t.c) ≠ (t.c,t.a) := fun eq => hbc (congrArg Prod.fst eq)
  change (∑ e ∈ directedEdges t, edgeArea C e) = _
  simp [directedEdges,h₁,h₂,h₃,edgeArea,orient,cross,vsub,t] ; ring

theorem faceArea_pos (f : VoronoiFace C.centers) : 0 < faceArea C f := by
  rw [faceArea_eq]
  exact div_pos (positiveTriangle_positive C.prepared.normalizedCover f) (by norm_num)

theorem faceArea_le (f : VoronoiFace C.centers) :
    faceArea C f ≤ faceCap*C.coveringRadius^2 := by
  rw [faceArea_eq]
  apply triangle_le (w := C.faceWitness f)
  all_goals
    apply C.faceWitness_rods f
    rw [← positiveTriangle_vertices f]
    simp [FiniteLinkEuler.Triangle.vertices]

theorem sum_faces (F : Finset (VoronoiFace C.centers)) :
    (∑ f ∈ F, faceArea C f) =
      ∑ e ∈ boundaryEdges F (fun f => directedEdges (positiveTriangle f)), edgeArea C e := by
  apply sum_faces_eq_boundary
  · exact fun f _ g _ e hf hg => directed_edge_unique C.prepared.normalizedCover f g e hf hg
  · intro e _
    dsimp [edgeArea,cross]
    ring

theorem sum_owner_area :
    (∑ f : VoronoiFace C.centers, faceArea C f) =
      ∑ i : Fin C.ownerCycle.count, edgeArea C (C.ownerCycle.owner i,
        C.ownerCycle.owner (C.ownerCycle.next i)) := by
  classical
  rw [sum_faces, full_boundary_eq_outer C.ownerCycle C.prepared.normalizedCover
    C.radius_lt_half, outerEdges, Finset.sum_image]
  intro i _ j _ hij
  exact C.ownerCycle.owner_injective (congrArg Prod.fst hij)

theorem sum_shell_area (D : Data C.centers C.block) :
    (∑ f ∈ faces C.centers C.block, faceArea C f) =
      ∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i)) := by
  classical
  rw [sum_faces]
  change (∑ e ∈ rim C.centers C.block, edgeArea C e) = _
  rw [D.rim_complete, Finset.sum_image]
  intro i _ j _ hij
  exact D.vertex.injective (congrArg Prod.fst hij)

theorem shell_area_le (D : Data C.centers C.block) :
    (∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i))) ≤
      ((faces C.centers C.block).card : ℝ) * (faceCap*C.coveringRadius^2) := by
  rw [← sum_shell_area C D]
  calc
    _ ≤ ∑ _f ∈ faces C.centers C.block, faceCap*C.coveringRadius^2 :=
      Finset.sum_le_sum (fun f _ => faceArea_le C f)
    _ = _ := by simp

/-- Counting typed physical faces and counting their original three-label
sets agree.  Both representations retain their identical site labels. -/
theorem central_face_card (Q : Finset (Fin C.siteCount)) :
    (faces C.centers Q).card = (CentralPatchEuler.faceSets C.centers Q).card := by
  classical
  apply Finset.card_bij (fun f _ => f.val)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ h
    exact Subtype.ext h
  · intro s hs
    let f : VoronoiFace C.centers := ⟨s,(Finset.mem_filter.mp hs).1⟩
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ f,(Finset.mem_filter.mp hs).2⟩,rfl⟩

theorem shell_face_count (D : Data C.centers C.block) :
    (faces C.centers C.block).card + D.size + 2 = 2*C.block.card := by
  rw [central_face_card]
  have hroot := (Finset.mem_sdiff.mp C.originLabel_deep).2
  exact CentralPatchEuler.face_count C.prepared.normalizedCover C.root hroot
    C.all_deep_in_block C.block_card_ge_three D

/-- The B14 upper bound on the actual block face count uses only n ≤ 27.
It is valid even for an original parent with outside attachments. -/
theorem shell_area_upper (hB : C.owners.card = 14) (D : Data C.centers C.block) :
    (∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i))) ≤
      (↑(24-D.size) : ℝ) * (faceCap*C.coveringRadius^2) := by
  have hblock := Finset.card_le_card C.block_subset_nonowners
  have htotal := C.actual_budget
  have hfaces := shell_face_count C D
  have hcard : (faces C.centers C.block).card ≤ 24-D.size := by omega
  exact (shell_area_le C D).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard) (mul_nonneg (by norm_num [faceCap]) (sq_nonneg _)))

theorem shell_area_nonneg (D : Data C.centers C.block) :
    0 ≤ ∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i)) := by
  rw [← sum_shell_area C D]
  exact Finset.sum_nonneg (fun f _ => (faceArea_pos C f).le)

theorem owner_face_count :
    Fintype.card (VoronoiFace C.centers) + C.ownerCycle.count + 2 = 2*C.siteCount := by
  rw [Fintype.card_coe]
  exact BoundaryFaceOrientation.face_count C.ownerCycle C.prepared.normalizedCover C.radius_lt_half

end
end DiskCovering.N27.Classification.Area14
