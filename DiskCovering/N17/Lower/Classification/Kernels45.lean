module

public import DiskCovering.N17.Lower.Classification.BranchCounts
meta import DiskCovering.N17.Lower.Classification.BranchCounts
public import DiskCovering.Geometry.UnitDiskVoronoi.InnerFaceSlots
meta import DiskCovering.Geometry.UnitDiskVoronoi.InnerFaceSlots

@[expose] public section

/-! Exact B13 and B12 inner kernels: the complete actual III face family
is respectively a quadrilateral or pentagonal fan.  Both conclusions
follow from the already obtained supported Hamiltonian cycle and the
shared finite oriented triangle checks.  They contain no symmetry premise
on center positions.
-/

namespace DiskCovering.N17.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open Geometry.FiniteComplex.FiniteTriangleFan
open scoped BigOperators

noncomputable section

theorem finCongr_rotate {n m : ℕ} (h : n = m) (i : Fin n) :
    finCongr h (finRotate n i) = finRotate m (finCongr h i) := by
  subst m
  rfl

/-- An exact fan conclusion identifies the entire original III face set,
including existence of every template face. -/
theorem actual_inner_fan_exact {n t m : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 → ∃! j, vertices (slots j) = s)
    (pivot : Fin n)
    (hfan : ∀ j : Fin t, actualInnerFaceState centers site slots j ≠ 0 ↔
      ∃ k : Fin (n - 2), vertices (slots j) =
        {pivot,(finRotate n)^[k.val+1] pivot,(finRotate n)^[k.val+2] pivot})
    (hthree : ∀ k : Fin (n-2),
      ({pivot,(finRotate n)^[k.val+1] pivot,(finRotate n)^[k.val+2] pivot} :
        Finset (Fin n)).card = 3) :
    (innerVoronoiFaces centers).image Subtype.val =
      Finset.univ.image (fun k : Fin (n-2) =>
        ({pivot,(finRotate n)^[k.val+1] pivot,(finRotate n)^[k.val+2] pivot} :
          Finset (Fin n)).image site) := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,hj,_⟩ := inner_face_unique_slot site hsite hcover slots hslots f hf
    have hp := (actualInnerFaceState_present centers site slots j).mpr ⟨f,hf,hj⟩
    obtain ⟨k,hk⟩ := (hfan j).mp hp
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    rw [← hk]
    exact hj.symm
  · intro hs
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j,hj,_⟩ := hslots _ (hthree k)
    have hp := (hfan j).mpr ⟨k,hj⟩
    obtain ⟨f,hf,hv⟩ := (actualInnerFaceState_present centers site slots j).mp hp
    exact Finset.mem_image.mpr ⟨f,hf,by rw [hv,hj]⟩

namespace SupportedCycle
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

def siteOfLength {n : ℕ} (h : S.cycle.length = n) (i : Fin n) : Fin 17 :=
  S.cycle.vertex ((finCongr h).symm i)

theorem siteOfLength_injective {n : ℕ} (h : S.cycle.length = n) :
    Function.Injective (S.siteOfLength h) :=
  S.cycle.vertex_injective.comp (finCongr h).symm.injective

theorem siteOfLength_covers {n : ℕ} (h : S.cycle.length = n) (v : Fin 17)
    (hv : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell G.centers v q) :
    ∃ i, S.siteOfLength h i = v := by
  have hin : G.InnerSite v := by
    simpa only [DiskCovering.N17.Lower.Classification.PreparedCover.InnerSite,unitBoundaryCells,Finset.mem_filter,
      Finset.mem_univ,true_and] using hv
  obtain ⟨i,hi⟩ := S.all_inner_sites v hin
  refine ⟨finCongr h i,?_⟩
  simpa only [siteOfLength,Equiv.symm_apply_apply] using hi

theorem siteOfLength_boundary {n : ℕ} (h : S.cycle.length = n) (i : Fin n) :
    (S.siteOfLength h i,S.siteOfLength h (finRotate n i)) ∈
      actualDirectedBoundary (innerVoronoiFaces G.centers) := by
  have he := S.cycle.edge_mem ((finCongr h).symm i)
  have hr : (finCongr h).symm (finRotate n i) =
      finRotate S.cycle.length ((finCongr h).symm i) :=
    finCongr_rotate h.symm i
  simpa only [siteOfLength,hr,DiskCovering.N17.Lower.Classification.PreparedCover.innerBoundary] using he

theorem quadrilateral_kernel (h : S.cycle.length = 4) :
    ∃ pivot : Fin 4,
      (innerVoronoiFaces G.centers).image Subtype.val =
        Finset.univ.image (fun k : Fin 2 =>
          ({pivot,(finRotate 4)^[k.val+1] pivot,(finRotate 4)^[k.val+2] pivot} :
            Finset (Fin 4)).image (S.siteOfLength h)) := by
  let site := S.siteOfLength h
  have hinput : RingInput triangles4 (actualInnerFaceState G.centers site triangles4) :=
    actualInner_ringInput G.normalized.distinct G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
      site (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      triangles4 triangles4_slots triangles4_frame_edge_match (S.siteOfLength_boundary h)
  obtain ⟨pivot,hfan⟩ := ringInput4_isFan _ hinput
  refine ⟨pivot,actual_inner_fan_exact site (S.siteOfLength_injective h)
    (S.siteOfLength_covers h) triangles4 triangles4_slots pivot hfan ?_⟩
  have hg : ∀ (p : Fin 4) (k : Fin 2),
      ({p,(finRotate 4)^[k.val+1] p,(finRotate 4)^[k.val+2] p} :
        Finset (Fin 4)).card = 3 := by native_decide
  exact hg pivot

theorem pentagonal_kernel (h : S.cycle.length = 5) :
    ∃ pivot : Fin 5,
      (innerVoronoiFaces G.centers).image Subtype.val =
        Finset.univ.image (fun k : Fin 3 =>
          ({pivot,(finRotate 5)^[k.val+1] pivot,(finRotate 5)^[k.val+2] pivot} :
            Finset (Fin 5)).image (S.siteOfLength h)) := by
  let site := S.siteOfLength h
  have hinput : RingInput triangles5 (actualInnerFaceState G.centers site triangles5) :=
    actualInner_ringInput G.normalized.distinct G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
      site (S.siteOfLength_injective h) (S.siteOfLength_covers h)
      triangles5 triangles5_slots triangles5_frame_edge_match (S.siteOfLength_boundary h)
  obtain ⟨pivot,hfan⟩ := ringInput5_isFan _ hinput
  refine ⟨pivot,actual_inner_fan_exact site (S.siteOfLength_injective h)
    (S.siteOfLength_covers h) triangles5 triangles5_slots pivot hfan ?_⟩
  have hg : ∀ (p : Fin 5) (k : Fin 3),
      ({p,(finRotate 5)^[k.val+1] p,(finRotate 5)^[k.val+2] p} :
        Finset (Fin 5)).card = 3 := by native_decide
  exact hg pivot

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
