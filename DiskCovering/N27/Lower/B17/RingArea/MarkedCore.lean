module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle00
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle00
public import DiskCovering.N27.Lower.B17.RingArea.Bundle01
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle01

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N27.Lower.Classification.SupportWordEncoding DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle
open scoped BigOperators

noncomputable section

private theorem no_three_rotates : ∀ n : Fin 13, 4≤n.val → ∀ i : Fin n.val,
    finRotate n.val (finRotate n.val (finRotate n.val i))≠i := by native_decide

private theorem rim_not_triangle {R : ℝ} {C : ActualCompetitor R}
    (D : Data C.centers C.block) (hn : 4≤D.size) (a b c : Fin C.siteCount) :
    ¬ ((a,b)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∧ (b,c)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block ∧ (c,a)∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block) := by
  rw [D.rim_complete]
  rintro ⟨ab,bc,ca⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ab
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp bc
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp ca
  have ij := D.vertex.injective ((congrArg Prod.snd hi).trans (congrArg Prod.fst hj).symm)
  have jk := D.vertex.injective ((congrArg Prod.snd hj).trans (congrArg Prod.fst hk).symm)
  have ki := D.vertex.injective ((congrArg Prod.snd hk).trans (congrArg Prod.fst hi).symm)
  have bound := DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C D
  apply no_three_rotates ⟨D.size,by omega⟩ hn i
  simpa only [ij,jk] using ki

theorem marked_core {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
    (hb : C.owners.card=17) (hn : 4≤D.size) (p : Price) :
    (∑ i : Fin D.size, cross (C.centers (D.vertex i)) (C.centers (D.vertex (finRotate D.size i)))/2) -
      coeff p/4*(∑ i : Fin D.size,sqDist (C.centers (D.vertex i)) (C.centers (D.vertex (finRotate D.size i)))) ≤
      cap (18-D.size) D.size p*C.coveringRadius^2 := by
  classical
  let F := faces C.centers C.block
  let M := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim C.centers C.block
  let T (f : C.Face) : MarkedDisk.Tri (Fin C.siteCount) :=
    ((positiveTriangle f).a,(positiveTriangle f).b,(positiveTriangle f).c)
  have bound := MarkedDisk.polygon F T C.centers M p C.coveringRadius
    (fun f _ => let h := positiveTriangle_valid C.prepared.normalizedCover f
                ⟨h.1.ne,h.2.1.ne,h.2.2.ne⟩)
    (fun f _ g _ e hf hg => directed_edge_unique C.prepared.normalizedCover f g e hf hg)
    (fun _ h => (Finset.mem_filter.mp h).1)
    (fun f _ => rim_not_triangle D hn _ _ _)
    (fun f _ => by
      refine ⟨C.faceWitness f,?_,?_,?_⟩
      all_goals
        apply C.faceWitness_rods
        rw [←positiveTriangle_vertices f]
        simp [T,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  change (∑ e∈M,cross (C.centers e.1) (C.centers e.2)/2) -
      coeff p/4*(∑ e∈M,sqDist (C.centers e.1) (C.centers e.2)) ≤
      cap F.card M.card p*C.coveringRadius^2 at bound
  let edge (i : Fin D.size) := (D.vertex i,D.vertex (finRotate D.size i))
  have inj : Function.Injective edge := fun _ _ h => D.vertex.injective (congrArg Prod.fst h)
  have hm : M=Finset.univ.image edge := D.rim_complete
  have su (v : (Fin C.siteCount × Fin C.siteCount) → ℝ) :
      (∑ e∈M,v e)=∑ i : Fin D.size,v (edge i) := by
    rw [hm,Finset.sum_image]
    exact fun i _ j _ h => inj h
  have cm : M.card=D.size := by rw [hm,Finset.card_image_of_injective _ inj]; simp
  have hf : F.card≤18-D.size := by
    have count := DiskCovering.N27.Lower.Classification.Area14.shell_face_count C D
    have space := C.actual_budget
    have sub := Finset.card_le_card C.block_subset_nonowners
    dsimp only [F]
    omega
  have up : cap F.card D.size p≤cap (18-D.size) D.size p := by
    unfold cap
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by norm_num [tight])
  rw [su,su,cm] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right up (sq_nonneg _))

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
