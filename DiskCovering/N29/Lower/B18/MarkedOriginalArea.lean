module

public import DiskCovering.N29.Lower.B18.MarkedArea
public import DiskCovering.N29.Lower.B18.FanRoles

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim block_shell_labels normalized_edges positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors shell)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral
open Geometry.Radial.RadialNormalization DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

private theorem sample_marked {n k : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (root : InteriorVertex e) (P : Data e (originalBlock root))
    (x : Fin n) (size : (faces e (originalBlock root)).card=10)
    (all : ∀ f : IncidentFace e x,f.val∈faces e (originalBlock root))
    (count : Fintype.card (IncidentFace e x)=k) (low : 7≤k) :
    (∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))) ≤ 2*ρ^2*areaCost k := by
  let F := faces e (originalBlock root)
  let G := Finset.univ.image (fun f : IncidentFace e x => f.val)
  have sub : G⊆F := by
    intro f hf; obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hf; exact all z
  have card : G.card=k := by simp [G,Finset.card_image_of_injective _ Subtype.val_injective,count]
  have ordinary : (F \ G).card=10-k := by
    have eqn := Finset.card_sdiff_add_card_eq_card sub
    change F.card=10 at size; omega
  have hs : (∑ f∈G,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)≤2*ρ^2*((k:ℝ)*triangleValue (2*Real.pi/k)) := by
    rw [show (∑ f∈G,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f) = ∑ f : IncidentFace e x,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f.val from
      Finset.sum_image Subtype.val_injective.injOn]
    exact star_bound h count (by omega)
  have ho := Finset.sum_le_sum (s:=F \ G) (fun f _ => face_bound h f)
  simp only [Finset.sum_const,ordinary,nsmul_eq_mul] at ho
  let E := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  let g := fun a : Fin n × Fin n => cross (e a.1) (e a.2)
  have flux := sum_faces_eq_boundary F E g
    (fun f _ f' _ a hf hg => directed_edge_unique h f f' a hf hg) (fun a _ => by dsimp [g,cross]; ring)
  change (∑ f∈F,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=(∑ a∈rim e (originalBlock root),g a) at flux
  rw [P.rim_complete,Finset.sum_image (fun i _ j _ he => P.vertex.injective (congrArg Prod.fst he))] at flux
  change (∑ f∈F,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=(∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))) at flux
  rw [←flux]
  have part := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.FifteenStar.flux e) sub
  unfold areaCost
  nlinarith only [hs,ho,part]

def Area {n m : ℕ} (e : Fin n→Point) (ρ : ℝ) (v : Fin m→Fin n) (k : ℕ) :=
  (∑ i,cross (e (v i)) (e (v (finRotate m i))))≤2*ρ^2*areaCost k

/-- The sharper radius-scaled central area and all inside thirds survive
on one and the same ordered original boundary. -/
theorem original_with_marked_area {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4)
    (size : Q.card=11) (ten : (shell Q (positiveOwners d) D.labels.1).card=10) {x : Fin n}
    (hx : x∈Q) (deep : x∉positiveOwners d) (sub : neighbors D.labels.1 x⊆Q)
    (low : 7≤(neighbors D.labels.1 x).card) :
    ∃ (v o : Fin 10→Fin n) (a : Lifts 10),NineLabels (shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧
      InnerThirds D.labels.1 Q v ∧ Area d r v (neighbors D.labels.1 x).card := by
  let k := (neighbors D.labels.1 x).card
  obtain ⟨v,o,a,P,H,area,_,both⟩ := original_cycle_with_geometry A hu attach ten
    (fun _ _ => True) (fun _ e ρ v _ => InnerThirds D.labels.1 Q v ∧ Area e ρ v k)
    (fun v _ => by
      by_cases h : InnerThirds D.labels.1 Q v
      · simp only [h,true_and,Area]; exact isClosed_le (by fun_prop [cross]) (by fun_prop)
      · simp [h])
    (fun {ε} {e} C root P ha small hF hQ hd hroot => by
      have hr : r+2*ε<1/2 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith
      have eqS := block_shell_labels (K:=D.labels) ha C hr hF root
      rw [hQ] at eqS
      have p10 : P.size=10 := by
        rw [P.size_eq_shell_card,hQ,←eqS]
        exact ten
      have count : Fintype.card (IncidentFace e x)=k := by
        rw [incident_card_eq_neighbor_card ha.normalized (by simpa only [ha.boundary_labels] using deep)]
        congr 1; ext i
        rw [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,mem_neighbors,←hF,normalized_edges C ha.normalized hr]
        exact (pair_mem_voronoiEdges_iff _ x i).symm
      refine ⟨trivial,?_,?_⟩
      · intro i
        let f := P.insideFace i
        obtain ⟨z,hz,hl,hr',hp,hzR,hzL,_⟩ := directed_edge_owners ha.normalized f (P.inside_edge i)
        have eqn := face_vertices_of_three ha.normalized f hp hzL hzR hl hr' hz
        exact ⟨z,hQ ▸ P.inside_subset i hz,eqn ▸ (hF ▸ f.property)⟩
      · refine sample_marked ha.normalized root P x ?_ ?_ count low
        · have img : (faces e (originalBlock root)).image Subtype.val=Geometry.CentralPatch.CentralPatchEuler.faceSets e (originalBlock root) := by
            ext f
            constructor
            · intro hf; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hf
              exact Finset.mem_filter.mpr ⟨t.property,(Finset.mem_filter.mp ht).2⟩
            · intro hf; obtain ⟨hf,sub⟩ := Finset.mem_filter.mp hf
              exact Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,rfl⟩
          have eqn := Geometry.CentralPatch.CentralPatchEuler.face_count ha.normalized root hroot hd (by rw [hQ,size]; decide) P
          rw [←img,Finset.card_image_of_injective _ Subtype.val_injective,p10,hQ,size] at eqn
          rw [hQ]
          omega
        · intro f
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          rw [hQ]; intro i hi
          by_cases same : x=i
          · exact same ▸ hx
          · exact sub (adjacent_of_face (hF ▸ f.val.property) same f.property hi))
  exact ⟨v,o,a,P,H,area,both⟩

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
