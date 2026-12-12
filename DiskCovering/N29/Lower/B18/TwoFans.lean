module

public import DiskCovering.N29.Lower.B18.TwoDeep
public import DiskCovering.N29.Lower.B18.Full
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.N29.Lower.B18.FanRoles

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors shell)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim normalized_edges onBlock positiveOwners)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

/-- The frozen star has as many original faces as original neighbors.
Both quantities are read from exactly the same chosen weak triangulation. -/
theorem original_degree {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {x : Fin n} (hx : x∉positiveOwners d) :
    4≤(neighbors D.labels.1 x).card ∧ (D.labels.1.filter (fun f => x∈f)).card=(neighbors D.labels.1 x).card := by
  obtain ⟨_,_,_,e,C,ha,hh,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  have interior : x∉unitBoundaryCells e := by simpa only [ha.boundary_labels] using hx
  have nb : Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors e x=neighbors D.labels.1 x := by
    ext i
    rw [Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors,mem_neighbors,←hF,normalized_edges C ha.normalized hh]
    exact (pair_mem_voronoiEdges_iff e x i).symm
  let K := D.labels.1.filter (fun f => x∈f)
  let eqv : IncidentFace e x ≃ K := {
    toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨hF ▸ f.val.property,f.property⟩⟩
    invFun := fun g => ⟨⟨g.val,hF.symm ▸ (Finset.mem_filter.mp g.property).1⟩,(Finset.mem_filter.mp g.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have count : Fintype.card (IncidentFace e x)=K.card := (Fintype.card_congr eqv).trans (Fintype.card_coe _)
  rw [←nb]
  exact ⟨Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four ha.normalized ha.privatePoints x interior,
    count.symm.trans (incident_card_eq_neighbor_card ha.normalized interior)⟩

theorem block_degree {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (complete : Q∪positiveOwners d=Finset.univ) {x : Fin n}
    (hx : x∈Q \ shell Q (positiveOwners d) D.labels.1) :
    4≤(neighbors D.labels.1 x).card ∧
    ((onBlock D.labels.1 Q).filter (fun f => x∈f)).card=(neighbors D.labels.1 x).card := by
  have h := Finset.mem_sdiff.mp hx
  have original := original_degree D (Finset.disjoint_left.mp A.nonowners h.1)
  refine ⟨original.1,?_⟩
  have eqn : (onBlock D.labels.1 Q).filter (fun f => x∈f)=D.labels.1.filter (fun f => x∈f) := by
    ext f
    constructor
    · intro hf
      obtain ⟨hf,xf⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,xf⟩
    · intro hf
      obtain ⟨hf,xf⟩ := Finset.mem_filter.mp hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,?_⟩,xf⟩
      intro k hk
      rcases Finset.mem_union.mp (show k∈Q∪positiveOwners d by rw [complete]; exact Finset.mem_univ _) with hi|hi
      · exact hi
      · have ne : x≠k := fun eqn => (Finset.disjoint_left.mp A.nonowners (eqn ▸ h.1)) hi
        exact (h.2 (Finset.mem_filter.mpr ⟨h.1,k,hi,mem_neighbors.mp (adjacent_of_face hf ne xf hk)⟩)).elim
  rw [eqn]; exact original.2

theorem actual_fan_counts {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (hb : (positiveOwners d).card=18) (hQ : Q.card=11)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=9)
    {x y : Fin n} (xy : x≠y) (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2) :
    FanCounts D Q x y := by
  let S := shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  have xm : x∈Q \ S := by rw [pair]; simp
  have ym : y∈Q \ S := by rw [pair]; simp
  have e := all_labels A hn hb hQ
  have X := block_degree D A e xm
  have Y := block_degree D A e ym
  obtain ⟨P⟩ := A.patch (by omega)
  have size : P.size=9 := P.size_eq.trans hs
  have total : F.card=11 := by have h := P.face_count; dsimp only [F]; omega
  have eqn : F.filter (fun f => f⊆S)=noDeep F x y := by
    ext f
    simp only [noDeep,Finset.mem_filter]
    constructor
    · rintro ⟨hf,sub⟩
      exact ⟨hf,fun h => (Finset.mem_sdiff.mp xm).2 (sub h),fun h => (Finset.mem_sdiff.mp ym).2 (sub h)⟩
    · rintro ⟨hf,hx,hy⟩
      refine ⟨hf,fun k hk => ?_⟩
      by_contra bad
      have hin : k∈Q \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hk,bad⟩
      rw [pair] at hin
      simp only [Finset.mem_insert,Finset.mem_singleton] at hin
      rcases hin with rfl|rfl
      · exact hx hk
      · exact hy hk
  let N := fun i : Fin n => (F.filter (fun f => i∈f)).card
  let K := fun i j : Fin n => (starOnly F i j).card
  have by_x := (F.filter (fun f => x∈f)).card_filter_add_card_filter_not (fun f => y∈f)
  have by_y := (F.filter (fun f => y∈f)).card_filter_add_card_filter_not (fun f => x∈f)
  have by_nx := (F.filter (fun f => x∉f)).card_filter_add_card_filter_not (fun f => y∈f)
  have all := F.card_filter_add_card_filter_not (fun f => x∈f)
  simp only [Finset.filter_filter] at by_x by_y by_nx
  have two : (F.filter (fun f => x∈f ∧ y∈f)).card=2 := dds
  have two' : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using two
  have dx : 2+K x y=N x := by simpa only [two,K,N,starOnly] using by_x
  have dy : 2+K y x=N y := by simpa only [two',K,N,starOnly] using by_y
  have rest : K y x+(noDeep F x y).card=(F.filter (fun f => x∉f)).card := by
    have order : F.filter (fun f => x∉f ∧ y∈f)=starOnly F y x := by
      ext f; simp only [starOnly,Finset.mem_filter]; tauto
    simpa only [order,K,noDeep] using by_nx
  change 2≤K x y ∧ 2≤K y x ∧ K x y+2=_ ∧ K y x+2=_ ∧ K x y+K y x+(F.filter (fun f => f⊆S)).card=9
  rw [eqn]
  change 4≤_ ∧ N x=_ at X
  change 4≤_ ∧ N y=_ at Y
  change N x+_=F.card at all
  omega

/-- Six numerical profiles left by a genuine high-radius second deep
site. The ordered coordinates are the actual (DSS_x,DSS_y,ear) counts. -/
def HighProfiles {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  let F := onBlock D.labels.1 Q
    let a := (starOnly F x y).card
    let b := (starOnly F y x).card
    let j := (F.filter (fun f => f⊆shell Q (positiveOwners d) D.labels.1)).card
    (a,b,j)=(5,2,2) ∨ (a,b,j)=(5,3,1) ∨ (a,b,j)=(6,2,1) ∨
    (a,b,j)=(5,4,0) ∨ (a,b,j)=(6,3,0) ∨ (a,b,j)=(7,2,0)

theorem high_deep_profiles {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18) (hQ : Q.card=11)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=9) {x y : Fin n} (xy : x≠y)
    (pair : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (dds : ((onBlock D.labels.1 Q).filter (fun f => x∈f ∧ y∈f)).card=2)
    (high : 1-3*r≤length (d y)) :
    HighProfiles D Q x y := by
  unfold HighProfiles
  have xm : x∈Q \ shell Q (positiveOwners d) D.labels.1 := by rw [pair]; simp
  obtain ⟨a,b,da,db,total⟩ := actual_fan_counts D A hn hb hQ hs xy pair dds
  have bound := nine_shell_high_degree A L.covering W hu hn hb hQ (Finset.mem_sdiff.mp xm).1
    (Finset.mem_sdiff.mp xm).2 pair high all_six_neighbor_checks
  dsimp only
  simp only [Prod.mk.injEq]
  omega

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
