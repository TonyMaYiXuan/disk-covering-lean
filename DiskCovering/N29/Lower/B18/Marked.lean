module

public import DiskCovering.N29.Lower.B18.FanOwners
public import DiskCovering.N29.Lower.B18.OffsetExit
public import DiskCovering.N29.Lower.B18.MarkedEdge
meta import DiskCovering.N29.Lower.B18.FanOwners
meta import DiskCovering.N29.Lower.B18.OffsetExit
meta import DiskCovering.N29.Lower.B18.MarkedEdge

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cyclicEdges diskEdges normalized_edges onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (mem_neighbors neighbors not_self shell)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralPatchBoundary Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

/-- The directed lifted cycle carries both exact inside/outside thirds
and all face counts along its own edge table, in the original diagram. -/
theorem original_with_oriented_incidence {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n<(positiveOwners d).card+Q.card+4)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),NineLabels (shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧
        InnerThirds D.labels.1 Q v ∧ RingIncidence D.labels.1 Q v ∧
        ∀ i,0≤orient (d (v (finRotate b i))) (d (v i)) (d (o i)) := by
  let F := D.labels.1
  obtain ⟨v,o,a,P,H,area,_,inside⟩ := original_cycle_with_geometry A hu hattach hs
    (fun _ _ => True) (fun m e _ v o => (InnerThirds F Q v ∧ RingIncidence F Q v) ∧
      ∀ i,0≤orient (e (v (finRotate m i))) (e (v i)) (e (o i))) (fun v o => by
        by_cases h : InnerThirds F Q v ∧ RingIncidence F Q v
        · simp only [h,true_and,Set.ofPred_forall]
          exact isClosed_iInter (fun i => isClosed_le continuous_const (by fun_prop [orient,cross,vsub]))
        · simp [h]) (fun {_ε e} C root P ha small hF hQ hd hs => by
        refine ⟨trivial,⟨?_,?_⟩,?_⟩
        · intro i
          let f := P.insideFace i
          obtain ⟨z,hz,hl,hr,hp,hzR,hzL,_⟩ := directed_edge_owners ha.normalized f (P.inside_edge i)
          have e := face_vertices_of_three ha.normalized f hp hzL hzR hl hr hz
          have zin := P.inside_subset i hz
          rw [hQ] at zin
          have fac := f.property
          change f.val ∈ voronoiFaces _ at fac
          rw [e] at fac
          rw [hF] at fac
          exact ⟨z,zin,fac⟩
        · intro edge he
          have hE : diskEdges F = voronoiEdges e := by rw [show F=D.labels.1 by rfl,←hF,normalized_edges C ha.normalized (by
              norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith)]
          have he' : edge∈Geometry.CentralPatch.CentralPatchEuler.edges e (Geometry.CentralPatch.CentralRootBlock.originalBlock root) := by
            simpa only [onBlock,hE,Geometry.CentralPatch.CentralPatchEuler.edges,hQ] using he
          have hmin : 3≤(Geometry.CentralPatch.CentralRootBlock.originalBlock root).card := by rw [hQ]; have := A.ten; omega
          have cnt := Geometry.CentralPatch.CentralPatchEuler.original_edge_incidence ha.normalized root hs hd hmin edge he'
          have border : Geometry.CentralPatch.CentralPatchEuler.boundaryPairs e (Geometry.CentralPatch.CentralRootBlock.originalBlock root) =
              cyclicEdges P.vertex := by
            rw [Geometry.CentralPatch.CentralPatchEuler.boundaryPairs, P.rim_complete, Finset.image_image]
            rfl
          rw [border] at cnt
          simpa only [F,onBlock,Geometry.CentralPatch.CentralPatchEuler.faceSets,hF,hQ] using cnt
        · intro i
          obtain ⟨z,hz,_,_,_,az,bz,sgn⟩ := directed_edge_owners ha.normalized (P.outsideFace i) (P.outside_edge i)
          rw [P.outside_vertices] at hz
          have eq : z=P.support i := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with left | right | support
            · exact (az left.symm).elim
            · exact (bz right.symm).elim
            · exact support
          exact eq ▸ sgn.le)
  exact ⟨v,o,a,P,H,area,inside.1.1,inside.1.2,inside.2⟩

theorem original_with_incidence {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n<(positiveOwners d).card+Q.card+4)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),NineLabels (shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧
        InnerThirds D.labels.1 Q v ∧ RingIncidence D.labels.1 Q v := by
  obtain ⟨v,o,a,P,H,area,inside,inc,_⟩ := original_with_oriented_incidence D A hu hattach hs
  exact ⟨v,o,a,P,H,area,inside,inc⟩

theorem original_with_thirds {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (hu : r≤(Root.cap:ℝ)) (hattach : n<(positiveOwners d).card+Q.card+4)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),NineLabels (shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o ∧ NineGeometry d v a ∧ FaceArea d r Q.card v ∧ InnerThirds D.labels.1 Q v := by
  obtain ⟨v,o,a,P,H,area,inside,_⟩ := original_with_incidence D A hu hattach hs
  exact ⟨v,o,a,P,H,area,inside⟩

def category (B : Finset (Fin 10)) (i : Fin 10) : ℕ :=
  (if i∈B then 0 else 1)+(if finRotate 10 i∈B then 0 else 1)
def kind (B : Finset (Fin 10)) (k : ℕ) := Finset.univ.filter fun i => category B i=k

/-- The six observed (k,h) rows contain no unspecified marking word.
B is the set of indices mapped to the actual deep star. -/
theorem six_rows (B : Finset (Fin 10)) (lo : 7≤B.card) (hi : B.card≤9) :
    ∃ h, 1≤h ∧ h≤10-B.card ∧ (kind B 0).card=B.card-h ∧
      (kind B 1).card=2*h ∧ (kind B 2).card=10-B.card-h := by
  have all : ∀ B : Finset (Fin 10),7≤B.card → B.card≤9 →
    ∃ m : Fin 4, 1≤m.val ∧ m.val≤10-B.card ∧ (kind B 0).card=B.card-m.val ∧
      (kind B 1).card=2*m.val ∧ (kind B 2).card=10-B.card-m.val := by native_decide
  obtain ⟨h,hh⟩ := all B lo hi
  exact ⟨h.val,hh⟩

def MarkedRows {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ (v o : Fin 10→Fin n) (a : Lifts 10) (B : Finset (Fin 10)) (h : ℕ),
      NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o ∧
      NineGeometry d v a ∧ FaceArea d r Q.card v ∧
      Area d r v B.card ∧ ReducedArea d r v a B.card ∧
      length (DiskCovering.N29.Lower.Classification.TenInnerRadial.unitCenter d r x)<7/20 ∧
      (∀ i,Edge (shellRadius r (d (v i))) (shellRadius r (d (v (finRotate 10 i))))
        (shellRadius r (d (o i))) (a i).val (i∈B) (finRotate 10 i∈B)) ∧
      coveredMass d r (shell Q (positiveOwners d) D.labels.1 ∪ positiveOwners d) (neighbors D.labels.1 x) x ∧
      (∀ i,min (shellRadius r (d (v i))) (shellRadius r (d (v (finRotate 10 i))))≤351/100) ∧
      B=Finset.univ.filter (fun i => v i∈neighbors D.labels.1 x) ∧ B.image v=neighbors D.labels.1 x ∧
      1≤h ∧ h≤10-B.card ∧ (kind B 0).card=B.card-h ∧ (kind B 1).card=2*h ∧ (kind B 2).card=10-B.card-h ∧
      (∀ i∈kind B 0,({x,v i,v (finRotate 10 i)}:Finset (Fin n))∈D.labels.1) ∧
      (∀ y,let G := Finset.univ.filter (fun i => o i=y)
        G.Nonempty → ∃ k j,G=DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.run k j ∧ G.card=j.val+1 ∧ (∑ t∈G,(a t).val)≤DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.cone (DiskCovering.N29.Lower.Classification.EightPrice.radial d y))

theorem shared_edges {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=18) (hs : (shell Q (positiveOwners d) D.labels.1).card=10)
    {x : Fin n} (deep : Q \ shell Q (positiveOwners d) D.labels.1={x})
    (low : 7≤(neighbors D.labels.1 x).card) (high : (neighbors D.labels.1 x).card≤9) :
    MarkedRows D Q x := by
  let S := shell Q (positiveOwners d) D.labels.1
  have hh := A.shell_lt
  change S.card<Q.card at hh
  have hbQ := A.attachment_budget.1
  have hs' : S.card = 10 := hs
  have hQ : Q.card=11 := by omega
  have full := all_labels A hn hb hQ
  have hx : x∈Q \ S := by rw [deep]; simp
  obtain ⟨hxQ,hxS⟩ := Finset.mem_sdiff.mp hx
  have Nsub : neighbors D.labels.1 x⊆S := by
    intro i hi
    have part := Finset.mem_union.mp (show i∈Q ∪ positiveOwners d by rw [full]; exact Finset.mem_univ _)
    rcases part with h|h
    · by_contra bad
      have hi' := Finset.mem_sdiff.mpr ⟨h,bad⟩
      have eqn : i=x := Finset.mem_singleton.mp (deep ▸ hi')
      exact not_self _ _ (eqn ▸ hi)
    · exact (hxS (Finset.mem_filter.mpr ⟨hxQ,i,h,mem_neighbors.mp hi⟩)).elim
  obtain ⟨v,o,a,P,H,area,inside,sharp⟩ := original_with_marked_area D A hu (by omega) hQ hs hxQ
    (Finset.disjoint_left.mp A.nonowners hxQ) (fun i hi => (Finset.mem_filter.mp (Nsub hi)).1) low
  let B := Finset.univ.filter (fun i => v i∈neighbors D.labels.1 x)
  have img : B.image v=neighbors D.labels.1 x := by
    ext i
    constructor
    · rintro hi; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi; exact (Finset.mem_filter.mp hk).2
    · intro hi
      have hS : i ∈ shell Q (positiveOwners d) D.labels.1 := Nsub hi
      rw [←P.2.1] at hS
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  have hc : B.card=(neighbors D.labels.1 x).card := by rw [←img,Finset.card_image_of_injective _ P.1]
  obtain ⟨h,h1,h2,k0,k1,k2⟩ := six_rows B (hc.symm ▸ low) (hc.symm ▸ high)
  have mass := original_mass D A L W hu full deep Nsub
  have eccentricity := DiskCovering.N29.Lower.B18.Classification.Eighteen.Offset.deep_below D A L W hu hs hb Nsub mass
  have reduced := reduced_area D L W hu P H sharp
  have realEdge (i : Fin 10) := original_edge D L W hu P H (fun k => (reduced.1 k).1) eccentricity i
  refine ⟨v,o,a,B,h,P,H,area,hc.symm ▸ sharp,hc.symm ▸ reduced,eccentricity,
    fun i => by simpa [B] using realEdge i,mass,radial_pair D L W hu A hb P,rfl,img,h1,h2,k0,k1,k2,?_,DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.owner_runs_with_inside D A L W hu P H inside⟩
  intro i hi
  have htype := (Finset.mem_filter.mp hi).2
  change category B i=0 at htype
  have both : i∈B ∧ finRotate 10 i∈B := by
    by_cases hl : i∈B <;> by_cases hr : finRotate 10 i∈B <;> simp_all [category]
  have distinct : ∀ i : Fin 10,i≠finRotate 10 i := by native_decide
  exact original_three D (Finset.mem_filter.mp both.1).2 (adjacent_of_face (P.2.2.2 i) (P.1.ne (distinct i)) (by simp) (by simp))
    (neighbor_symm (Finset.mem_filter.mp both.2).2)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
