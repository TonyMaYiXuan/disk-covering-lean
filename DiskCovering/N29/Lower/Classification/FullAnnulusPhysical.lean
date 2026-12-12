module

public import DiskCovering.N29.Lower.Classification.FullOwnerAnnulus
public import DiskCovering.N29.Lower.Classification.OriginalRimOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OwnerAnnulus
open Geometry.Basic (cross sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n}

def Equidistant (d : Fin n→Point) (r : ℝ) (f : Finset (Fin n)) (p : Point) : Prop :=
  inUnitDisk p ∧ (∀ i∈f,sqDist p (d i)≤r^2) ∧ ∀ i∈f,∀ j∈f,sqDist p (d i)=sqDist p (d j)

structure Measured (A : Full D Q v o) where
  rimWitness : Index d→Point
  shellWitness : Fin k→Point
  rimRods : ∀ i,Equidistant d r (side D A.third i) (rimWitness i)
  shellRods : ∀ j,Equidistant d r (shellSide v o j) (shellWitness j)
  anchor : ∀ i,sqNorm (switchPoint D.turns i)=1 ∧
    sqDist (switchPoint D.turns i) (d (D.owner i))=sqDist (switchPoint D.turns i) (d (D.owner (cycleNext i))) ∧
    sqDist (switchPoint D.turns i) (d (D.owner i))≤r^2
  advance : ∀ i,switchPoint D.turns (cycleNext i)=rotatePoint (arcGap D.turns (cycleNext i)) (switchPoint D.turns i)
  turn : (∑ i,arcGap D.turns i)=1
  interval : ∀ i,0<arcGap D.turns i ∧ arcGap D.turns i<(arcTurnCap:ℝ)
  ownerNet : (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)-
    (∑ i,orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2)≤
    ((D.labels.1.card-(positiveOwners d).card : ℕ):ℝ)*(faceCap:ℝ)*r^2

theorem evidence (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (hb : 3≤(positiveOwners d).card) (A : Full D Q v o)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (nonowners : Disjoint Q (positiveOwners d)) : Nonempty (Measured A) := by
  have witness (f) (hf : f∈D.labels.1) : ∃ p,Equidistant d r f p := by
    obtain ⟨p,inside,H⟩ := D.face_rods M.covering hf
    exact ⟨p,inside,fun i hi => (sqDist_swap p (d i)).trans_le (H i hi).1,
      fun i hi j hj => le_antisymm ((H i hi).2 j) ((H j hj).2 i)⟩
  choose F hr using fun i => witness _ (A.rimFaces i)
  choose G hs using fun i => witness _ (A.shellFaces i)
  refine ⟨⟨F,G,hr,hs,D.arcs.closed_arcs.switch_incidence M.covering,
    fun i => by simpa only [D.arcs.closed_arcs.switch_next] using D.arcs.closed_arcs.arc_transport (cycleNext i),
    D.arcs.degree_one,fun i => ⟨D.arcs.gap_positive i,D.arcs.gap_capped i⟩,?_⟩⟩
  have om (i) : D.owner i∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have outside (i) : A.third i∉positiveOwners d := Finset.disjoint_left.mp nonowners
    (Finset.mem_filter.mp (L.2.1 ▸ A.onShell i)).1
  have fee (i) : raw T d (side D A.third i)=
      orient (d (D.owner i)) (d (D.owner (cycleNext i))) (d (A.third i))/2 := by
    let x := D.owner i
    let y := D.owner (cycleNext i)
    let z := A.third i
    have xOwner : x∈positiveOwners d := om i
    have yOwner : y∈positiveOwners d := om (cycleNext i)
    have zNotOwner : z∉positiveOwners d := outside i
    have same : side D A.third i=({x,y,z}:Finset (Fin n)) := by ext j;simp [side,x,y,z,or_comm,or_left_comm]
    rw [same]
    exact rim_raw T (D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) i))
      (fun eq => zNotOwner (eq ▸ xOwner)) (fun eq => zNotOwner (eq ▸ yOwner))
      (D.listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (same ▸ A.rimFaces i)
  let B := Finset.univ.image (side D A.third)
  have sub : B⊆D.labels.1 := by intro f hf;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf;exact A.rimFaces i
  have pay := strip_budget T M.covering sub
  have card : B.card=(positiveOwners d).card := by simp [B,Finset.card_image_of_injective _ A.distinctRim,Index]
  rw [card] at pay
  simpa only [B,Finset.sum_image A.distinctRim.injOn,fee] using pay

/-- Exclusive physical exits for the outside of a given ordered ring. -/
inductive Route (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v o : Fin k→Fin n) : Prop where
  | outside (x : Fin n) (notIn : x∉Q) (nonowner : x∉positiveOwners d)
  | ear (full : Q=Finset.univ \ positiveOwners d) (f : Finset (Fin n)) (face : f∈D.labels.1) (owns : f⊆positiveOwners d)
  | annulus (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (A : Full D Q v o) (physical : Measured A)

theorem route (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=k)
    (hb : 3≤(positiveOwners d).card) (T : Orientation D.labels)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o) :
    Route D Q v o := by
  by_cases full : Q=Finset.univ \ positiveOwners d
  · by_cases ear : ∃ f∈D.labels.1,f⊆positiveOwners d
    · obtain ⟨f,hf,owners⟩ := ear
      exact .ear full f hf owners
    · push Not at ear
      obtain ⟨X⟩ := original P hk L hb full ear
      obtain ⟨Y⟩ := evidence M T hb X L A.nonowners
      exact .annulus full ear X Y
  · have notSub : ¬Finset.univ \ positiveOwners d⊆Q := fun sub => full (Finset.Subset.antisymm
      (fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,Finset.disjoint_left.mp A.nonowners hi⟩) sub)
    obtain ⟨x,hx,no⟩ := Finset.not_subset.mp notSub
    exact .outside x no (Finset.mem_sdiff.mp hx).2

theorem patch_labels (P : ShellPatch (positiveOwners d) Q D.labels.1) :
    NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 P.vertices P.supporter :=
  ⟨P.vertices.injective,P.vertex_set,P.genuine_owner,P.outside⟩

end
end DiskCovering.N29.Lower.Classification.OwnerAnnulus
