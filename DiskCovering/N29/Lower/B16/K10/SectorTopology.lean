module

public import DiskCovering.N29.Lower.B16.K10.SectorFrame
meta import DiskCovering.N29.Lower.B16.K10.SectorFrame

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (local_degree)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes Triangle)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Fin.NatCast
open scoped BigOperators
def shapeLocal (m : Sector) : Prop :=
  (∀j∈m.peaks,earFace j∈m.faces) ∧
  (∀t∈m.faces,(m.peaks.filter (fun j=>decide (shell13 j∈nodes t))).toFinset.card≤1) ∧
  ∀i k : Fin 3,(m.triangle ∨ i=1) → neighbor m (m.deep i.val) (m.deep k.val)
instance (m) : Decidable (shapeLocal m) := by
  unfold shapeLocal
  let _ : Decidable (∀ j∈m.peaks,earFace j∈m.faces) := List.decidableBAll _ _
  let _ : Decidable
      (∀ t∈m.faces,(m.peaks.filter (fun j=>decide (shell13 j∈nodes t))).toFinset.card≤1) :=
    List.decidableBAll _ _
  infer_instance
def checkTopology (i : Shape) : Bool := match atShape i with
  | none=>false
  | some rows=>match description rows with
    | none=>false | some (.cap _)=>true
    | some (.sector m)=>decide (∀ (a : Shell) (b : Bool),shapeLocal (m.spun a b))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem topologies : ∀i : Shape,checkTopology i=true := by native_decide
local instance {k : Nat} (ts : List (Triangle k)) : Decidable (distinctFaces ts) := by
  unfold distinctFaces; infer_instance
set_option maxHeartbeats 2000000 in
theorem outerTopology : ∀(e : Family) (j : Shell),
    distinctFaces (starLink (word e) j) ∧ balance (starLink (word e) j) (earLink (word e) j) := by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
variable {R : SectorRoute D Q W L}
theorem topology (R : SectorRoute D Q W L) : shapeLocal R.model := by
  have may:=topologies L.index
  simp only [checkTopology,R.mesh.spec.1,R.description] at may
  exact (of_decide_eq_true may) R.mesh.start R.mesh.backward

def tipLabel (R : SectorRoute D Q W L) (j : Shell) := R.relabel (shell13 j)
theorem tip_inj (R : SectorRoute D Q W L) : Function.Injective (tipLabel R) :=
  R.relabel.injective.comp (fun _ _ h=>Fin.ext (congrArg (fun i : Site13 => i.val) h))
theorem tip_no (R : SectorRoute D Q W L) (auto : Autonomous d mark r D.labels Q) (j : Shell) : tipLabel R j∉positiveOwners d := by
  apply Finset.disjoint_left.mp auto.nonowners
  exact (congrArg (fun S => tipLabel R j ∈ S) L.sites).mp
    (Finset.mem_image_of_mem L.label (Finset.mem_univ _))
theorem tip_degree (S : Selected R) (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q) (none : ∀t∈D.labels.1,¬t⊆positiveOwners d)
    {j : Shell} (hj : j∈R.model.peaks) :
    (D.labels.1.filter (fun t=>tipLabel R j∈t)).card=(word S.family).getD j.val 0+3 := by
  rw [(original_degree D (tip_no R auto j)).2]
  have base:=local_degree P ten A auto W none (pose R.route R.flip R.start j)
  have eq:=(R.incidence (shell13 j)).symm.trans (R.valid.2.2.1 j hj).1
  rw [R.shell_label] at eq
  rw [eq,S.positions] at base
  rw [tipLabel,R.shell_label]
  omega

theorem single_ear (S : Selected R) (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) {t : Finset (Fin n)} (ht : t∈D.labels.1) :
    ((S.layout.ears.toFinset.image (tipLabel R)).filter (fun i=>i∈t)).card≤1 := by
  rw [←R.full_set A auto M S.family S.whole] at ht
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
  rw [Finset.filter_image,Finset.card_image_of_injective _ (tip_inj R)]
  apply Finset.card_le_one.mpr
  intro j hj k hk
  obtain ⟨js,jt⟩:=Finset.mem_filter.mp hj
  obtain ⟨ks,kt⟩:=Finset.mem_filter.mp hk
  have jpeak:=S.sites.2.1 j (List.mem_toFinset.mp js)
  have kpeak:=S.sites.2.1 k (List.mem_toFinset.mp ks)
  have back (z : Shell) (h:tipLabel R z∈(nodes u).image R.go) : gcore (shell13 z)∈nodes u := by
    change R.relabel (shell13 z)∈_ at h
    rw [←R.go_core] at h
    obtain ⟨p,hp,eq⟩:=Finset.mem_image.mp h
    exact R.injective auto eq ▸ hp
  rcases List.mem_append.mp hu with core|ann
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp core
    have lift (z : Shell) (h : gcore (shell13 z)∈nodes (mapTri gcore v)) : shell13 z∈nodes v := by
      rw [nodes_of_map] at h
      obtain ⟨p,hp,eq⟩:=Finset.mem_image.mp h
      exact (show p=shell13 z from Fin.ext (congrArg (fun i : GSite => i.val) eq)) ▸ hp
    have card:=Finset.card_le_one.mp ((topology R).2.1 v hv)
    exact card _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨jpeak,decide_eq_true (lift j (back j jt))⟩))
      _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨kpeak,decide_eq_true (lift k (back k kt))⟩))
  · rcases (annular_books S.family).2.2.2.2 _ ann j k (back j jt) (back k kt) with eq|eq|eq
    · exact eq
    · exact ((R.valid.1.2.2.1 j jpeak) (by rwa [eq])).elim
    · exact ((R.valid.1.2.2.1 k kpeak) (by rwa [eq])).elim
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
