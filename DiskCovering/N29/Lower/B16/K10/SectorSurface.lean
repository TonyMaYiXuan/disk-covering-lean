module

public import DiskCovering.N29.Lower.B16.K10.SectorGrades
meta import DiskCovering.N29.Lower.B16.K10.SectorGrades

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
open Fin.NatCast
open scoped BigOperators Classical
abbrev GSite := Fin 29
abbrev GFace := Triangle 29
def gcore (u : Site13) : GSite := u.castAdd 16
def gowner (i : Hand) : GSite := ⟨13+i.val,by omega⟩
def gsite (j : Site) : GSite := if h:j.val<10 then gcore (shell13 ⟨j.val,h⟩) else gowner ⟨j.val-10,by omega⟩
def mapTri {m n : Nat} (f : Fin m→Fin n) (t : Triangle m) : Triangle n := (f t.1,f t.2.1,f t.2.2)
def annFaces (w : List Nat) : List GFace := (outerTriangles w++innerTriangles w).map (mapTri gsite)
def allFaces (w : List Nat) (m : Sector) := m.faces.map (mapTri gcore) ++ annFaces w
def distinctFaces {n : Nat} (ts : List (Triangle n)) := (ts.map nodes).Nodup
def earLink (w : List Nat) (j : Shell) : List GSite :=
  [gcore (shell13 (j-1))]++((List.range (w.getD j.val 0+1)).map (fun t=>gowner (((w.take j.val).sum+t:Nat):Hand)))++
    [gcore (shell13 (j+1))]
def starLink (w : List Nat) (j : Shell) : List GFace :=
  (edgesOf (earLink w j)).map (fun e=>(gcore (shell13 j),e.1,e.2))
def earFace (j : Shell) : Tri13 := (shell13 (j-1),shell13 j,shell13 (j+1))
def body (w : List Nat) (j : Shell) : List GFace := mapTri gcore (earFace j)::(annFaces w).filter (fun t=>gcore (shell13 j)∈nodes t)
def annTest (e : Family) : Prop :=
  let w:=word e
  (annFaces w).length=26 ∧ distinctFaces (annFaces w) ∧
  (∀ t∈annFaces w,∃ j : Hand,gowner j∈nodes t) ∧
  (∀ j : Shell,((body w j).map nodes).Perm ((starLink w j).map nodes) ∧
    (body w j).length=w.getD j.val 0+3) ∧
  ∀ t∈annFaces w,∀j k : Shell,gcore (shell13 j)∈nodes t → gcore (shell13 k)∈nodes t →
    j=k ∨ j+1=k ∨ k+1=j
instance (e : Family) : Decidable (annTest e) := by unfold annTest distinctFaces;infer_instance
set_option maxHeartbeats 2000000 in
theorem annular_books : ∀ e : Family,annTest e := by native_decide

noncomputable section
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open Residual.Twelve.Receiver.BridgeLeaf
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
def rawLab (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : Site) : Fin n :=
  if h:i.val<10 then v (W.perm ⟨i.val,h⟩) else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb (W.start+(⟨i.val-10,by omega⟩:Hand))
@[simp] theorem rawLab_shell (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (j : Shell) :
    rawLab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)=v (W.perm j) := by simp [rawLab,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite,j.isLt]
@[simp] theorem rawLab_owner (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : Hand) :
    rawLab W (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (k:=10) i)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.ownerAt D hb (W.start+i) := by simp [rawLab,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite]
theorem ann_true (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {t : Finset Site} (ht : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Owns W.g t) :
    t.image (rawLab W)∈D.labels.1 := by
  obtain ⟨j,h|⟨k,act,h⟩⟩:=ht
  · rw [h,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellRow];simp only [Finset.image_insert,Finset.image_singleton,rawLab_shell,rawLab_owner]
    have eq:=congrArg (Finset.image v) (W.endpoints j)
    simp only [Finset.image_insert,Finset.image_singleton] at eq
    have reorder (t z c : Fin n) : ({t,z,c}:Finset (Fin n))=insert c {t,z}:=by ext;simp;tauto
    have hf:=A.shellFaces (W.shellPort j)
    rw [shellSide,finRotate_apply,reorder,eq,W.port] at hf
    simpa only [reorder] using hf
  · rw [h,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerRow];simp only [Finset.image_insert,Finset.image_singleton,rawLab_shell,rawLab_owner]
    simpa [add_assoc] using W.faces j k act

def ownerEquiv (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (f : Bool) (a : Shell) :
    Hand ≃ Index d :=
  let reflected := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip x f
  let offset := shift W.g (pose x f a 0) reflected
  let owners : Hand ≃ Hand := {
    toFun := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner offset reflected
    invFun := fun i => if reflected then offset-i else i-offset
    left_inv := by
      intro i
      cases reflected <;> simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,Bool.false_eq_true,ite_false,ite_true] <;> abel
    right_inv := by
      intro i
      cases reflected <;> simp only [DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldOwner,Bool.false_eq_true,ite_false,ite_true] <;> abel }
  (owners.trans (Equiv.addLeft W.start)).trans (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.slot hb)

def SectorRoute.go (R : SectorRoute D Q W L) (u : GSite) : Fin n :=
  if h:u.val<13 then R.relabel ⟨u.val,h⟩ else
    D.owner (ownerEquiv W R.route R.flip R.start ⟨u.val-13,by omega⟩)
@[simp] theorem SectorRoute.go_core (R : SectorRoute D Q W L) (i : Site13) : R.go (gcore i)=R.relabel i := by simp [go,gcore,i.isLt]
@[simp] theorem SectorRoute.go_owner (R : SectorRoute D Q W L) (i : Hand) : R.go (gowner i)=D.owner (ownerEquiv W R.route R.flip R.start i) := by
  simp [go,gowner]
def SectorRoute.pt (R : SectorRoute D Q W L) (u : GSite) := Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip) (d (R.go u))
theorem SectorRoute.pt_shell (R : SectorRoute D Q W L) (j : Shell) :
    R.pt (gcore (shell13 j))=R.frame.z (shell j) := by simp [pt,R.shell_label,R.frame.shellAt,W.inner]
theorem SectorRoute.pt_owner (R : SectorRoute D Q W L) (i : Hand) :
    R.pt (gowner i)=R.frame.z (owner i) := by rw [pt,R.go_owner,R.frame.ownerAt,W.outer];rfl
theorem SectorRoute.injective (R : SectorRoute D Q W L) (auto : Autonomous d mark r D.labels Q) : Function.Injective R.go := by
  have q (u : Site13) : R.relabel u∈Q := by
    have mem : R.relabel u ∈ Finset.univ.image L.label :=
      Finset.mem_image_of_mem L.label (Finset.mem_univ (chartSite R.mesh.start R.mesh.backward u))
    exact (congrArg (fun (S : Finset (Fin n)) => R.relabel u ∈ S) L.sites).mp mem
  have o (t : Hand) : D.owner (ownerEquiv W R.route R.flip R.start t)∈positiveOwners d :=
    D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ _)
  intro i j eq
  unfold go at eq
  split at eq <;> split at eq
  · exact Fin.ext (congrArg (fun z : Site13 => z.val) (R.relabel.injective eq))
  · rename_i x y; exact (Finset.disjoint_left.mp auto.nonowners (q _) (eq.symm ▸ o _)).elim
  · rename_i x y; exact (Finset.disjoint_left.mp auto.nonowners (q _) (eq ▸ o _)).elim
  · have h:=(ownerEquiv W R.route R.flip R.start).injective (D.listed.1 eq)
    apply Fin.ext;have:=congrArg Fin.val h;dsimp at this;omega

theorem SectorRoute.full_set (R : SectorRoute D Q W L) (A : Full D Q v o)
    (auto : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (e : Family) (whole : wholeWord W.g R.route R.flip R.start=word e) :
    ((allFaces (word e) R.model).map (fun t=>(nodes t).image R.go)).toFinset = D.labels.1 := by
  let w:=word e
  let ts:=allFaces w R.model
  have g (u : Site) : R.go (gsite u)=rawLab W (fromSite (pose R.route R.flip R.start)
      (shift W.g (pose R.route R.flip R.start 0) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip)) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip) u) := by
    by_cases h:u.val<10
    · simp [gsite,fromSite,h,R.shell_label]
    · simp [gsite,fromSite,h];rfl
  have nodes_map {m n} (a : Fin m→Fin n) (t : Triangle m) : nodes (mapTri a t)=(nodes t).image a := by simp [nodes,mapTri]
  have seen:=R.chart.2
  obtain ⟨_,_,_,_,_,_,_,_,member⟩:=seen
  rw [whole] at member
  have truth (t : GFace) (mem : t∈ts) : (nodes t).image R.go∈D.labels.1 := by
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
      rw [nodes_map,Finset.image_image]
      simp only [Function.comp_def,R.go_core,←Finset.map_eq_image]
      exact R.trueFace hu
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
      have hit:=ann_true A W (member u hu)
      rw [nodes_map,Finset.image_image]
      simp only [Finset.image_image] at hit
      have imageEq : (nodes u).image (R.go ∘ gsite) =
          (nodes u).image (rawLab W ∘ fromSite (pose R.route R.flip R.start)
            (shift W.g (pose R.route R.flip R.start 0) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip))
            (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip)) :=
        Finset.image_congr (fun y _ => g y)
      rwa [imageEq]
  let T := (ts.map (fun t=>(nodes t).image R.go)).toFinset
  have sub : T⊆D.labels.1 := by
    intro t m;obtain ⟨u,hu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp m);exact truth _ hu
  have seenCore : (R.model.faces.map nodes).Nodup := R.valid.1.2.2.2.2.2.2
  have distinct : (ts.map nodes).Nodup := by
    simp only [ts,allFaces,List.map_append,List.nodup_append]
    refine ⟨?_,(annular_books e).2.1,?_⟩
    · have coreInj : Function.Injective gcore := fun _ _ h =>
        Fin.ext (congrArg (fun z : GSite => z.val) h)
      simpa only [List.map_map,Function.comp_def,nodes_map] using seenCore.map (Finset.image_injective coreInj)
    · intro F hf G hg eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      obtain ⟨j,hit⟩ := (annular_books e).2.2.1 _ ha
      rw [←eq,nodes_map] at hit
      obtain ⟨j',_,eq'⟩:=Finset.mem_image.mp hit
      have :=congrArg Fin.val eq';dsimp [gcore,gowner] at this;omega
  have mapped : (ts.map (fun t=>(nodes t).image R.go)).Nodup := by
    simpa only [List.map_map,Function.comp_def] using distinct.map (Finset.image_injective (R.injective auto))
  have lengthCore : R.model.faces.length=14 := R.valid.1.2.2.2.1
  have forty : ts.length=40 := by simp only [ts,allFaces,List.length_append,List.length_map,lengthCore,w,(annular_books e).1]
  apply Finset.eq_of_subset_of_card_le sub
  rw [List.toFinset_card_of_nodup mapped,List.length_map,forty]
  have fc:=D.incidences.face_count
  have nn:=M.count_le
  omega
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
