module

public import DiskCovering.N23.Lower.Residual.B14CentralCatalogueData
public import DiskCovering.N23.Lower.Candidate.CentralCatalogue
meta import DiskCovering.N23.Lower.Residual.B14CentralCatalogueData
meta import DiskCovering.N23.Lower.Candidate.CentralCatalogue
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-! A bounded inverse of deep-edge contraction. The only new choices are
seven Boolean labels on the seven already known contracted faces. Pure
shallow faces stay unlabelled, each deep side has at least two faces, and
there are exactly two shared shallow neighbors. The 120×128 gate restores
exactly the 770 members of the thirty supplied D7×S2 orbits.
-/
namespace DiskCovering.N23.Lower.Residual.B14CentralCatalogue
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators

def label (shift : Fin 7) (rev swap : Bool) (v : Fin 9) : Fin 9 :=
  if h : v.val<7 then
    ⟨(if rev then shift.val+7-v.val else shift.val+v.val)%7,by
      have hh:=Nat.mod_lt (if rev then shift.val+7-v.val else shift.val+v.val) (by decide : 0<7)
      omega⟩
  else if swap then if v=7 then 8 else 7 else v

def relabel (shift : Fin 7) (rev swap : Bool) (q : Diagram) : Diagram :=
  q.image (fun t=>t.image (label shift rev swap))

def supplied : Finset Diagram:=representatives.biUnion (fun q=>
  (Finset.univ : Finset (Fin 7)).biUnion (fun s=>
    (Finset.univ : Finset Bool).biUnion (fun rev=>
      (Finset.univ : Finset Bool).image (fun swap=>relabel s rev swap q))))

def contract (q : Diagram) : Candidate.CentralCatalogue.Disk:=
  (q.filter (fun t=>¬((7 : Fin 9)∈t ∧ 8∈t))).image
    (fun t=>t.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse)

def contractions : Finset Candidate.CentralCatalogue.Disk:=supplied.image contract

theorem supplied_count : supplied.card=770 := by native_decide
theorem contractions_count : contractions.card=120 := by native_decide

/-- The independently checked root-face cuts of the supplied contractions
give the same complete one-root catalogue already used by B15. -/
theorem contractions_eq_catalogue : contractions=Candidate.CentralCatalogue.catalogue := by native_decide

def triangleRows : List (Finset (Fin 8)):=
  (List.finRange 8).flatMap fun a=>(List.finRange 8).flatMap fun b=>
    (List.finRange 8).flatMap fun c=>if a<b ∧ b<c then [{a,b,c}] else []

def faceList (q : Candidate.CentralCatalogue.Disk) : List (Finset (Fin 8)):=
  triangleRows.filter (fun t=>decide (t∈q))

private def faceListCheck (disks : Finset Candidate.CentralCatalogue.Disk) : Bool :=
  disks.checkAll fun q =>
    decide ((faceList q).length = 7 ∧ (faceList q).Nodup ∧ (faceList q).toFinset = q)

theorem faceList_checked (q : Candidate.CentralCatalogue.Disk) (hq : q ∈ contractions) :
    (faceList q).length=7 ∧ (faceList q).Nodup ∧ (faceList q).toFinset=q := by
  have checked : faceListCheck contractions = true := by native_decide
  unfold faceListCheck at checked
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp checked q hq)

theorem faceList_spec (q : Candidate.CentralCatalogue.Disk)
    (hq : q∈Candidate.CentralCatalogue.catalogue) :
    (faceList q).length=7 ∧ (faceList q).Nodup ∧ (faceList q).toFinset=q := by
  rw [←contractions_eq_catalogue] at hq
  exact faceList_checked q hq

private def faceListLookupCheck (disks : Finset Candidate.CentralCatalogue.Disk) : Bool :=
  disks.checkAll fun q =>
    q.checkAll fun t => decide ((faceList q).getD ((faceList q).idxOf t % 7) ∅ = t)

private theorem faceList_lookup_checked (q : Candidate.CentralCatalogue.Disk)
    (hq : q ∈ contractions) (t : Finset (Fin 8)) (ht : t ∈ q) :
    (faceList q).getD ((faceList q).idxOf t%7) ∅=t := by
  have checked : faceListLookupCheck contractions = true := by native_decide
  unfold faceListLookupCheck at checked
  have h := (Finset.checkAll_eq_true _ _).mp checked q hq
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp h t ht)

theorem faceList_lookup (q : Candidate.CentralCatalogue.Disk)
    (hq : q∈Candidate.CentralCatalogue.catalogue) (t : Finset (Fin 8)) (ht : t∈q) :
    (faceList q).getD ((faceList q).idxOf t%7) ∅=t := by
  rw [←contractions_eq_catalogue] at hq
  exact faceList_lookup_checked q hq t ht

abbrev Flags:=Fin 7→Bool

def colour (q : Candidate.CentralCatalogue.Disk) (a : Flags) (t : Finset (Fin 8)) : Bool:=
  a ⟨(faceList q).idxOf t%7,Nat.mod_lt _ (by decide)⟩

def xFaces (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Finset (Finset (Fin 8)):=
  q.filter (fun t=>(7 : Fin 8)∈t ∧ colour q a t=true)
def yFaces (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Finset (Finset (Fin 8)):=
  q.filter (fun t=>(7 : Fin 8)∈t ∧ colour q a t=false)

def changed (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Finset (Fin 7):=
  Finset.univ.filter (fun i=>
    (∃ t∈xFaces q a, i.castSucc∈t) ∧ (∃ t∈yFaces q a,i.castSucc∈t))

def Valid (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Prop:=
  (∀ t∈q,(7 : Fin 8)∉t → colour q a t=false) ∧
    2≤(xFaces q a).card ∧ 2≤(yFaces q a).card ∧ (changed q a).card=2
instance (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Decidable (Valid q a) := by
  unfold Valid
  infer_instance

def lift (x : Bool) (v : Fin 8) : Fin 9:=
  if v=7 then if x then 7 else 8 else v.castSucc

def split (q : Candidate.CentralCatalogue.Disk) (a : Flags) : Diagram:=
  (q.image (fun t=>t.image (lift (colour q a t))))∪
    ((changed q a).image (fun i=>({7,8,DiskCovering.N23.Lower.Residual.DeepEdgeContraction.rim i} : Finset (Fin 9))))

def splitCheck : Bool :=
  let diagrams := supplied
  contractions.checkAll fun q => decide (∀ a : Flags, Valid q a → split q a ∈ diagrams)
theorem split_checked : splitCheck=true := by native_decide

theorem split_mem (q : Candidate.CentralCatalogue.Disk)
    (hq : q∈Candidate.CentralCatalogue.catalogue) (a : Flags) (ha : Valid q a) :
    split q a∈supplied := by
  rw [←contractions_eq_catalogue] at hq
  have checked := split_checked
  unfold splitCheck at checked
  have hd := (Finset.checkAll_eq_true _ _).mp checked q hq
  exact (of_decide_eq_true hd) a ha

theorem supplied_face_count (q : Diagram) (hq : q ∈ supplied) : q.card = 9 := by
  have checked : supplied.checkAll (fun d => decide (d.card = 9)) = true := by native_decide
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp checked q hq)

theorem split_card (q : Candidate.CentralCatalogue.Disk)
    (hq : q∈Candidate.CentralCatalogue.catalogue) (a : Flags) (ha : Valid q a) :
    (split q a).card=9 := supplied_face_count _ (split_mem q hq a ha)

theorem lift_contract_surviving : ∀ t : Finset (Fin 9),t.card=3 →
    ¬((7 : Fin 9)∈t ∧ 8∈t) →
    (t.image DiskCovering.N23.Lower.Residual.DeepEdgeContraction.collapse).image (lift (decide ((7 : Fin 9)∈t)))=t := by native_decide

theorem supplied_representative (q : Diagram) (hq : q∈supplied) :
    ∃ q₀∈representatives,∃ s : Fin 7,∃ rev swap : Bool,relabel s rev swap q₀=q := by
  obtain ⟨q₀,hq₀,hq⟩:=Finset.mem_biUnion.mp hq
  obtain ⟨s,_,hq⟩:=Finset.mem_biUnion.mp hq
  obtain ⟨rev,_,hq⟩:=Finset.mem_biUnion.mp hq
  obtain ⟨swap,_,he⟩:=Finset.mem_image.mp hq
  exact ⟨q₀,hq₀,s,rev,swap,he⟩

/-- The root-face colours are the entire finite reconstruction input;
this gate does not assume that a certificate row is topologically valid. -/
theorem reconstructed_representative (q : Candidate.CentralCatalogue.Disk)
    (hq : q∈Candidate.CentralCatalogue.catalogue) (a : Flags) (ha : Valid q a) :
    ∃ q₀∈representatives,∃ s : Fin 7,∃ rev swap : Bool,
      relabel s rev swap q₀=split q a :=
  supplied_representative _ (split_mem q hq a ha)

end DiskCovering.N23.Lower.Residual.B14CentralCatalogue
