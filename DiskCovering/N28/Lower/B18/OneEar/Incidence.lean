module

public import DiskCovering.N28.Lower.B18.OneEar.OriginalCut

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.OriginalCut.Chart
open Root (upperRadius)
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.Energy.Area.BandWords Classification.ActualCentral
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading Classification.OuterEar.ClippedAnnulus
open K9.Shell.NineShell.Actual (shellOrder)
open DiskCovering.N28.Lower.B18.PortShape (shellCode clippedOwner clippedStrip clippedFaces)
open Geometry.CentralPatch.CentralBarrier SingleDeep.Links DiskCovering.N28.Lower.B18.OrientedLink
open scoped Classical BigOperators
noncomputable section

private theorem sum_mono (w : List Nat) {a b : Nat} (h : a≤b) : (w.take a).sum≤(w.take b).sum :=by
  obtain ⟨t,eq⟩:=List.take_prefix_take_left (l:=w) h
  rw [←eq,List.sum_append]; omega

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} {T : Classification.OuterEar.Reading A Q E}
  {h9 : A.rim.size=9} {o : Move} (L : Chart T h9 o)
abbrev S := shellOrder A h9 o
abbrev g (_ : Chart T h9 o) (i : Fin 9) := A.advance ((shellOrder A h9 o).map i)
def base (i : Fin 9) := ((List.ofFn L.g).take i.val).sum
def labelOwner (i : Fin 18) := L.owners.map (Fin.ofNat 18 (L.cut.val+2+i.val))
def label (v : Nat) := if v<36 then C.owner (L.labelOwner (Fin.ofNat 18 (v-18)))
  else A.rim.vertex ((shellOrder A h9 o).map (Fin.ofNat 9 (v-36)))

private theorem restored (m : Nat) (hm : m≤9) :
    ((raw T (shellOrder A h9 o)).take m).sum=((List.ofFn L.g).take m).sum+
      (if L.marked.val<m then 1 else 0) :=by
  induction m with
  | zero=>simp
  | succ m ih=>
    let u : Fin 9 := ⟨m,by omega⟩
    have eq : (shellOrder A h9 o).map u=T.cut.1 ↔ m=L.marked.val :=
      ⟨fun h=>congrArg Fin.val ((shellOrder A h9 o).map.injective (h.trans L.slot_eq.symm)),
       fun h=> (congrArg (shellOrder A h9 o).map (Fin.ext h)).trans L.slot_eq⟩
    have ht : m<(raw T (shellOrder A h9 o)).length:=by simp [raw]; omega
    have hw : m<(List.ofFn L.g).length:=by simp; omega
    rw [List.take_succ_eq_append_getElem ht,List.take_succ_eq_append_getElem hw,List.sum_append,
      List.sum_append,List.sum_singleton,List.sum_singleton,ih (by omega)]
    have raw_at : (raw T (shellOrder A h9 o))[m] = T.advances ((shellOrder A h9 o).map u) :=
      List.getElem_ofFn ht
    have g_at : (List.ofFn L.g)[m] = L.g u := List.getElem_ofFn hw
    let pre := (List.take m (List.ofFn L.g)).sum
    let before := if L.marked.val < m then 1 else 0
    let after := if L.marked.val < m+1 then 1 else 0
    have arithmetic : pre+before+T.advances ((shellOrder A h9 o).map u) = pre+L.g u+after := by
      change pre+before+(L.g u + (if (shellOrder A h9 o).map u = T.cut.1 then 1 else 0)) =
        pre+L.g u+after
      unfold before after
      simp only [eq]
      split_ifs <;> omega
    exact (congrArg (fun x => pre+before+x) raw_at).trans
      (arithmetic.trans (congrArg (fun x => pre+x+after) g_at.symm))

private theorem terminal (i : Fin 9) :
    ((List.ofFn L.g).take (i.val+1)).sum=L.base i+L.g i :=by
  have hi : i.val < (List.ofFn L.g).length := by simp
  rw [List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton, List.getElem_ofFn]
  rfl

theorem position (i : Fin 9) (j : Fin (L.g i+1)) :
    run T (shellOrder A h9 o) i +localOffset T (shellOrder A h9 o) i j=
      L.base i+j.val+(if L.cut.val<L.base i+j.val then 1 else 0) :=by
  have shift:=L.offset_eq
  change L.cut.val=L.base L.marked+cutOffset T o.flip at shift
  have off : cutOffset T o.flip<L.g L.marked :=by
    unfold g
    rw [L.slot_eq]
    unfold cutOffset; split
    · exact T.cut.2.rev.isLt
    · exact T.cut.2.isLt
  have mv : (shellOrder A h9 o).map i=T.cut.1 ↔ i=L.marked :=by rw [←L.slot_eq]; exact (shellOrder A h9 o).map.injective.eq_iff
  rw [run,L.restored i.val i.isLt.le,Classification.OuterEar.ClippedAnnulus.offset_eq]
  simp only [mv]
  change L.base i+_+(j.val+_)=_
  have bj:=j.isLt
  rcases lt_trichotomy i.val L.marked.val with h|h|h
  · have bound:=sum_mono (List.ofFn L.g) (Nat.succ_le_of_lt h)
    rw [L.terminal] at bound; change _≤L.base L.marked at bound
    have ne : i≠L.marked:=fun e=>h.ne (congrArg Fin.val e)
    split_ifs <;> omega
  · have eq : i=L.marked:=Fin.ext h
    subst i; split_ifs <;> omega
  · have bound:=sum_mono (List.ofFn L.g) (Nat.succ_le_of_lt h)
    rw [L.terminal] at bound; change _≤L.base i at bound
    have ne : i≠L.marked:=fun e=>h.ne (congrArg Fin.val e.symm)
    split_ifs <;> omega

private theorem order (c : Fin 17) (s : Nat) (hi : s≤17) :
    Fin.ofNat 18 (c.val+2+(16-c.val+s)%17)=Fin.ofNat 18 (s+if c.val<s then 1 else 0) :=by
  apply Fin.ext; change _%18=_%18
  have hc:=c.isLt
  split_ifs <;> omega

theorem owner_id (s : Nat) (hs : s≤17) :
    L.label (clippedOwner L.cut s)=C.owner (L.owners.map (Fin.ofNat 18 (s+if L.cut.val<s then 1 else 0))) :=by
  have m: (16-L.cut.val+s)%17<17:=Nat.mod_lt _ (by decide)
  unfold label clippedOwner
  rw [ite_eq_left (show 18+(16-L.cut.val+s)%17<36 by omega), Nat.add_sub_cancel_left]
  unfold labelOwner
  change C.owner (L.owners.map (Fin.ofNat 18 (L.cut.val+2+((16-L.cut.val+s)%17)%18))) = _
  rw [Nat.mod_eq_of_lt (m.trans (by decide)), order L.cut s hs]
theorem shell_id (i : Fin 9) :
    L.label (shellCode i)=A.rim.vertex ((shellOrder A h9 o).map i) :=by
  simp [label,shellCode,show ¬36+i.val<36 by omega,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

def sites (f : List Nat) := ∃ F : VoronoiFace d,∀ j∈f,18≤j ∧ j<45 ∧ L.label j∈F.val

theorem original (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hd : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (ms : List (Fin 9))
    (hole : ∀ i∈ms, neighbor (mask A h9 o) (i+1)=false) {f : List Nat} (hf : f∈clippedFaces L.g L.cut ms) : L.sites f :=by
  have total : (List.ofFn L.g).sum=17 :=by
    have h:=A.advance_sum Q
    have sum: (List.ofFn L.g).sum=∑ i,A.advance i:=(Fin.sum_ofFn _).trans ((shellOrder A h9 o).map.sum_comp _)
    omega
  have shellBound (i : Fin 9) : 18≤shellCode i ∧ shellCode i<45 :=by unfold shellCode; have :=i.isLt; omega
  have ownerBound (s : Nat) : 18≤clippedOwner L.cut s ∧ clippedOwner L.cut s<45 :=by unfold clippedOwner; omega
  rcases List.mem_append.mp hf with exterior|inside
  · rcases List.mem_append.mp exterior with band|tip
    · obtain ⟨row,hr,mem⟩:=List.mem_flatten.mp band
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hr
      have end_le : L.base i+L.g i≤17 :=by
        have h:=sum_mono (List.ofFn L.g) (show i.val+1≤9 by have :=i.isLt; omega)
        rw [L.terminal,List.take_of_length_le (by simp),total] at h; exact h
      have idx (j : Fin (L.g i+1)) : L.label (clippedOwner L.cut (L.base i+j.val))=
          C.owner (L.owners.map (Fin.ofNat 18 (run T (shellOrder A h9 o) i+localOffset T (shellOrder A h9 o) i j))) :=by
        rw [L.position,L.owner_id]; have :=j.isLt; omega
      rcases List.mem_append.mp mem with hm|hrim
      · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hm
        obtain ⟨F,eq⟩:=L.faces.middle i j
        refine ⟨F,?_⟩
        intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl
        · refine ⟨(ownerBound _).1,(ownerBound _).2,?_⟩
          change L.label (clippedOwner L.cut (L.base i+j.castSucc.val)) ∈ F.val
          rw [idx j.castSucc,eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · refine ⟨(ownerBound _).1,(ownerBound _).2,?_⟩
          change L.label (clippedOwner L.cut (L.base i+j.succ.val)) ∈ F.val
          rw [idx j.succ,eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact ⟨(shellBound _).1,(shellBound _).2,by rw [L.shell_id,eq]; simp⟩
      · obtain rfl:=List.mem_singleton.mp hrim
        obtain ⟨F,eq⟩:=L.faces.rim i
        have last : localOffset T (shellOrder A h9 o) i (Fin.last (L.g i))=T.advances ((shellOrder A h9 o).map i) :=by
          have full_prefix (v : Fin A.rim.size) : T.ownerPrefix v (A.advance v) = T.advances v := by
            unfold Classification.OuterEar.Reading.ownerPrefix Classification.OuterEar.Reading.advances
            by_cases hit : v = T.cut.1
            · have le : T.cut.2.val < A.advance v := hit.symm ▸ T.cut.2.isLt
              rw [ite_eq_left hit, ite_eq_left ⟨hit,le⟩]
            · have no : ¬(v = T.cut.1 ∧ T.cut.2.val < A.advance v) := fun h => hit h.1
              rw [ite_eq_right no, ite_eq_right hit]
          unfold localOffset
          split
          · rw [Fin.rev_last]
            change _ - T.ownerPrefix _ 0 = _
            simp [Classification.OuterEar.Reading.ownerPrefix]
          · exact full_prefix _
        refine ⟨F,?_⟩; intro v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl
        · exact ⟨(shellBound _).1,(shellBound _).2,by rw [L.shell_id,eq]; simp⟩
        · refine ⟨(ownerBound _).1,(ownerBound _).2,?_⟩
          change L.label (clippedOwner L.cut (L.base i+(Fin.last (L.g i)).val)) ∈ F.val
          rw [idx (Fin.last (L.g i)),last,eq]
          simp
        · exact ⟨(shellBound _).1,(shellBound _).2,by rw [L.shell_id,eq,finRotate_apply]; simp⟩
    · obtain rfl:=List.mem_singleton.mp tip
      refine ⟨E.val,?_⟩; intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      have eq (c : Fin 17) : Fin.ofNat 18 (c.val+2+16)=Fin.ofNat 18 c.val ∧
          Fin.ofNat 18 (c.val+2+17)=Fin.ofNat 18 (c.val+1) :=by
        constructor <;> apply Fin.ext <;> change _%18=_%18 <;> omega
      rcases hv with rfl|rfl|rfl
      · refine ⟨by decide, by decide, ?_⟩
        change C.owner (L.owners.map (Fin.ofNat 18 (L.cut.val+2+16))) ∈ E.val.val
        rw [(eq L.cut).1, L.ear]
        exact Finset.mem_insert_self _ _
      · refine ⟨by decide, by decide, ?_⟩
        change C.owner (L.owners.map (Fin.ofNat 18 (L.cut.val+2+17))) ∈ E.val.val
        rw [(eq L.cut).2, L.ear]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine ⟨by decide, by decide, ?_⟩
        change C.owner (L.owners.map (Fin.ofNat 18 (L.cut.val+2))) ∈ E.val.val
        rw [L.ear]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp inside
    let F : VoronoiFace d:=⟨_,DiskCovering.N28.Lower.B18.OrientedLink.ear_face A h9 hd hu hn o i (hole i hi)⟩
    refine ⟨F,?_⟩; intro v hv
    change v∈[shellCode i,shellCode (i+1),shellCode (i+2)] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have site_eq (j : Fin 9) :
        A.rim.vertex ((shellOrder A h9 o).map j) = site A h9 (reading o j) := rfl
    rcases hv with rfl|rfl|rfl <;>
      exact ⟨(shellBound _).1,(shellBound _).2,by rw [L.shell_id, site_eq]; simp [F]⟩

def shifted : Reading 18 C.count o.flip where
  map:= (Equiv.addLeft (Fin.ofNat 18 (L.cut.val+2))).trans L.owners.map
  step i:=by
    let s:=Fin.ofNat 18 (L.cut.val+2)
    have h:=L.owners.step (s+i)
    have e : s+finRotate 18 i=finRotate 18 (s+i):=by simp [finRotate_apply,add_assoc]
    change if o.flip then finRotate _ (L.owners.map (s+finRotate 18 i))=L.owners.map (s+i)
      else L.owners.map (s+finRotate 18 i)=finRotate _ (L.owners.map (s+i))
    rw [e]; exact h

theorem shifted_eq (i : Fin 18) : L.shifted.map i=L.labelOwner i :=by
  apply congrArg L.owners.map
  apply Fin.ext
  change (Fin.ofNat 18 (L.cut.val + 2) + i).val = (Fin.ofNat 18 (L.cut.val + 2 + i.val)).val
  simp [Fin.val_add, Fin.ofNat, Nat.mod_add_mod]

end
end DiskCovering.N28.Lower.B18.OneEar.OriginalCut.Chart
