module

public import DiskCovering.N18.Lower.Classification.CapFanOrientation
public import DiskCovering.N18.Lower.Classification.CapFanGuardCount
meta import DiskCovering.N18.Lower.Classification.CapFanOrientation
meta import DiskCovering.N18.Lower.Classification.CapFanGuardCount

@[expose] public section

/-! Prefixes and literal attachment tables.  These identities are general
list algebra; the physical extraction supplies their actual cap letters. -/

namespace DiskCovering.N18.Lower.Classification.Census
open Geometry.Basic (length)

open scoped BigOperators

def capPrefix (fan : Fan) (j : Nat) : Nat := ((fan.map capWeight).take j).sum

@[simp] theorem capPrefix_zero (fan : Fan) : capPrefix fan 0=0 := by simp [capPrefix]
@[simp] theorem capPrefix_nil (j : Nat) : capPrefix [] j=0 := by simp [capPrefix]
@[simp] theorem capPrefix_cons_succ (c : Cap) (fan : Fan) (j : Nat) :
    capPrefix (c::fan) (j+1)=capWeight c+capPrefix fan j := by simp [capPrefix]

theorem capPrefix_last (fan : Fan) : capPrefix fan fan.length=fanWeight fan := by
  change ((fan.map capWeight).take fan.length).sum = (fan.map capWeight).sum
  rw [show fan.length = (fan.map capWeight).length by simp,List.take_length]

theorem capPrefix_step (fan : Fan) (j : Fin fan.length) :
    capPrefix fan (j.val+1)=capPrefix fan j.val+capWeight (fan.get j) := by
  induction fan with
  | nil => exact Fin.elim0 j
  | cons c fan ih =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [capPrefix]
      · simpa only [Fin.val_succ,capPrefix_cons_succ,List.get_cons_succ',Nat.add_assoc]
          using congrArg (fun n => capWeight c+n) (ih j)

theorem capPrefix_le_weight (fan : Fan) (j : Nat) : capPrefix fan j≤fanWeight fan := by
  have h := List.sum_take_add_sum_drop (fan.map capWeight) j
  change capPrefix fan j+_=fanWeight fan at h
  omega

theorem capPrefix_mono (fan : Fan) : Monotone (capPrefix fan) := by
  intro i j hij
  induction fan generalizing i j with
  | nil => simp
  | cons c fan ih =>
      cases i with
      | zero => simp
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              simp only [capPrefix_cons_succ]
              exact Nat.add_le_add_left (ih (by omega)) _

theorem orient_fan_prefix (r : Bool) (fan : Fan) (j : Nat) :
    capPrefix (fan.map (orientCap r)) j=capPrefix fan j := by
  simp [capPrefix,List.map_map,Function.comp_def]

theorem orient_fan_weight (r : Bool) (fan : Fan) :
    fanWeight (fan.map (orientCap r))=fanWeight fan := by
  simp [fanWeight,List.map_map,Function.comp_def]

theorem fanPrefix_zero (fans : Fans) : CapFanGuardCount.fanPrefix fans 0=0 := by
  simp [CapFanGuardCount.fanPrefix]

theorem fanPrefix_last (fans : Fans) :
    CapFanGuardCount.fanPrefix fans fans.length=totalWeight fans := by
  change ((fans.map fanWeight).take fans.length).sum = (fans.map fanWeight).sum
  rw [show fans.length = (fans.map fanWeight).length by simp,List.take_length]

theorem fanPrefix_step (fans : Fans) (i : Fin fans.length) :
    CapFanGuardCount.fanPrefix fans (i.val+1)=
      CapFanGuardCount.fanPrefix fans i.val+fanWeight (fans.get i) := by
  induction fans with
  | nil => exact Fin.elim0 i
  | cons fan fans ih =>
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [CapFanGuardCount.fanPrefix]
      · simpa only [Fin.val_succ,CapFanGuardCount.fanPrefix_cons_succ,
          List.get_cons_succ',Nat.add_assoc] using
          congrArg (fun n => fanWeight fan+n) (ih i)

theorem fan_weight_le_total {fan : Fan} {fans : Fans} (h : fan∈fans) :
    fanWeight fan≤totalWeight fans := by
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨fan,h,rfl⟩)

theorem attachFan_end (B inner p : Nat) (fan : Fan) :
    (attachFan B inner p fan).1=p+fanWeight fan := by
  induction fan generalizing p with
  | nil => simp [attachFan,fanWeight]
  | cons c tail ih =>
      simpa only [attachFan,fanWeight,List.map_cons,List.sum_cons,Nat.add_assoc] using
        ih (p+capWeight c)

theorem attachFan_rows (B inner p : Nat) (fan : Fan) :
    (attachFan B inner p fan).2=
      (List.ofFn (fun j : Fin fan.length =>
        capAttachment B (p+capPrefix fan j.val) inner (fan.get j))).flatten := by
  induction fan generalizing p with
  | nil => simp [attachFan]
  | cons c tail ih =>
      rw [attachFan,ih,List.ofFn_succ,List.flatten_cons]
      simp only [Fin.val_zero,capPrefix_zero,Nat.add_zero,List.get_cons_zero,
        Fin.val_succ,capPrefix_cons_succ,List.get_cons_succ',Nat.add_assoc]

def fanAttachment (B k i p : Nat) (fan : Fan) : Faces :=
  [[p%B,B+((i+k-1)%k),B+i]]++(attachFan B (B+i) p fan).2

theorem attachFans_rows (B k i p : Nat) (fans : Fans) :
    attachFans B k i p fans=
      (List.ofFn (fun j : Fin fans.length =>
        fanAttachment B k (i+j.val)
          (p+CapFanGuardCount.fanPrefix fans j.val) (fans.get j))).flatten := by
  induction fans generalizing i p with
  | nil => simp [attachFans]
  | cons fan rest ih =>
      rw [attachFans,attachFan_end,ih,List.ofFn_succ,List.flatten_cons]
      simp only [Fin.val_zero,fanPrefix_zero,Nat.add_zero,List.get_cons_zero,
        Fin.val_succ,CapFanGuardCount.fanPrefix_cons_succ,List.get_cons_succ',
        fanAttachment,Nat.add_assoc,List.append_assoc]
      congr 2
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext j
      simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem tableSets_append (fs gs : Faces) : tableSets (fs++gs)=tableSets fs∪tableSets gs := by
  simp [tableSets,Finset.image_union]

theorem tableSets_map (fs : Faces) (f : Nat→Nat) :
    tableSets (fs.map (List.map f))=(tableSets fs).image (Finset.image f) := by
  simp only [tableSets,list_toFinset_map,Finset.image_image]
  apply Finset.image_congr
  intro row _
  exact list_toFinset_map f row

theorem tableSets_flatten_ofFn {n : Nat} (fs : Fin n→Faces) :
    tableSets (List.ofFn fs).flatten=Finset.univ.biUnion (fun i => tableSets (fs i)) := by
  ext f
  simp only [tableSets,Finset.mem_image,List.mem_toFinset,List.mem_flatten,
    List.mem_ofFn,Finset.mem_biUnion,Finset.mem_univ,true_and]
  aesop

theorem tableSets_capAttachment (B p inner : Nat) (c : Cap) :
    tableSets (capAttachment B p inner c)=
      {{p%B,(p+capWeight c)%B,inner}} ∪
        (tableSets c.faces).image (fun f => f.image (fun j => (p+j)%B)) := by
  rw [capAttachment,tableSets_append]
  rw [tableSets_map]
  simp [tableSets]

theorem tableSets_attachFan (B inner p : Nat) (fan : Fan) :
    tableSets (attachFan B inner p fan).2=
      Finset.univ.biUnion (fun j : Fin fan.length =>
        tableSets (capAttachment B (p+capPrefix fan j.val) inner (fan.get j))) := by
  rw [attachFan_rows,tableSets_flatten_ofFn]

theorem tableSets_attachFans (B k i p : Nat) (fans : Fans) :
    tableSets (attachFans B k i p fans)=
      Finset.univ.biUnion (fun j : Fin fans.length =>
        tableSets (fanAttachment B k (i+j.val)
          (p+CapFanGuardCount.fanPrefix fans j.val) (fans.get j))) := by
  rw [attachFans_rows,tableSets_flatten_ofFn]

def smallCapDataCheck : Bool :=
  ([0,1,2] : List Nat).all fun e => (capGenerate e).all fun c =>
    decide (c.faces.length=c.removed) &&
    decide (∀ f∈c.faces, f.length=3 ∧ f.Nodup)

theorem smallCapDataCheck_ok : smallCapDataCheck=true := by native_decide

theorem small_cap_data {e : Nat} (he : e≤2) {c : Cap} (hc : CapDissection e c) :
    c.faces.length=c.removed ∧ ∀ f∈c.faces, f.length=3 ∧ f.Nodup := by
  have hem : e∈([0,1,2] : List Nat) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp smallCapDataCheck_ok e hem) c
    (cap_complete hc)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using h

def smallCoreDataCheck : Bool :=
  branches.all fun b => (diskGenerate b.k b.deep).all fun fs =>
    decide (fs.length=2*(b.k+b.deep)-b.k-2) &&
    decide (∀ f∈fs, f.length=3 ∧ f.Nodup)

theorem smallCoreDataCheck_ok : smallCoreDataCheck=true := by native_decide

theorem small_core_data {b : Branch} (hb : b∈branches) {fs : Faces}
    (h : DiskDissection b.k b.deep fs) :
    fs.length=2*(b.k+b.deep)-b.k-2 ∧ ∀ f∈fs, f.length=3 ∧ f.Nodup := by
  have hk : 0<b.k := by
    simp only [branches,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have hs := List.all_eq_true.mp (List.all_eq_true.mp smallCoreDataCheck_ok b hb)
    fs (disk_complete hk h)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hs

theorem capAttachment_length {B p inner e : Nat} (he : e≤2) {c : Cap}
    (hc : CapDissection e c) : (capAttachment B p inner c).length=capWeight c := by
  simp only [capAttachment,List.length_append,List.length_cons,List.length_nil,
    List.length_map,(small_cap_data he hc).1,capWeight]
  omega

theorem attachFan_length {B inner p e : Nat} (he : e≤2) (fan : Fan)
    (hcaps : ∀ c∈fan, CapDissection e c) :
    (attachFan B inner p fan).2.length=fanWeight fan := by
  induction fan generalizing p with
  | nil => simp [attachFan,fanWeight]
  | cons c tail ih =>
      rw [attachFan,List.length_append,capAttachment_length he (hcaps c (by simp)),
        ih (fun d hd => hcaps d (by simp [hd]))]
      simp only [fanWeight,List.map_cons,List.sum_cons]

theorem attachFans_length {B k i p e : Nat} (he : e≤2) (fans : Fans)
    (hcaps : ∀ fan∈fans, ∀ c∈fan, CapDissection e c) :
    (attachFans B k i p fans).length=fans.length+totalWeight fans := by
  induction fans generalizing i p with
  | nil => simp [attachFans,totalWeight]
  | cons fan rest ih =>
      rw [attachFans,List.length_append,List.length_append,
        attachFan_length he fan (hcaps fan (by simp)),
        ih (fun f hf => hcaps f (by simp [hf]))]
      simp only [List.length_cons,List.length_nil,totalWeight,List.map_cons,List.sum_cons]
      omega

theorem capAttachment_rows_three {B p inner e : Nat} (he : e≤2) {c : Cap}
    (hc : CapDissection e c) {f : Face} (hf : f∈capAttachment B p inner c) : f.length=3 := by
  simp only [capAttachment,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | hf
  · rfl
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    simpa only [List.length_map] using ((small_cap_data he hc).2 g hg).1

theorem attachFan_rows_three {B inner p e : Nat} (he : e≤2) (fan : Fan)
    (hcaps : ∀ c∈fan, CapDissection e c) {f : Face}
    (hf : f∈(attachFan B inner p fan).2) : f.length=3 := by
  induction fan generalizing p with
  | nil => simp [attachFan] at hf
  | cons c tail ih =>
      simp only [attachFan,List.mem_append] at hf
      rcases hf with hf | hf
      · exact capAttachment_rows_three he (hcaps c (by simp)) hf
      · exact ih (fun d hd => hcaps d (by simp [hd])) hf

theorem attachFans_rows_three {B k i p e : Nat} (he : e≤2) (fans : Fans)
    (hcaps : ∀ fan∈fans, ∀ c∈fan, CapDissection e c) {f : Face}
    (hf : f∈attachFans B k i p fans) : f.length=3 := by
  induction fans generalizing i p with
  | nil => simp [attachFans] at hf
  | cons fan rest ih =>
      simp only [attachFans,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with (rfl | hf) | hf
      · rfl
      · exact attachFan_rows_three he fan (hcaps fan (by simp)) hf
      · exact ih (fun f hf => hcaps f (by simp [hf])) hf

theorem list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] (xs : List α)
    (hcard : xs.toFinset.card=xs.length) : xs.Nodup := by
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (xs : Multiset α))).mp hcard

end DiskCovering.N18.Lower.Classification.Census
