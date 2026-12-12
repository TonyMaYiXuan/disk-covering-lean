module

public import DiskCovering.N18.Lower.Classification.ActualFanOwnerCycleProduction
public import DiskCovering.N18.Lower.Classification.CapFanOuterCycle
public import DiskCovering.N18.Lower.Classification.CapFanOwnerOrder
public import DiskCovering.N18.Lower.Classification.CapFanRowAlgebra
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
Substitution of the actual short rooted caps into the actual mixed fan
word.  A placement contains only the already extracted actual owner
cycle.  Its direction, all cap letters, and their weighted positions are
derived from that cycle and its literal root faces.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators Classical
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N18.Lower.Classification.Census Census.CapFanGuardCount

noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

private theorem placement_sym2_of_pair {α : Type*} [DecidableEq α]
    {a b c d : α} (hab : a≠b) (h : ({a,b} : Finset α)={c,d}) : s(a,b)=s(c,d) := by
  have ha : a=c ∨ a=d := by
    have hm : a∈({c,d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hb : b=c ∨ b=d := by
    have hm : b∈({c,d} : Finset α) := by rw [← h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hab rfl)

namespace ActualBBIOwnerCycle

variable {L : RawInnerLabeling P} (C : ActualBBIOwnerCycle P L)

def rooted : DiskCovering.N18.Lower.Classification.Census.RootedCapCycle P.boundary.count where
  length := C.count
  positive := C.count_pos
  owner := C.owner
  cap := fun j => (actualDecoratedRootCap P L (C.index j)).positioned P
  cap_mem := fun j => (actualDecoratedRootCap P L (C.index j)).positioned_mem P
  root_eq := by
    intro j
    rw [(actualDecoratedRootCap P L (C.index j)).root_index_pair P]
    have h := C.root_pair j
    change s(P.boundary.owner ((C.index j).owner0 P),
      P.boundary.owner ((C.index j).owner1 P))=_ at h
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [P.boundary.owner_injective ha,P.boundary.owner_injective hb]
    · rw [P.boundary.owner_injective ha,P.boundary.owner_injective hb]
      exact Finset.pair_comm _ _
  roots_injective := by
    intro i j h
    apply C.index.injective
    apply BBI_root_injective P L
    have hi := congrArg (fun s : Finset Nat => s.image (outerNat P)) h
    rw [(actualDecoratedRootCap P L (C.index i)).root_literal P,
      (actualDecoratedRootCap P L (C.index j)).root_literal P] at hi
    exact placement_sym2_of_pair
      (P.boundary.owner_injective.ne ((C.index i).owner_pair P).1) hi
  separate := by
    intro i j hij
    exact decorated_caps_separate P L (C.index.injective.ne hij)
      (actualDecoratedRootCap P L (C.index i)) (actualDecoratedRootCap P L (C.index j))

theorem prefix_le_count (n : Nat) (hn : n≤L.branch.k) : C.prefix n≤C.count := by
  have hmono : ∀ t, n≤t → t≤L.branch.k → C.prefix n≤C.prefix t := by
    intro t hnt
    induction hnt with
    | refl => intro _; exact le_refl _
    | @step t hnt ih =>
        intro ht
        have hit : t<L.branch.k := by omega
        have hs := C.prefix_succ ⟨t,hit⟩
        change C.prefix (t+1) = C.prefix t +
          ((actualMixedFan P L ⟨t,hit⟩).bbi P).length at hs
        have hstep : C.prefix t≤C.prefix (t+1) := by
          rw [hs]
          omega
        exact (ih (by omega)).trans hstep
  have h := hmono L.branch.k hn (le_refl _)
  rwa [C.prefix_last] at h

theorem local_position_le_count (i : Fin L.branch.k)
    (j : Nat) (hj : j≤((actualMixedFan P L i).bbi P).length) :
    C.prefix i.val+j≤C.count := by
  have h := C.prefix_le_count P (i.val+1) (by omega)
  rw [C.prefix_succ i] at h
  omega

end ActualBBIOwnerCycle

structure ActualCapPlacement (L : RawInnerLabeling P) where
  cycle : ActualBBIOwnerCycle P L

def actualCapPlacement (L : RawInnerLabeling P) : ActualCapPlacement P L :=
  ⟨actualBBIOwnerCycle P L⟩

namespace ActualCapPlacement

variable {L : RawInnerLabeling P} (A : ActualCapPlacement P L)

def rooted : DiskCovering.N18.Lower.Classification.Census.RootedCapCycle P.boundary.count := A.cycle.rooted P

def start : Fin P.boundary.count := (A.rooted P).ownerAt 0

def reversed : Bool := (A.rooted P).reversed

def decoration (_A : ActualCapPlacement P L) (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    DecoratedRootCap P
      ⟨(actualMixedFan P L i).bbiFace P j,(actualMixedFan P L i).bbiFace_BBI P j⟩ :=
  actualDecoratedRootCap P L _

def fan (i : Fin L.branch.k) : DiskCovering.N18.Lower.Classification.Census.Fan :=
  (actualBBIRun P L i).map
    (fun f => DiskCovering.N18.Lower.Classification.Census.orientCap (A.reversed P) (actualDecoratedRootCap P L f).cap)

def fans : DiskCovering.N18.Lower.Classification.Census.Fans := List.ofFn (A.fan P)

theorem fan_ofFn (i : Fin L.branch.k) :
    A.fan P i=List.ofFn (fun j : Fin ((actualMixedFan P L i).bbi P).length =>
      DiskCovering.N18.Lower.Classification.Census.orientCap (A.reversed P) (A.decoration P i j).cap) := by
  simp only [fan,actualBBIRun,List.map_ofFn,Function.comp_def,decoration]

theorem fan_length (i : Fin L.branch.k) :
    (A.fan P i).length=((actualMixedFan P L i).bbi P).length := by
  simp only [fan,List.length_map,actualBBIRun_length]

theorem fan_get (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (A.fan P i).get ⟨j.val,by rw [A.fan_length P]; exact j.isLt⟩=
      DiskCovering.N18.Lower.Classification.Census.orientCap (A.reversed P) (A.decoration P i j).cap := by
  simp only [List.get_eq_getElem]
  rw [List.getElem_of_eq (A.fan_ofFn P i)]
  simp

theorem fans_length : (A.fans P).length=L.branch.k := by simp [fans]

theorem fans_get (i : Fin L.branch.k) :
    (A.fans P).get ⟨i.val,by rw [A.fans_length P]; exact i.isLt⟩=A.fan P i := by
  simp [fans]

theorem fans_getD (i : Fin L.branch.k) : (A.fans P).getD i.val []=A.fan P i := by
  have hi : i.val<(A.fans P).length := by rw [A.fans_length P]; exact i.isLt
  exact (List.getD_eq_get (A.fans P) [] ⟨i.val,hi⟩).trans (A.fans_get P i)

theorem fan_mem (i : Fin L.branch.k) : A.fan P i∈A.fans P := by
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem fan_caps (i : Fin L.branch.k) :
    ∀ c∈A.fan P i, DiskCovering.N18.Lower.Classification.Census.CapDissection (P.boundary.count-11) c := by
  intro c hc
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hc
  apply DiskCovering.N18.Lower.Classification.Census.orient_cap_dissection
  · have hb := L.boundary_branches P
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    omega
  · exact (actualDecoratedRootCap P L f).admissible

theorem cap_admissible (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    DiskCovering.N18.Lower.Classification.Census.CapDissection (P.boundary.count-11)
      ((A.fan P i).get ⟨j.val,by rw [A.fan_length P]; exact j.isLt⟩) :=
  A.fan_caps P i _ (List.get_mem _ _)

theorem global_stepIndex (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (A.rooted P).stepIndex (A.cycle.prefix i.val+j.val)=A.cycle.globalIndex i j := by
  apply Fin.ext
  have hlt : A.cycle.prefix i.val+j.val<A.cycle.count := by
    have h := (A.cycle.globalIndex i j).isLt
    rwa [A.cycle.globalIndex_val] at h
  change (A.cycle.prefix i.val+j.val)%A.cycle.count=(A.cycle.globalIndex i j).val
  rw [Nat.mod_eq_of_lt hlt,A.cycle.globalIndex_val]

theorem weight_global (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (A.rooted P).weight (A.cycle.globalIndex i j)=
      DiskCovering.N18.Lower.Classification.Census.capWeight ((A.fan P i).get ⟨j.val,by rw [A.fan_length P]; exact j.isLt⟩) := by
  rw [A.fan_get P,DiskCovering.N18.Lower.Classification.Census.orientCap_weight]
  change DiskCovering.N18.Lower.Classification.Census.capWeight (actualDecoratedRootCap P L
    (A.cycle.index (A.cycle.globalIndex i j))).cap=_
  rw [A.cycle.index_global]
  rfl

/-- The cumulative cap weight inside a single actual BBI run. -/
theorem prefixWeight_row (i : Fin L.branch.k) (j : Nat)
    (hj : j≤((actualMixedFan P L i).bbi P).length) :
    (A.rooted P).prefixWeight (A.cycle.prefix i.val+j)=
      (A.rooted P).prefixWeight (A.cycle.prefix i.val)+DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      simp only [Nat.add_zero,DiskCovering.N18.Lower.Classification.Census.capPrefix_zero]
  | succ j ih =>
      intro hj
      have hjlt : j<((actualMixedFan P L i).bbi P).length := by omega
      let jj : Fin ((actualMixedFan P L i).bbi P).length := ⟨j,hjlt⟩
      have ht : A.cycle.prefix i.val+j<(A.rooted P).length := by
        have h := (A.cycle.globalIndex i jj).isLt
        rw [A.cycle.globalIndex_val] at h
        exact h
      have hw : (A.rooted P).weight ((A.rooted P).stepIndex (A.cycle.prefix i.val+j))=
          DiskCovering.N18.Lower.Classification.Census.capWeight ((A.fan P i).get ⟨j,by rw [A.fan_length P]; exact hjlt⟩) := by
        rw [A.global_stepIndex P i jj]
        exact A.weight_global P i jj
      have hs := (A.rooted P).prefixWeight_succ (A.cycle.prefix i.val+j) ht
      rw [hw] at hs
      have hc := DiskCovering.N18.Lower.Classification.Census.capPrefix_step (A.fan P i)
        ⟨j,by rw [A.fan_length P]; exact hjlt⟩
      change DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) (j+1)=
        DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j+_ at hc
      rw [show A.cycle.prefix i.val+(j+1)=(A.cycle.prefix i.val+j)+1 by omega,
        hs,ih (by omega),hc]
      omega

/-- Regrouping uses the actual row lengths and index map, including all
empty rows and the last seam of the closed owner cycle. -/
theorem prefixWeight_prefix (n : Nat) (hn : n≤L.branch.k) :
    (A.rooted P).prefixWeight (A.cycle.prefix n)=
      Census.CapFanGuardCount.fanPrefix (A.fans P) n := by
  revert hn
  induction n with
  | zero =>
      intro _
      rw [A.cycle.prefix_zero]
      simp only [Census.RootedCapCycle.prefixWeight_zero,DiskCovering.N18.Lower.Classification.Census.fanPrefix_zero]
  | succ n ih =>
      intro hn
      let i : Fin L.branch.k := ⟨n,by omega⟩
      have hs := A.cycle.prefix_succ i
      change A.cycle.prefix (n+1)=A.cycle.prefix n+
        ((actualMixedFan P L i).bbi P).length at hs
      have hrow := A.prefixWeight_row P i ((actualMixedFan P L i).bbi P).length (le_refl _)
      have hend : DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) ((actualMixedFan P L i).bbi P).length=
          DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i) := by
        simpa only [A.fan_length P] using DiskCovering.N18.Lower.Classification.Census.capPrefix_last (A.fan P i)
      rw [hend] at hrow
      have hfan := DiskCovering.N18.Lower.Classification.Census.fanPrefix_step (A.fans P)
        ⟨n,by rw [A.fans_length P]; omega⟩
      rw [A.fans_get P i] at hfan
      change Census.CapFanGuardCount.fanPrefix (A.fans P) (n+1)=
        Census.CapFanGuardCount.fanPrefix (A.fans P) n+DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i) at hfan
      calc
        (A.rooted P).prefixWeight (A.cycle.prefix (n+1))=
            (A.rooted P).prefixWeight
              (A.cycle.prefix n+((actualMixedFan P L i).bbi P).length) := by rw [hs]
        _=(A.rooted P).prefixWeight (A.cycle.prefix n)+DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i) := hrow
        _=Census.CapFanGuardCount.fanPrefix (A.fans P) n+DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i) := by
          rw [ih (by omega)]
        _=Census.CapFanGuardCount.fanPrefix (A.fans P) (n+1) := hfan.symm

theorem prefixWeight_local (i : Fin L.branch.k) (j : Nat)
    (hj : j≤((actualMixedFan P L i).bbi P).length) :
    (A.rooted P).prefixWeight (A.cycle.prefix i.val+j)=
      Census.CapFanGuardCount.fanPrefix (A.fans P) i.val+DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j := by
  rw [A.prefixWeight_row P i j hj,A.prefixWeight_prefix P i.val (Nat.le_of_lt i.isLt)]

theorem total : DiskCovering.N18.Lower.Classification.Census.totalWeight (A.fans P)=P.boundary.count := by
  have h := (A.rooted P).prefixWeight_total (L.boundary_branches P)
  change (A.rooted P).prefixWeight A.cycle.count=P.boundary.count at h
  rw [← A.cycle.prefix_last,A.prefixWeight_prefix P L.branch.k (le_refl _)] at h
  have hlast := DiskCovering.N18.Lower.Classification.Census.fanPrefix_last (A.fans P)
  rw [A.fans_length P] at hlast
  exact hlast.symm.trans h

theorem fan_weight_le_total (i : Fin L.branch.k) :
    DiskCovering.N18.Lower.Classification.Census.fanWeight (A.fan P i)≤P.boundary.count := by
  have h := DiskCovering.N18.Lower.Classification.Census.fan_weight_le_total (A.fan_mem P i)
  rwa [A.total P] at h

/-- Every local owner, including the endpoint of an empty or terminal
fan, occupies the cumulative weighted position in one original owner
rotation or reflection. -/
theorem owner_position (i : Fin L.branch.k)
    (j : Fin (((actualMixedFan P L i).bbi P).length+1)) :
    (actualMixedFan P L i).ownerPath P j=
      P.ownerIndex (ownerPosition P (A.start P) (A.reversed P)
        (Census.CapFanGuardCount.fanPrefix (A.fans P) i.val+
          DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j.val)) := by
  have hj : j.val≤((actualMixedFan P L i).bbi P).length := by have := j.isLt; omega
  have ht : A.cycle.prefix i.val+j.val≤(A.rooted P).length :=
    A.cycle.local_position_le_count P i j.val hj
  have howner : (A.rooted P).ownerAt (A.cycle.prefix i.val+j.val)=
      P.ownerIndex (ownerPosition P (A.start P) (A.reversed P)
        ((A.rooted P).prefixWeight (A.cycle.prefix i.val+j.val))) := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [P.ownerIndex_val_int]
    simpa only [start,reversed,ownerPosition,add_ite,sub_eq_add_neg] using
      (A.rooted P).owner_prefix_int (L.boundary_branches P)
        (A.cycle.prefix i.val+j.val) ht
  rw [A.prefixWeight_local P i j.val hj] at howner
  exact (A.cycle.owner_local P i j).symm.trans howner

theorem owner_target (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (A.rooted P).owner (finRotate (A.rooted P).length (A.cycle.globalIndex i j))=
      (actualMixedFan P L i).ownerPath P j.succ := by
  have he : finRotate A.cycle.count (A.cycle.globalIndex i j)=
      ⟨(A.cycle.prefix i.val+j.succ.val)%A.cycle.count,
        Nat.mod_lt _ A.cycle.count_pos⟩ := by
    apply Fin.ext
    rw [finRotate_val,A.cycle.globalIndex_val]
    simp only [Fin.val_succ,Nat.add_assoc]
  change A.cycle.owner (finRotate A.cycle.count (A.cycle.globalIndex i j))=_
  rw [he]
  exact A.cycle.owner_local P i j.succ

/-- The physical first owner of the original cap.  A reflected cap starts
at the endpoint of its word step, exactly as required when reflecting
its complete literal triangle table. -/
theorem cap_first (i : Fin L.branch.k)
    (j : Fin ((actualMixedFan P L i).bbi P).length) :
    (A.decoration P i j).first=
      P.ownerIndex (ownerPosition P (A.start P) (A.reversed P)
        (if A.reversed P then
          (Census.CapFanGuardCount.fanPrefix (A.fans P) i.val+
            DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j.val)+DiskCovering.N18.Lower.Classification.Census.capWeight (A.decoration P i j).cap
        else Census.CapFanGuardCount.fanPrefix (A.fans P) i.val+
          DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j.val)) := by
  have hc := (A.rooted P).cap_start (L.boundary_branches P) (A.cycle.globalIndex i j)
  have hfirst : ((A.rooted P).cap (A.cycle.globalIndex i j)).first=
      (A.decoration P i j).first.val := by
    change (actualDecoratedRootCap P L (A.cycle.index (A.cycle.globalIndex i j))).first.val=_
    rw [A.cycle.index_global]
    rfl
  have hsource : (A.rooted P).owner (A.cycle.globalIndex i j)=
      (actualMixedFan P L i).ownerPath P j.castSucc := A.cycle.owner_global i j
  rw [hfirst,hsource,A.owner_target P] at hc
  change (if A.reversed P then (A.decoration P i j).first.val=
    ((actualMixedFan P L i).ownerPath P j.succ).val else
      (A.decoration P i j).first.val=
        ((actualMixedFan P L i).ownerPath P j.castSucc).val) at hc
  cases hr : A.reversed P with
  | false =>
      have hf : (A.decoration P i j).first=
          (actualMixedFan P L i).ownerPath P j.castSucc := by
        apply Fin.ext
        simpa only [hr,Bool.false_eq_true,ite_false] using hc
      rw [hf,A.owner_position P i j.castSucc]
      simp only [hr,Bool.false_eq_true,ite_false,Fin.val_castSucc]
  | true =>
      have hf : (A.decoration P i j).first=
          (actualMixedFan P L i).ownerPath P j.succ := by
        apply Fin.ext
        simpa [hr] using hc
      have hs := DiskCovering.N18.Lower.Classification.Census.capPrefix_step (A.fan P i)
        ⟨j.val,by rw [A.fan_length P]; exact j.isLt⟩
      rw [A.fan_get P,DiskCovering.N18.Lower.Classification.Census.orientCap_weight] at hs
      change DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) (j.val+1)=
        DiskCovering.N18.Lower.Classification.Census.capPrefix (A.fan P i) j.val+DiskCovering.N18.Lower.Classification.Census.capWeight (A.decoration P i j).cap at hs
      rw [hf,A.owner_position P i j.succ]
      simp [hr,Fin.val_succ,hs,Nat.add_assoc]

end ActualCapPlacement
end
end DiskCovering.N18.Lower.Classification.ActualDisk
