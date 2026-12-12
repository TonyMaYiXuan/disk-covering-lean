module

public import DiskCovering.N29.Lower.B17.K10.SourceCuts
meta import DiskCovering.N29.Lower.B17.K10.SourceCuts

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open Zero.Classification.SeventeenTen.FanLength (BoundedFans)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical BigOperators Fin.NatCast Fin.IntCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem marked_sector (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover)
    (E : EarOffset (origins D hb) C.frame C.cumulative) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (t : Nat)
    (hit : t<Central.Classification.SeventeenCentral.Annular.run C.cumulative (E.marked+j)) :
    let i:=E.origin+((wire E j.val:Slot)+(t:Slot))
    Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame i=Central.Classification.SeventeenCentral.Annular.cell C.cumulative (E.marked+j) ∧
      (i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) →
        C.ears.w i=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative (E.marked+j)))) := by
  let V:=C.cumulative;let m:=E.marked+j;let a:=Central.Classification.SeventeenCentral.Annular.cuts V m.val
  change t < Central.Classification.SeventeenCentral.Annular.run V m at hit
  have diff : Central.Classification.SeventeenCentral.Annular.cuts V (m.val+1) = a+Central.Classification.SeventeenCentral.Annular.run V m := C.differences m
  have bd : Central.Classification.SeventeenCentral.Annular.cuts V (m.val+1)≤17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  have up : a+t<Central.Classification.SeventeenCentral.Annular.cuts V (m.val+1) := by rw [diff]; omega
  let q : Slot:=⟨a+t,by omega⟩
  have lower : a ≤ q.val := Nat.le_add_right a t
  have raw:=C.same_fan m q lower up
  have cast : (a:Slot)+(t:Slot)=q:=by
    rw [←Nat.cast_add];apply Fin.ext;exact Nat.mod_eq_of_lt q.isLt
  have loc : E.origin+((wire E j.val:Slot)+(t:Slot))=V.start+q:=by
    rw [←add_assoc,actual_wire,Fin.cast_val_eq_self]
    change (V.start+(Central.Classification.SeventeenCentral.Annular.cuts V m.val:Slot))+(t:Slot)=_
    rw [add_assoc,cast]
  rw [loc]
  refine ⟨raw,?_⟩
  intro live
  have src : Central.Classification.SeventeenCentral.Annular.source (origins D hb) (V.start+q)=V.start+q := by
    generalize V.start+q = i at live ⊢
    rw [E.sole] at live ⊢
    exact (by native_decide : ∀ (v w : Slot),w∈K11.Classification.SeventeenEleven.Ear.Many.kept {v} → Central.Classification.SeventeenCentral.Annular.source {v} w=w) _ _ live
  change C.frame.side (Central.Classification.SeventeenCentral.Annular.source (origins D hb) (V.start+q))=Central.Classification.SeventeenCentral.Annular.cell V m at raw
  rw [src] at raw
  rw [←C.bound.fan _ live,raw]

theorem source_seam (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover)
    (E : EarOffset (origins D hb) C.frame C.cumulative) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    C.frame.port (Central.Classification.SeventeenCentral.Annular.seamID C.cumulative (E.marked+j))=E.origin+(wire E (j.val+1):Slot) := by
  let m:=E.marked+j
  have ix : E.marked+((j.val+1:Nat):Central.Classification.SeventeenCentral.Annular.ShellSlot)=m+1:=by simp [m,Nat.cast_add,add_assoc]
  rw [C.same_port,actual_wire,ix]
  change C.cumulative.start+(Central.Classification.SeventeenCentral.Annular.cuts C.cumulative (m.val+1):Slot)=
    C.cumulative.start+(Central.Classification.SeventeenCentral.Annular.cuts C.cumulative (m+1).val:Slot)
  by_cases last : m.val=9
  · have v : m+1=0:=(by decide : ∀ m : Central.Classification.SeventeenCentral.Annular.ShellSlot,m.val=9 → m+1=0) m last
    rw [show m.val+1=10 by omega,v,Fin.val_zero,C.endpoints.1,C.endpoints.2]
    rw [show ((17:ℕ):Slot)=0 by decide,Nat.cast_zero]
  · rw [(by decide : ∀ m : Central.Classification.SeventeenCentral.Annular.ShellSlot,m.val≠9 → (m+1).val=m.val+1) m last]

structure SourceFans (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends BoundedFans D Q hb cover where
  clipped_total : (∑ j,paidRun cumulative j)+(origins D hb).card=17
  one_word : (origins D hb).card=1 → ∃ E : EarOffset (origins D hb) frame cumulative,
    word E∈DiskCovering.N29.Lower.B17.B17Unit22.words ∧
    (∀ j : Fin 11,(word E)[j.val]?=some (wire E j.val)) ∧ wire E 10=wire E 0+17 ∧
    (∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,frame.port (Central.Classification.SeventeenCentral.Annular.seamID cumulative (E.marked+j))=E.origin+(wire E (j.val+1):Slot)) ∧
    ∀ (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (t : Nat),t<Central.Classification.SeventeenCentral.Annular.run cumulative (E.marked+j) →
      let i:=E.origin+((wire E j.val:Slot)+(t:Slot))
      Central.Classification.SeventeenCentral.Annular.side (origins D hb) frame i=Central.Classification.SeventeenCentral.Annular.cell cumulative (E.marked+j) ∧
      (i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) → ears.w i=patch.vertices (finCongr size.symm (Central.Classification.SeventeenCentral.Annular.cell cumulative (E.marked+j))))

theorem original_words (D : PhysicalDiagram d mark r) (h : Nonempty (BoundedFans D Q hb cover)) :
    Nonempty (SourceFans D Q hb cover) := by
  obtain ⟨B⟩:=h
  refine ⟨⟨B,total_steps B.cumulative,?_⟩⟩
  intro one
  obtain ⟨E⟩:=ear_offset B.toMeasured.toCoordinates one
  exact ⟨E,source_member E (B.single one),value_at E,endpoint_distance E,
    source_seam _ E,marked_sector _ E⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (StrictArcFamily TurnBox arcGap switchPoint)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
private def first (s : Slot) (k : Fin 18) : Slot:=⟨(s.val+k.val)%17,by omega⟩
private def laps (s : Slot) (k : Fin 18) : Int:=(s.val+k.val)/17

private theorem indices : ∀ (s : Slot) (i : Slot),
    first s i.castSucc=s+i ∧
    (((first s i.succ).castSucc=(s+i).succ ∧ laps s i.succ=laps s i.castSucc) ∨
      ((s+i).succ=Fin.last 17 ∧ (first s i.succ).castSucc=0 ∧ laps s i.succ=laps s i.castSucc+1)) := by native_decide
private theorem ends : ∀ s : Slot,(first s 0).castSucc=s.castSucc ∧
    (first s (Fin.last 17)).castSucc=s.castSucc ∧ laps s 0=0 ∧ laps s (Fin.last 17)=1 := by native_decide

private theorem local_mono (v : Fin 18→ℝ) (up : ∀ i : Slot,v i.castSucc<v i.succ) : StrictMono v := by
  have cmp (n : Nat) : ∀ i j : Fin 18,i<j → j.val≤n → v i<v j := by
    induction n with
    | zero=>intro i j lt hi;omega
    | succ n ih=>
      intro i j lt hi
      by_cases small : j.val≤n
      · exact ih i j lt small
      let k : Slot:=⟨j.val-1,by omega⟩
      have r : k.succ=j:=Fin.ext (by dsimp [k];omega)
      have l : i.val≤k.val:=by dsimp [k];omega
      by_cases eq : i.val=k.val
      · have id : i=k.castSucc:=Fin.ext eq
        rw [id,←r];exact up k
      · exact (ih i k.castSucc (by change i.val<k.val;omega) (by dsimp [k];omega)).trans (r ▸ up k)
  exact fun i j h=>cmp j.val i j h le_rfl

/-- Cyclically rebase the original ordered arcs at any chosen owner, with
the same physical boundaryPoint up to integral turns on every whole arc. -/
theorem rotated_arcs {n : ℕ} {d : Fin n→Point} {o : Slot→Fin n} {t : TurnBox 17}
    (H : StrictArcFamily o d t) (s : Slot) : ∃ v : TurnBox 17,
    StrictArcFamily (fun j=>o (s+j)) d v ∧ ∀ i,switchPoint v i=switchPoint t (s+i) := by
  let base : Int:=if (1:ℝ)≤(t s.castSucc).val then 1 else 0
  let lift : Fin 18→ℝ:=fun k=>(t (first s k).castSucc).val+((laps s k-base:Int):ℝ)
  have walls:=ends s
  have start : lift 0=(t s.castSucc).val-(base:ℝ) := by
    dsimp only [lift]
    rw [walls.1,walls.2.2.1,zero_sub,Int.cast_neg,sub_eq_add_neg]
  have end0 : lift (Fin.last 17)=lift 0+1 := by
    rw [start]
    dsimp only [lift]
    rw [walls.2.1,walls.2.2.2,Int.cast_sub,Int.cast_one]
    ring
  have lft (i : Slot) : lift i.castSucc=(t (s+i).castSucc).val+((laps s i.castSucc-base:Int):ℝ):=by dsimp only [lift];rw [(indices s i).1]
  have rgt (i : Slot) : lift i.succ=(t (s+i).succ).val+((laps s i.castSucc-base:Int):ℝ):=by
    rcases (indices s i).2 with ⟨r,h⟩|⟨last,r,h⟩
    · dsimp only [lift];rw [r,h]
    · dsimp only [lift];rw [r,h,last,H.closed_arcs.1];push_cast;ring
  have diff (i : Slot) : lift i.succ-lift i.castSucc=arcGap t (s+i):=by rw [lft,rgt];dsimp [arcGap];ring
  have mono:=local_mono lift (fun i=>sub_pos.mp (by rw [diff];exact H.gap_positive (s+i)))
  have norm : 0≤lift 0 ∧ lift 0≤1:=by
    rw [start]
    by_cases lo : (1:ℝ)≤(t s.castSucc).val
    · rw [show base=1 by simp [base,lo],Int.cast_one];constructor <;> linarith only [lo,(t s.castSucc).property.2]
    · rw [show base=0 by simp [base,lo],Int.cast_zero,sub_zero];exact ⟨(t s.castSucc).property.1,le_of_not_ge lo⟩
  let v : TurnBox 17:=fun j=>⟨lift j,norm.1.trans (mono.monotone (Fin.zero_le _)),
    (mono.monotone (Fin.le_last j)).trans (by linarith only [end0,norm.2])⟩
  have same (j : Slot) : arcGap v j=arcGap t (s+j):=diff j
  have pt (i : Slot) (a : Set.Icc (0:ℝ) 1) :
      boundaryPoint ((1-a.val)*lift i.castSucc+a.val*lift i.succ)=
      boundaryPoint ((1-a.val)*(t (s+i).castSucc).val+a.val*(t (s+i).succ).val) := by
    rw [lft,rgt]
    convert boundaryPoint_int_shift ((1-a.val)*(t (s+i).castSucc).val+a.val*(t (s+i).succ).val) (laps s i.castSucc-base) using 1
    congr 1
    ring
  refine ⟨v,⟨⟨end0,fun i=>(mono (Fin.castSucc_lt_succ (i := i))).le,?_,?_⟩,mono,
    fun i=>by rw [same];exact H.gap_positive _,fun i=>by rw [same];exact H.gap_capped _,?_⟩,?_⟩
  · intro i;change lift i.succ-lift i.castSucc≤1/6;rw [diff];exact H.closed_arcs.2.2.1 _
  · intro i a k
    change sqDist (boundaryPoint ((1-a.val)*lift i.castSucc+a.val*lift i.succ)) _≤_
    rw [pt];exact H.closed_arcs.2.2.2 _ _ _
  · simp only [same]
    have shifted : (∑ i : Slot, arcGap t (s+i)) = ∑ i : Slot, arcGap t i :=
      Equiv.sum_comp (Equiv.addLeft s) (arcGap t)
    exact shifted.trans H.degree_one
  · intro i;change boundaryPoint (lift i.succ)=_;rw [rgt,boundaryPoint_int_shift];rfl

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
