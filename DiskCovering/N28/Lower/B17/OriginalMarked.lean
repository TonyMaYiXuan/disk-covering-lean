module

public import DiskCovering.N28.Lower.Classification.SingleEarReading
public import DiskCovering.N28.Lower.B17.PortBudget
public import DiskCovering.N28.Lower.Classification.SupportWord
meta import DiskCovering.N28.Lower.Classification.SingleEarReading
meta import DiskCovering.N28.Lower.B17.PortBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OriginalMarked
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open ClippedNinePorts.MarkedWords DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A hQ E)

def raw (h9 : A.rim.size=9) : List Nat := List.ofFn (fun i : Fin 9=>T.advances (Fin.cast h9.symm i))
def slot (h9 : A.rim.size=9) : Fin 9 := Fin.cast h9 T.cut.1
def tag : Nat := if A.advance T.cut.1=1 then 4 else if T.cut.2.val=0 then 5 else 6

theorem raw_at (h9 : A.rim.size=9) (i : Fin 9) : (raw T h9).getD i.val 0=T.advances (Fin.cast h9.symm i) := by
  unfold raw
  have hi : i.val < (List.ofFn fun j : Fin 9 => T.advances (Fin.cast h9.symm j)).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

private theorem zero_count (w : List Nat) : w.count 0=(w.map (fun v=>if v=0 then 1 else 0)).sum := by
  induction w with
  | nil => simp
  | cons v tail ih => by_cases h : v=0 <;> simp [h,ih,Nat.add_comm]

private theorem support_check : Classification.SupportPrice.originalRows.all (fun p =>
    decide (p.1=17 → p.2.1=9 → 7≤p.2.2.1+p.2.2.2))=true := by native_decide

theorem zeros (h17 : C.count=17) (h9 : A.rim.size=9) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) : (raw T h9).count 0≤2 := by
  have hp:=Classification.SupportPrice.survivors A (by decide) (by omega) hu hn
  have hsu : 7≤Classification.SupportPrice.single A+Classification.SupportPrice.multiple A :=
    of_decide_eq_true (List.all_eq_true.mp support_check _ hp) h17 h9
  have step:0<A.advance T.cut.1 := by have h := T.cut.2.isLt; omega
  have pos:=A.positive_fans_of_step hQ ⟨T.cut.1,step⟩
  have any (i : Fin A.rim.size) : T.advances i=0 ↔ A.advance i=0 := by
    by_cases h : i=T.cut.1
    · subst i
      have ne : A.advance T.cut.1 ≠ 0 := step.ne'
      simp [Classification.OuterEar.Reading.advances, ne]
    · simp [Classification.OuterEar.Reading.advances,h]
  have calc0 : (raw T h9).count 0=(Finset.univ.filter (fun i : Fin A.rim.size => A.advance i=0)).card := by
    rw [zero_count]
    simp only [raw,List.map_ofFn,List.sum_ofFn,Function.comp_apply,any]
    let F:=finCongr h9.symm
    have eq:=F.sum_comp (fun i => if A.advance i=0 then (1:Nat) else 0)
    apply eq.trans
    rw [← Finset.sum_filter]
    simp
  rw [calc0]
  have total:=(Finset.univ : Finset (Fin A.rim.size)).card_filter_add_card_filter_not (fun i=>A.advance i=0)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.pos_iff_ne_zero, ne_eq] at pos total
  omega

theorem actual_word (h17 : C.count=17) (h9 : A.rim.size=9) (hE : Fintype.card (OwnerFace d)=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (small : ∀i,T.advances i≤3) :
    let v:=raw T h9
    v.length=9 ∧ v.sum=17 ∧ (∀a∈v,a∈digits) ∧ v.count 0≤2 ∧
    tag T∈tags (v.getD (slot T h9).val 0) ∧
    ∀i : Fin 9,DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance ((mark v (slot T h9) (tag T)).getD i.val 0)=A.advance (Fin.cast h9.symm i) := by
  let v:=raw T h9
  have lo : 0<A.advance T.cut.1 := by have := T.cut.2.isLt; omega
  have hi : A.advance T.cut.1≤2 := by have h:=small T.cut.1; simp [Classification.OuterEar.Reading.advances] at h; omega
  have atcut : (raw T h9).getD (slot T h9).val 0=A.advance T.cut.1+1 := by
    rw [raw_at]; simp [slot,Classification.OuterEar.Reading.advances]
  refine ⟨by simp [raw],?_,?_,zeros T h17 h9 hu hn,?_,?_⟩
  · rw [raw,List.sum_ofFn]
    exact ((finCongr h9.symm).sum_comp T.advances).trans ((T.total hE).trans h17)
  · intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    have h:=small (Fin.cast h9.symm i)
    simp [digits]; omega
  · rw [atcut]
    have h : A.advance T.cut.1=1 ∨ A.advance T.cut.1=2 := by omega
    rcases h with h|h <;> by_cases q : T.cut.2.val=0 <;> simp [h,q,tag,tags]
  · intro i
    by_cases eq : slot T h9=i
    · subst i
      have len : (slot T h9).val<(raw T h9).length := by simp [raw]
      simp only [mark,List.getD_eq_getElem?_getD,List.getElem?_set_self len,Option.getD_some]
      have h : A.advance T.cut.1=1 ∨ A.advance T.cut.1=2 := by omega
      rcases h with h|h <;> by_cases q : T.cut.2.val=0 <;> simp [h,q,tag,DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance,slot]
    · have nev : (slot T h9).val≠i.val := fun h=>eq (Fin.ext h)
      have ne : Fin.cast h9.symm i≠T.cut.1 := by
        intro h; apply eq; exact Fin.ext (congrArg Fin.val h).symm
      have line : (mark (raw T h9) (slot T h9) (tag T)).getD i.val 0=(raw T h9).getD i.val 0 := by
        simp only [mark,List.getD_eq_getElem?_getD,List.getElem?_set_ne nev]
      rw [line,raw_at]
      have advance : T.advances (Fin.cast h9.symm i) = A.advance (Fin.cast h9.symm i) := by
        unfold Classification.OuterEar.Reading.advances
        rw [ite_eq_right ne, Nat.add_zero]
      rw [advance]
      have h : A.advance (Fin.cast h9.symm i) ≤ 3 := advance ▸ small _
      generalize e : A.advance (Fin.cast h9.symm i)=v at *
      interval_cases v <;> rfl

/-- The raw decoded digits, ear offset and support prefix read actual Voronoi
faces. A four-step fan remains an explicitly located, geometric alternative. -/
theorem from_frame {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9)
    (hd : deepSites d={x,y}) (hne : x≠y) (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    ∃ T : Classification.OuterEar.Reading A (DiskCovering.N28.Lower.B17.TwoDeep.saturated17 A h17 h9 hd hne) E,
      (∃ i,4≤T.advances i) ∨
      (let w:=mark (raw T h9) (slot T h9) (tag T)
       (∀ i : Fin 9,DiskCovering.N28.Lower.B17.TwoDeep.retainedAdvance (w.getD i.val 0)=A.advance (Fin.cast h9.symm i)) ∧
       ∃ m : Move,m.turn<w.length ∧
        ((∃ B∈DiskCovering.N28.Lower.B17.ClippedNineShell.blocks, ∃ r∈B.2.rows,r.key=appendDigits "" (action m w) ∧
          (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z))) ∨
         (appendDigits "" (action m w)∈restKeys ∧ ∃ B∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks, ∃ r∈B.2.rows,
          r.key=residualKey (appendDigits "" (action m w)) ∧
          (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z))))) := by
  obtain ⟨T⟩:=Classification.OuterEar.original_reading A (Or.inl h17) (DiskCovering.N28.Lower.B17.TwoDeep.saturated17 A h17 h9 hd hne) E hE
  refine ⟨T,?_⟩
  by_cases h : ∃ i,4≤T.advances i
  · exact Or.inl h
  · have small (i) : T.advances i≤3 := by by_contra! hi; exact h ⟨i,hi⟩
    obtain ⟨hl,hs,hd,hz,hmark,hr⟩:=actual_word T h17 h9 hE hu hn small
    exact Or.inr ⟨hr,at_marked _ hl hs hd hz (slot T h9) (tag T) hmark⟩

end
end DiskCovering.N28.Lower.B17.OriginalMarked
