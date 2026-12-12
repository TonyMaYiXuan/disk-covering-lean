module

public import DiskCovering.N29.Lower.B17.K10.Unit22Assembly
meta import DiskCovering.N29.Lower.B17.K10.Unit22Assembly
public import DiskCovering.N29.Lower.B17.K10.AlignedData
meta import DiskCovering.N29.Lower.B17.K10.AlignedData

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
def sparseKeys : List (Fin 471):=[392,396,410,427,434,452,459,461,462,464]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical

def act (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := if p.2.1 then p.1-j else p.1+j
def recover (p : Central.Classification.SeventeenCentral.Catalog.Pose) (x : Central.Classification.SeventeenCentral.Annular.ShellSlot) := if p.2.1 then p.1-x else x-p.1
def poses : List Central.Classification.SeventeenCentral.Catalog.Pose := (List.finRange 10).flatMap (fun z=>[false,true].flatMap (fun r=>[false,true].map (fun b=>(z,r,b))))
def stable (k : Fin 471) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  let code:=Central.Classification.SeventeenCentral.Catalog.patterns[k.val]?.getD 0
  decide (Central.Classification.SeventeenCentral.Catalog.moved code p=Central.Classification.SeventeenCentral.Catalog.unpack code)
def group (k : Fin 471) := poses.filter (stable k)
def entries (k : Fin 471) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := Central.Classification.SeventeenCentral.Catalog.roots.filter
  (fun r=>decide (2≤r.family ∧ r.pattern=k.val) && r.earMask.testBit j.val)
def classified (r : Central.Classification.SeventeenCentral.Catalog.Root) :=
  let k : Fin 471:=⟨r.pattern%471,by omega⟩
  let a : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨r.ear%10,by omega⟩
  let orbit:=((group k).map (fun p=>act p a)).toFinset
  decide (r.pattern<471 ∧ r.ear<10 ∧ ∀ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,r.earMask.testBit i.val=true ↔ i∈orbit)

theorem original_groups : sparseKeys.Nodup ∧ sparseKeys.length=10 ∧
    (Central.Classification.SeventeenCentral.Catalog.roots.filter (fun r=>decide (2≤r.family))).all classified=true ∧
    ∀ (k : Fin 471) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot),(entries k j).length=(if k∈sparseKeys then 1 else 0) := by native_decide

theorem source22 : (∀ (k : Fin 471) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot),singleSource∈entries k j ↔ k=originalKey ∧ j=0) ∧
    group originalKey=[(0,false,false)] := by native_decide

theorem inverse : ∀ (p : Central.Classification.SeventeenCentral.Catalog.Pose) (x j : Central.Classification.SeventeenCentral.Annular.ShellSlot),
    act p (recover p x)=x ∧ (act p j=x ↔ j=recover p x) ∧ (recover p x=0 ↔ p.1=x) ∧
    Central.Classification.SeventeenCentral.Catalog.permute p (Fin.castAdd 2 j)=Fin.castAdd 2 (act p j) := by native_decide

theorem original_orbit {k : Fin 471} {j : Central.Classification.SeventeenCentral.Annular.ShellSlot} {r : Central.Classification.SeventeenCentral.Catalog.Root} (member : r∈entries k j) :
    r∈Central.Classification.SeventeenCentral.Catalog.roots ∧ r.pattern=k.val ∧ r.ear<10 ∧ ∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,
      stable k p=true ∧ act p ⟨r.ear%10,by omega⟩=j := by
  obtain ⟨original,checks⟩:=List.mem_filter.mp member
  obtain ⟨target,marked⟩:=Bool.and_eq_true_iff.mp checks
  obtain ⟨single,shape⟩:=of_decide_eq_true target
  have atSource:=List.all_eq_true.mp original_groups.2.2.1 r (List.mem_filter.mpr ⟨original,decide_eq_true single⟩)
  obtain ⟨bounded,ear,record⟩:=of_decide_eq_true atSource
  obtain ⟨p,inGroup,image⟩:=List.mem_map.mp (List.mem_toFinset.mp ((record j).mp marked))
  have right : (⟨r.pattern%471,Nat.mod_lt _ (by decide)⟩:Fin 471)=k := by
    apply Fin.ext
    change r.pattern % 471 = k.val
    rw [shape,Nat.mod_eq_of_lt k.isLt]
  have sg:= (List.mem_filter.mp inGroup).2
  rw [right] at sg
  exact ⟨original,shape,ear,p,sg,image⟩

theorem singled {k : Fin 471} {j : Central.Classification.SeventeenCentral.Annular.ShellSlot} (listed : k∈sparseKeys) : ∃! r,r∈entries k j := by
  have one:=original_groups.2.2.2 k j
  rw [ite_eq_left listed] at one
  cases h : entries k j with
  | nil=>simp [h] at one
  | cons a tail=>
    cases tail with
    | nil=>exact ⟨a,by simp,fun _ hit=>by simpa using hit⟩
    | cons b more=>simp [h] at one

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
end

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim StrictArcFamily TurnBox Unit22Placement positiveOwners switchPoint)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral B17Unit22.SwitchMatrix
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure AlignedSource (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends SourceFans D Q hb cover where
  actual_outer : ∀ E : EarOffset (origins D hb) frame cumulative,∀ j : Fin 27,
    labelledTriangle (sourceLabels toSourceFans.toBoundedFans.toMeasured.toCoordinates E) ((DiskCovering.N29.Lower.B17.B17Unit22.faceSites DiskCovering.N29.Lower.B17.B17Unit22.faces (word E)).getD j.val [])∈D.labels.1
  actual_boundaries : ∀ E : EarOffset (origins D hb) frame cumulative,∃ t : TurnBox 17,
    StrictArcFamily (rimOrder (sourceLabels toSourceFans.toBoundedFans.toMeasured.toCoordinates E)) d t ∧
    ∀ i,switchPoint t i=Central.Classification.SeventeenCentral.Network.originalAnchor D hb (E.origin+i)
  other_core : ∀ E : EarOffset (origins D hb) frame cumulative,¬aligned toSourceFans.toBoundedFans.toMeasured.toCoordinates E

theorem original_aligned (D : PhysicalDiagram d mark r) (excluded : ¬Nonempty (Unit22Placement D))
    (src : Nonempty (SourceFans D Q hb cover)) : Nonempty (AlignedSource D Q hb cover) := by
  obtain ⟨C⟩:=src
  let A:=C.toBoundedFans.toMeasured.toCoordinates
  refine ⟨⟨C,fun E i=>actual_prefix A E i,?_,?_⟩⟩
  · intro E;obtain ⟨t,_,family,ties⟩:=actual_arcs A E;exact ⟨t,by rw [source_rim];exact family,ties⟩
  · intro E hit
    have single : (origins D hb).card=1:=by rw [E.sole];simp
    exact excluded (placement A E (source_member E (C.single single)) hit)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical Fin.NatCast Fin.IntCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def actualIndex (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :=
  recover C.pose (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)

open scoped Fin.CommRing in
/-- The third vertex of the actual long SOO opposite the deleted ear's two
outer endpoints recovers exactly one shell vertex of the central catalogue. -/
theorem measured (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (Fin.castAdd 2 j)=C.ears.w E.origin ↔ j=actualIndex C E := by
  let x:=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked
  let shell:=fun i : Central.Classification.SeventeenCentral.Annular.ShellSlot=>C.labels.core (Fin.castAdd 2 i)
  have cap : E.off<Central.Classification.SeventeenCentral.Annular.run C.cumulative (E.marked+0):=by
    have before:=E.limit;rw [add_zero,E.gaps];simp;omega
  have orig : E.origin∈origins D hb:=by simp [E.sole]
  have co:=marked_sector C E 0 E.off cap
  dsimp only at co
  have atZero : (wire E (0:Central.Classification.SeventeenCentral.Annular.ShellSlot).val:Slot)+(E.off:Slot)=0:=by simp [wire]
  rw [atZero,add_zero] at co
  have trueShell:=co.2 (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb orig)
  rw [add_zero] at trueShell
  have lk : C.ears.w E.origin=shell x:=by
    rw [trueShell]
    change C.patch.vertices (finCongr C.size.symm x) = C.labels.core (Fin.castAdd 2 x)
    exact (C.labels.shell_at (finCongr C.size.symm x)).symm
  rw [lk]
  change C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose (Fin.castAdd 2 j))=C.labels.core (Fin.castAdd 2 x) ↔ _
  rw [(inverse C.pose x j).2.2.2,C.labels.core.injective.eq_iff]
  have same : Fin.castAdd 2 (act C.pose j)=Fin.castAdd 2 x ↔ act C.pose j=x:=by
    constructor
    · intro eq;exact Fin.ext (congrArg (fun i : Fin 12 => i.val) eq)
    · exact congrArg (Fin.castAdd 2)
  rw [same];exact (inverse C.pose x j).2.1

theorem witness (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    {src : Central.Classification.SeventeenCentral.Catalog.Root} (hit : src∈entries C.key (actualIndex C E)) :
    src∈Central.Classification.SeventeenCentral.Catalog.roots ∧ src.pattern=C.key.val ∧ ∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,stable C.key p=true ∧
    Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (Fin.castAdd 2 (act p ⟨src.ear%10,by omega⟩))=C.ears.w E.origin := by
  obtain ⟨actual,shape,_,p,fix,whereAt⟩:=original_orbit hit
  exact ⟨actual,shape,p,fix,(measured C E _).mpr whereAt⟩

theorem unit22_forces (C : AlignedSource D Q hb cover)
    (E : EarOffset (origins D hb) C.frame C.cumulative)
    (src : singleSource∈entries C.key (actualIndex C.toSourceFans.toBoundedFans.toMeasured.toCoordinates E)) :
    C.key=originalKey ∧ Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (Fin.castAdd 2 (0:Central.Classification.SeventeenCentral.Annular.ShellSlot))=C.ears.w E.origin ∧
      C.pose.2.1≠C.cumulative.flip := by
  let A:=C.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  obtain ⟨key,at0⟩:=(source22.1 _ _).mp src
  have base:=((inverse C.pose (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) 0).2.2.1).mp at0
  exact ⟨key,(measured A E 0).mpr at0.symm,fun direction=>C.other_core E ⟨key,base,direction⟩⟩

structure MarkedSource (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends AlignedSource D Q hb cover where
  real_address : ∀ E : EarOffset (origins D hb) frame cumulative,let C:=toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.Catalog.sites labels pose (Fin.castAdd 2 j)=ears.w E.origin ↔ j=actualIndex C E
  original_orbits : ∀ E : EarOffset (origins D hb) frame cumulative,let C:=toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    (key∈sparseKeys → ∃! r,r∈entries key (actualIndex C E)) ∧
    (∀ r∈entries key (actualIndex C E),∃ p,stable key p=true ∧
      Central.Classification.SeventeenCentral.Catalog.sites labels pose (Fin.castAdd 2 (act p ⟨r.ear%10,by omega⟩))=ears.w E.origin) ∧
    (singleSource∈entries key (actualIndex C E) → pose.2.1≠cumulative.flip)

theorem original_mark (D : PhysicalDiagram d mark r) (h : Nonempty (AlignedSource D Q hb cover)) :
    Nonempty (MarkedSource D Q hb cover) := by
  obtain ⟨T⟩:=h
  let C:=T.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  refine ⟨⟨T,fun E j=>measured C E j,?_⟩⟩
  intro E
  exact ⟨fun k=>singled k,fun _ mem=>(witness C E mem).2.2,fun s=>(unit22_forces T E s).2.2⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
