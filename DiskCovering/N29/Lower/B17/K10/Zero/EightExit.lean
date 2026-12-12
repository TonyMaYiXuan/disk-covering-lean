module

public import DiskCovering.N29.Lower.B17.K10.Zero.Address
public import DiskCovering.N29.Lower.B17.K10.GeneralCentral
public import DiskCovering.N29.Lower.B17.K10.GeneralDual
meta import DiskCovering.N29.Lower.B17.K10.Zero.Address
meta import DiskCovering.N29.Lower.B17.K10.GeneralCentral
meta import DiskCovering.N29.Lower.B17.K10.GeneralDual

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem past (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (empty : origins D hb=∅) (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (lo : cut C.cumulative C.pose t.val≤j.val) (hi : j.val<cut C.cumulative C.pose (t.val+1)) :
    Central.Classification.SeventeenCentral.SourceRods.row (sheet C) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j)={Central.Classification.SeventeenCentral.Annular.o j,Central.Classification.SeventeenCentral.Annular.o (j+1),Central.Classification.SeventeenCentral.Annular.sh t} := by
  obtain ⟨s,found,l,u⟩:=fit C empty j
  have order : Monotone (cut C.cumulative C.pose):=by apply monotone_nat_of_le_succ;intro i;rw [step];omega
  have id:s=t:=by
    apply Fin.ext
    rcases lt_trichotomy s.val t.val with lt|eq|gt
    · have sep:=order (by omega : s.val+1≤t.val);omega
    · exact eq
    · have sep:=order (by omega : t.val+1≤s.val);omega
  subst s
  have canonical : ∀ (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot),({Central.Classification.SeventeenCentral.SourceRods.site j.val,Central.Classification.SeventeenCentral.SourceRods.site ((j.val+1)%17),Central.Classification.SeventeenCentral.SourceRods.shellAt (0+t.val)}:Finset (Fin 29))=
    {Central.Classification.SeventeenCentral.Annular.o j,Central.Classification.SeventeenCentral.Annular.o (j+1),Central.Classification.SeventeenCentral.Annular.sh t}:=by decide
  simpa only [Central.Classification.SeventeenCentral.SourceRods.row,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId,ite_eq_left j.isLt,show (sheet C).single=false from rfl,Bool.false_and,
    Bool.false_eq_true,ite_false,found,Option.getD_some,show (sheet C).ear.val=0 from rfl] using canonical j t

def seamRow (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Fin 39 :=
  ⟨17 + t.val, (Nat.add_lt_add_left t.isLt 17).trans (by decide : 27 < 39)⟩
theorem joints (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    Central.Classification.SeventeenCentral.SourceRods.row (sheet C) (seamRow t)={Central.Classification.SeventeenCentral.Annular.sh t,Central.Classification.SeventeenCentral.Annular.sh (t+1),Central.Classification.SeventeenCentral.Annular.o (cut C.cumulative C.pose (t.val+1):Slot)} := by
  have early : ¬17+t.val<17:=by omega
  have mid : 17+t.val<27:=by have q:=t.isLt;omega
  have cell : ∀ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.SourceRods.shellAt t.val=Central.Classification.SeventeenCentral.Annular.sh t ∧
      Central.Classification.SeventeenCentral.SourceRods.shellAt (t.val+1)=Central.Classification.SeventeenCentral.Annular.sh (t+1) ∧ (t.val+10-0)%10=t.val:=by decide
  have pt (x : Nat) : Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (x:Int)=Central.Classification.SeventeenCentral.Annular.o (x:Slot):=by apply Fin.ext;change ((x:ℤ)%17).toNat%29=x%17;omega
  have endpoint : Central.Classification.SeventeenCentral.SourceRods.read (sheet C) (t.val + 1) = (cut C.cumulative C.pose (t.val + 1) : Int) :=
    read C t.succ
  unfold seamRow Central.Classification.SeventeenCentral.SourceRods.row
  rw [ite_eq_right early, ite_eq_left mid]
  simp only [Nat.add_sub_cancel_left,show (sheet C).single=false from rfl,
    show (sheet C).ear.val=0 from rfl,Bool.false_eq_true,ite_false,(cell t).1,(cell t).2.1,(cell t).2.2,endpoint,pt]

theorem next_residue (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (empty : origins D hb=∅) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    (cut C.cumulative C.pose ((t-1).val+1):Slot)=(cut C.cumulative C.pose t.val:Slot) := by
  let V:=C.cumulative;let p:=C.pose
  by_cases first : t=0
  · subst t;change (cut V p 10:Slot)=(cut V p 0:Slot)
    rw [(full_turn V p empty).1,(full_turn V p empty).2];decide
  · rw [(by decide : ∀ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,t≠0 → (t-1).val+1=t.val) t first]

theorem close_shell (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (x : Int)
    (lo : (cut C.cumulative C.pose t.val:Int)-1≤x) (hi : x≤(cut C.cumulative C.pose (t.val+1):Int)) :
    length (vsub (P.points (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.turn x).val) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint P (Central.Classification.SeventeenCentral.Annular.sh t)))≤3*r := by
  let V:=C.cumulative;let p:=C.pose;let l:=cut V p t.val;let u:=cut V p (t.val+1)
  have ids (z : Nat) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.turn (z:Int)=(z:Slot) ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.turn ((z:Int)-1)+1=(z:Slot):=by
    constructor <;> apply Fin.ext
    · change ((z:ℤ)%17).toNat=z%17;omega
    · change ((((z:ℤ)-1)%17).toNat+1)%17=z%17;omega
  change (l:Int)-1≤x at lo;change x≤(u:Int) at hi
  by_cases low : x=(l:Int)-1
  · let s:=t-1
    have row:=joints C s
    have neighbor : s+1=t:=by dsimp [s];abel
    rw [neighbor,next_residue C empty t] at row
    apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.three P (seamRow s) (Central.Classification.SeventeenCentral.Annular.o (l:Slot)) (Central.Classification.SeventeenCentral.Annular.sh t) _ _ _ (Or.inr (by rw [low,(ids l).2]))
    · rw [row]; simp [l, V, p]
    · rw [row]; simp
  by_cases last : x=(u:Int)
  · apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.three P (seamRow t) (Central.Classification.SeventeenCentral.Annular.o (u:Slot)) (Central.Classification.SeventeenCentral.Annular.sh t) _ _ _ (Or.inl (by rw [last,(ids u).1]))
    · rw [joints]; simp [u, V, p]
    · rw [joints]; simp
  · have mono : Monotone (cut V p):=by apply monotone_nat_of_le_succ;intro i;rw [step];omega
    have cap:=mono (by have a:=t.isLt;omega : t.val+1≤10);rw [(full_turn V p empty).2] at cap
    let j:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.turn x
    have val : x=(j.val:Int):=by change x=((x%17).toNat:Int);change u≤17 at cap;omega
    have inLo : l≤j.val:=by omega
    have inHi : j.val<u:=by omega
    have row:=past C empty j t inLo inHi
    exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.three P (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j) (Central.Classification.SeventeenCentral.Annular.o j) (Central.Classification.SeventeenCentral.Annular.sh t) j (by rw [row];simp) (by rw [row];simp) (Or.inl rfl)

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}

theorem anchor (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot)
    (hit : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.hits (cuts C.cumulative C.pose) t j=true) :
    length (vsub (P.points j.val) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint P (Central.Classification.SeventeenCentral.Annular.sh t)))≤3*r := by
  let W:=cuts C.cumulative C.pose;let l:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read W t.val-1;let x:=(j.val:Int)+17*((l-j.val+16)/17)
  have left : l≤x:=by dsimp [x];omega
  have right : x≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read W (t.val+1):=of_decide_eq_true hit
  have low : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read W t.val=(cut C.cumulative C.pose t.val:Int):=at_cut _ _ t.castSucc
  have hi : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read W (t.val+1)=(cut C.cumulative C.pose (t.val+1):Int):=at_cut _ _ t.succ
  have mod : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.turn x=j:=by apply Fin.ext;change (x%17).toNat=j.val;dsimp [x];have b:=j.isLt;omega
  rw [hi] at right
  simpa only [mod] using close_shell P empty t x (by rw [←low]; exact left) right

theorem forbidden (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (cap : r≤(Root.cap:ℝ))
    (a b : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot) (m : Nat) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.criterion C.key 0 (cuts C.cumulative C.pose) a b j m=false := by
  cases h : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.criterion C.key 0 (cuts C.cumulative C.pose) a b j m with
  | false=>rfl
  | true=>
    simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.criterion,Bool.and_eq_true,sub_zero] at h
    obtain ⟨⟨⟨test,common⟩,left⟩,right⟩:=h
    have pu:=anchor P empty a j left;have pv:=anchor P empty b (j+(m:Slot)) right
    rw [length_vsub_swap] at pv
    have core:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.central_edge P a b common
    have big:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.opposite P.winds cap j.val m (of_decide_eq_true test).2
    have stop : (j+(m:Slot)).val=(j.val+m)%17:=by change (j.val+m%17)%17=(j.val+m)%17;omega
    rw [Nat.mod_eq_of_lt j.isLt,←stop] at big
    exact False.elim (by linarith only [pu,pv,core,big,
      length_vsub_triangle (P.points j.val) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint P (Central.Classification.SeventeenCentral.Annular.sh a)) (P.points (j+(m:Slot)).val),
      length_vsub_triangle (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint P (Central.Classification.SeventeenCentral.Annular.sh a)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.sitePoint P (Central.Classification.SeventeenCentral.Annular.sh b)) (P.points (j+(m:Slot)).val)])

theorem survives (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (cap : r≤(Root.cap:ℝ)) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate C.key 0 (cuts C.cumulative C.pose)=false := by
  cases flag : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate C.key 0 (cuts C.cumulative C.pose) with
  | false=>rfl
  | true=>
    obtain ⟨a,_,ok⟩:=List.any_eq_true.mp flag;obtain ⟨b,_,ok⟩:=List.any_eq_true.mp ok
    obtain ⟨j,_,ok⟩:=List.any_eq_true.mp ok
    rw [forbidden P empty cap a b j 8, forbidden P empty cap a b j 9] at ok
    change false = true at ok
    cases ok

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight
open Central.Classification.SeventeenCentral
def shape : Fin 471:=68
def sampleWord : List Int:=[0, 0, 2, 5, 7, 9, 10, 12, 14, 15, 17]
def counts : Vector Nat 10:=#v[0, 2, 3, 2, 2, 1, 2, 2, 1, 2]
def exteriorKey : Nat:=4217
def shellPair : Central.Classification.SeventeenCentral.Annular.ShellSlot×Central.Classification.SeventeenCentral.Annular.ShellSlot:=(0,3)
def path : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.Witness:=⟨16,8,9741515983667841168⟩
def wrong : Fin 17:=0
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (word)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open scoped Classical Fin.NatCast
noncomputable section

def originalInput : Central.Classification.SeventeenCentral.SourceRods.Word:=⟨shape,false,0,sampleWord.toArray⟩
theorem sample : ((atShape shape).any (fun s=>decide (s.family=0 ∧ s.unit=0)))=true ∧
    ((sourceWords 0).any (fun q=>decide (q.1=exteriorKey ∧ ∃ a b,∀ j,counts.get j=digit q.2 (perm a b j))))=true ∧
    (∀ i : Fin 11,sampleWord.getD i.val 0=((∑ k∈Finset.range i.val,counts.get (k:Central.Classification.SeventeenCentral.Annular.ShellSlot)):Nat)) ∧
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.criterion shape 0 sampleWord shellPair.1 shellPair.2 path.start path.steps.val=true ∧
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.criterion shape 0 sampleWord shellPair.1 shellPair.2 wrong path.steps.val=false ∧
    DiskCovering.N29.Lower.B17.B17Unit22.checkPath (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges originalInput) ⟨path.start.val,(path.start.val+path.steps.val)%17,0,8⟩ path.code=true ∧
    DiskCovering.N29.Lower.B17.B17Unit22.checkPath (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges originalInput) ⟨path.start.val,(path.start.val+path.steps.val)%17,0,8⟩ 2=false := by native_decide

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.rods in
theorem not_sample (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (_empty : origins D hb=∅) (cap : r≤(Root.cap:ℝ)) (hr : 0≤r) (id : C.key=shape) :
    cuts C.cumulative C.pose≠sampleWord := by
  intro word
  have same : sheet C=originalInput:=by simp [sheet,originalInput,id,word]
  have actual : ∀ z∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceEdges originalInput,length (vsub (P.points z.1) (P.points z.2))≤r:=by
    intro z m
    rw [← same] at m
    exact P.bounds z (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.mem_rodList (sheet := sheet C) (uv := z) |>.mp m)
  have route:=DiskCovering.N29.Lower.B17.B17Unit22.checkPath_sound hr actual sample.2.2.2.2.2.1
  have distance : path.steps.val=8 ∨ path.steps.val=9:=by decide +kernel
  have lower:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.opposite P.winds cap path.start.val path.steps.val distance
  rw [Nat.mod_eq_of_lt path.start.isLt] at lower
  exact (not_lt_of_ge route) lower

structure Filtered (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Observed D Q hb cover where
  no_charge : (origins D hb).card=0 →
    let C:=toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    let b:=backwards C.cumulative.flip C.pose
    ∃ H : PhysicalDiagram (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.marks b mark) r,H.labels.1=D.labels.1 ∧ H.labels.2=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2 ∧
      ∃ A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C),A.label=index C ∧ Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate C.key 0 (cuts C.cumulative C.pose)=false ∧
        (∀ form paths,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sourceCheck (sheet C) form paths=false) ∧ (C.key=shape → cuts C.cumulative C.pose≠sampleWord)
theorem original_filtered (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (Observed D Q hb cover)) :
    Nonempty (Filtered D Q hb cover) := by
  obtain ⟨P⟩:=stock;refine ⟨⟨P,?_⟩⟩;intro none
  let C:=P.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  let b:=backwards C.cumulative.flip C.pose
  obtain ⟨H,faces,edges,A,ids,⟨Z⟩⟩:=(P.sourceRows none).2.2.2.1
  have L' : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  have blank:=Finset.card_eq_zero.mp none
  exact ⟨H,faces,edges,A,ids,⟨Z⟩,survives Z blank cap,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.no_dual Z L' cap,not_sample Z blank cap L.covering.1⟩

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight
