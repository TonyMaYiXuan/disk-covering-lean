module

public import DiskCovering.N29.Lower.B17.K10.Zero.Faces
public import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral
meta import DiskCovering.N29.Lower.B17.K10.Zero.Faces
meta import DiskCovering.N29.Lower.B17.K10.SourceDrawGeneral

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def sheet (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) : Central.Classification.SeventeenCentral.SourceRods.Word:=⟨C.key,false,0,(cuts C.cumulative C.pose).toArray⟩
theorem read (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (j : Fin 11) :
    Central.Classification.SeventeenCentral.SourceRods.read (sheet C) j.val=(cut C.cumulative C.pose j.val:Int) := by
  simp only [Central.Classification.SeventeenCentral.SourceRods.read, sheet, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  exact at_cut C.cumulative C.pose j
theorem fit (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (zero : origins D hb=∅) (j : Slot) :
    ∃ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.SourceRods.turnAt (sheet C) j.val=some t.val ∧ cut C.cumulative C.pose t.val≤j.val ∧
      j.val<cut C.cumulative C.pose (t.val+1) := by
  let V:=C.cumulative;let p:=C.pose;let W:=fun i : Nat=>(cut V p i:Int)
  have ends:=full_turn V p zero
  have mono : Monotone (cut V p):=by apply monotone_nat_of_le_succ;intro i;rw [step];omega
  have lift (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) : (j.val:Int)+17*((W t.val-j.val+16)/17)<W (t.val+1) ↔
      cut V p t.val≤j.val ∧ j.val<cut V p (t.val+1) := by
    have low:=mono (show 0≤t.val by omega);have up:=mono (show t.val+1≤10 by have h:=t.isLt;omega)
    have order:=mono (show t.val≤t.val+1 by omega);have small:=j.isLt;dsimp [W] at *;omega
  have ordered (i k : Nat) (h : i ≤ k) : W i ≤ W k := by
    change (cut V p i : Int) ≤ (cut V p k : Int)
    exact Int.ofNat_le.mpr (mono h)
  obtain ⟨t, test, sole⟩ := DiskCovering.N29.Lower.B17.B17Unit22.unique_shell W j.val
    (fun i k h _ => ordered i k h) (by dsimp [W]; rw [ends.1, ends.2]; norm_num)
  have truth (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) : (let a:=Central.Classification.SeventeenCentral.SourceRods.read (sheet C) i.val;let b:=Central.Classification.SeventeenCentral.SourceRods.read (sheet C) (i.val+1)
      let x:=(j.val:Int)+17*((a-j.val+16)/17);a≤x ∧ x<b) ↔ (j.val:Int)+17*((W i.val-j.val+16)/17)<W (i.val+1):=by
    have low : Central.Classification.SeventeenCentral.SourceRods.read (sheet C) i.val = W i.val := read C i.castSucc
    have high : Central.Classification.SeventeenCentral.SourceRods.read (sheet C) (i.val + 1) = W (i.val + 1) := read C i.succ
    dsimp only
    rw [low, high]
    omega
  refine ⟨t,?_,(lift t).mp test⟩
  cases id : Central.Classification.SeventeenCentral.SourceRods.turnAt (sheet C) j.val with
  | none=>
    unfold Central.Classification.SeventeenCentral.SourceRods.turnAt at id
    have h := List.find?_eq_none.mp id t.val (List.mem_range.mpr t.isLt)
    exact (h (decide_eq_true ((truth t).mpr test))).elim
  | some u=>
    unfold Central.Classification.SeventeenCentral.SourceRods.turnAt at id
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some id)
    let a : Central.Classification.SeventeenCentral.Annular.ShellSlot := ⟨u, bound⟩
    have found := List.find?_some id
    have valid := (truth a).mp (of_decide_eq_true found)
    exact congrArg some (congrArg (fun i : Central.Classification.SeventeenCentral.Annular.ShellSlot => i.val) (sole a valid))

theorem outer (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (zero : origins D hb=∅) (j : Slot) :
    (Central.Classification.SeventeenCentral.SourceRods.row (sheet C) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j)).map (index C)∈D.labels.1 := by
  obtain ⟨t,located,left,right⟩:=fit C zero j
  have row : Central.Classification.SeventeenCentral.SourceRods.row (sheet C) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId j)=
      {Central.Classification.SeventeenCentral.Annular.o j,Central.Classification.SeventeenCentral.Annular.o (j+1),Central.Classification.SeventeenCentral.Annular.sh t}:=by
    have id : ∀ (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot),({Central.Classification.SeventeenCentral.SourceRods.site j.val,Central.Classification.SeventeenCentral.SourceRods.site ((j.val+1)%17),Central.Classification.SeventeenCentral.SourceRods.shellAt (0+t.val)}:Finset (Fin 29))=
      {Central.Classification.SeventeenCentral.Annular.o j,Central.Classification.SeventeenCentral.Annular.o (j+1),Central.Classification.SeventeenCentral.Annular.sh t}:=by decide
    simpa only [Central.Classification.SeventeenCentral.SourceRods.row,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.ordinaryId,ite_eq_left j.isLt,show (sheet C).single=false from rfl,
      Bool.false_and,Bool.false_eq_true,ite_false,located,Option.getD_some,show (sheet C).ear.val=0 from rfl] using id j t
  rw [row];simp only [Finset.map_insert,Finset.map_singleton];exact original_outer C zero j t left right

theorem seam (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    (Central.Classification.SeventeenCentral.SourceRods.row (sheet C) ⟨17+t.val,by have b:=t.isLt;omega⟩).map (index C)∈D.labels.1 := by
  have early : ¬17+t.val<17:=by omega
  have mid : 17+t.val<27:=by have b:=t.isLt;omega
  have cell : ∀ t : Central.Classification.SeventeenCentral.Annular.ShellSlot,Central.Classification.SeventeenCentral.SourceRods.shellAt t.val=Central.Classification.SeventeenCentral.Annular.sh t ∧
      Central.Classification.SeventeenCentral.SourceRods.shellAt (t.val+1)=Central.Classification.SeventeenCentral.Annular.sh (t+1) ∧ (t.val+10-0)%10=t.val:=by decide
  have compare (x : Nat) : Central.Classification.SeventeenCentral.SourceRods.ownerAtCut (x:Int)=Central.Classification.SeventeenCentral.Annular.o (x:Slot):=by
    apply Fin.ext;change ((x:ℤ)%17).toNat%29=x%17;omega
  have endpoint : Central.Classification.SeventeenCentral.SourceRods.read (sheet C) (t.val + 1) = (cut C.cumulative C.pose (t.val + 1) : Int) :=
    read C t.succ
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_right early,ite_eq_left mid,Nat.add_sub_cancel_left,show (sheet C).single=false from rfl,
    show (sheet C).ear.val=0 from rfl,Bool.false_eq_true,ite_false,(cell t).1,(cell t).2.1,(cell t).2.2,endpoint,
    compare,Finset.map_insert,Finset.map_singleton,at_owner]
  exact true_seam C t

theorem central (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (i : Fin 12) :
    (Central.Classification.SeventeenCentral.SourceRods.row (sheet C) ⟨27+i.val,by have h:=i.isLt;omega⟩).map (index C)∈D.labels.1 := by
  have none : ¬27+i.val<17:=by omega
  have tail : ¬27+i.val<27:=by omega
  have row : Central.Classification.SeventeenCentral.SourceRods.row (sheet C) ⟨27+i.val,by have h:=i.isLt;omega⟩=
      (Central.Classification.SeventeenCentral.Network.faceAt C.key i).image Central.Classification.SeventeenCentral.Annular.inner:=by
    simp only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_right none,ite_eq_right tail,show (sheet C).shape=C.key from rfl,Nat.add_sub_cancel_left,
      Central.Classification.SeventeenCentral.Network.faceAt,Central.Classification.SeventeenCentral.Network.wordAt]
    apply Finset.image_congr;intro v _;exact (by decide : ∀ v : Fin 12,Central.Classification.SeventeenCentral.SourceRods.site (17+v.val)=Central.Classification.SeventeenCentral.Annular.inner v) v
  have term : Central.Classification.SeventeenCentral.Network.faceAt C.key i∈Central.Classification.SeventeenCentral.Catalog.unpack (Central.Classification.SeventeenCentral.Network.wordAt C.key):=by
    rw [←(Central.Classification.SeventeenCentral.Network.original_faces C.key).2];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have trueFace:=Finset.mem_image_of_mem (fun f : Finset (Fin 12)=>f.map (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose)) term
  rw [Central.Classification.SeventeenCentral.Network.wordAt, Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees] at trueFace
  rw [row,Finset.map_eq_image,Finset.image_image]
  change (Central.Classification.SeventeenCentral.Network.faceAt C.key i).image (fun x=>index C (Central.Classification.SeventeenCentral.Annular.inner x))∈_
  rw [show (fun x=>index C (Central.Classification.SeventeenCentral.Annular.inner x))=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose from funext (at_center C),←Finset.map_eq_image]
  exact (Finset.mem_filter.mp trueFace).1

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem zero_faces (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (empty : origins D hb=∅) (j : Fin 39) :
    (Central.Classification.SeventeenCentral.SourceRods.row (sheet C) j).map (index C)∈D.labels.1 := by
  by_cases initial : j.val<17
  · exact outer C empty ⟨j.val,initial⟩
  by_cases second : j.val<27
  · let t : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨j.val-17,by omega⟩
    have eq : (⟨17+t.val,by have b:=t.isLt;omega⟩:Fin 39)=j:=Fin.ext (by dsimp [t];omega)
    rw [←eq];exact seam C t
  · let i : Fin 12:=⟨j.val-27,by have b:=j.isLt;omega⟩
    have eq : (⟨27+i.val,by have b:=i.isLt;omega⟩:Fin 39)=j:=Fin.ext (by dsimp [i];omega)
    rw [←eq];exact central C i

theorem zero_network (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (empty : origins D hb=∅)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) :
    let b:=backwards C.cumulative.flip C.pose
    ∃ H : PhysicalDiagram (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.marks b mark) r,
      H.labels.1=D.labels.1 ∧ H.labels.2=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2 ∧
      ∃ A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C),A.label=index C ∧ Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) := by
  let b:=backwards C.cumulative.flip C.pose
  obtain ⟨H,faces,border⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.actual_diagram D L cap b
  obtain ⟨t,listed,arcs⟩:=ordered_arcs C
  let A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C):=⟨index C,t,border.symm ▸ listed,arcs,fun j=>faces.symm ▸ zero_faces C empty j⟩
  have L' : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  exact ⟨H,faces,border,A,rfl,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.draw A L'⟩

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
def fiveWords : List (Nat×Nat):=[(4084,440996944),(4085,323556432),(4138,306811984),(4216,440968272),(4217,323527760),(4271,438903888),(4274,424223824),(4277,292103248),(4298,306553936)]
def highWords : List (Nat×Nat):=[(809,323560520),(1559,441000584),(1918,323556488),(1960,306812040),(2024,323527816),(2081,323298440),(2096,438903944),(2097,321463432),(2100,424223880),(2101,306783368),(2103,409543816),(2104,292103304),(2105,174662792),(2108,319628424),(2111,304948360),(2115,172827784),(2223,306754696),(2269,290010248),(2357,306808456),(2908,306782920),(3036,306779336),(3113,290006216),(3565,441000976),(3566,323560464),(3569,308880400),(3724,441029200),(3805,441000528),(3820,307044944),(3838,440771152),(3850,306815568),(3938,306786896),(4030,441025616),(4084,440996944),(4085,323556432),(4087,426316880),(4088,308876368),(4099,307041360),(4123,440767568),(4124,323327056),(4127,308646992),(4135,321492048),(4138,306811984),(4216,440968272),(4217,323527760),(4220,308847696),(4231,307012688),(4233,292332624),(4247,442573904),(4260,440738896),(4261,323298384),(4262,543499344),(4264,308618320),(4265,411378768),(4271,438903888),(4272,321463376),(4274,424223824),(4275,306783312),(4277,292103248),(4281,304948304),(4283,290268240),(4289,425829456),(4295,321234000),(4298,306553936),(4301,436839504),(4304,304718928),(4306,290038864),(4307,302883920),(4325,439104592),(4352,306754640),(4375,306525264),(4381,304690256),(4433,321717840),(4542,306779728),(4601,306751056),(4622,306521680),(4627,304686672),(4750,441000080),(4868,440996496),(4869,323555984),(4917,306811536),(4959,440967824),(4960,323527312),(4963,308847248),(4973,307012240),(4992,440738448),(4993,323297936),(4996,308617872),(5002,438903440),(5003,321462928),(5005,424223376),(5006,306782864),(5007,409543312),(5011,304947856),(5023,306553488),(5028,304718480),(5070,306754192),(5087,306524816),(5114,440992912),(5165,440964240),(5179,307008656),(5190,440734864),(5191,323294352),(5194,308614288),(5197,438899856),(5198,321459344),(5200,424219792),(5201,306779280),(5202,409539728),(5217,306549904),(5225,440935568),(5240,440706192),(5244,308585616),(5247,438871184),(5248,321430672),(5249,424191120),(5250,306750608),(5251,409511056),(5256,440476816),(5261,438641808),(5262,321201296),(5263,423961744),(5264,409281680),(5265,436806800),(5266,422126736),(5267,407446672),(5623,440967768),(5635,440738392),(5639,438903384),(5640,424223320),(5675,440964184),(5685,440734808),(5689,438899800),(5690,424219736),(5699,440706136),(5702,438871128),(5703,424191064),(5705,438641752),(5747,440705688),(5749,438870680),(5913,440996937),(5914,323556425),(5922,307041353),(5940,306811977),(5965,440968265),(5973,307012681),(5981,440738889),(5984,308618313),(5986,438903881),(5987,321463369),(5988,424223817),(5989,306783305),(6050,440996489),(6051,323555977),(6053,308875913),(6077,440967817),(6078,323527305),(6080,308847241),(6086,307012233),(6095,440738441),(6096,323297929),(6098,308617865),(6101,438903433),(6102,321462921),(6103,424223369),(6104,306782857),(6105,292102793),(6107,304947849),(6108,290267785),(6112,306553481),(6115,304718473),(6127,306754185),(6134,306524809),(6136,304689801),(6143,440964233),(6149,440734857),(6150,323294345),(6152,308614281),(6154,438899849),(6155,321459337),(6156,424219785),(6157,306779273),(6171,306750601),(6192,306750545)]
def originalSamples : List (Nat×Nat×Nat×Nat×Nat):=[(0,0,68,4084,440996944),(1,0,223,809,323560520)]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
def records := Central.Classification.SeventeenCentral.Catalog.roots.filter (fun s=>decide (s.family<2))
def atShape (k : Fin 471) := records.filter (fun s=>decide (s.pattern=k.val))
def sourceWords (f : Nat) :=if f=0 then fiveWords else if f=1 then highWords else []
def digit (code : Nat) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := (code >>> (3*j.val))%8
def perm (shift : Central.Classification.SeventeenCentral.Annular.ShellSlot) (negative : Bool) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := if negative then shift-j else shift+j
def orientedCode (code : Nat) (shift : Central.Classification.SeventeenCentral.Annular.ShellSlot) (negative : Bool) :=
  (List.finRange 10).foldl (fun z j=>z+((digit code (perm shift negative j)) <<< (3*j.val))) 0
def exterior (f : Nat) := ((sourceWords f).flatMap (fun q=>(List.finRange 10).flatMap fun shift=>[false,true].map (orientedCode q.2 shift))).toFinset
def addressed (f : Nat) (g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat) : Bool :=
  (sourceWords f).any fun q=>(List.finRange 10).any fun s=>[false,true].any fun b=>decide (∀ j,g j=digit q.2 (perm s b j))
theorem receipt : records.length=111 ∧ (records.filter (fun s=>decide (s.family=0))).length=90 ∧
    (records.filter (fun s=>decide (s.family=1))).length=21 ∧
    (∀ k : Fin 471,(atShape k).length≤1) ∧ fiveWords.length=9 ∧ highWords.length=183 ∧
    (exterior 0).card=180 ∧ (exterior 1).card=3560 ∧
    originalSamples.all (fun q=>records.any fun r=>decide (r.family=q.1 ∧ r.unit=q.2.1 ∧ r.pattern=q.2.2.1 ∧
      (q.2.2.2.1,q.2.2.2.2)∈sourceWords r.family))=true := by native_decide

theorem lookup {f : Nat} {g : Central.Classification.SeventeenCentral.Annular.ShellSlot→Nat} (h : addressed f g=true) :
    ∃ q∈sourceWords f,∃ shift negative,∀ j,g j=digit q.2 (perm shift negative j) := by
  obtain ⟨q,mem,good⟩:=List.any_eq_true.mp h
  obtain ⟨a,_,good⟩:=List.any_eq_true.mp good
  obtain ⟨b,_,eq⟩:=List.any_eq_true.mp good
  exact ⟨q,mem,a,b,of_decide_eq_true eq⟩

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure Observed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.PricedWindows D Q hb cover where
  sourceRows : (origins D hb).card=0 →
    let C:=toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    let V:=C.cumulative;let p:=C.pose;let b:=backwards V.flip p
    cut V p 0=0 ∧ cut V p 10=17 ∧ (∀ t,width V p t≤5) ∧
    (∃ H : PhysicalDiagram (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.marks b mark) r,H.labels.1=D.labels.1 ∧ H.labels.2=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2 ∧
      ∃ A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C),A.label=index C ∧ Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A)) ∧
    ((atShape C.key).length≤1 ∧ records.length=111 ∧ (exterior 0).card=180 ∧ (exterior 1).card=3560) ∧
    ∀ s∈atShape C.key,addressed s.family (width V p)=true →
      s.pattern=C.key.val ∧ s∈Central.Classification.SeventeenCentral.Catalog.roots ∧ s.family<2 ∧ ∃ q∈sourceWords s.family,∃ a b,∀ j,
        cut V p (j.val+1)=cut V p j.val+digit q.2 (perm a b j) ∧
        Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose (Fin.castAdd 2 j)=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell V (sector V p j)))
theorem original_zero (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (seed : Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.PricedWindows D Q hb cover)) : Nonempty (Observed D Q hb cover) := by
  obtain ⟨P⟩:=seed;refine ⟨⟨P,?_⟩⟩;intro none
  let C:=P.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  let V:=C.cumulative;let p:=C.pose
  have blank:=Finset.card_eq_zero.mp none
  have full:=full_turn V p blank
  refine ⟨full.1,full.2,fun j=>(transparent V blank _).trans_le (P.zero none _),zero_network C blank L cap,
    ⟨receipt.2.2.2.1 C.key,receipt.1,receipt.2.2.2.2.2.2.1,receipt.2.2.2.2.2.2.2.1⟩,?_⟩
  intro s member pay
  obtain ⟨inTable,eq⟩:=List.mem_filter.mp member
  obtain ⟨root,tag⟩:=List.mem_filter.mp inTable
  obtain ⟨q,qm,a,b,lens⟩:=lookup pay
  refine ⟨of_decide_eq_true eq,root,of_decide_eq_true tag,q,qm,a,b,fun j=>⟨?_,?_⟩⟩
  · rw [step,Fin.cast_val_eq_self,lens j]
  · exact (at_center C (Fin.castAdd 2 j)).symm.trans (at_shell C j)

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
