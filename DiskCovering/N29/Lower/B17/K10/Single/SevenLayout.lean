module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenBank
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenBank
public import DiskCovering.N29.Lower.B17.K10.Single.PairPhysical

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
abbrev Slot:=Fin 10
def marked (mask:Nat) : Finset Slot := Finset.univ.filter (fun i=>mask.testBit i.val)
def reflected (b:Bool) (s:Slot) : Slot:=if b then 5-s else s
def marks (b:Bool) (mask:Nat) := (marked mask).image (reflected b)
def zeroFits (i:Slot) (b:Bool) (s:Book) := decide (marks b s.zeros={i} ∧ s.ordinary=0)
def normalFits (v:Finset Slot) (b:Bool) (s:Book) := decide (s.zeros=0 ∧ (marks b s.ordinary).Nonempty ∧ marks b s.ordinary⊆v)

theorem catalogue : (∀ i:Slot,bank.any (fun s=>zeroFits i false s || zeroFits i true s)=true) ∧
    ∀ v∈(Finset.univ : Finset Slot).powersetCard 3,
      bank.any (fun s=>normalFits v false s || normalFits v true s)=true := by native_decide

theorem zero_event (i:Slot) : ∃ s∈bank,∃ b:Bool,zeroFits i b s=true := by
  obtain ⟨s,mem,h⟩:=List.any_eq_true.mp (catalogue.1 i)
  rcases Bool.or_eq_true_iff.mp h with l|r
  · exact ⟨s,mem,false,l⟩
  · exact ⟨s,mem,true,r⟩

theorem ordinary_event (v:Finset Slot) (enough:3≤v.card) :
    ∃ s∈bank,∃ b:Bool,normalFits v b s=true := by
  obtain ⟨t,sub,ct⟩:=Finset.exists_subset_card_eq enough
  obtain ⟨s,mem,h⟩:=List.any_eq_true.mp (catalogue.2 t (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ct⟩))
  have monotone (b:Bool) (ok:normalFits t b s=true) : normalFits v b s=true:=by
    obtain ⟨z,ne,mask⟩:=of_decide_eq_true ok
    exact decide_eq_true ⟨z,ne,mask.trans sub⟩
  rcases Bool.or_eq_true_iff.mp h with l|r
  · exact ⟨s,mem,false,monotone false l⟩
  · exact ⟨s,mem,true,monotone true r⟩

theorem discharge (s:Book) (mem:s∈bank) (v:Node→Point) (actual:∀ l∈s.lines,l.1.holds v) : False :=
  impossible s (List.all_eq_true.mp bank_ok s mem) v actual

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear Zero.Classification.SeventeenTen.FanLength.ZeroSource Geometry.Basic.OrthogonalPhase
open scoped Classical Fin.NatCast

theorem only_sevens : ∀ k:Cell,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=7 → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=7 → k=470 := by native_decide

def shellAt (swap rev:Bool) (j:Slot):Slot:=(if swap then 5 else 0)+(if rev then 3-j else j)
def sideAt (swap rev:Bool) (j:Slot):Slot:=if rev then shellAt swap rev (j+1) else shellAt swap rev j
def siteAt (swap rev:Bool) (i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node:=
  if i.val<10 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ownerNode (sideAt swap rev (i.val:Nat))
  else if i.val<20 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.shellNode (shellAt swap rev (i.val-10:Nat))
  else if i.val=20 then DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.coreNode (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.nearLabel swap) else DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.coreNode (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.farLabel swap)
def rotated {α} (a b:Trio α) : Prop :=
  a=b ∨ a=(b.2.1,b.2.2,b.1) ∨ a=(b.2.2,b.1,b.2.1)
instance {α} [DecidableEq α] (a b:Trio α) : Decidable (rotated a b):=by unfold rotated;infer_instance
def reverse {α} (r:Bool) (t:Trio α) := if r then (t.1,t.2.2,t.2.1) else t
def namedAt (swap rev:Bool) (i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face) :=
  reverse rev (lift3 (siteAt swap rev) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 i))
def faceAt (swap rev:Bool) (i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face :=
  ((List.finRange 22).find? (fun j=>decide (rotated (namedAt swap rev i) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 j)))).getD 0

theorem labels :
    (∀ b r:Bool,Function.Bijective (faceAt b r) ∧ ∀ f,rotated (namedAt b r f) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 (faceAt b r f))) ∧
    (∀ b r j,faceAt b r (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceSide j)=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceSide (sideAt b r j)) ∧
    (∀ b r j,∀ f:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Core,(Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈edges (corner 470 f) →
      let i:=sideAt b r j;let g:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Core:=(faceAt b r (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceCore f)).val
      (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (i+1))∈edges (corner 470 g) ∧ (10∈verts (corner 470 g) ∨ 11∈verts (corner 470 g))) :=
  by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

def sites (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (rev:Bool) (i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node) :=
  Geometry.Basic.OrthogonalPhase.reflected rev (W.V (siteAt W.swap rev i))
def face (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (rev:Bool) (f:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face) :=
  Geometry.Basic.OrthogonalPhase.reflected rev (W.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.faceNode (faceAt W.swap rev f)))
def crossing (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (rev:Bool) (i:Slot) :=
  Geometry.Basic.OrthogonalPhase.reflected rev (W.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode (sideAt W.swap rev i)))

private theorem effect (b:Bool) (V:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node→Point) (t:Trio DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node) :
    value (fun i=>Geometry.Basic.OrthogonalPhase.reflected b (V i)) t=value V (reverse b t):=by
  cases b <;> dsimp [value,reverse,Geometry.Basic.OrthogonalPhase.reflected,reflect,orient,cross,vsub]; ring

theorem area (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (key:C.key=470) (b:Bool) (f:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face) :
    value (sites W b) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f)=DiskCovering.N29.Lower.Classification.OriginalArea.area W.T d (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.originalFace C (faceAt W.swap b f)).val:=by
  let t:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f
  have eq : value (sites W b) t=value W.V (namedAt W.swap b f):=by
    change value (fun i=>Geometry.Basic.OrthogonalPhase.reflected b ((fun i=>W.V (siteAt W.swap b i)) i)) t=_
    rw [effect];cases b <;> rfl
  rw [eq,←W.area,key]
  rcases (labels.1 W.swap b).2 f with same|once|twice
  · rw [same]
  · rw [once];dsimp [value,orient,cross,vsub];ring
  · rw [twice];dsimp [value,orient,cross,vsub];ring

theorem bounds (W:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (key:C.key=470) (b:Bool) (f:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Face)
    (i:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node) (mem:i∈verts (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f)) :
    sqDist (face W b f) (sites W b i)≤1 := by
  have mapped : siteAt W.swap b i∈verts (namedAt W.swap b f):=by
    change _∈verts (reverse b (lift3 _ _))
    rcases (show i=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f).1 ∨ i=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f).2.1 ∨ i=(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named 470 f).2.2 by simpa [verts] using mem) with h|h|h <;>
      cases b <;> simp [reverse,lift3,verts,h]
  have real : siteAt W.swap b i∈verts (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.named C.key (faceAt W.swap b f)):=by
    rw [key]
    rcases (labels.1 W.swap b).2 f with h|h|h <;> rw [h] at mapped <;> simp only [verts,Finset.mem_insert,Finset.mem_singleton] at mapped ⊢ <;> tauto
  simpa only [face,sites,Geometry.Basic.OrthogonalPhase.reflected_distance] using (W.legs (faceAt W.swap b f) _ real).1

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
