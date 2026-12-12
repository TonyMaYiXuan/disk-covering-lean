module

public import DiskCovering.N30.Lower.B17.Base16.Geometry141
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev)
variable (hb : (((original M).val).B)=16)
def data := interior M (sixChunk M K) ⟨[],[]⟩
def z := circleChart M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (data M K)
local notation "array" => z M K hb

theorem pin_coord (j : ℕ) : array (pin j)=SixRing.Bank.outerPin M C hb rev (j:Fin 16):=by
  have slot : pin j=pin ((j:Fin 16)).val:=by change node (j%16)=node ((j%16)%16);rw [Nat.mod_mod]
  rw [slot,z,on_pin,physicalPin,SixRing.Bank.pin_label];rfl

theorem owner_coord (j : ℕ) : array (own j)=placed M rev (SixRing.Bank.outerSite M C hb rev (j:Fin 16)):=by
  let a₀:=(((original M).val).boundary.next) C.first
  let i:Fin 16:=j
  have slot : own j=own i.val:=by change node (16+j%16)=node (16+(j%16)%16);rw [Nat.mod_mod]
  rw [slot,z,owner_at]
  apply congrArg (fun k=>reflect rev (originalCenter M ((((original M).val).boundary.owner) k)))
  change (if rev then idx M hb _ rev i else idx M hb _ rev (i+1))=SixRing.Bank.ownerIndex (a:=a₀) rev hb i
  rw [SixRing.Bank.pin_label,SixRing.Bank.pin_label]
  cases rev
  · change Fin.cast hb.symm (Fin.cast hb a₀+(i+1)-1)=Fin.cast hb.symm (Fin.cast hb a₀+i)
    congr 1;abel
  · rfl

theorem read_owner (j k : ℕ) (hit : (if rev then 3-(j:Fin 16) else j)=(k:Fin 16)) :
    array (own j)=reflect rev (point M C k):=by
  let D:=(original M).val
  let a₀:=D.boundary.next C.first
  rw [owner_coord]
  apply congrArg (fun a=>reflect rev (originalCenter M ((((original M).val).boundary.owner) a)))
  apply (finCongr hb).injective
  change Fin.cast hb (SixRing.Bank.ownerIndex (a:=a₀) rev hb (j:Fin 16))=Fin.cast hb (path D a₀ k)
  rw [SixRing.Bank.owner_phase]
  unfold SixRing.Bank.ownerIndex
  rw [Fin.cast_cast,Fin.cast_eq_self,←hit]
  cases rev
  · simp
  · simp;ring

theorem read_pin (j k : ℕ) (hit : (if rev then 3-(j:Fin 16) else (j:Fin 16)-1)=(k:Fin 16)) :
    array (pin j)=reflect rev (knot M C k):=by
  let D:=(original M).val
  let a₀:=D.boundary.next C.first
  rw [pin_coord]
  apply congrArg (fun a=>reflect rev (originalPin M a))
  apply (finCongr hb).injective
  change Fin.cast hb (SixRing.Bank.pinIndex (a:=a₀) rev hb (j:Fin 16))=Fin.cast hb (path D a₀ k)
  rw [SixRing.Bank.owner_phase]
  unfold SixRing.Bank.pinIndex
  rw [Fin.cast_cast,Fin.cast_eq_self,←hit]
  cases rev <;> (simp;ring)

theorem nucleus (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (two : C.inside=2) :
    Wired M array cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face] ∧
      PathMap M C rev array cap:=by
  let d:=Description.marked 0 rev
  let a:=SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb
  let x:=sixChunk M K
  let y:Chunk M:=⟨[],[]⟩
  have room : 32+(book M x y).length≤96:=by change 32+8≤96;decide
  have slot:=first_slots M hb a rev x y room
  have ft:=all_tips M hb a rev x y room
  have tips : Tips M array rev 37 x.caps:=by
    intro j u tagged
    exact ft j u (by change (x.caps++[])[j]?=some u;simpa using tagged)
  have read:=original_reading M hb C.first (afterPin M C.first d.actualShift) d rfl
  have rim:=(whole_rims M hb read (data M K)).1
  have outer (j : Fin 4) : array (node (16+0+j.val))=placed M rev (sixSite (original M).val P rev ⟨j.val,by omega⟩):=by
    rw [six_site M P rev j,show node (16+0+j.val)=own (0+j.val) by simp [own,Nat.mod_eq_of_lt (by have :=j.isLt;omega : j.val<16)]]
    exact rim.owners j.val j.isLt
  exact ⟨six_wired M K _ 0 32 37 outer slot tips,six_path M hB S two K 0 32 (by decide) rim slot⟩

theorem rim_legs (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16) (hn : M.diagram.m=30)
    (two : C.inside=2) (v : Vec) (hv : v∈fixed) :
    valuation array (formRod v)=8*(optimalRadius M.count)^2:=by
  have checked : fixed.all (fun x=>(List.finRange 16).any fun i=>decide (i.val∉SixRing.Bank.cap.loose ∧
      (x=SixRing.Bank.leftLeg i ∨ x=SixRing.Bank.rightLeg i)))=true:=by decide +kernel
  obtain ⟨j,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp checked v hv)
  obtain ⟨n,eq⟩:=of_decide_eq_true hit
  have row:=SixRing.Bank.circle_legs M (C:=C) (rev:=rev) hb array (pin_coord M K hb) (owner_coord M K hb) A hB hn two j (S:=S)
  rcases eq with rfl|rfl
  · exact row.1.trans (row.2 n)
  · exact row.2 n

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
