module

public import DiskCovering.N30.Lower.B17.Base16.Geometry136
meta import DiskCovering.N30.Lower.B17.Base16.Geometry136
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced minimum_price physical)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped Fin.NatCast
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

theorem impossible (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C : MinimumCell M w) : C.band≠.eight:=by
  intro eight
  obtain ⟨K⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.actual M hb S C eight
  obtain ⟨T⟩:=original_sides M C eight K hb S
  have only:=(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo.sole_site M C eight K hn hb S).1
  obtain ⟨y,p,inner,hp,⟨F⟩⟩:=physical M C eight K hn hb S
  let D:=(original M).val
  let k:=C.inside+1
  let mode:=chosenMode k p
  have count : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  let z:=coords M C eight K count y F
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count
  let r:=optimalRadius M.count
  have h:=minimum_price M hb S C
  have width : C.inside=3 ∨ C.inside=4:=by
    simp only [Priced,eight,reduceCtorEq,false_and,false_or,true_and] at h
    rcases h with h|h <;> omega
  have size : k=4 ∨ k=5:=by dsimp [k];omega
  have pin_at (i : Fin 16) : sqNorm (z (pin i.val))=1:=by
    have low : (pin i.val).val<40:=by change (i.val%16)%96<40;omega
    rw [show z (pin i.val)=v (pin i.val) from near M C eight K count y F _ low]
    dsimp only [v]
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.pin_position,pin_unit]
  have zero : sqNorm (z (pin 0))=1:=pin_at 0
  have unit : sqNorm (z (reversedNode k p (pin 0)))=sqNorm (z (pin 0)):=by
    rw [zero]
    have q : reversedNode k p (pin 0)=pin ((k+1:ℕ):Fin 16).val:=by
      change node ((k+17-0)%16)=node (((k+1)%16)%16)
      simp only [Nat.mod_mod,Nat.sub_zero]
      exact congrArg node (by omega)
    rw [q]
    exact pin_at _
  have small : smallTerms objective=true:=by native_decide
  have fund : 8*(floorCap:ℝ)≤valuation z objective:=by
    rw [agree_below z v objective (near M C eight K count y F) small]
    exact chart_floor M count (C.first.cast count) false (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.spill M C eight K)
  apply forbidden size p hp z r (by dsimp [r];linarith only [M.above_fifth]) (radius_bound M).le unit fund
  intro b mem
  change b∈basePrices k mode++capRods k p++(if mode=7 then reflectedRods (k-1) else []) at mem
  rcases List.mem_append.mp mem with initial|mirrors
  · rcases List.mem_append.mp initial with basis|caps
    · exact on_base M C eight K count y F width basis (base_paid M C eight K count hn hb S width T mode b basis)
    · exact cap_fees M C eight K count y F width hp b caps
  · by_cases used : mode=7
    · exact mirror_fees M C eight K count y F T size hp used only inner b
        (by simpa only [ite_eq_left used,k,Nat.add_sub_cancel] using mirrors)
    · simp [used] at mirrors

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
open scoped Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {row : Fin 73}
variable (U : Window W rev (key row)) (hb : (((original M).val).B)=16)
local notation "Z" => z M K W U hb
local notation "r" => optimalRadius M.count

theorem rim_switch (t : Fin 16) :
    let seed:=(((original M).val).boundary.next) C.first
    let o:=pinIndex (a:=seed) rev hb t
    (if rev then ownerIndex (a:=seed) rev hb t else ownerIndex (a:=seed) rev hb (t-1))=o ∧
    (if rev then ownerIndex (a:=seed) rev hb (t-1) else ownerIndex (a:=seed) rev hb t)=(((original M).val).boundary.next) o:=by
  let D:=(original M).val
  have adv (o : Fin (((original M).val).B)) : Fin.cast hb ((((original M).val).boundary.next) o)=Fin.cast hb o+1:=by
    rw [←show path D o 1=(((original M).val).boundary.next) o from Classification.ShortCaps.path_step D o 0]
    simpa using owner_phase (D:=D) hb o 1
  cases rev <;> constructor
  · apply (finCongr hb).injective;change Fin.cast hb _=Fin.cast hb _
    simp only [ownerIndex,pinIndex,Bool.false_eq_true,ite_false,Fin.cast_cast,Fin.cast_eq_self];ring
  · apply (finCongr hb).injective;change Fin.cast hb _=Fin.cast hb _
    simp only [ownerIndex,pinIndex,Bool.false_eq_true,ite_false,adv,Fin.cast_cast,Fin.cast_eq_self];ring
  · apply (finCongr hb).injective;change Fin.cast hb _=Fin.cast hb _
    simp only [ownerIndex,pinIndex,ite_true,Fin.cast_cast,Fin.cast_eq_self]
  · apply (finCongr hb).injective;change Fin.cast hb _=Fin.cast hb _
    simp only [ownerIndex,pinIndex,ite_true,adv,Fin.cast_cast,Fin.cast_eq_self];ring

theorem original_tie (o : Fin (((original M).val).B)) : sqDist (originalPin M o) (originalCenter M ((((original M).val).boundary.owner) o))=
    sqDist (originalPin M o) (originalCenter M ((((original M).val).boundary.owner) ((((original M).val).boundary.next) o))):=by
  let a:=(((original M).val).boundary.owner) o
  let b:=(((original M).val).boundary.owner) ((((original M).val).boundary.next) o)
  have tie : sqDist ((scaled M).q o) ((scaled M).c a)=sqDist ((scaled M).q o) ((scaled M).c b):=
    le_antisymm (tip_nearest M (.inr (o,false)) b) (tip_nearest M (.inr (o,true)) a)
  change sqDist (originalPin M o) (originalCenter M a)=sqDist (originalPin M o) (originalCenter M b)
  rw [←world_pin M o,←world_site M a,←world_site M b]
  simp only [world,sqDist_scale,tie]

def leftLeg (t : Fin 16) : Vec:=distVec t.val (16+(t-1).val)
def rightLeg (t : Fin 16) : Vec:=distVec t.val (16+t.val)

theorem circle_legs (array : Site→Point)
    (pins : ∀ j : ℕ,array (pin j)=outerPin M C hb rev (j:Fin 16))
    (owners : ∀ j : ℕ,array (own j)=placed M rev (outerSite M C hb rev (j:Fin 16))) {S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w} (A : Anchors M w) (hB : M.diagram.B=16) (hn : M.diagram.m=30)
    (two : C.inside=2) (t : Fin 16) :
    valuation array (formRod (leftLeg t))=valuation array (formRod (rightLeg t)) ∧
    (t.val∉cap.loose → valuation array (formRod (rightLeg t))=8*r^2):=by
  let D:=(original M).val
  let seed:=D.boundary.next C.first
  let o:=pinIndex (a:=seed) rev hb t
  let x:=originalPin M o
  let a:=originalCenter M ((((original M).val).boundary.owner) o)
  let b:=originalCenter M ((((original M).val).boundary.owner) ((((original M).val).boundary.next) o))
  have T:=rim_switch M (C:=C) (rev:=rev) hb t
  have leg (j : Fin 16) : valuation array (formRod (distVec t.val (16+j.val)))=
      8*sqDist x (originalCenter M (outerSite M C hb rev j)):=by
    rw [distVec,distance,show node t.val=pin t.val from by simp [pin,Nat.mod_eq_of_lt t.isLt],
      show node (16+j.val)=own j.val from by simp [own,Nat.mod_eq_of_lt j.isLt],pins,owners]
    simp only [Fin.cast_val_eq_self,outerPin,placed,reflect_dist,Int.cast_ofNat];rfl
  have strict (fixed : t.val∉cap.loose) (bit : Bool) :
      sqDist x (originalCenter M (Classification.MinimumWeights.site (.inr (o,bit))))=r^2:=by
    let k:Fin 16:=if rev then 3-t else t-1
    have choose : ∀b : Bool,∀i : Fin 16,i.val∉cap.loose → 3≤(if b then (3:Fin 16)-i else i-1).val:=by decide +kernel
    have dir : o=path D seed k.val:=by
      apply (finCongr hb).injective
      change Fin.cast hb (pinIndex (a:=seed) rev hb t)=Fin.cast hb (path D seed k.val)
      rw [owner_phase,pinIndex,Fin.cast_cast,Fin.cast_eq_self,Fin.cast_val_eq_self]
      cases rev <;> dsimp [k] <;> ring
    have pos:=positive_at M C hB hn S A two k.val (choose rev t fixed) k.isLt dir
    have pair:=end_sides_of_unique M S.pins.balanced o pos (by omega : 2≤(((original M).val).B)) (fun _ h=>A.injective h)
    have one : sqDist ((scaled M).q o) ((scaled M).c (Classification.MinimumWeights.site (.inr (o,bit))))=1:=by
      cases bit <;> first | exact pair.1 | exact pair.2.1
    change sqDist (originalPin M o) (originalCenter M _)=_
    rw [←world_pin,←world_site]
    simp only [world,sqDist_scale,one,mul_one]
  have equal : sqDist x a=sqDist x b:=original_tie M o
  unfold leftLeg rightLeg
  rw [leg,leg]
  simp only [outerSite]
  cases rev
  · change ownerIndex (a:=seed) false hb (t-1)=o ∧ ownerIndex (a:=seed) false hb t=(((original M).val).boundary.next) o at T
    rw [T.1,T.2]
    exact ⟨congrArg (8*·) equal,fun h=>congrArg (8*·) (strict h true)⟩
  · change ownerIndex (a:=seed) true hb t=o ∧ ownerIndex (a:=seed) true hb (t-1)=(((original M).val).boundary.next) o at T
    rw [T.1,T.2]
    exact ⟨congrArg (8*·) equal.symm,fun h=>congrArg (8*·) (strict h false)⟩

theorem both {S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w} (A : Anchors M w) (hB : M.diagram.B=16) (hn : M.diagram.m=30)
    (two : C.inside=2) (t : Fin 16) :
    valuation Z (formRod (leftLeg t))=valuation Z (formRod (rightLeg t)) ∧
    (t.val∉cap.loose → valuation Z (formRod (rightLeg t))=8*r^2):=
  circle_legs M (C:=C) (rev:=rev) hb Z (pin_coord M K W U hb) (owner_coord M K W U hb) (S:=S) A hB hn two t

theorem pin_cases : pinRods.all (fun p=>(List.finRange 16).any (fun t=>
    decide (p.1=t.val ∧ (p.2=leftLeg t ∨ p.2=rightLeg t))))=true:=by native_decide

theorem fixed_leg (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16)
    (hn : M.diagram.m=30) (two : C.inside=2) (p : ℕ×Vec) (hp : p∈pinRods) (ok : p.1∉cap.loose) :
    valuation Z (formRod p.2)=8*r^2:=by
  obtain ⟨t,_,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp pin_cases p hp)
  obtain ⟨eq,left|right⟩:=of_decide_eq_true h
  · obtain ⟨same,h⟩:=both M K W U hb (S:=S) A hB hn two t
    rw [left,same];exact h (eq ▸ ok)
  · rw [right];exact (both M K W U hb (S:=S) A hB hn two t).2 (eq ▸ ok)

theorem equal_tie (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16)
    (hn : M.diagram.m=30) (two : C.inside=2) (j : ℕ) (small : j∈[1,2,3]) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits Z r (tie j):=by
  have live : ∀j : ℕ,j∈[1,2,3] → ∃ t : Fin 16,
      distVec j (16+(j-1))=leftLeg t ∧ distVec j (16+j)=rightLeg t:=by
    intro j h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> first | exact ⟨1,rfl,rfl⟩ | exact ⟨2,rfl,rfl⟩ | exact ⟨3,rfl,rfl⟩
  obtain ⟨t,l,rr⟩:=live j small
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,tie,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
  change valuation Z (formRod (distVec j (16+(j-1)))++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg (formRod (distVec j (16+j))))=8*(0+r^2*0)
  dsimp only [valuation];rw [value_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg,value_scale]
  change valuation Z (formRod (distVec j (16+(j-1))))+(-1:ℤ)*valuation Z (formRod (distVec j (16+j)))=8*(0+r^2*0)
  rw [l,rr,(both M K W U hb (S:=S) A hB hn two t).1]
  simp only [Int.cast_neg,Int.cast_one];ring

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
