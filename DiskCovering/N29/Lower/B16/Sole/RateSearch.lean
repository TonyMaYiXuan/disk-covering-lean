module

public import DiskCovering.N29.Lower.B16.Sole.MixedExit
public import DiskCovering.N29.Lower.B16.Sole.FanSweep

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
open Exact.Interval Geometry.Circle.HarmonicCapTree B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan

def indexAt (S : Bounds) (n : ℕ) :=
  let a:=(midpoint S-(q-3))*(n-1)/(49/10-(q-3))
  (a.num/(a.den:ℤ)).toNat
def readAt (a : Array Seed) (S : Bounds) (d : ℤ) : Seed :=
  let i:=((indexAt S a.size:ℤ)+d).toNat
  a[min (a.size-1) i]?.getD (0,0)

def candidates (g : Fin 4) (S : Bounds) : List Seed :=
  let base:=ordinary.get g
  let extra:=extraRates.get g
  let left:=if extra.isEmpty then [] else ([0,1,-1]:List ℤ).map (readAt extra S)
  let both:=left++([0,1,-1,2,-2,3,-3,4,-4,5,-5]:List ℤ).map (readAt base S)
  let saturated:=if q-1≤S.hi then both.map (fun (a,_) => (a,65)) else []
  let three:=if g=3 then [(330,0),(400,22),(400,39)] else []
  (both++saturated++three).eraseDups

def anglesAt (p : Rates) (S U : Bounds) :=
  let d := DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan.separation S U
  if 2 < d then 0
  else (if p.lam == 0 then 0 else p.lam * proposeAngleApprox (handCos U)) +
       (if p.nu == 0 then 0 else p.nu * proposeAngleApprox (d / 2))

def preview (p : Rates) (S : Bounds) : ℚ :=
  let l:=max ownerRange.lo (S.lo-2)
  let h:=min ownerRange.hi (S.hi+2)
  (List.range 33).foldl (fun t i=>let v:=l+(h-l)*i/32; max t (anglesAt p S ⟨v,v⟩)) 0

/-- The probes control work only. Every resulting common middle price is
rechecked against the entire owner interval by checkStrip. -/
def envelope (p : Rates) (S U : Bounds) (hint : ℚ) : Nat→ℚ
  | 0=>anglesAt p S U
  | k+1=>if 2<separation S U then 0 else
    let upper:=anglesAt p S U
    let m:=midpoint U
    let estimate:=max hint (max (anglesAt p S ⟨U.lo,U.lo⟩) (max (anglesAt p S ⟨m,m⟩) (anglesAt p S ⟨U.hi,U.hi⟩)))
    if upper≤estimate+1/50000 then upper else max (envelope p S (leftHalf U) hint k) (envelope p S (rightHalf U) hint k)

def propose (seed : Seed) (g : Fin 4) (S : Bounds) : Rates :=
  let p : Rates:=⟨(seed.1:ℚ)/100,(seed.2:ℚ)/100,0⟩
  let M:=if g=1 then p.lam*hand+p.nu*piHi/2 else envelope p S ownerRange (preview p S) 15
  {p with mid:=M}

def direct (g : Fin 4) (S : Bounds) (endDepth midDepth : ℕ) :=
  (candidates g S).any (fun p =>checkStrip (propose p g S) g S endDepth midDepth)

def covered (g : Fin 4) (S : Bounds) (ds dm : ℕ) : Nat → Bool
  | 0=>direct g S ds dm
  | k+1=>direct g S ds dm || (covered g (leftHalf S) ds dm k && covered g (rightHalf S) ds dm k)

theorem direct_tree {g : Fin 4} {S : Bounds} {ds dm : ℕ} (ok : direct g S ds dm=true) :
    ∃ tree : ProofTree,test g S tree=true := by
  obtain ⟨p,_,hit⟩:=List.any_eq_true.mp ok
  exact ⟨.leaf (propose p g S) ds dm,hit⟩

theorem covered_tree {g : Fin 4} {S : Bounds} {ds dm : ℕ} (h : ℕ) (ok : covered g S ds dm h=true) :
    ∃ tree : ProofTree,test g S tree=true := by
  induction h generalizing S with
  | zero=>exact direct_tree ok
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with finished|both
    · exact direct_tree finished
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
    obtain ⟨a,A⟩:=ih l
    obtain ⟨b,B⟩:=ih r
    exact ⟨.split a b,Bool.and_eq_true_iff.mpr ⟨A,B⟩⟩

def pay (g : Fin 4) (i : Fin 650) :=
  if g=0 ∨ ¬active g i ∨ (g=3 ∧ i=90) then true else covered g (needed g i) 32 27 15

theorem from_slots (slots : ∀ g i,pay g i=true) : Missing := by
  intro g gn i act other
  have raw:=slots g i
  have live : ¬(g=0 ∨ ¬active g i ∨ (g=3 ∧ i=90)):=by
    rintro (z|off|⟨a,b⟩)
    · exact gn z
    · exact off act
    · rcases other with e|e
      · exact e a
      · exact e b
  rw [pay,ite_eq_right live] at raw
  exact covered_tree 15 raw
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search

def familyCheck (g : Fin 4) := decide (∀ i : Fin 650,pay g i=true)

def shardCheck (g : Fin 4) (k : Fin 16) :=
  decide (∀ i : Fin 650,i.val%16=k.val → pay g i=true)

theorem familyCheck_of_shards (g : Fin 4)
    (h : ∀ k : Fin 16,shardCheck g k=true) : familyCheck g=true := by
  unfold familyCheck
  refine decide_eq_true (fun i=>?_)
  have hk : shardCheck g ⟨i.val%16,Nat.mod_lt _ (by decide)⟩=true:=h _
  unfold shardCheck at hk
  exact of_decide_eq_true hk i rfl

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep.Search
