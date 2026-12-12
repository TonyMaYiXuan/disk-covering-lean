module

public import DiskCovering.N30.Lower.B17.FullStars.Chords.FullStarChordUpper
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.BoundarySound

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Boundary DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open B18.K9.Shell.Ears.TwoEars.Fan.Double (Box Fits)
open Chords.FullStarChordSlabs (Row markedRow)
open scoped Classical

inductive Kind where
| ordinary | nearLeft | nearRight | cut
deriving DecidableEq, Repr, Inhabited

def isCut (mode:Kind):Bool:=decide (mode=Kind.cut)
noncomputable def fee (x:ℝ):ℝ:=min (3/4) (max 0 (x-((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1)))
def feeQ (x:ℚ):ℚ:=min (3/4) (max 0 (x-(Classification.B17Profile.Switch.SeventeenProfile.q-1)))
noncomputable def tip (mode:Kind) (x y:ℝ):ℝ:=(marked.endpoint/100000:ℝ)*match mode with
  | .ordinary=>0 | .nearLeft=> -fee x | .nearRight=> -fee y | .cut=>fee x+fee y
def tipMax (mode:Kind) (r:Box):ℚ:=(marked.endpoint/100000:ℚ)*match mode with
  | .ordinary=>0 | .nearLeft=> -feeQ r.x | .nearRight=> -feeQ r.y | .cut=>feeQ r.X+feeQ r.Y

def trimmed (mode:Kind) (r:Box):Box:=
  let cap := DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.footHi r.x r.X+DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.footHi r.y r.Y+(if isCut mode then 0.44 else 0)
  {r with T := min r.T cap}
def signed (l:Bool):ℚ:=if l then (marked.mark:ℚ)/100000 else 0
structure Slab where
  lo : ℚ
  hi : ℚ
  cap : ℚ
  deriving Inhabited

/-- The 192 intervals use one common evaluation of the 385 by 97 supporting grid. -/
def prepare (R:Row):Vector Slab 192:=
  let D:=Chords.FullStarChordSlabs.degrees R
  let fee:=Chords.FullStarChordSlabs.hPenalty R+Chords.FullStarChordSlabs.tPenalty R
  let atTick (j:Fin 193):ℚ:=
    (max (D.get ⟨j.val,by omega⟩) (D.get ⟨384-j.val,by omega⟩):ℚ)/Faces.FullFaceGrid.unit+fee
  Vector.ofFn fun i=>
    let l:=Chords.FullStarChordUpper.first i
    let u:=Chords.FullStarChordUpper.last i
    ⟨(Chords.FullStarChordUpper.coord l).1,(Chords.FullStarChordUpper.coord u).2,max (atTick l) (atTick u)⟩
def rangeFare (S:Vector Slab 192) (L U:ℚ):ℚ:=
  (List.finRange 192).foldl (fun a i=>let s:=S.get i
    if L≤s.hi ∧ s.lo≤U then max a s.cap else a) (-100)

theorem prepared (R:Row):rangeFare (prepare R)=Chords.FullStarChordUpper.fare R:=by
  funext L U
  simp only [rangeFare,prepare,Exact.Certificate.FiniteTable.vector_get_ofFn,Chords.FullStarChordUpper.fare,
    Chords.FullStarChordUpper.available,decide_eq_true_eq,Chords.FullStarChordSlabs.quote,
    Chords.FullStarChordSlabs.folded,Int.cast_max,add_assoc]

def amountFor (estimate:ℚ→ℚ→ℚ) (mode:Kind) (l u:Bool) (cost:ℚ) (r:Box):B18.K9.Shell.Ears.NinePath.Ring.Boundary.Price:=
  ⟨(marked.turn:ℚ)/100000,signed l,signed u,0,cost-tipMax mode r-estimate (near r) (far r)⟩
abbrev amountDue (m:Kind) (R:Row):=amountFor (Chords.FullStarChordUpper.fare R) m
def payable (estimate:ℚ→ℚ→ℚ) (mode:Kind) (l u:Bool) (cost:ℚ) (r:Box):Bool:=
  decide (r.T<r.t) || B18.K9.Shell.Ears.NinePath.Ring.Boundary.leaf (isCut mode) (amountFor estimate mode l u cost r) r
abbrev accepted (m:Kind) (R:Row):=payable (Chords.FullStarChordUpper.fare R) m

def axis (r:Box):Fin 3:=if 8*(r.T-r.t)≥max (r.X-r.x) (r.Y-r.y) then 0 else if r.X-r.x≥r.Y-r.y then 2 else 1

def traverse (estimate:ℚ→ℚ→ℚ) (mode:Kind) (l u:Bool) (cost:ℚ):ℕ→Box→Bool
  | 0,r=>decide (DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.x r.X ∧ DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.y r.Y) &&
      payable estimate mode l u cost (trimmed mode r)
  | n+1,r=>
    let c:=trimmed mode r
    decide (DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.x r.X ∧ DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.y r.Y) &&
      (payable estimate mode l u cost c ||
        (traverse estimate mode l u cost n (c.children (axis c)).1 && traverse estimate mode l u cost n (c.children (axis c)).2))

abbrev visit (mode:Kind) (R:Row):=traverse (Chords.FullStarChordUpper.fare R) mode
def check (mode:Kind) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (l u:Bool) (cost:ℚ):Bool:=
  decide (signed u≤signed l) && visit mode (markedRow k l u) l u cost 48 (box (isCut mode) false false)
def fastCheck (mode:Kind) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (l u:Bool) (cost:ℚ):Bool:=
  let curve:=prepare (markedRow k l u)
  decide (signed u≤signed l) && traverse (rangeFare curve) mode l u cost 48 (box (isCut mode) false false)
@[csimp] theorem check_prepared:check=fastCheck:=by
  funext m k l r c
  simp only [check,fastCheck,visit,prepared]

noncomputable section
private theorem fee_mono:Monotone fee:=by
  intro a b h;exact min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _))
private theorem fee_cast (v:ℚ):fee (v:ℝ)=(feeQ v:ℝ):=by unfold fee feeQ;push_cast;rfl

theorem tip_bound (m:Kind) (r:Box) {x y g:ℝ} (fit:Fits r x y g):tip m x y≤(tipMax m r:ℝ):=by
  have xl:=fee_mono fit.1.1;have xu:=fee_mono fit.1.2
  have yl:=fee_mono fit.2.1.1;have yu:=fee_mono fit.2.1.2
  rw [fee_cast] at xl xu yl yu
  have pos:0≤(marked.endpoint/100000:ℝ):=by norm_num [marked]
  cases m <;> simp only [tip,tipMax,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_add,Rat.cast_zero] <;> apply mul_le_mul_of_nonneg_left _ pos
  · exact le_rfl
  · exact neg_le_neg xl
  · exact neg_le_neg yl
  · exact add_le_add xu yu

theorem physical (m:Kind) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (l u:Bool) (cost:ℚ) (ok:check m k l u cost=true)
    {g a b V d x y F:ℝ} (e:Edge (isCut m) g a b V (d^2) x y)
    (input:∀{L U:ℚ},(L:ℝ)≤d^2→d^2≤(U:ℝ)→F≤(Chords.FullStarChordUpper.fare (markedRow k l u) L U:ℝ)):
    (marked.turn/100000:ℝ)*g-V-(signed l:ℝ)*a-(signed u:ℝ)*b+F+tip m x y≤(cost:ℝ):=by
  obtain ⟨order,tree⟩:=Bool.and_eq_true_iff.mp ok
  have ordered:=of_decide_eq_true order
  obtain ⟨fa,fb,X,Y,span⟩:=e.footprint
  let goal:Prop:=(marked.turn/100000:ℝ)*g-V-(signed l:ℝ)*a-(signed u:ℝ)*b+F+tip m x y≤(cost:ℝ)
  let R:=markedRow k l u
  have go (r:Box) (fit:Fits r x y g) (yes:accepted m R l u cost r=true):goal:=by
    rcases Bool.or_eq_true_iff.mp yes with empty|paid
    · have falsehood:¬r.T<r.t:=not_lt_of_ge (Rat.cast_le.mp (fit.2.2.1.trans fit.2.2.2))
      exact (falsehood (of_decide_eq_true empty)).elim
    · let p:=amountDue m R l u cost r
      have take:=B18.K9.Shell.Ears.NinePath.Ring.Boundary.leaf_sound e p ordered r fit paid
      obtain ⟨xl,yl,_,_,tl,tu,_⟩:=of_decide_eq_true paid
      obtain ⟨L,U,_⟩:=B18.K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds e r fit xl yl tl tu
      have face:=input L U
      have ends:=tip_bound m r fit
      dsimp only [amountDue,amountFor,p] at take
      simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_zero,zero_mul,sub_zero,Rat.cast_sub] at take
      change (marked.turn/100000:ℝ)*g-V-_-_+F+tip m x y≤_
      linarith only [take,face,ends]
  have clip (r:Box) (fit:Fits r x y g)
      (valid:DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.x r.X ∧ DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.certifiedFoot r.y r.Y):Fits (trimmed m r) x y g:=by
    have wx:=DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.foot valid.1 fit.1 X
    have wy:=DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange.foot valid.2 fit.2.1 Y
    refine ⟨fit.1,fit.2.1,fit.2.2.1,?_⟩
    simp only [trimmed,Rat.cast_min,Rat.cast_add]
    have eq:((if isCut m then 0.44 else 0:ℚ):ℝ)=(if isCut m then 0.44 else 0:ℝ):=by cases m <;> norm_num [isCut]
    rw [eq];exact le_min fit.2.2.2 (by linarith only [wx,wy,span])
  have descend (n:ℕ) (r:Box) (fit:Fits r x y g) (passed:visit m R l u cost n r=true):goal:=by
    induction n generalizing r with
    | zero=>
      obtain ⟨fx,z⟩:=Bool.and_eq_true_iff.mp passed
      exact go _ (clip r fit (of_decide_eq_true fx)) z
    | succ n ih=>
      obtain ⟨fx,z⟩:=Bool.and_eq_true_iff.mp passed
      let c:=trimmed m r
      have fits:=clip r fit (of_decide_eq_true fx)
      rcases Bool.or_eq_true_iff.mp z with h|ch
      · exact go c fits h
      obtain ⟨L,U⟩:=Bool.and_eq_true_iff.mp ch
      rcases B18.K9.Shell.Ears.TwoEars.Fan.Double.choose_half _ _ fits with lo|hi
      · exact ih _ lo L
      · exact ih _ hi U
  obtain ⟨S,_,_,_,_⟩:=e.located
  apply descend 48 _ _ tree
  refine ⟨⟨by simpa [box] using e.xrange.1,by simpa [box] using e.xrange.2⟩,
    ⟨by simpa [box] using e.yrange.1,by simpa [box] using e.yrange.2⟩,by simpa [box] using S.tx.le,?_⟩
  cases m <;> simpa [box,isCut] using e.short

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
