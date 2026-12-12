module

public import DiskCovering.N29.Lower.B17.K10.Single.WeightedWindows
public import DiskCovering.N29.Lower.B17.K10.FanStepOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Bridge.Classification.SeventeenBridgeCorner Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open Exact.Interval
open scoped Classical BigOperators

variable (G:Scheme)

def verified (start width : Nat) (data : Array ℤ) := decide
  (data.size=256*width ∧ ∀ k : Fin width,∀ b : Bool,∀ j : Radial,∀ l h : Part,
    priced G b (child (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt start k.val) l) (child j h) (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry data k.val b j)=true)

def closedPrice (fee : Bool→Radial→Radial→ℤ) (i : Radial) : Bool:=decide
  (G.target<(G.rate+G.eta)*(2*(3141592/1000000))+trunc (atCost (rows (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.payment fee) i 16) 1 i))

def closedPriceTable (W : Tables) (i : Radial) : Bool:=decide
  (G.target<(G.rate+G.eta)*(2*(3141592/1000000))+trunc (atCost (rows W i 16) 1 i))

theorem closedPrice_eq_table (fee : Bool→Radial→Radial→ℤ) (i : Radial) :
    closedPrice G fee i = closedPriceTable G (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.payment fee) i := rfl

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

theorem original (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let s:=origins D hb;let o:=ownerAt D hb;let v:=K11.Classification.SeventeenEleven.Ear.Many.next s i;let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i
    let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (E.w i);let z:=sqDist (scaled d (o i)) (scaled d (o v))
    (∃ R:ℝ,0≤θ ∧ θ≤Real.pi ∧ 0≤R ∧ R≤1 ∧ z=4*R^2*(Real.sin θ)^2 ∧
      area T d f≤R^2*(Real.sin (2*θ)/2+Real.sin θ)) ∧
    (i∉s → (G.rate:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-wedge d (o i) (o v)+area T d f+(G.eta:ℝ)*θ<G.sharp) := by
  let s:=origins D hb;let o:=ownerAt D hb;let Z:=fun i : Slot=>scaled d (o i)
  let v:=K11.Classification.SeventeenEleven.Ear.Many.next s i;let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i;let g:=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  have data:=owner_radii D hb M coarse cap
  have radi (i : Slot) : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length (Z i) := by
    simpa [Z,o,ownerRange,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using (data i).1
  have large (i : Slot) : 1<length (Z i) := by linarith only [radius_large data i]
  have genu : ({E.w i,o i,o v}:Finset (Fin n))∈D.labels.1 := by simpa [o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends] using E.actual i live
  have face : f={E.w i,o i,o v} := by simp [f,K11.Classification.SeventeenEleven.Ear.Many.face,o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends]
  have diff : i≠v := by by_cases k : i∈s <;> simp only [v,K11.Classification.SeventeenEleven.Ear.Many.next,k,ite_true,ite_false] <;>
    first | exact (by decide : ∀ i : Slot,i≠tip i) i | exact (by decide : ∀ i : Slot,i≠nextOwner (tip i)) i
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ix (j : Slot) : E.w i≠o j := fun id=>E.non i live (id.symm ▸ own j)
  obtain ⟨R,dpos,r0,r1,angle,side,areaBound⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos (ix i) (ix v) ((rim17 D hb).1.ne diff) genu
  let h:=edgeLength (Z i) (Z v)/2
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d ({E.w i,o i,o v}:Finset (Fin n)) (E.w i)
  have half : h=R*Real.sin θ := by change length (vsub (p d (o i)) (p d (o v)))/2=_;linarith only [side]
  obtain ⟨h0,h1,ar⟩:=side_area r0 r1 ⟨angle.1.le,angle.2.le⟩ half areaBound
  have raw : Geometry.Basic.SignedAngle.value (Z i) (Z v)=g := by
    by_cases ear : i∈s
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip,nextOwner,show i+1+1=i+2 by abel] using
        (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.skip data M cap ear).1
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip] using (owner_step_of_large D M cap hb large i).2.1
  have gp : 0≤g := by
    dsimp [g,K11.Classification.SeventeenEleven.Ear.Many.advance];split <;> first
      | exact add_nonneg (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1
      | simpa only [add_zero,ownerTurn] using (angle_mem_Icc (Z i) (Z (nextOwner i))).1
  have fangle : Geometry.Basic.VectorAngle.angle (Z i) (Z v)=g := by
    rw [←Geometry.Basic.SignedAngle.abs_value,raw,abs_of_nonneg gp]
  have cr : 0≤cross (Z i) (Z v) := by
    rw [Geometry.Basic.SignedAngle.cross_value,raw,←fangle]
    exact mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2)
  have common : decide (i∈s)=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w (Z i)≤1 ∧ sqDist w (Z v)≤1 := by
    intro hj
    have hi : i∉s := by simpa using hj
    simpa [v,K11.Classification.SeventeenEleven.Ear.Many.next,hi,Z,o,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using handover D hb M cap i
  let j:=decide (i∈s)
  obtain ⟨m,x,law,turn,line⟩:=exact_coordinates j (Z i) (Z v) (area T d f) ⟨radi i,radi v⟩ common cr h0 h1 (by simpa only [face] using ar)
  have angleId : DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (E.w i)=θ:=by rw [face]
  have zId : sqDist (Z i) (Z v)=4*h^2 := by
    change sqNorm (vsub (Z i) (Z v))=4*(length (vsub (Z i) (Z v))/2)^2
    rw [←length_sq]
    ring
  have chord : 4*h^2=4*R^2*(Real.sin θ)^2:=by rw [half];ring
  have price : area T d f≤R^2*(Real.sin (2*θ)/2+Real.sin θ):=by simpa only [face] using areaBound
  change (∃ R:ℝ,_) ∧ _
  rw [angleId]
  refine ⟨⟨R,angle.1.le,angle.2.le,r0,r1,zId.trans chord,price⟩,?_⟩
  intro ordinary
  have no : j=false := decide_eq_false ordinary
  rw [no] at law
  have paid:=G.regular law ⟨angle.1.le,angle.2.le⟩ r0 r1 chord price
  rw [turn,fangle,line] at paid
  exact paid

theorem edge {a b : Fine} {w : ℤ} (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (lx : Contains (rimCell a) (length (scaled d (ownerAt D hb i))))
    (ly : Contains (rimCell b) (length (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))))
    (used : priced G (decide (i∈origins D hb)) a b w=true) :
    (G.rate:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc w:ℝ) ≤
      wedge d (ownerAt D hb i) (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-
      (area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)+(G.eta:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)) := by
  let j:=decide (i∈origins D hb)
  obtain ⟨geo,usual⟩:=original G M coarse cap E T pos i live
  rcases Bool.or_eq_true_iff.mp used with common|table
  · obtain ⟨skip,budget⟩:=Bool.and_eq_true_iff.mp common
    have plain : i∉origins D hb:=by simpa using skip
    have actual:=usual plain
    have cast : (trunc w:ℝ)≤-(G.sharp:ℝ):=by exact_mod_cast (of_decide_eq_true budget)
    linarith only [actual,cast]
  · obtain ⟨R,ang0,angPi,r0,r1,side,areaBound⟩:=geo
    obtain ⟨non,_,ang,low,high,eq,_,turn⟩:=Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.original E M coarse cap T i live
    obtain ⟨_,_,k,_,_,_,top⟩:=subdivision E M coarse cap i live
    have h:=(of_decide_eq_true (band_valid k)).2.2.1
    have upper : K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤1:=top.trans (by exact_mod_cast h)
    have actual:=paid_range G lx ly (j:=j) (fun h=>turn (by simpa [j] using h)) eq low high ⟨ang0,angPi⟩ r0 r1 side areaBound
      (l:=0) (h:=8192) (by decide) (by decide) ⟨by simpa [tick] using non,by simpa [tick] using upper⟩ 13 table
    have flux:=Geometry.Basic.SignedAngle.cross_value (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))
    rw [ang] at flux
    rw [wedge,flux];linarith only [actual]

theorem area_of_fees (fees : Bool→Radial→Radial→ℤ)
    (valid : ∀ j a b,priced G j a b (fees j (parent a) (parent b))=true)
    (budget : ∀ i,closedPrice G fees i=true) (D : PhysicalDiagram d m r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (ec : (origins D hb).card=1) :
    (G.target:ℝ)<(∑ f∈innerRows D,area T d f)-(G.eta:ℝ)*(∑ f∈innerRows D,ownerAngle d f) := by
  let S:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S;let o:=ownerAt D hb
  let v:=fun i : Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ h=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le h
  have packed:=enumerate D hb P A short
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb packed.1
  have listed:=all_faces D hb E packed.1 (outer_count D hb P A short)
  have totals : (∑ i∈K,area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i))=∑ f∈row D 2,area T d f := by
    rw [←listed,Finset.sum_image (face_injective E)]
  obtain ⟨a,tour⟩:=schedules false S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ec⟩) (fun i hi=>(packed.2 i hi).1)
  choose binAt fits using fun i=>fine_cover (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  let b:=bit S a;let u:=fun k=>parent (binAt (walk S a k))
  let t:=parent (binAt a)
  let w:=fun i=>fees (decide (i∈S)) (parent (binAt i)) (parent (binAt (K11.Classification.SeventeenEleven.Ear.Many.next S i)))
  let total:=atCost (rows (payment fees) t 16) 1 t
  have endpt : u (0+16)=t := by simp [u,t,show walk S a 16=a from tour.1]
  have booked:=path (payment fees) b u t 0 16 1 tour.2.2.2 endpt
  have lookup (k : Bool) (i j : Radial) : Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.fee (payment fees) k i j=fees k i j := by
    cases k <;> simp only [Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.fee,payment,Bool.false_eq_true,ite_false,ite_true,Exact.Certificate.FiniteTable.vector_get_ofFn]
  have exactSum : pathCost (payment fees) b u 0 16=∑ i∈K,w i := by
    unfold pathCost;simp only [Nat.zero_add,lookup]
    change (∑ j∈Finset.range (horizon false),w (walk S a j))=∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,w i
    rw [←tour.2.2.1,Finset.sum_image tour.2.1.injOn]
    exact (Fin.sum_univ_eq_sum_range (fun j : Nat=>w (walk S a j)) (horizon false)).symm
  rw [exactSum] at booked
  change total≤_ at booked
  have f : (G.target:ℝ)<((G.rate:ℝ)+(G.eta:ℝ))*(2*(3141592/1000000:ℝ))+(trunc total:ℝ) := by
    have checked : G.target<(G.rate+G.eta)*(2*(3141592/1000000))+trunc total :=
      of_decide_eq_true (budget t)
    have cast := (Rat.cast_lt (K:=ℝ)).mpr checked
    push_cast at cast
    exact cast
  have each (i : Slot) (hi : i∈K) : (G.rate:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (w i):ℝ)≤v i-(area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)+(G.eta:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)) :=
    edge G E M coarse cap T pos i hi (fits i) (fits _) (valid _ _ _)
  have paid:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,totals] at paid
  have winding:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M) (by exact_mod_cast G.positive.1 : 0≤(G.rate:ℝ))
  have compare : (trunc total:ℝ)≤∑ i∈K,(trunc (w i):ℝ) := by
    unfold trunc;push_cast;rw [←Finset.sum_div];apply div_le_div_of_nonneg_right _ (by norm_num [den])
    exact_mod_cast booked
  have bound:=graded_area D hb packed.1 T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at bound
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f l r=>by
    have a:=(Finset.mem_filter.mp l).2;have b:=(Finset.mem_filter.mp r).2;omega)
  have splitArea : (∑ f∈innerRows D,area T d f)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f) :=
    Finset.sum_union dis
  rw [←splitArea] at bound
  have angles:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.transfer M A P hn coarse cap E
  have phi:=congrArg (fun z:ℝ=>(G.eta:ℝ)*z) angles
  have step:=mul_le_mul_of_nonneg_left (show 2*(3141592/1000000:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (show (0:ℝ)≤(G.rate:ℝ)+(G.eta:ℝ) by exact_mod_cast add_nonneg G.positive.1 G.positive.2)
  nlinarith only [f,step,winding,paid,compare,bound,phi]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted
