module

public import DiskCovering.N29.Lower.B17.K10.Single.OuterScalar

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Bridge.Classification.SeventeenBridgeCorner Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open Exact.Interval
open scoped Classical BigOperators

def verified (start width : Nat) (data : Array ℤ) := decide
  (data.size=256*width ∧ ∀ k : Fin width,∀ b : Bool,∀ j : Radial,∀ l h : Part,
    priced b (child (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.rowAt start k.val) l) (child j h) (Twin.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.Priced.entry data k.val b j)=true)

def payment (fee : Bool→Radial→Radial→ℤ) : Tables :=
  ⟨Vector.ofFn (fun i=>Vector.ofFn (fee false i)),Vector.ofFn (fun i=>Vector.ofFn (fee true i))⟩

def goal : ℚ:=26817/1000
def closedPrice (fee : Bool→Radial→Radial→ℤ) (i : Radial) : Bool := decide
  (goal < cost*(2*(3141592/1000000))+trunc (atCost (rows (payment fee) i 16) 1 i))

def closedPriceTable (W : Tables) (i : Radial) : Bool := decide
  (goal < cost*(2*(3141592/1000000))+trunc (atCost (rows W i 16) 1 i))

theorem closedPrice_eq_table (fee : Bool→Radial→Radial→ℤ) (i : Radial) :
    closedPrice fee i = closedPriceTable (payment fee) i := rfl

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

theorem edge {a b : Fine} {w : ℤ} (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (lx : Contains (rimCell a) (length (scaled d (ownerAt D hb i))))
    (ly : Contains (rimCell b) (length (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))))
    (used : priced (decide (i∈origins D hb)) a b w=true) :
    (cost:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc w:ℝ) ≤
      wedge d (ownerAt D hb i) (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
  let j:=decide (i∈origins D hb)
  rcases Bool.or_eq_true_iff.mp used with common|table
  · obtain ⟨skip,budget⟩:=Bool.and_eq_true_iff.mp common
    have plain : j=false:=by simpa [j] using skip
    obtain ⟨h,m,u,data,ang,value⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.original_edge M coarse cap E T pos i live
    change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge j h m u _ at data
    rw [plain] at data
    have bounds : Contains ⟨0,1⟩ h := by
      simpa only [Contains,Rat.cast_zero,Rat.cast_one] using And.intro data.h0 data.h1
    have bound := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.chords_sound data bounds 17 ordinary
    rw [ang,value] at bound
    have cast : (trunc w:ℝ)≤-(sharp:ℝ):=by exact_mod_cast (of_decide_eq_true budget)
    linarith only [bound,cast]
  · obtain ⟨non,_,ang,low,high,eq,capFace,turn⟩:=original E M coarse cap T i live
    have upper : K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤1 := by
      obtain ⟨_,_,k,_,_,_,top⟩:=subdivision E M coarse cap i live
      have h:=(of_decide_eq_true (band_valid k)).2.2.1
      exact top.trans (by exact_mod_cast h)
    have actual := ranges_sound lx ly (j:=j)
      (fun h=>turn (by simpa [j] using h)) eq low high (l:=0) (h:=8192) (by decide) (by decide)
      ⟨by simpa [tick] using non,by simpa [tick] using upper⟩ 13 table
    have flux:=Geometry.Basic.SignedAngle.cross_value (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))
    rw [ang] at flux
    have real : K11.Classification.SeventeenEleven.Ear.Many.face E i∈D.labels.1 := E.actual i live
    have scale : area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
      rw [area,raw,dite_eq_left real,dite_eq_left real];simp only [tripleArea,p,scaled_orient]
      change (B18.Classification.Eighteen.Chord.q:ℝ)^2*_/2=(B18.Classification.Eighteen.Chord.q:ℝ)^2*(_/2);ring
    rw [scale,wedge,flux]
    linarith only [actual,capFace]

theorem area_of_fees (fees : Bool→Radial→Radial→ℤ)
    (valid : ∀ j a b,priced j a b (fees j (parent a) (parent b))=true)
    (budget : ∀ i,closedPrice fees i=true) (D : PhysicalDiagram d m r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (ec : (origins D hb).card=1) :
    (goal:ℝ)<∑ f∈innerRows D,area T d f := by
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
  have lookup (k : Bool) (i j : Radial) : fee (payment fees) k i j=fees k i j := by
    cases k <;> simp only [fee,payment,Bool.false_eq_true,ite_false,ite_true,Exact.Certificate.FiniteTable.vector_get_ofFn]
  have exactSum : pathCost (payment fees) b u 0 16=∑ i∈K,w i := by
    unfold pathCost;simp only [Nat.zero_add,lookup]
    change (∑ j∈Finset.range (horizon false),w (walk S a j))=∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,w i
    rw [←tour.2.2.1,Finset.sum_image tour.2.1.injOn]
    exact Finset.sum_range (fun j : ℕ => w (walk S a j))
  rw [exactSum] at booked
  change total≤_ at booked
  have f : (goal:ℝ)<(cost:ℝ)*(2*(3141592/1000000:ℝ))+(trunc total:ℝ) := by
    have pass : goal<cost*(2*(3141592/1000000))+trunc total := of_decide_eq_true (budget t)
    have cast := (Rat.cast_lt (K:=ℝ)).2 pass
    push_cast at cast
    exact cast
  have each (i : Slot) (hi : i∈K) : (cost:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (w i):ℝ)≤v i-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) :=
    edge E M coarse cap T pos i hi (fits i) (fits _) (valid _ _ _)
  have paid:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,totals] at paid
  have winding:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M) (by norm_num [cost,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price] : 0≤(cost:ℝ))
  have compare : (trunc total:ℝ)≤∑ i∈K,(trunc (w i):ℝ) := by
    unfold trunc;push_cast;rw [←Finset.sum_div];apply div_le_div_of_nonneg_right _ (by norm_num [den])
    exact_mod_cast booked
  have bound:=graded_area D hb packed.1 T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at bound
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f l r=>by
    have a:=(Finset.mem_filter.mp l).2;have b:=(Finset.mem_filter.mp r).2;omega)
  rw [innerRows,Finset.sum_union dis]
  norm_num [cost,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price] at f winding paid
  linarith only [f,winding,paid,compare,bound,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
