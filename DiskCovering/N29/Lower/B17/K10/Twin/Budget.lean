module

public import DiskCovering.N29.Lower.B17.K10.DeepRimExit
public import DiskCovering.N29.Lower.Residual.Nine.EarChordRoot

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.TwinBudget
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Bridge.Classification.SeventeenBridgeCorner
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim} {Q : Finset (Fin n)}

/-- The one- and two-ear Bellman cycles on original owners apply to the 22 inner faces
independently of the number of shell vertices. Each kept side uses its actual SOO face. -/
theorem cycle_area (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (two : Bool)
    (ec : (origins D hb).card=Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count two) :
    22*(12990381056/10000000000:ℝ)-(goal two:ℝ) < ∑ f∈innerRows D,area T d f := by
  let S:=origins D hb
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S
  let o:=ownerAt D hb
  let v:=fun i : Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have packed:=enumerate D hb P A short
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb packed.1
  have listed:=all_faces D hb E packed.1 (outer_count D hb P A short)
  have totals : (∑ i∈K,area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i))=∑ f∈row D 2,area T d f := by
    rw [←listed,Finset.sum_image (face_injective E)]
  obtain ⟨a,tour⟩:=schedules two S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ec⟩)
    (fun i hi=> (packed.2 i hi).1)
  choose binAt fits using fun i=>radial_cover (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  let h:=horizon two
  let u:=fun k=>binAt (walk S a k)
  let b:=bit S a
  let w:=fun i=>weight two (decide (i∈S)) (binAt i) (binAt (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  let cost:=atCost (rows (make two) (binAt a) h) (ears two) (binAt a)
  have copy : u (0+h)=binAt a := by simp [u,h,tour.1]
  have walkCost:=path (make two) b u (binAt a) 0 h (ears two) tour.2.2.2 copy
  have wc : pathCost (make two) b u 0 h=∑ i∈K,w i := by
    unfold pathCost
    simp only [Nat.zero_add,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.source]
    change (∑ j∈Finset.range (horizon two),w (walk S a j))=∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept S,w i
    rw [←tour.2.2.1,Finset.sum_image tour.2.1.injOn]
    exact Finset.sum_range (fun j : ℕ => w (walk S a j))
  change cost≤_ at walkCost
  rw [wc] at walkCost
  have firm:=of_decide_eq_true (List.all_eq_true.mp (closed two) (binAt a) (List.mem_finRange _))
  change 22*faceCap-goal two≤Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price two*(2*(3141592/1000000))+trunc cost at firm
  have f : 22*(faceCap:ℝ)-(goal two:ℝ)≤(Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price two:ℝ)*(2*(3141592/1000000:ℝ))+(trunc cost:ℝ) := by
    have cast := (Rat.cast_le (K:=ℝ)).2 firm
    push_cast at cast
    exact cast
  have each (i : Slot) (hi : i∈K) : (Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price two:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (w i):ℝ)
      ≤v i-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
    obtain ⟨_,_,j,_,_,phase⟩:=subdivision E M coarse cap i hi
    have charge:=weight_paid E M coarse cap T two i hi (binAt i) (binAt (K11.Classification.SeventeenEleven.Ear.Many.next S i)) j (fits i) (fits _) phase
    have real : K11.Classification.SeventeenEleven.Ear.Many.face E i∈D.labels.1:=E.actual i hi
    have scaled : area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
      rw [area,raw,dite_eq_left real,dite_eq_left real]
      simp only [tripleArea,p,scaled_orient]
      change (B18.Classification.Eighteen.Chord.q:ℝ)^2*_/2=(B18.Classification.Eighteen.Chord.q:ℝ)^2*(_/2)
      ring
    rw [scaled]
    exact charge
  have paid:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,totals] at paid
  have weighted:=mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M) (by cases two <;> norm_num [Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price] : 0≤(Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price two:ℝ))
  have compare : (trunc cost:ℝ)≤∑ i∈K,(trunc (w i):ℝ) := by
    unfold trunc;push_cast;rw [←Finset.sum_div];apply div_le_div_of_nonneg_right _ (by norm_num [den])
    exact_mod_cast walkCost
  have bound:=graded_area D hb packed.1 T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at bound
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f l r=>by
    have a:=(Finset.mem_filter.mp l).2;have b:=(Finset.mem_filter.mp r).2;omega)
  rw [innerRows,Finset.sum_union dis]
  cases two <;> norm_num [faceCap,goal,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price] at f weighted paid ⊢ <;>
    linarith only [f,weighted,paid,compare,bound,Real.pi_gt_d6]

theorem lower_area (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (ec : (origins D hb).card=2) :
    22*(12990381056/10000000000:ℝ)-33/40 < ∑ f∈innerRows D,area T d f := by
  simpa [goal] using cycle_area D M A P hb hn coarse cap T pos true ec

theorem one_ear_area (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=17) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (ec : (origins D hb).card=1) :
    22*(12990381056/10000000000:ℝ)-1013/500 < ∑ f∈innerRows D,area T d f := by
  simpa [goal] using cycle_area D M A P hb hn coarse cap T pos false ec

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.TwinBudget
