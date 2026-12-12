module

public import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
public import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordBellman
meta import DiskCovering.N29.Lower.Residual.Nine.EarChordCenter

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (exterior winding)
open Bridge.Receiver.BridgeLeaf (Slot steps)
open DiskCovering.N29.Lower.Residual.Receiver (kept)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.K11.Classification.SeventeenEleven.Ear B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain Classification.OriginalArea
open DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area Area.Complex Exact.Interval
open scoped Classical BigOperators

def walk (S : Finset Slot) (a : Slot) : ℕ→Slot
  | 0=>a
  | k+1=>B17.K11.Classification.SeventeenEleven.Ear.Many.next S (walk S a k)
def bit (S : Finset Slot) (a : Slot) (k : ℕ) := decide (walk S a k∈S)
def goodWalk (two : Bool) (S : Finset Slot) (a : Slot) : Prop :=
  let n:=horizon two
  walk S a n=a ∧ Function.Injective (fun j : Fin n=>walk S a j.val) ∧
  Finset.univ.image (fun j : Fin n=>walk S a j.val)=B17.K11.Classification.SeventeenEleven.Ear.Many.kept S ∧ steps (bit S a) 0 n=(ears two).val
instance (two S a) : Decidable (goodWalk two S a) := by unfold goodWalk;infer_instance

theorem schedules : ∀ two,∀ S∈(Finset.univ:Finset Slot).powersetCard (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.count two),
    (∀ i∈S,i+1∉S) → ∃ a,goodWalk two S a := by native_decide

noncomputable section
private theorem sum_walk {α : Type*} [AddCommMonoid α] {two : Bool} {S : Finset Slot} {a : Slot}
    (tour : goodWalk two S a) (f : Slot→α) :
    (∑ j∈Finset.range (horizon two),f (walk S a j))=∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S,f i := by
  rw [←tour.2.2.1,Finset.sum_image tour.2.1.injOn]
  exact Finset.sum_range (fun j : ℕ => f (walk S a j))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

/-- Every scalar edge and every transition uses the same original cyclic order, including the wrap edge. -/
theorem original_closed (K : Canonical B) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (done : passed (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep)=true) :
    22*(faceCap:ℝ)-(goal (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep):ℝ)≤
      ∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),(clippedFlux D hb i-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face B.exterior.actual i)) := by
  let two:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep;let S:=origins D hb;let X:=B.exterior
  have sz:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.originals K
  obtain ⟨a,tour⟩:=schedules two S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩)
    (fun i hi => (X.separated i hi).1)
  choose bin fit using fun i => radial_cover (B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  let h:=horizon two;let u:=fun k=>bin (walk S a k);let b:=bit S a
  let w:=fun i=>weight two (decide (i∈S)) (bin i) (bin (B17.K11.Classification.SeventeenEleven.Ear.Many.next S i))
  let total:=fun i=>clippedFlux D hb i-(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (B17.K11.Classification.SeventeenEleven.Ear.Many.face X.actual i)
  have copy : u (0+h)=bin a := by simp [u,h,tour.1]
  let A:=atCost (rows (make two) (bin a) h) (ears two) (bin a)
  have walkCost:=path (make two) b u (bin a) 0 h (ears two) tour.2.2.2 copy
  have wc : pathCost (make two) b u 0 h=∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S,w i := by
    unfold pathCost
    simp only [Nat.zero_add,source]
    exact sum_walk tour w
  change A≤_ at walkCost
  rw [wc] at walkCost
  have firm:=of_decide_eq_true (List.all_eq_true.mp done (bin a) (List.mem_finRange _))
  change 22*faceCap-goal two≤price two*(2*(3141592/1000000))+trunc A at firm
  have f : 22*(faceCap:ℝ)-(goal two:ℝ)≤(price two:ℝ)*(2*(3141592/1000000:ℝ))+(trunc A:ℝ) := by
    have cast := (Rat.cast_le (K:=ℝ)).2 firm
    push_cast at cast
    exact cast
  have balance (i : Slot) (hi : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : (price two:ℝ)*B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (w i):ℝ)≤total i := by
    obtain ⟨_,_,j,_,_,rng⟩:=subdivision X.actual M coarse cap i hi
    exact weight_paid X.actual M coarse cap T two i hi (bin i) (bin (B17.K11.Classification.SeventeenEleven.Ear.Many.next S i)) j (fit i) (fit _) rng
  have paid:=Finset.sum_le_sum balance
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at paid
  have winding : 2*(3141592/1000000:ℝ)≤∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S,B17.K11.Classification.SeventeenEleven.Ear.Many.advance D hb i := by linarith only [turns X M,Real.pi_gt_d6]
  have turn:=mul_le_mul_of_nonneg_left winding (by cases two <;> norm_num [price]:0≤(price two:ℝ))
  have compare : (trunc A:ℝ)≤∑ i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S,(trunc (w i):ℝ) := by
    unfold trunc;push_cast;rw [←Finset.sum_div];apply div_le_div_of_nonneg_right _ (by norm_num [den]);exact_mod_cast walkCost
  linarith only [f,paid,turn,compare]

theorem measured (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (ok : accounting K.w) (heads : twoOwners K.w)
    (done : passed (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep)=true) : Measured K (goal (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep)) := by
  let two:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Clipped.countTwo K.sep
  have bound:=original_closed K M coarse cap T done
  rw [net_stokes B.exterior T,center_identity K ok heads T] at bound
  let c:ℝ:=22*(faceCap:ℝ)-(goal two:ℝ)
  have nc : 0≤c := by dsimp [c];cases two <;> norm_num [goal,faceCap]
  have qr : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := by
    have tmp:=mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q]:0≤(B18.Classification.Eighteen.Chord.q:ℝ));norm_num [B18.Classification.Eighteen.Chord.q,Root.cap] at tmp ⊢;linarith only [tmp]
  have qsq : (B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2≤1 := by
    have n:=mul_nonneg (by norm_num [B18.Classification.Eighteen.Chord.q]:0≤(B18.Classification.Eighteen.Chord.q:ℝ)) M.covering.1
    simpa [mul_pow] using pow_le_pow_left₀ n qr 2
  have joined : c*r^2≤DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.shell K+strip K := by
    apply le_of_mul_le_mul_left (a:=(B18.Classification.Eighteen.Chord.q:ℝ)^2) _ (by norm_num [B18.Classification.Eighteen.Chord.q])
    calc
      _ = c*((B18.Classification.Eighteen.Chord.q:ℝ)^2*r^2) := by ring
      _ ≤ c := (mul_le_mul_of_nonneg_left qsq nc).trans_eq (mul_one _)
      _ ≤ _ := bound
  have old:=Area.Complex.measured K DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance hn T (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.subset hb M hn coarse cap T) ok
  have stripHigh : strip K≤9*(faceCap:ℝ)*r^2 := by
    rw [port_stokes K T ok]
    have each (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.S) : raw T d (Area.Complex.f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) (tailSlot i))≤(faceCap:ℝ)*r^2 :=
      raw_cap T M.covering (K.faces (ok.1.1 (tailSlot i)))
    have upper := Finset.sum_le_sum (s:=(Finset.univ:Finset DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.S)) (fun i _=>each i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using upper
  have gap:=mul_le_mul_of_nonneg_right (by norm_num [lowerFace,faceCap]:(lowerFace:ℝ)≤(faceCap:ℝ)) (sq_nonneg r)
  dsimp only [c] at joined
  refine ⟨old.total,old.central,old.joined,?_,?_,?_⟩ <;> nlinarith only [joined,gap,old.central,stripHigh]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle
