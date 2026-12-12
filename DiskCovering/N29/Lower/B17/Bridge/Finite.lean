module

public import DiskCovering.N29.Lower.B17.Bridge.AllCells
meta import DiskCovering.N29.Lower.B17.Bridge.AllCells
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear K10.Classification.SeventeenTen.BridgeChain Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.Classification.AnnularPrice B15.Classification.AnnularPrice
open scoped Classical BigOperators

/-- One closed angular domain for a pair of actual radial cells. The two foot
checks justify restricting the sum of the two endpoint widths. -/
def top (k : ℕ) (b : Bool) (V W : Bounds) := min (2*halfLimit b)
  ((angleRow V B18.Classification.Eighteen.Chord.q).upper+(angleRow W B18.Classification.Eighteen.Chord.q).upper+2*((k:ℚ)-1)*earBound)
def magnitude (fee : ℤ) := (fee:ℚ)/10000000

def entry (k : ℕ) (b : Bool) (u v : Cell) (fee : ℤ) (fuel : ℕ) :=
  let V := slab u
  let W := slab v
  ((angleRow V B18.Classification.Eighteen.Chord.q).check V B18.Classification.Eighteen.Chord.q && (angleRow W B18.Classification.Eighteen.Chord.q).check W B18.Classification.Eighteen.Chord.q) &&
    run k b (magnitude fee) V W ⟨0,top k b V W⟩ fuel

@[no_expose] def slabAngleTable : Array (Bool × ℚ) :=
  Array.ofFn fun u : Cell =>
    let Vq := Lower.Classification.NativeIntervalBridge.ofBounds (slab u)
    let r := Lower.NativeKernel.Trig.angleRow Vq
      Lower.NativeKernel.Interval.chordQ
    (Lower.NativeKernel.Trig.angleRowCheck r.1 r.2 Vq
      Lower.NativeKernel.Interval.chordQ,
     Lower.Classification.NativeBridge.toRat r.2)

private theorem slabAngleTable_spec (u : Cell) :
    slabAngleTable.getD u.val (false, 0) =
      ((angleRow (slab u) B18.Classification.Eighteen.Chord.q).check (slab u) B18.Classification.Eighteen.Chord.q, (angleRow (slab u) B18.Classification.Eighteen.Chord.q).upper) := by
  open Lower.Classification.NativeBridge Lower.Classification.NativeIntervalBridge in
  have hget : slabAngleTable.getD u.val (false, 0) =
      (Lower.NativeKernel.Trig.angleRowCheck
        (Lower.NativeKernel.Trig.angleRow (ofBounds (slab u))
          Lower.NativeKernel.Interval.chordQ).1
        (Lower.NativeKernel.Trig.angleRow (ofBounds (slab u))
          Lower.NativeKernel.Interval.chordQ).2
        (ofBounds (slab u)) Lower.NativeKernel.Interval.chordQ,
       toRat (Lower.NativeKernel.Trig.angleRow (ofBounds (slab u))
          Lower.NativeKernel.Interval.chordQ).2) := by
    simp [slabAngleTable, u.isLt]
  rw [hget]
  set Vq := ofBounds (slab u)
  have hV : ValidB Vq := ofBounds_valid (slab u)
  have hC : 0 < Lower.NativeKernel.Interval.chordQ.den := by decide
  have hCr : toRat Lower.NativeKernel.Interval.chordQ = B18.Classification.Eighteen.Chord.q := by
    norm_num [toRat, Lower.NativeKernel.Interval.chordQ, B18.Classification.Eighteen.Chord.q]
  have hrow := angleRow_eq hV hC
  have hval := angleRow_valid hV hC
  have hchk := angleRowCheck_eq hval.1 hval.2 hV hC
  rw [toBounds_ofBounds, hCr] at hrow hchk
  have hmk : DiskCovering.N29.Lower.Classification.TenInnerRadial.AngleRow.mk (toRat (Lower.NativeKernel.Trig.angleRow Vq
      Lower.NativeKernel.Interval.chordQ).1)
      (toRat (Lower.NativeKernel.Trig.angleRow Vq
      Lower.NativeKernel.Interval.chordQ).2) = angleRow (slab u) B18.Classification.Eighteen.Chord.q := by
    rw [hrow.1, hrow.2]
  rw [hmk] at hchk
  exact Prod.ext hchk hrow.2

@[no_expose] def entryNative (k : ℕ) (b : Bool) (u v : Cell) (fee : ℤ) (fuel : ℕ) : Bool :=
  let a := slabAngleTable.getD u.val (false, 0)
  let c := slabAngleTable.getD v.val (false, 0)
  if !(a.1 && c.1) then false
  else
    let topVal := min (2 * halfLimit b) (a.2 + c.2 + 2 * ((k : ℚ) - 1) * earBound)
    run k b (magnitude fee) (slab u) (slab v) ⟨0, topVal⟩ fuel

@[csimp] theorem entry_eq_native : entry = entryNative := by
  funext k b u v fee fuel
  unfold entry entryNative top
  rw [slabAngleTable_spec u, slabAngleTable_spec v]
  dsimp only
  cases ((angleRow (slab u) B18.Classification.Eighteen.Chord.q).check (slab u) B18.Classification.Eighteen.Chord.q &&
         (angleRow (slab v) B18.Classification.Eighteen.Chord.q).check (slab v) B18.Classification.Eighteen.Chord.q) <;> rfl

/-- The two endpoint radii have interchangeable roles in the continuous bound.
Evaluate only the lower triangle, even for the virtual edge. -/
def orderedEntry (k : ℕ) (b : Bool) (x y : Cell) (fee : ℤ) (fuel : ℕ) :=
  if y ≤ x then entry k b x y fee fuel else entry k b y x fee fuel

def allEntries (A : Tables) (t : Fin 6) (fuel : ℕ) :=
  (List.finRange 100).all fun x => (List.finRange 100).all fun y =>
    decide ((∀ b : Bool,A.step b x y=A.step b y x ∧
      orderedEntry (if b then 2 else 1) false x y (A.step b x y) fuel=true) ∧
      orderedEntry t.val true x y (A.jump x y) fuel=true)

theorem allEntries_spec (A : Tables) (t : Fin 6) (fuel : ℕ) : allEntries A t fuel=true ↔
    ∀ x y : Cell, (∀ b : Bool,A.step b x y=A.step b y x ∧
      orderedEntry (if b then 2 else 1) false x y (A.step b x y) fuel=true) ∧
      orderedEntry t.val true x y (A.jump x y) fuel=true := by
  constructor
  · intro checked x y
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked x (List.mem_finRange x)) y
      (List.mem_finRange y))
  · intro checked
    exact List.all_eq_true.mpr fun x _ => List.all_eq_true.mpr fun y _ => decide_eq_true (checked x y)

def gate (A : Tables) (t : Fin 6) (e : Fin 3) (fuel : ℕ) := validate A t e && allEntries A t fuel

noncomputable section

theorem entry_sound {k : ℕ} {b : Bool} {v w t d score : ℝ} (h : EdgeGeometry k b v w t d score) (k0 : 1≤k)
    {i j : Cell} (ri : Contains (slab i) v) (rj : Contains (slab j) w) {fee : ℤ} {fuel : ℕ}
    (ck : entry k b i j fee fuel=true) : (fee:ℝ)≤10000000*score := by
  obtain ⟨p,run⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨ai,aj⟩ := Bool.and_eq_true_iff.mp p
  have iTop := (angleRow (slab i) B18.Classification.Eighteen.Chord.q).sound ai ri
  have jTop := (angleRow (slab j) B18.Classification.Eighteen.Chord.q).sound aj rj
  have constant := Exact.Interval.InverseTrigUpper.asin_sound (angles.2 b) (le_rfl : (((if b then 2 else 1)/(B18.Classification.Eighteen.Chord.q-1):ℚ):ℝ)≤_)
  have hard : t≤(2*halfLimit b:ℚ) := by
    have constraint := h.advance_cap
    cases b <;> norm_num at constant constraint ⊢ <;> linarith only [constraint,constant]
  have maxFoot := Exact.Interval.InverseTrigUpper.asin_sound angles.1 (le_rfl : ((1/B18.Classification.Eighteen.Chord.q:ℚ):ℝ)≤_)
  have ear : Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ))≤(earBound:ℝ) := by simpa using maxFoot
  have one : (1:ℝ)≤k := by exact_mod_cast k0
  have times := mul_le_mul_of_nonneg_left ear (show 0≤2*((k:ℝ)-1) by linarith only [one])
  have soft : t≤((angleRow (slab i) B18.Classification.Eighteen.Chord.q).upper+(angleRow (slab j) B18.Classification.Eighteen.Chord.q).upper+2*((k:ℚ)-1)*earBound:ℚ) := by
    push_cast;linarith only [h.footprint,iTop,jTop,times]
  have hit : Contains ⟨0,top k b (slab i) (slab j)⟩ t := ⟨by simpa using h.nonnegative,
    by simpa only [top,Rat.cast_min,le_min_iff] using And.intro hard soft⟩
  have price := sound h k0 fuel ri rj hit run
  unfold magnitude at price;push_cast at price;linarith only [price]

private theorem swap_endpoints {k : ℕ} {b : Bool} {v w t d score : ℝ}
    (h : EdgeGeometry k b v w t d score) : EdgeGeometry k b w v t d score := by
  refine ⟨h.nonnegative, h.turnπ, ?_, ?_, h.length0, h.length_cap, h.advance_cap, ?_⟩
  · simpa only [add_comm (beta B18.Classification.Eighteen.Chord.q w) (beta B18.Classification.Eighteen.Chord.q v)] using h.footprint
  · calc
      d^2 = (v-w)^2+4*v*w*(Real.sin (t/2))^2 := h.chord
      _ = (w-v)^2+4*w*v*(Real.sin (t/2))^2 := by ring
  · simpa only [mul_comm w v] using h.price

theorem orderedEntry_sound {k : ℕ} {b : Bool} {v w t d score : ℝ}
    (h : EdgeGeometry k b v w t d score) (k0 : 1≤k)
    {i j : Cell} (ri : Contains (slab i) v) (rj : Contains (slab j) w) {fee : ℤ} {fuel : ℕ}
    (ck : orderedEntry k b i j fee fuel=true) : (fee:ℝ)≤10000000*score := by
  unfold orderedEntry at ck
  split at ck
  · exact entry_sound h k0 ri rj ck
  · exact entry_sound (swap_endpoints h) k0 rj ri ck

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def Pending (t : Fin 6) (e : Fin 3) : Prop := ∀ A : Tables,∀ fuel : ℕ,gate A t e fuel=false

def Address (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z : Fin n) : Prop :=
  ∃ a : Slot,∃ t : Fin 6,∃ e : Fin 3,2≤t.val ∧ t.val≤3 ∧ Fits (ownerSlots D hb z) a t ∧
    let S := origins D hb
    let T := ownerSlots D hb z
    e.val=ears S (leftHalf S T a t)+ears S (rightHalf S T a t) ∧ Pending t e

/-- No independent scalar or per-cell assumption. A physical remaining bridge
forces one of its six finite data addresses to reject *every* certified table. -/
theorem actual_address {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) {z p : Fin n}
    (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (short : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb) (count : (outerRows D).card=17)
    (star : Remaining D hb z p) (ang : RemainingAngle D z p) (shell : DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Shell.Budget D Q z p) : Address D hb z := by
  obtain ⟨a,t,small,fit,actual,left,right,corner,area⟩ := star
  obtain ⟨E⟩ := K11.Classification.SeventeenEleven.Ear.Many.packet D hb short
  obtain ⟨ori,pos⟩ := D.incidences.recurs.original_orientation M
  let S := origins D hb
  let T := ownerSlots D hb z
  let R := fun j : Slot => length (scaled d (ownerAt D hb j))
  let c := fun j : Slot => realCell (R j)
  let l := leftHalf S T a t
  let r' := rightHalf S T a t
  let fee := ordinaryCost E ori
  have wd := actual_word D hb zo small fit actual (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.at_most_two D hb M coarse cap hn)
  let e : Fin 3 := ⟨ears S l+ears S r',wd.2.2.1⟩
  refine ⟨a,t,e,fit.1,small,fit,rfl,?_⟩
  intro A fuel
  by_contra! bad
  have ok : gate A t e fuel=true := by cases h : gate A t e fuel <;> simp [h] at bad ⊢
  obtain ⟨value,all⟩ := Bool.and_eq_true_iff.mp ok
  have cells := (allEntries_spec A t fuel).mp all
  have rad := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have box (j : Slot) : Contains (slab (c j)) (R j) := in_slab (rad j)
  have step (rev : Bool) (i : Slot) (im : i∈(if rev then l else r')) :
      (A.step (decide (i∈S)) (c (src S rev i)) (c (dst S rev i)):ℝ)≤10000000*fee i := by
    have geom := original_edge D hb M coarse cap E ori pos i (member_kept wd rev i im)
    let j := K11.Classification.SeventeenEleven.Ear.Many.next S i
    let b := decide (i∈S)
    have data := (cells (c i) (c j)).1 b
    have span : (if b then 2 else 1:ℕ)=(if i∈S then 2 else 1) := by by_cases m : i∈S <;> simp [b,m]
    have row := data.2;rw [span] at row
    have bound := orderedEntry_sound geom (by split <;> decide) (box i) (box j) row
    cases rev
    · exact bound
    · change (A.step b (c j) (c i):ℝ)≤10000000*fee i
      rw [←data.1];exact bound
  have geom := virtual_edge D hb M coarse cap zo small fit actual corner.1
  have jump := orderedEntry_sound geom (by have low := fit.1;omega) (box a) (box (finish a t)) (cells (c a) (c (finish a t))).2
  have no := close_sound A value S c fee a (finish a t) l r' wd.1 wd.2.1 wd.2.2.2.1 wd.2.2.2.2.1 rfl fit.1 (step true) (step false) jump
  rw [word_sum wd] at no
  have paid := scoped_price D hb M zo po small fit actual left right short count area ang shell E ori pos
  exact (not_lt_of_ge paid) no

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics.Cells
