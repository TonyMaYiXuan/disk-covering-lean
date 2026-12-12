module

public import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
public import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
public import DiskCovering.N29.Lower.B17.K11.UnpaidProbe
public import DiskCovering.N29.Lower.B17.K11.AdvanceProbe
public import DiskCovering.N29.Lower.B17.K11.ContractProbe
public import DiskCovering.N29.Lower.B17.K11.Bisector
public import DiskCovering.N29.Lower.B17.K11.Affine
public import DiskCovering.N29.Lower.B17.K11.FastEval
public import DiskCovering.N29.Lower.Classification.NativeIntervalBridge
meta import DiskCovering.N29.Lower.B17.K11.OriginalLineProbe
meta import DiskCovering.N29.Lower.B17.K11.MarkedRadialProbe
meta import DiskCovering.N29.Lower.B17.K11.UnpaidProbe
meta import DiskCovering.N29.Lower.B17.K11.AdvanceProbe
meta import DiskCovering.N29.Lower.B17.K11.Bisector
meta import DiskCovering.N29.Lower.B17.K11.FastEval
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical

def shellRoom (p q : Bool) (B : FaceBox) :=
  cost 1+(potBox q B.new B.hold B.angleNew).lo-(potBox p B.old B.hold B.angleOld).hi-shellCap B.old+tol 1
def directPrice (k : Kind) (p q : Bool) (B : FaceBox) (depth : ℕ) :=
  if k=.shell then shellCheck p q B (shellRoom p q B) (-tol 1) depth
  else ordinaryCheck p B (-tol (tag k)-(cost (tag k)-cost 0))

theorem directPrice_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (m : MarkDebit k p t l y) {depth : ℕ} (ok : directPrice k p q B depth=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  by_cases s : k=.shell
  · subst k
    obtain ⟨hh,ha,hb,hu,hv⟩ := hit
    have pr (hp : p=true) := m rfl hp
    have proof := shell_sound ok ha hb hh hu hv (fun h => ⟨by linarith only [ha.1,(pr h).1],(pr h).2⟩)
    simpa only [fee,ite_true,tag,Rat.cast_neg] using proof
  · rw [directPrice,ite_eq_right s] at ok
    have lemma' := ordinary_sound ok hit.1 hit.2.1 hit.2.2.1 hit.2.2.2.1 hit.2.2.2.2
    rw [fee,ite_eq_right s];push_cast at lemma';linarith only [lemma']

def affordable (k : Kind) (p q : Bool) (B : FaceBox) (depth : ℕ) :=
  directPrice k p q B depth || Centered.check k p q B depth

theorem affordable_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (m : MarkDebit k p t l y) {depth : ℕ} (ok : affordable k p q B depth=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  rcases Bool.or_eq_true_iff.mp ok with direct|centered
  · exact directPrice_sound hit m direct
  · exact Centered.sound hit m centered

def advanceFails (k : Kind) (B : FaceBox) :=
  let a := angleRow B.old B18.Classification.Eighteen.Chord.q
  let b := angleRow B.new B18.Classification.Eighteen.Chord.q
  (decide (B.angleNew.hi<B.angleOld.lo)) ||
    ((a.check B.old B18.Classification.Eighteen.Chord.q && b.check B.new B18.Classification.Eighteen.Chord.q) &&
      decide (a.upper+b.upper+(if k=.jump then 58/100 else 0)<B.angleNew.lo-B.angleOld.hi))

@[no_expose] def advanceFailsNative (k : Kind) (B : FaceBox) : Bool :=
  decide (B.angleNew.hi < B.angleOld.lo) ||
    Lower.NativeKernel.Interval.turnStop
      (if k = .jump then ⟨29, 50⟩ else Lower.NativeKernel.Q.zero)
      (Lower.Classification.NativeIntervalBridge.ofBounds B.old)
      (Lower.Classification.NativeIntervalBridge.ofBounds B.new)
      ⟨Lower.Classification.NativeBridge.ofRat (B.angleNew.lo - B.angleOld.hi),
        Lower.NativeKernel.Q.zero⟩

@[csimp] theorem advanceFails_eq_native : advanceFails = advanceFailsNative := by
  funext k B
  unfold advanceFails advanceFailsNative
  dsimp only
  congr 1
  have heD : 0 < (if k = .jump then (⟨29, 50⟩ : Lower.NativeKernel.Q)
      else Lower.NativeKernel.Q.zero).den := by
    split_ifs <;> decide
  have heR : Lower.Classification.NativeBridge.toRat
      (if k = .jump then (⟨29, 50⟩ : Lower.NativeKernel.Q)
        else Lower.NativeKernel.Q.zero) =
      (if k = .jump then (58 / 100 : ℚ) else 0) := by
    split_ifs <;> norm_num [Lower.Classification.NativeBridge.toRat, Lower.NativeKernel.Q.zero]
  have hT : Lower.Classification.NativeIntervalBridge.ValidB
      ⟨Lower.Classification.NativeBridge.ofRat (B.angleNew.lo - B.angleOld.hi),
        Lower.NativeKernel.Q.zero⟩ :=
    ⟨Lower.Classification.NativeBridge.ofRat_den_pos _, by show 0 < Lower.NativeKernel.Q.zero.den; decide⟩
  have hts := Lower.Classification.NativeIntervalBridge.turnStop_eq heD
    (Lower.Classification.NativeIntervalBridge.ofBounds_valid B.old)
    (Lower.Classification.NativeIntervalBridge.ofBounds_valid B.new) hT
  rw [heR, Lower.Classification.NativeIntervalBridge.toBounds_ofBounds,
      Lower.Classification.NativeIntervalBridge.toBounds_ofBounds] at hts
  rw [hts]
  simp only [Lower.Classification.NativeIntervalBridge.toBounds,
    Lower.Classification.NativeBridge.toRat_ofRat]
  rfl

theorem advance_sound {k : Kind} {B : FaceBox} {t : Vars} {p q : Bool}
    (hit : Inside B t) (real : Extra k p q t) (mode : k≠.shell) (ok : advanceFails k B=true) : False := by
  obtain ⟨lower,upper⟩ := real.2.2 mode
  rcases Bool.or_eq_true_iff.mp ok with impossible|both
  · have h : (B.angleNew.hi:ℝ)<B.angleOld.lo := by exact_mod_cast of_decide_eq_true impossible
    linarith only [h,lower,hit.2.2.2.1.1,hit.2.2.2.2.2]
  · obtain ⟨rows,near⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp rows
    have x := (angleRow B.old B18.Classification.Eighteen.Chord.q).sound l hit.2.1
    have z := (angleRow B.new B18.Classification.Eighteen.Chord.q).sound r hit.2.2.1
    have bound := of_decide_eq_true near
    have cap : ((angleRow B.old B18.Classification.Eighteen.Chord.q).upper:ℝ)+(angleRow B.new B18.Classification.Eighteen.Chord.q).upper+
        (if k=.jump then (58/100:ℝ) else 0)<(B.angleNew.lo:ℝ)-B.angleOld.hi := by
      have cast := (Rat.cast_lt (K:=ℝ)).2 bound
      simp only [Rat.cast_add,Rat.cast_sub] at cast
      by_cases j : k=.jump
      · simpa only [j,ite_true,Rat.cast_div,Rat.cast_ofNat] using cast
      · simpa only [j,ite_false,Rat.cast_zero] using cast
    linarith only [upper,cap,x,z,hit.2.2.2.1.2,hit.2.2.2.2.1]

def prune (k : Kind) (p q : Bool) (B : FaceBox) (depth : ℕ) : Bool :=
  (Jet.insideBox B Jet.probe || impossibleTriangle B) ||
    (if k=.shell then p && q && (Bisector.reject B innerRange || witnessRun B innerRange witnessRoot depth) else
      advanceFails k B || (decide (k=.ordinary) && (Bisector.reject B seamRange || witnessRun B seamRange witnessRoot depth)))
theorem prune_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} (hit : Inside B t)
    (geom : Edges t) (extra : Extra k p q t) {depth : ℕ} (success : prune k p q B depth=true) : False := by
  rcases Bool.or_eq_true_iff.mp success with out|branch
  · rcases Bool.or_eq_true_iff.mp out with inside|other
    · exact Jet.through_original hit geom inside
    · exact triangle_sound hit geom other
  by_cases same : k=.shell
  · simp only [same,ite_true] at branch
    obtain ⟨pair,ok⟩ := Bool.and_eq_true_iff.mp branch
    obtain ⟨old,new⟩ := Bool.and_eq_true_iff.mp pair
    rcases Bool.or_eq_true_iff.mp ok with plane|grid
    · exact Bisector.sound hit plane (extra.2.1 same old new)
    · exact disqualify hit (by norm_num [innerRange,eccentricity,B18.Classification.Eighteen.Chord.q]) depth grid (extra.2.1 same old new)
  · simp only [same,ite_false] at branch
    rcases Bool.or_eq_true_iff.mp branch with turn|bis
    · exact advance_sound hit extra same turn
    obtain ⟨raw,ok⟩ := Bool.and_eq_true_iff.mp bis
    rcases Bool.or_eq_true_iff.mp ok with plane|grid
    · exact Bisector.sound hit plane (extra.1 (of_decide_eq_true raw))
    · exact disqualify hit (by norm_num [seamRange,pointBounds,B18.Classification.Eighteen.Chord.q]) depth grid (extra.1 (of_decide_eq_true raw))

def halve (axis : Fin 5) (right : Bool) (B : FaceBox) : FaceBox :=
  let f := if right then rightHalf else leftHalf
  match axis with
  | 0 => {B with hold := f B.hold}
  | 1 => {B with old := f B.old}
  | 2 => {B with new := f B.new}
  | 3 => {B with angleOld := f B.angleOld}
  | _ => {B with angleNew := f B.angleNew}

theorem split_covers (axis : Fin 5) {B : FaceBox} {t : Vars} (h : Inside B t) :
    Inside (halve axis false B) t ∨ Inside (halve axis true B) t := by
  rcases h with ⟨u,a,b,l,r⟩
  have U := midpoint_cases u;have A := midpoint_cases a;have B' := midpoint_cases b
  have L := midpoint_cases l;have R := midpoint_cases r
  have values : axis=0 ∨ axis=1 ∨ axis=2 ∨ axis=3 ∨ axis=4 := by
    exact (by decide +kernel : ∀ i : Fin 5,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) axis
  rcases values with rfl|rfl|rfl|rfl|rfl
  · exact U.elim (fun h => Or.inl ⟨h,a,b,l,r⟩) (fun h => Or.inr ⟨h,a,b,l,r⟩)
  · exact A.elim (fun h => Or.inl ⟨u,h,b,l,r⟩) (fun h => Or.inr ⟨u,h,b,l,r⟩)
  · exact B'.elim (fun h => Or.inl ⟨u,a,h,l,r⟩) (fun h => Or.inr ⟨u,a,h,l,r⟩)
  · exact L.elim (fun h => Or.inl ⟨u,a,b,h,r⟩) (fun h => Or.inr ⟨u,a,b,h,r⟩)
  · exact R.elim (fun h => Or.inl ⟨u,a,b,l,h⟩) (fun h => Or.inr ⟨u,a,b,l,h⟩)

def splitAxis (B : FaceBox) : Fin 5 := Id.run do
  let score : Vector ℚ 5 := #v[width B.hold,width B.old,width B.new,2*width B.angleOld,2*width B.angleNew]
  let mut j : Fin 5 := 0
  for i in List.finRange 5 do
    if score.get j < score.get i then j := i
  return j

structure Fuel where
  outer : ℕ
  moment : ℕ
  witness : ℕ
  deriving Repr

def localFee (k : Kind) (p q : Bool) (B : FaceBox) (m : ℕ) :=
  ((OriginalLine.paid k p q B || (decide (k=.jump ∧ p=false ∧ q=false) && Jet.insideBox B Jet.feeFace)) ||
    (OriginalMark.sourcePrice k p q B || OriginalMark.attempt k p q B m)) || ((Unpaid.savedPrice k p q B || AdvanceLine.sourcePrice k p q B) || Jet.automatic k p q B m)

theorem localFee_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (h : Inside B t) (g : Edges t) (extra : Extra k p q t) (m : MarkDebit k p t l y) {d : ℕ} (ok : localFee k p q B d=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  rcases Bool.or_eq_true_iff.mp ok with first|fit
  · rcases Bool.or_eq_true_iff.mp first with owner|shell
    · rcases Bool.or_eq_true_iff.mp owner with actualLine|sample
      · exact OriginalLine.paid_sound h g actualLine
      · obtain ⟨mode,box⟩:=Bool.and_eq_true_iff.mp sample
        obtain ⟨rfl,rfl,rfl⟩:=of_decide_eq_true mode
        exact Jet.fee_subbox h g box
    · rcases Bool.or_eq_true_iff.mp shell with original|other
      · exact OriginalMark.source_paid h g m original
      · exact OriginalMark.attempt_sound h g m other
  · rcases Bool.or_eq_true_iff.mp fit with saved|other
    · rcases Bool.or_eq_true_iff.mp saved with unpaid|advance
      · exact Unpaid.saved_price_sound h g extra unpaid
      · exact AdvanceLine.original_price h g extra advance
    · exact Jet.automatic_sound h g m other

def shellRoomWith (p q : Bool) (B : FaceBox) (sc : ℚ) : ℚ :=
  cost 1 + (FastEval.potBoxFast q B.new B.hold B.angleNew).lo -
    (FastEval.potBoxFast p B.old B.hold B.angleOld).hi - sc + tol 1

def centeredRoomWith (k : Kind) (sc : ℚ) (inc : FastEval.Form48) : ℚ :=
  inc.lowerQ + tol (tag k) - sc

def ordDirectRoomWith (k : Kind) (p : Bool) (B : FaceBox) (sc : ℚ) : ℚ :=
  cost (tag k) + (FastEval.potBoxFast p B.hold B.new B.angleNew).lo -
    (FastEval.potBoxFast p B.hold B.old B.angleOld).hi - adv * (B.angleNew.hi - B.angleOld.lo) -
    sc + tol (tag k)

def fastShellAff (p q : Bool) (moment : ℕ) (B : FaceBox) (capOK : Bool) (sc : ℚ)
    (inc : FastEval.Form48) : Bool :=
  capOK &&
    let r1 := shellRoomWith p q B sc
    let r2 := centeredRoomWith .shell sc inc
    if p then FastEval.momentRunFast B.old (max r1 r2) ⟨B.old.lo - eccentricity, 2⟩ moment
    else decide (0 ≤ r1 ∨ 0 ≤ r2)

theorem fastShellAff_sound {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (m : MarkDebit .shell p t l y) {moment : ℕ}
    {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → shellPay t.a ≤ (sc : ℝ))
    (ok : fastShellAff p q moment B capOK sc (FastEval.incomeFormFast48 .shell p q B) = true) :
    -(tol (tag .shell) : ℝ) ≤ fee .shell p q t l y := by
  obtain ⟨hcap, hrest⟩ := Bool.and_eq_true_iff.mp ok
  have fixed : shellPay t.a ≤ (sc : ℝ) := hPay hcap
  let inc := FastEval.incomeFormFast48 .shell p q B
  let r1 := shellRoomWith p q B sc
  let r2 := centeredRoomWith .shell sc inc
  have hr1_bd : (r1 : ℝ) - (tol 1 : ℝ) ≤
      (cost 1 : ℝ) + pot q t.b t.h t.v - pot p t.a t.h t.u - shellPay t.a := by
    have old := (FastEval.potBoxFast_sound p hit.2.1 hit.1 hit.2.2.2.1).2
    have new := (FastEval.potBoxFast_sound q hit.2.2.1 hit.1 hit.2.2.2.2).1
    dsimp [r1, shellRoomWith]; push_cast; linarith only [old, new, fixed]
  have hr2_bd : (r2 : ℝ) - (tol 1 : ℝ) ≤
      (cost 1 : ℝ) + pot q t.b t.h t.v - pot p t.a t.h t.u - shellPay t.a := by
    have incoming := FastEval.Form48.lower_sound (Jet.normalizes hit).1 (FastEval.incomeFast48_sound .shell p q hit)
    simp only [Centered.income, ite_true] at incoming
    dsimp [r2, centeredRoomWith, tag]; push_cast; linarith only [incoming, fixed]
  cases p
  · simp only [Bool.false_eq_true, ite_false] at hrest
    rcases of_decide_eq_true hrest with h1 | h2
    · have h1r : (0 : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast h1
      simp only [fee, ite_true, shellLocal, tag, Bool.false_eq_true, ite_false]
      linarith only [hr1_bd, h1r]
    · have h2r : (0 : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast h2
      simp only [fee, ite_true, shellLocal, tag, Bool.false_eq_true, ite_false]
      linarith only [hr2_bd, h2r]
  · simp only [ite_true] at hrest
    obtain ⟨a, b, c, d⟩ := m rfl rfl
    have hmark := FastEval.momentRunFast_sound moment hrest hit.2.1
      (show Contains ⟨B.old.lo - eccentricity, 2⟩ l by
        constructor
        · change ((B.old.lo - eccentricity : ℚ) : ℝ) ≤ l
          push_cast
          have h : (B.old.lo : ℝ) ≤ t.a := hit.2.1.1
          simpa only [eccentricity, Rat.cast_sub, Rat.cast_ofNat] using
            (sub_le_sub_right h (eccentricity : ℝ)).trans a
        · exact_mod_cast b) c d
    by_cases h12 : r1 ≤ r2
    · have hmax : ((max r1 r2 : ℚ) : ℝ) = (r2 : ℝ) := congrArg (Rat.cast : ℚ → ℝ) (max_eq_right h12)
      have hm : markPay t.a l y ≤ (r2 : ℝ) := hmax ▸ hmark
      simp only [fee, ite_true, shellLocal, tag]
      linarith only [hr2_bd, hm]
    · have hmax : ((max r1 r2 : ℚ) : ℝ) = (r1 : ℝ) := congrArg (Rat.cast : ℚ → ℝ) (max_eq_left (le_of_not_ge h12))
      have hm : markPay t.a l y ≤ (r1 : ℝ) := hmax ▸ hmark
      simp only [fee, ite_true, shellLocal, tag]
      linarith only [hr1_bd, hm]

def fastOrdAff (k : Kind) (p : Bool) (B : FaceBox) (capOK : Bool) (sc : ℚ) (inc : FastEval.Form48) : Bool :=
  capOK && decide (0 ≤ centeredRoomWith k sc inc ∨ (0 ≤ adv ∧ 0 ≤ ordDirectRoomWith k p B sc))

private theorem fastOrdAff_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hk : k ≠ .shell) (hit : Inside B t) {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → ownerPay t.a ≤ (sc : ℝ))
    (ok : fastOrdAff k p B capOK sc (FastEval.incomeFormFast48 k p q B) = true) : -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  obtain ⟨hcap, hrest⟩ := Bool.and_eq_true_iff.mp ok
  have occ : ownerPay t.a ≤ (sc : ℝ) := hPay hcap
  rcases of_decide_eq_true hrest with hcent | hdir
  · have incoming := FastEval.Form48.lower_sound (Jet.normalizes hit).1 (FastEval.incomeFast48_sound k p q hit)
    have hbd : (0 : ℝ) ≤ (centeredRoomWith k sc (FastEval.incomeFormFast48 k p q B) : ℝ) := by exact_mod_cast hcent
    simp only [centeredRoomWith, Rat.cast_sub, Rat.cast_add] at hbd
    simp only [Centered.income, hk, ite_false] at incoming
    simp only [fee, hk, ite_false, ordinaryNet]
    linarith only [incoming, occ, hbd]
  · obtain ⟨hadv, hbd0⟩ := hdir
    have pos : (0 : ℝ) ≤ (adv : ℝ) := by exact_mod_cast hadv
    have loNew := (FastEval.potBoxFast_sound p hit.1 hit.2.2.1 hit.2.2.2.2).1
    have hiOld := (FastEval.potBoxFast_sound p hit.1 hit.2.1 hit.2.2.2.1).2
    have march := mul_le_mul_of_nonneg_left (sub_le_sub hit.2.2.2.2.2 hit.2.2.2.1.1) pos
    have hbd : (0 : ℝ) ≤ (ordDirectRoomWith k p B sc : ℝ) := by exact_mod_cast hbd0
    simp only [ordDirectRoomWith, Rat.cast_sub, Rat.cast_add, Rat.cast_mul] at hbd
    simp only [fee, hk, ite_false, ordinaryNet]
    linarith only [loNew, hiOld, march, occ, hbd]

def fastAff (k : Kind) (p q : Bool) (moment : ℕ) (B : FaceBox) (capOK : Bool) (sc : ℚ)
    (inc : FastEval.Form48) : Bool :=
  if k == .shell then fastShellAff p q moment B capOK sc inc
  else fastOrdAff k p B capOK sc inc

private theorem fastAff_sound {k : Kind} {p q : Bool} {moment : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (m : MarkDebit k p t l y)
    {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → (if k = .shell then shellPay t.a else ownerPay t.a) ≤ (sc : ℝ))
    (ok : fastAff k p q moment B capOK sc (FastEval.incomeFormFast48 k p q B) = true) :
    -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  by_cases hk : k = .shell
  · subst hk
    exact fastShellAff_sound hit m (fun hc => by simpa using hPay hc) (by simpa [fastAff] using ok)
  · simp only [fastAff, beq_iff_eq, hk, ite_false] at ok
    exact fastOrdAff_sound hk hit (fun hc => by simpa [hk] using hPay hc) ok

def fastPrune (k : Kind) (p q : Bool) (witness : ℕ) (B : FaceBox) : Bool :=
  (Jet.insideBox B Jet.probe || FastEval.impossibleTriangleFast B) ||
    (if k == .shell then p && q && (FastEval.bisectorRejectFast B innerRange || FastEval.witnessRunFast B innerRange witnessRoot witness)
     else advanceFails k B || (decide (k = .ordinary) && (FastEval.bisectorRejectFast B seamRange || FastEval.witnessRunFast B seamRange witnessRoot witness)))

private theorem fastPrune_sound {k : Kind} {p q : Bool} {witness : ℕ} {B : FaceBox}
    {t : Vars} (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t)
    (ok : fastPrune k p q witness B = true) : False := by
  unfold fastPrune at ok
  rcases Bool.or_eq_true_iff.mp ok with hOut | hBr
  · rcases Bool.or_eq_true_iff.mp hOut with hIn | hTri
    · exact Jet.through_original hit geom hIn
    · exact FastEval.impossibleTriangleFast_sound hit geom hTri
  · by_cases hk : k = .shell
    · subst hk
      simp only [beq_self_eq_true, ite_true] at hBr
      obtain ⟨hpq, hBW⟩ := Bool.and_eq_true_iff.mp hBr
      obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hpq
      rcases Bool.or_eq_true_iff.mp hBW with hBis | hWit
      · exact FastEval.bisectorRejectFast_sound hit hBis (extra.2.1 rfl hp hq)
      · exact FastEval.witnessRunFast_sound hit (by norm_num [innerRange, eccentricity, B18.Classification.Eighteen.Chord.q]) witness hWit (extra.2.1 rfl hp hq)
    · simp only [beq_iff_eq, hk, ite_false] at hBr
      rcases Bool.or_eq_true_iff.mp hBr with hAdv | hOrd
      · exact advance_sound hit extra hk hAdv
      · obtain ⟨hOrd', hBW⟩ := Bool.and_eq_true_iff.mp hOrd
        rcases Bool.or_eq_true_iff.mp hBW with hBis | hWit
        · exact FastEval.bisectorRejectFast_sound hit hBis (extra.1 (of_decide_eq_true hOrd'))
        · exact FastEval.witnessRunFast_sound hit (by norm_num [seamRange, pointBounds, B18.Classification.Eighteen.Chord.q]) witness hWit (extra.1 (of_decide_eq_true hOrd'))

def fastStaticLoc (k : Kind) (p q : Bool) (B : FaceBox) : Bool :=
  (decide (k = .jump ∧ p = false ∧ q = false) && Jet.insideBox B Jet.feeFace) ||
  AdvanceLine.sourcePrice k p q B ||
  Unpaid.savedPrice k p q B ||
  OriginalMark.sourcePrice k p q B

private theorem fastStaticLoc_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t) (m : MarkDebit k p t l y)
    (ok : fastStaticLoc k p q B = true) : -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  unfold fastStaticLoc at ok
  rcases Bool.or_eq_true_iff.mp ok with hS123 | hS4
  · rcases Bool.or_eq_true_iff.mp hS123 with hS12 | hS3
    · rcases Bool.or_eq_true_iff.mp hS12 with hS1 | hS2
      · obtain ⟨hMode, hBox⟩ := Bool.and_eq_true_iff.mp hS1
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hMode
        exact Jet.fee_subbox hit geom hBox
      · exact AdvanceLine.original_price hit geom extra hS2
    · exact Unpaid.saved_price_sound hit geom extra hS3
  · exact OriginalMark.source_paid hit geom m hS4

private theorem rat_le_lowerQ (q : ℚ) (a : FastEval.Form48)
    (h : q.num * (FastEval.scale48 : ℤ) ≤ a.lowerNum * (q.den : ℤ)) :
    (q : ℝ) ≤ (a.lowerQ : ℝ) := by
  have hS : (0 : ℝ) < (FastEval.scale48 : ℝ) := by norm_num [FastEval.scale48]
  have hqd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hcast : (q.num : ℝ) * (FastEval.scale48 : ℝ) ≤ (a.lowerNum : ℝ) * (q.den : ℝ) := by exact_mod_cast h
  have hqEq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  dsimp [FastEval.Form48.lowerQ]
  rw [hqEq]; push_cast
  rw [div_le_div_iff₀ hqd hS]
  exact hcast

private theorem formsFast48_subComb_lower {B : FaceBox} {t : Vars} (hit : Inside B t) (geom : Edges t)
    {base : FastEval.Form48} {s : ℝ} (hb : FastEval.F48Holds base (Jet.normalized B t) s)
    (v0 v1 v2 v3 v4 : ℤ) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hv4 : 0 ≤ v4) :
    ((base.subComb30 (FastEval.formsFast48 B) v0 v1 v2 v3 v4).lowerQ : ℝ) ≤ s := by
  have hx := (Jet.normalizes hit).1
  have hc := FastEval.Form48.subComb30_sound hx hb
    (by simpa [FastEval.Forms48.get] using FastEval.encloseFast48 hit 0)
    (by simpa [FastEval.Forms48.get] using FastEval.encloseFast48 hit 1)
    (by simpa [FastEval.Forms48.get] using FastEval.encloseFast48 hit 2)
    (by simpa [FastEval.Forms48.get] using FastEval.encloseFast48 hit 3)
    (by simpa [FastEval.Forms48.get] using FastEval.encloseFast48 hit 4)
    hv0 hv1 hv2 hv3 hv4
  have hlo := FastEval.Form48.lower_sound hx hc
  have hS30 : (0 : ℝ) < (FastEval.scale30Z : ℝ) := by norm_num [FastEval.scale30Z]
  have hterm (v : ℤ) (hv : 0 ≤ v) (i : Fin 5) :
      0 ≤ ((v : ℝ) / (FastEval.scale30Z : ℝ)) * (Jet.rows t).get i :=
    mul_nonneg (div_nonneg (by exact_mod_cast hv) hS30.le) (Jet.feasible geom i)
  have h0 := hterm v0 hv0 0; have h1 := hterm v1 hv1 1
  have h2 := hterm v2 hv2 2; have h3 := hterm v3 hv3 3; have h4 := hterm v4 hv4 4
  linarith only [hlo, h0, h1, h2, h3, h4]

def fastLinePaid (k : Kind) (fs : FastEval.Forms48) (nf : FastEval.Form48) : Bool :=
  let t := -(tol (tag k))
  decide (t.num * (FastEval.scale48 : ℤ) ≤ nf.lowerNum * (t.den : ℤ)) ||
    let vL := FastEval.fitFast48 nf fs 3
    if 0 ≤ vL.1 && 0 ≤ vL.2.1 && 0 ≤ vL.2.2.1 && 0 ≤ vL.2.2.2.1 && 0 ≤ vL.2.2.2.2 then
      let ch := nf.subComb30 fs vL.1 vL.2.1 vL.2.2.1 vL.2.2.2.1 vL.2.2.2.2
      decide (t.num * (FastEval.scale48 : ℤ) ≤ ch.lowerNum * (t.den : ℤ))
    else false

private theorem fastLinePaid_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hk : k ≠ .shell) (hit : Inside B t) (geom : Edges t)
    {L : OriginalLine.Line} (hSup : OriginalLine.supports L B.old = true)
    (ok : fastLinePaid k (FastEval.formsFast48 B)
      ((FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))) = true) :
    -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  let inc := FastEval.incomeFormFast48 k p q B
  let fs := FastEval.formsFast48 B
  let nf := inc.sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))
  have hRadius : Jet.Holds (Jet.input B 1) (Jet.normalized B t) t.a := (Jet.normalizes hit).2 1
  have hAffine := Jet.plus_sound (Jet.times_sound (OriginalLine.rate L) hRadius)
    (Jet.val_sound (OriginalLine.constant L) (Jet.normalized B t))
  have hRad48 : FastEval.F48Holds (FastEval.Form48.fromJet (OriginalLine.radialForm L B))
      (Jet.normalized B t) ((OriginalLine.rate L : ℝ) * t.a + (OriginalLine.constant L : ℝ)) :=
    FastEval.Form48.fromJet_sound (Jet.normalizes hit).1 hAffine
  have hNf : FastEval.F48Holds nf (Jet.normalized B t)
      (Centered.income k p q t - ((OriginalLine.rate L : ℝ) * t.a + (OriginalLine.constant L : ℝ))) :=
    FastEval.Form48.sub_sound (FastEval.incomeFast48_sound k p q hit) hRad48
  have hUpper := (OriginalLine.line_sound hit.2.1 hSup).2
  unfold fastLinePaid at ok
  rcases Bool.or_eq_true_iff.mp ok with h0 | hFit
  · have hq : ((-(tol (tag k)) : ℚ) : ℝ) ≤ (nf.lowerQ : ℝ) :=
      rat_le_lowerQ (-(tol (tag k))) nf (of_decide_eq_true h0)
    have hlo := hq.trans (FastEval.Form48.lower_sound (Jet.normalizes hit).1 hNf)
    simp only [Centered.income, hk, ite_false, Rat.cast_neg] at hlo
    simp only [fee, hk, ite_false, ordinaryNet]
    linarith only [hlo, hUpper]
  · set vL := FastEval.fitFast48 nf fs 3
    by_cases hSign : (0 ≤ vL.1 && 0 ≤ vL.2.1 && 0 ≤ vL.2.2.1 && 0 ≤ vL.2.2.2.1 && 0 ≤ vL.2.2.2.2) = true
    · simp only [hSign, ite_true] at hFit
      have hv4 : 0 ≤ vL.2.2.2.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hSign).2
      have h123 := (Bool.and_eq_true_iff.mp hSign).1
      have hv3 : 0 ≤ vL.2.2.2.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h123).2
      have h12 := (Bool.and_eq_true_iff.mp h123).1
      have hv2 : 0 ≤ vL.2.2.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h12).2
      have h01 := (Bool.and_eq_true_iff.mp h12).1
      have hv1 : 0 ≤ vL.2.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h01).2
      have hv0 : 0 ≤ vL.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h01).1
      set ch := nf.subComb30 fs vL.1 vL.2.1 vL.2.2.1 vL.2.2.2.1 vL.2.2.2.2
      have hq : ((-(tol (tag k)) : ℚ) : ℝ) ≤ (ch.lowerQ : ℝ) :=
        rat_le_lowerQ (-(tol (tag k))) ch (of_decide_eq_true hFit)
      have hlo := hq.trans (formsFast48_subComb_lower hit geom hNf vL.1 vL.2.1 vL.2.2.1 vL.2.2.2.1 vL.2.2.2.2
        hv0 hv1 hv2 hv3 hv4)
      simp only [Centered.income, hk, ite_false, Rat.cast_neg] at hlo
      simp only [fee, hk, ite_false, ordinaryNet]
      linarith only [hlo, hUpper]
    · simp only [hSign, Bool.false_eq_true, ite_false] at hFit

def fastMarkPaid (k : Kind) (p : Bool) (moment : ℕ) (B : FaceBox)
    (capOK : Bool) (sc : ℚ) (inc ch : FastEval.Form48) (vAutoOK : Bool) : Bool :=
  if k == .shell && p && capOK then
    let r0 := inc.lowerQ + tol 1
    let r1 := if vAutoOK then ch.lowerQ + tol 1 else r0
    FastEval.coverFast B.old sc (max r0 r1) (OriginalMark.distances B.old) moment
  else false

private theorem fastMarkPaid_sound {k : Kind} {p q : Bool} {moment : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (m : MarkDebit k p t l y)
    {capOK : Bool} {sc : ℚ}
    (hPay : k = .shell → capOK = true → shellPay t.a ≤ (sc : ℝ))
    {vAutoOK : Bool} {ch : FastEval.Form48}
    (hch : vAutoOK = true → (ch.lowerQ : ℝ) ≤ Centered.income k p q t)
    (ok : fastMarkPaid k p moment B capOK sc (FastEval.incomeFormFast48 k p q B) ch vAutoOK = true) :
    -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  unfold fastMarkPaid at ok
  have hk : k = .shell := by
    by_contra hne; simp [hne] at ok
  subst hk
  have hp : p = true := by
    by_contra hne
    have hpf : p = false := Bool.eq_false_iff.mpr hne
    simp [hpf] at ok
  subst hp
  have hCap : capOK = true := by
    by_contra hne
    have hcf : capOK = false := Bool.eq_false_iff.mpr hne
    simp [hcf] at ok
  have hShell : shellPay t.a ≤ (sc : ℝ) := hPay rfl hCap
  let inc := FastEval.incomeFormFast48 .shell true q B
  let r0 := inc.lowerQ + tol 1
  let r1 := if vAutoOK then ch.lowerQ + tol 1 else r0
  have hCov : FastEval.coverFast B.old sc (max r0 r1) (OriginalMark.distances B.old) moment = true := by
    simpa [hCap, inc, r0, r1] using ok
  obtain ⟨_, _, low, high⟩ := m rfl rfl
  by_cases hv : vAutoOK = true
  · by_cases h01 : r0 ≤ r1
    · rw [max_eq_right h01] at hCov
      have hinc := hch hv
      have hspend := FastEval.coverFast_sound hit.2.1 (OriginalMark.radius_range hit.2.1 m) low high hShell moment hCov
      simp only [fee, ite_true, shellLocal, Centered.income, tag] at *
      have hr1 : (r1 : ℝ) = (ch.lowerQ : ℝ) + (tol 1 : ℝ) := by
        simp only [r1, hv, ite_true, Rat.cast_add]
      linarith only [hspend, hinc, hr1]
    · rw [max_eq_left (le_of_not_ge h01)] at hCov
      have lo := FastEval.Form48.lower_sound (Jet.normalizes hit).1 (FastEval.incomeFast48_sound .shell true q hit)
      have hspend := FastEval.coverFast_sound hit.2.1 (OriginalMark.radius_range hit.2.1 m) low high hShell moment hCov
      simp only [fee, ite_true, shellLocal, Centered.income, tag] at *
      have hr0 : (r0 : ℝ) = (inc.lowerQ : ℝ) + (tol 1 : ℝ) := by dsimp [r0]; push_cast; rfl
      linarith only [hspend, lo, hr0]
  · have hvf : vAutoOK = false := Bool.eq_false_iff.mpr hv
    have h01 : max r0 r1 = r0 := by simp [r1, hvf]
    rw [h01] at hCov
    have lo := FastEval.Form48.lower_sound (Jet.normalizes hit).1 (FastEval.incomeFast48_sound .shell true q hit)
    have hspend := FastEval.coverFast_sound hit.2.1 (OriginalMark.radius_range hit.2.1 m) low high hShell moment hCov
    simp only [fee, ite_true, shellLocal, Centered.income, tag] at *
    have hr0 : (r0 : ℝ) = (inc.lowerQ : ℝ) + (tol 1 : ℝ) := by dsimp [r0]; push_cast; rfl
    linarith only [hspend, lo, hr0]

def fastFundedPaid (k : Kind) (p _q : Bool) (_moment : ℕ) (_B : FaceBox)
    (capOK : Bool) (sc : ℚ) (_inc ch : FastEval.Form48) (vAutoOK : Bool) : Bool :=
  if vAutoOK && capOK then
    let rm := ch.lowerQ + tol (tag k) - sc
    if k == .shell then
      if p then false
      else decide (0 ≤ rm)
    else decide (0 ≤ rm)
  else false

private theorem fastFundedPaid_sound {k : Kind} {p q : Bool} {moment : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (_hit : Inside B t) (_m : MarkDebit k p t l y)
    {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → (if k = .shell then shellPay t.a else ownerPay t.a) ≤ (sc : ℝ))
    {vAutoOK : Bool} {ch : FastEval.Form48}
    (hch : vAutoOK = true → (ch.lowerQ : ℝ) ≤ Centered.income k p q t)
    (ok : fastFundedPaid k p q moment B capOK sc (FastEval.incomeFormFast48 k p q B) ch vAutoOK = true) :
    -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  unfold fastFundedPaid at ok
  have hvc : (vAutoOK && capOK) = true := by
    by_contra hne
    have hvf : (vAutoOK && capOK) = false := Bool.eq_false_iff.mpr hne
    simp [hvf] at ok
  obtain ⟨hv', hcap⟩ := Bool.and_eq_true_iff.mp hvc
  have hinc := hch hv'
  let rm := ch.lowerQ + tol (tag k) - sc
  by_cases hk : k = .shell
  · subst hk
    cases p with
    | true => simp [hvc] at ok
    | false =>
      have hFund' : decide (0 ≤ rm) = true := by simpa [rm, hvc] using ok
      have fixed : shellPay t.a ≤ (sc : ℝ) := by simpa using hPay hcap
      have pay : (0 : ℝ) ≤ (rm : ℝ) := by exact_mod_cast of_decide_eq_true hFund'
      simp only [Centered.income, ite_true] at hinc
      simp only [rm, tag, Rat.cast_sub, Rat.cast_add] at pay
      simp only [fee, ite_true, shellLocal, tag, Bool.false_eq_true, ite_false]
      linarith only [hinc, fixed, pay]
  · have hmargin : decide (0 ≤ rm) = true := by
      simpa [rm, hvc, hk] using ok
    have pay : ownerPay t.a ≤ (sc : ℝ) := by simpa [hk] using hPay hcap
    have bound : (0 : ℝ) ≤ (rm : ℝ) := by exact_mod_cast of_decide_eq_true hmargin
    simp only [rm, Rat.cast_sub, Rat.cast_add] at bound
    simp only [Centered.income, hk, ite_false] at hinc
    simp only [fee, hk, ite_false, ordinaryNet]
    linarith only [hinc, pay, bound]

def fastProjected (k : Kind) (_p _q : Bool) (B : FaceBox)
    (fs : FastEval.Forms48) (lineAndNet : Option (OriginalLine.Line × FastEval.Form48)) : FastEval.Region15 :=
  let baseRows := [fs.f0, fs.f1, fs.f2, fs.f3, fs.f4]
  match lineAndNet with
  | none => FastEval.passes15 baseRows FastEval.Region15.initial 3
  | some (_, nf) =>
    let a := FastEval.supportArr FastEval.advCapArr B.old
    let b := FastEval.supportArr FastEval.advCapArr B.new
    let advRows :=
      if FastEval.supportsRawArr FastEval.advCapArr a B.old &&
          FastEval.supportsRawArr FastEval.advCapArr b B.new then
        [FastEval.Form48.fromJet (AdvanceLine.joint k B a b)]
      else []
    let diffRow := (FastEval.Form48.input48 B 4).sub (FastEval.Form48.input48 B 3)
    let feeRow := (FastEval.Form48.fromQ (-tol (tag k))).sub nf
    FastEval.passes15 ((baseRows ++ [diffRow, feeRow]) ++ advRows) FastEval.Region15.initial 3

private theorem fastProjected_sound {k : Kind} {p q : Bool} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t)
    (lineAndNet : Option (OriginalLine.Line × FastEval.Form48))
    (hLN : ∀ L nf, lineAndNet = some (L, nf) →
      k ≠ .shell ∧ OriginalLine.supports L B.old = true ∧
      nf = (FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))) :
    -(tol (tag k) : ℝ) ≤ fee k p q t l y ∨
    FastEval.Admits15 (fastProjected k p q B (FastEval.formsFast48 B) lineAndNet) (Jet.normalized B t) := by
  by_cases feeOK : -(tol (tag k) : ℝ) ≤ fee k p q t l y
  · exact Or.inl feeOK
  · right
    have hUnder : fee k p q t l y < -(tol (tag k) : ℝ) := lt_of_not_ge feeOK
    have initAdm : FastEval.Admits15 FastEval.Region15.initial (Jet.normalized B t) :=
      FastEval.Admits15_initial (Jet.normalizes hit).1
    have hRestr : ∀ f ∈ [(FastEval.formsFast48 B).f0, (FastEval.formsFast48 B).f1,
        (FastEval.formsFast48 B).f2, (FastEval.formsFast48 B).f3, (FastEval.formsFast48 B).f4],
        ∃ s : ℝ, FastEval.F48Holds f (Jet.normalized B t) s ∧ 0 ≤ s := by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, FastEval.encloseFast48 hit 0, Jet.feasible geom 0⟩
      · exact ⟨_, FastEval.encloseFast48 hit 1, Jet.feasible geom 1⟩
      · exact ⟨_, FastEval.encloseFast48 hit 2, Jet.feasible geom 2⟩
      · exact ⟨_, FastEval.encloseFast48 hit 3, Jet.feasible geom 3⟩
      · exact ⟨_, FastEval.encloseFast48 hit 4, Jet.feasible geom 4⟩
    cases hres : lineAndNet with
    | none =>
      unfold fastProjected
      exact FastEval.passes15_safe initAdm hRestr 3
    | some pnf =>
      rcases pnf with ⟨L, nf⟩
      obtain ⟨hk, hSup, hNfEq⟩ := hLN L nf hres
      subst hNfEq
      unfold fastProjected
      apply FastEval.passes15_safe initAdm
      intro f hf
      rcases List.mem_append.mp hf with hPref | hAdv
      · rcases List.mem_append.mp hPref with hGeom | hMid
        · exact hRestr f hGeom
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hMid
          rcases hMid with rfl | rfl
          · exact ⟨t.v - t.u,
              FastEval.Form48.sub_sound (FastEval.Form48.input48_sound hit 4) (FastEval.Form48.input48_sound hit 3),
              (extra.2.2 hk).1⟩
          · have raw : Jet.Holds (Jet.input B 1) (Jet.normalized B t) t.a := (Jet.normalizes hit).2 1
            have affine := Jet.plus_sound (Jet.times_sound (OriginalLine.rate L) raw)
              (Jet.val_sound (OriginalLine.constant L) (Jet.normalized B t))
            have bound := (OriginalLine.line_sound hit.2.1 hSup).2
            have hRad48 := FastEval.Form48.fromJet_sound (Jet.normalizes hit).1 affine
            have hNf := FastEval.Form48.sub_sound (FastEval.incomeFast48_sound k p q hit) hRad48
            have total := FastEval.Form48.sub_sound
              (FastEval.Form48.fromQ_sound (-tol (tag k)) (Jet.normalized B t)) hNf
            refine ⟨_, total, ?_⟩
            simp only [fee, hk, ite_false, ordinaryNet] at hUnder
            simp only [Centered.income, hk, ite_false, Rat.cast_neg]
            linarith only [hUnder, bound]
      · by_cases hAdvOK : (FastEval.supportsRawArr FastEval.advCapArr
            (FastEval.supportArr FastEval.advCapArr B.old) B.old &&
            FastEval.supportsRawArr FastEval.advCapArr
            (FastEval.supportArr FastEval.advCapArr B.new) B.new) = true
        · simp only [hAdvOK, ite_true, List.mem_singleton] at hAdv
          subst hAdv
          let a := FastEval.supportArr FastEval.advCapArr B.old
          let b := FastEval.supportArr FastEval.advCapArr B.new
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hAdvOK
          have ca : OriginalLine.supportsFor AdvanceLine.angleMass a B.old = true :=
            FastEval.supportsRawArr_adv_sound ha
          have cb : OriginalLine.supportsFor AdvanceLine.angleMass b B.new = true :=
            FastEval.supportsRawArr_adv_sound hb
          have first := (AdvanceLine.line_bound hit.2.1 ca).2
          have second := (AdvanceLine.line_bound hit.2.2.1 cb).2
          have turn := (extra.2.2 hk).2
          let mQ : ℚ := if k = .jump then 58 / 100 else 0
          have realMark : (mQ : ℝ) = (if k = .jump then (58 / 100 : ℝ) else 0) := by
            dsimp [mQ]; split <;> norm_num
          have flo := Jet.plus_sound (Jet.times_sound (OriginalLine.rate a) ((Jet.normalizes hit).2 1))
            (Jet.val_sound (OriginalLine.constant a) (Jet.normalized B t))
          have fhi := Jet.plus_sound (Jet.times_sound (OriginalLine.rate b) ((Jet.normalizes hit).2 2))
            (Jet.val_sound (OriginalLine.constant b) (Jet.normalized B t))
          have v := Jet.plus_sound (Jet.plus_sound flo fhi) (Jet.plus_sound (Jet.val_sound mQ (Jet.normalized B t))
            (Jet.sub_sound ((Jet.normalizes hit).2 3) ((Jet.normalizes hit).2 4)))
          have hj := FastEval.Form48.fromJet_sound (Jet.normalizes hit).1 v
          refine ⟨_, hj, ?_⟩
          change 0 ≤ ((OriginalLine.rate a : ℝ) * t.a + (OriginalLine.constant a : ℝ)) +
            ((OriginalLine.rate b : ℝ) * t.b + (OriginalLine.constant b : ℝ)) + ((mQ : ℝ) + (t.u - t.v))
          rw [← realMark] at turn
          linarith only [first, second, turn]
        · simp [hAdvOK] at hAdv

def fastLineAndNet (k : Kind) (B : FaceBox) (inc : FastEval.Form48) :
    Option (OriginalLine.Line × FastEval.Form48) :=
  if k == .shell then none
  else
    let L := FastEval.supportArr FastEval.origRawArr B.old
    if FastEval.supportsRawArr FastEval.origRawArr L B.old then
      some (L, inc.sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B)))
    else none

private theorem fastLineAndNet_spec {k : Kind} {B : FaceBox} {inc : FastEval.Form48}
    {L : OriginalLine.Line} {nf : FastEval.Form48}
    (hEq : fastLineAndNet k B inc = some (L, nf)) :
    k ≠ .shell ∧ OriginalLine.supports L B.old = true ∧
    nf = inc.sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B)) := by
  unfold fastLineAndNet at hEq
  by_cases hk : k = .shell
  · simp [hk] at hEq
  · simp only [beq_iff_eq, hk, ite_false] at hEq
    split_ifs at hEq with hSupRaw
    · cases hEq
      exact ⟨hk, FastEval.supportsRawArr_orig_sound hSupRaw, rfl⟩

def fastTail (k : Kind) (p q : Bool) (moment : ℕ) (B : FaceBox)
    (capOK : Bool) (sc : ℚ) (fs : FastEval.Forms48) (inc : FastEval.Form48)
    (lineAndNet : Option (OriginalLine.Line × FastEval.Form48))
    (vAutoOK : Bool) (ch : FastEval.Form48) : Option FastEval.Region15 :=
  if fastMarkPaid k p moment B capOK sc inc ch vAutoOK then none
  else if fastFundedPaid k p q moment B capOK sc inc ch vAutoOK then none
  else some (fastProjected k p q B fs lineAndNet)

private theorem fastTail_sound {k : Kind} {p q : Bool} {moment : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t)
    (m : MarkDebit k p t l y) {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → (if k = .shell then shellPay t.a else ownerPay t.a) ≤ (sc : ℝ))
    (inc : FastEval.Form48) (vAutoOK : Bool) (ch : FastEval.Form48)
    (lineAndNet : Option (OriginalLine.Line × FastEval.Form48))
    (hInc : inc = FastEval.incomeFormFast48 k p q B)
    (hch : vAutoOK = true → (ch.lowerQ : ℝ) ≤ Centered.income k p q t)
    (hLN : ∀ L nf, lineAndNet = some (L, nf) →
      k ≠ .shell ∧ OriginalLine.supports L B.old = true ∧
      nf = (FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))) :
    match fastTail k p q moment B capOK sc (FastEval.formsFast48 B) inc lineAndNet vAutoOK ch with
    | none => -(tol (tag k) : ℝ) ≤ fee k p q t l y
    | some projected => -(tol (tag k) : ℝ) ≤ fee k p q t l y ∨ FastEval.Admits15 projected (Jet.normalized B t) := by
  subst hInc
  unfold fastTail
  by_cases hMark : fastMarkPaid k p moment B capOK sc (FastEval.incomeFormFast48 k p q B) ch vAutoOK = true
  · simp [hMark, fastMarkPaid_sound hit m (fun hk hc => by simpa [hk] using hPay hc) hch hMark]
  simp only [hMark]
  by_cases hFund : fastFundedPaid k p q moment B capOK sc (FastEval.incomeFormFast48 k p q B) ch vAutoOK = true
  · simp [hFund, fastFundedPaid_sound hit m hPay hch hFund]
  simp only [hFund]
  exact fastProjected_sound (p := p) (q := q) hit geom extra lineAndNet hLN

def fastAfterStatic (k : Kind) (p q : Bool) (moment : ℕ) (B : FaceBox)
    (capOK : Bool) (sc : ℚ) (fs : FastEval.Forms48) (inc : FastEval.Form48)
    (lineAndNet : Option (OriginalLine.Line × FastEval.Form48)) : Option FastEval.Region15 :=
  let linePaid := match lineAndNet with
    | none => false
    | some (_, nf) => fastLinePaid k fs nf
  if linePaid then none
  else
    let vAuto := FastEval.fitFast48 inc fs 3
    let vAutoOK := decide (0 ≤ vAuto.1 ∧ 0 ≤ vAuto.2.1 ∧ 0 ≤ vAuto.2.2.1 ∧ 0 ≤ vAuto.2.2.2.1 ∧ 0 ≤ vAuto.2.2.2.2)
    let ch := if vAutoOK then inc.subComb30 fs vAuto.1 vAuto.2.1 vAuto.2.2.1 vAuto.2.2.2.1 vAuto.2.2.2.2 else inc
    fastTail k p q moment B capOK sc fs inc lineAndNet vAutoOK ch

private theorem fastAfterStatic_sound {k : Kind} {p q : Bool} {moment : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t)
    (m : MarkDebit k p t l y) {capOK : Bool} {sc : ℚ}
    (hPay : capOK = true → (if k = .shell then shellPay t.a else ownerPay t.a) ≤ (sc : ℝ))
    (inc : FastEval.Form48) (lineAndNet : Option (OriginalLine.Line × FastEval.Form48))
    (hInc : inc = FastEval.incomeFormFast48 k p q B)
    (hLN : ∀ L nf, lineAndNet = some (L, nf) →
      k ≠ .shell ∧ OriginalLine.supports L B.old = true ∧
      nf = (FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))) :
    match fastAfterStatic k p q moment B capOK sc (FastEval.formsFast48 B) inc lineAndNet with
    | none => -(tol (tag k) : ℝ) ≤ fee k p q t l y
    | some projected => -(tol (tag k) : ℝ) ≤ fee k p q t l y ∨ FastEval.Admits15 projected (Jet.normalized B t) := by
  subst hInc
  unfold fastAfterStatic
  set vAuto := FastEval.fitFast48 (FastEval.incomeFormFast48 k p q B) (FastEval.formsFast48 B) 3
  set vAutoOK := decide (0 ≤ vAuto.1 ∧ 0 ≤ vAuto.2.1 ∧ 0 ≤ vAuto.2.2.1 ∧ 0 ≤ vAuto.2.2.2.1 ∧ 0 ≤ vAuto.2.2.2.2)
  set ch := if vAutoOK then
      (FastEval.incomeFormFast48 k p q B).subComb30 (FastEval.formsFast48 B)
        vAuto.1 vAuto.2.1 vAuto.2.2.1 vAuto.2.2.2.1 vAuto.2.2.2.2
    else FastEval.incomeFormFast48 k p q B
  have hch : vAutoOK = true → (ch.lowerQ : ℝ) ≤ Centered.income k p q t := by
    intro hvOK
    obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := of_decide_eq_true hvOK
    have hchEq : ch = (FastEval.incomeFormFast48 k p q B).subComb30 (FastEval.formsFast48 B)
        vAuto.1 vAuto.2.1 vAuto.2.2.1 vAuto.2.2.2.1 vAuto.2.2.2.2 := by
      dsimp [ch]; exact ite_eq_left hvOK
    rw [hchEq]
    exact formsFast48_subComb_lower hit geom (FastEval.incomeFast48_sound k p q hit)
      vAuto.1 vAuto.2.1 vAuto.2.2.1 vAuto.2.2.2.1 vAuto.2.2.2.2 hv0 hv1 hv2 hv3 hv4
  cases hres : lineAndNet with
  | none =>
    simp only [Bool.false_eq_true, ite_false]
    exact fastTail_sound hit geom extra m hPay (FastEval.incomeFormFast48 k p q B) vAutoOK ch none rfl hch
      (by simp)
  | some pnf =>
    rcases pnf with ⟨L, nf⟩
    obtain ⟨hk, hSup, rfl⟩ := hLN L nf hres
    dsimp only
    by_cases hLine : fastLinePaid k (FastEval.formsFast48 B)
        ((FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))) = true
    · simp only [hLine, ite_true]
      exact fastLinePaid_sound hk hit geom hSup hLine
    · simp only [hLine]
      exact fastTail_sound hit geom extra m hPay (FastEval.incomeFormFast48 k p q B) vAutoOK ch
        (some (L, (FastEval.incomeFormFast48 k p q B).sub (FastEval.Form48.fromJet (OriginalLine.radialForm L B))))
        rfl hch (by simpa [hres] using hLN)

def capOf (k : Kind) (T : Bounds) : Bool × ℚ :=
  if k == .shell then FastEval.fastShellCap T else FastEval.fastFixedCap T

def fastStepWith (k : Kind) (p q : Bool) (moment witness : ℕ) (B : FaceBox)
    (capPair : Bool × ℚ) : Option FastEval.Region15 :=
  let inc := FastEval.incomeFormFast48 k p q B
  if fastAff k p q moment B capPair.1 capPair.2 inc then none
  else if fastPrune k p q witness B then none
  else if fastStaticLoc k p q B then none
  else
    let fs := FastEval.formsFast48 B
    fastAfterStatic k p q moment B capPair.1 capPair.2 fs inc (fastLineAndNet k B inc)

def fastStep (k : Kind) (p q : Bool) (moment witness : ℕ) (B : FaceBox) : Option FastEval.Region15 :=
  fastStepWith k p q moment witness B (capOf k B.old)

theorem fastStep_sound {k : Kind} {p q : Bool} {moment witness : ℕ} {B : FaceBox}
    {t : Vars} {l y : ℝ} (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t)
    (m : MarkDebit k p t l y) :
    match fastStep k p q moment witness B with
    | none => -(tol (tag k) : ℝ) ≤ fee k p q t l y
    | some projected => -(tol (tag k) : ℝ) ≤ fee k p q t l y ∨ FastEval.Admits15 projected (Jet.normalized B t) := by
  unfold fastStep fastStepWith capOf
  dsimp only
  set capPair := if k == .shell then FastEval.fastShellCap B.old else FastEval.fastFixedCap B.old
  set inc := FastEval.incomeFormFast48 k p q B
  have hPay : capPair.1 = true → (if k = .shell then shellPay t.a else ownerPay t.a) ≤ (capPair.2 : ℝ) := by
    intro hcap
    by_cases hk : k = .shell
    · simp only [capPair, hk, beq_self_eq_true, ite_true] at hcap ⊢
      exact FastEval.fastShellCap_sound hcap hit.2.1
    · simp only [capPair, beq_iff_eq, hk, ite_false] at hcap ⊢
      exact FastEval.fastFixedCap_sound hcap hit.2.1
  by_cases hAff : fastAff k p q moment B capPair.1 capPair.2 inc = true
  · rw [ite_eq_left hAff]; exact fastAff_sound hit m hPay hAff
  rw [ite_eq_right hAff]
  by_cases hPrn : fastPrune k p q witness B = true
  · rw [ite_eq_left hPrn]; exact (fastPrune_sound hit geom extra hPrn).elim
  rw [ite_eq_right hPrn]
  by_cases hStat : fastStaticLoc k p q B = true
  · rw [ite_eq_left hStat]; exact fastStaticLoc_sound hit geom extra m hStat
  rw [ite_eq_right hStat]
  exact fastAfterStatic_sound hit geom extra m hPay inc (fastLineAndNet k B inc) rfl
    (fun L nf h => fastLineAndNet_spec h)

def runCached (k : Kind) (p q : Bool) (moment witness : ℕ) (B : FaceBox)
    (oldB : Bounds) (capPair : Bool × ℚ) : ℕ → Bool
  | 0 =>
    let cp := if oldB == B.old then capPair else capOf k B.old
    (fastStepWith k p q moment witness B cp).isNone
  | n + 1 =>
    let cp := if oldB == B.old then capPair else capOf k B.old
    match fastStepWith k p q moment witness B cp with
    | none => true
    | some projected =>
      FastEval.empty15 projected ||
        (let child := FastEval.fromNormal15 B projected
         if Jet.reducedSize B child then runCached k p q moment witness child B.old cp n
         else if Jet.usesContraction B then runCached k p q moment witness (Jet.tight B) B.old cp n
         else
           let ax := splitAxis B
           runCached k p q moment witness (halve ax false B) B.old cp n &&
           runCached k p q moment witness (halve ax true B) B.old cp n)

def run (k : Kind) (p q : Bool) (moment witness : ℕ) (B : FaceBox) (n : ℕ) : Bool :=
  runCached k p q moment witness B B.old (capOf k B.old) n

def runAt (k : Kind) (p q : Bool) (moment witness : ℕ) (B : FaceBox)
    (oldB : Bounds) (capPair : Bool × ℚ) (n : ℕ) : List Bool → Bool
  | [] => runCached k p q moment witness B oldB capPair n
  | bit :: rest =>
    match n with
    | 0 =>
      let cp := if oldB == B.old then capPair else capOf k B.old
      (fastStepWith k p q moment witness B cp).isNone
    | n + 1 =>
      let cp := if oldB == B.old then capPair else capOf k B.old
      match fastStepWith k p q moment witness B cp with
      | none => true
      | some projected =>
        FastEval.empty15 projected ||
          (let child := FastEval.fromNormal15 B projected
           if Jet.reducedSize B child then runAt k p q moment witness child B.old cp n (bit :: rest)
           else if Jet.usesContraction B then runAt k p q moment witness (Jet.tight B) B.old cp n (bit :: rest)
           else
             let ax := splitAxis B
             runAt k p q moment witness (halve ax bit B) B.old cp n rest)

theorem runAt_split (k : Kind) (p q : Bool) (mf wf : ℕ) (B : FaceBox)
    (oldB : Bounds) (capPair : Bool × ℚ) (n : ℕ) (path : List Bool)
    (h0 : runAt k p q mf wf B oldB capPair n (path ++ [false]) = true)
    (h1 : runAt k p q mf wf B oldB capPair n (path ++ [true]) = true) :
    runAt k p q mf wf B oldB capPair n path = true := by
  induction n generalizing B oldB capPair path with
  | zero =>
    cases path with
    | nil => simpa [runAt, runCached] using h0
    | cons bit rest => simpa [runAt] using h0
  | succ n ih =>
    cases path with
    | nil =>
      simp only [List.nil_append, runAt] at h0 h1 ⊢
      unfold runCached
      dsimp only at h0 h1 ⊢
      cases hstep : fastStepWith k p q mf wf B (if oldB == B.old then capPair else capOf k B.old) with
      | none => rfl
      | some projected =>
        simp only [hstep] at h0 h1 ⊢
        rcases Bool.or_eq_true_iff.mp h0 with emp | br0
        · exact Bool.or_eq_true_iff.mpr (Or.inl emp)
        · rcases Bool.or_eq_true_iff.mp h1 with emp | br1
          · exact Bool.or_eq_true_iff.mpr (Or.inl emp)
          · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
            split_ifs at br0 br1 ⊢ <;>
              first
              | exact Bool.and_eq_true_iff.mpr ⟨br0, br1⟩
              | simpa [runAt] using ih _ _ _ [] br0 br1
    | cons bit rest =>
      simp only [List.cons_append, runAt] at h0 h1 ⊢
      cases hstep : fastStepWith k p q mf wf B (if oldB == B.old then capPair else capOf k B.old) with
      | none => rfl
      | some projected =>
        simp only [hstep] at h0 h1 ⊢
        rcases Bool.or_eq_true_iff.mp h0 with emp | br0
        · exact Bool.or_eq_true_iff.mpr (Or.inl emp)
        · rcases Bool.or_eq_true_iff.mp h1 with emp | br1
          · exact Bool.or_eq_true_iff.mpr (Or.inl emp)
          · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
            split_ifs at br0 br1 ⊢ <;>
              first
              | exact ih _ _ _ rest br0 br1
              | exact ih _ _ _ (bit :: rest)
                  (by rw [List.cons_append]; exact br0)
                  (by rw [List.cons_append]; exact br1)

theorem run_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (geom : Edges t) (extra : Extra k p q t) (m : MarkDebit k p t l y)
    {mf wf : ℕ} (n : ℕ) (ok : run k p q mf wf B n = true) : -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
  have aux : ∀ (n : ℕ) (B : FaceBox) (oldB : Bounds) (capPair : Bool × ℚ),
      capPair = capOf k oldB → Inside B t → Edges t → Extra k p q t → MarkDebit k p t l y →
      runCached k p q mf wf B oldB capPair n = true → -(tol (tag k) : ℝ) ≤ fee k p q t l y := by
    intro n
    induction n with
    | zero =>
      intro B oldB capPair hOld hit geom extra m ok
      unfold runCached at ok
      have hcp : (if oldB == B.old then capPair else capOf k B.old) = capOf k B.old := by
        split_ifs with he
        · rw [beq_iff_eq.mp he] at hOld; exact hOld
        · rfl
      rw [hcp] at ok
      change (fastStep k p q mf wf B).isNone = true at ok
      have hstep := fastStep_sound (k := k) (p := p) (q := q) (moment := mf) (witness := wf) hit geom extra m
      rcases hres : fastStep k p q mf wf B with _ | projected
      · simpa [hres] using hstep
      · simp [hres] at ok
    | succ n ih =>
      intro B oldB capPair hOld hit geom extra m ok
      unfold runCached at ok
      have hcp : (if oldB == B.old then capPair else capOf k B.old) = capOf k B.old := by
        split_ifs with he
        · rw [beq_iff_eq.mp he] at hOld; exact hOld
        · rfl
      rw [hcp] at ok
      change (match fastStep k p q mf wf B with | none => true | some projected => _) = true at ok
      have hstep := fastStep_sound (k := k) (p := p) (q := q) (moment := mf) (witness := wf) hit geom extra m
      rcases hres : fastStep k p q mf wf B with _ | projected
      · simpa [hres] using hstep
      · rw [hres] at hstep
        rcases hstep with paid | hadm
        · exact paid
        · simp only [hres] at ok
          rcases Bool.or_eq_true_iff.mp ok with emp | br
          · exact (FastEval.empty15_excludes hadm emp).elim
          · split_ifs at br with hred huse
            · exact ih _ B.old (capOf k B.old) rfl (FastEval.fromNormal15_sound hit hadm) geom extra m br
            · exact ih _ B.old (capOf k B.old) rfl (Jet.tight_original hit geom huse) geom extra m br
            · obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp br
              rcases split_covers (splitAxis B) hit with first | second
              · exact ih _ B.old (capOf k B.old) rfl first geom extra m left
              · exact ih _ B.old (capOf k B.old) rfl second geom extra m right
  exact aux n B B.old (capOf k B.old) rfl hit geom extra m ok

def address (initial : FaceBox) (path : List Bool) := path.foldl (fun B bit => halve (splitAxis B) bit B) initial

def ordinaryPath : List Bool := [false, false, true, true, true, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false]
def markedPath : List Bool := [true, false, false, true, true, true, false, true, false, false, false, false, false, true, false, false, true, false, true, true]

theorem ordinary_address : run .ordinary false false 5 0 (address (root .ordinary false false) ordinaryPath) 0=true := by native_decide
def ordinaryParentPath := ordinaryPath.take 17
theorem ordinary_parent : run .ordinary false false 5 0
    (address (root .ordinary false false) ordinaryParentPath) 3=true := by native_decide

theorem marked_address : run .shell true true 5 0 (address (root .shell true true) markedPath) 0=true := by native_decide

def ordinaryMarkedPath : List Bool := [false, true, true, false, true, true, true, true, false, true, false, false, false, true, true, false, false, false, true, false]
theorem ordinaryMarked_address : run .ordinary true true 4 0
    (address (root .ordinary true true) ordinaryMarkedPath) 0=true := by native_decide

def shellMarkedOldPath : List Bool := [false, true, false, false, false, true, true, false, true, true, false, false, false, true, false, true, false, true, false, false, true, true]
theorem shellMarkedOld_address : run .shell true false 4 0
    (address (root .shell true false) shellMarkedOldPath) 0=true := by native_decide

def activeJumpPath : List Bool := [false, true, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, true, true, false, true, true, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false]
theorem activeJump_address : run .jump true true 12 0
    (address (root .jump true true) activeJumpPath) 0=true := by native_decide

def activeShellPath : List Bool := [false, true, false, true, true, false, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, false, true, true, false, true, true, false, true, false, true]
theorem activeShell_address : run .shell true false 12 0
    (address (root .shell true false) activeShellPath) 0=true := by native_decide

def ordinaryCenteredPath := ordinaryPath.take 11
theorem ordinary_centered : Centered.check .ordinary false false
    (address (root .ordinary false false) ordinaryCenteredPath) 5=true := by native_decide

theorem marked_centered : Centered.check .ordinary true true
    (address (root .ordinary true true) (ordinaryMarkedPath.take 9)) 4=true := by native_decide

theorem jump_centered : Centered.check .jump true true
    (address (root .jump true true) (activeJumpPath.take 49)) 12=true := by native_decide

def chartRun (fuel : Fuel) (k : Kind) (p q : Bool) :=
  run k p q fuel.moment fuel.witness (root k p q) fuel.outer

def chartBranch (fuel : Fuel) (k : Kind) (p q : Bool) (path : List Bool) : Bool :=
  let B := root k p q
  runAt k p q fuel.moment fuel.witness B B.old (capOf k B.old) fuel.outer path

theorem chartBranch_split {fuel : Fuel} {k : Kind} {p q : Bool} {path : List Bool}
    (h0 : chartBranch fuel k p q (path ++ [false]) = true)
    (h1 : chartBranch fuel k p q (path ++ [true]) = true) :
    chartBranch fuel k p q path = true :=
  runAt_split k p q fuel.moment fuel.witness (root k p q) (root k p q).old
    (capOf k (root k p q).old) fuel.outer path h0 h1

theorem chartRun_of_chartBranch {fuel : Fuel} {k : Kind} {p q : Bool}
    (h : chartBranch fuel k p q [] = true) : chartRun fuel k p q = true := by
  simpa [chartBranch, chartRun, run, runAt] using h
def noEarRun (fuel : Fuel) := decide (∀ p : Bool,chartRun fuel .ordinary p p=true ∧
  ∀ q : Bool,chartRun fuel .shell p q=true)
def allRun (fuel : Fuel) := noEarRun fuel && decide (∀ p : Bool,chartRun fuel .jump p p=true)
def otherSeven (F : Fuel) := noEarRun F && chartRun F .jump true true
def JumpPaid (p : Bool) : Prop := ∀ (t : Vars),Inside (root .jump p p) t → Edges t →
  Extra .jump p p t → -(tol (tag .jump):ℝ)≤fee .jump p p t 0 0
structure Certified (F : Fuel) : Prop where
  noEar : noEarRun F=true
  jumps : ∀ p,JumpPaid p

theorem checked_jump {F : Fuel} {p : Bool} (good : chartRun F .jump p p=true) : JumpPaid p := by
  intro t hit geom ext
  exact run_sound hit geom ext (by intro e;cases e) F.outer good

theorem all_from_full {F : Fuel} (ok : allRun F=true) : Certified F := by
  obtain ⟨ordinary,jump⟩:=Bool.and_eq_true_iff.mp ok
  exact ⟨ordinary,fun p=>checked_jump ((of_decide_eq_true jump) p)⟩

theorem all_of_seven {F : Fuel} (known : JumpPaid false) (rest : otherSeven F=true) : Certified F := by
  obtain ⟨ordinary,marked⟩:=Bool.and_eq_true_iff.mp rest
  refine ⟨ordinary,?_⟩
  intro p;cases p with
  | false=>exact known
  | true=>exact checked_jump marked

theorem triggered {F : Fuel} (ok : noEarRun F=true) (k : Kind) (p q : Bool)
    (cases : k=.ordinary ∧ p=q ∨ k=.shell) : chartRun F k p q=true := by
  have src : ∀ p : Bool,chartRun F .ordinary p p=true ∧ ∀ q : Bool,chartRun F .shell p q=true := of_decide_eq_true ok
  rcases cases with ⟨rfl,rfl⟩|rfl
  · exact (src p).1
  · exact (src p).2 q

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
