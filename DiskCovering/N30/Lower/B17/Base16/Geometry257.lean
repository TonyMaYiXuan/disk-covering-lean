module

public import DiskCovering.N30.Lower.B17.Base16.Geometry125
meta import DiskCovering.N30.Lower.B17.Base16.Geometry125
public import DiskCovering.N30.Lower.B17.Base16.Geometry254
meta import DiskCovering.N30.Lower.B17.Base16.Geometry254
public import DiskCovering.N30.Lower.B17.Base16.Geometry256
meta import DiskCovering.N30.Lower.B17.Base16.Geometry256
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (original shell)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle
  (U L canonical leader shift flip first last live diagNonneg close_shift_eq permitAt_shift_eq word0_sum word_rot_eq turn_eq_add)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage (turn inverse)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord (passes Allowed Hits fare circuit)

def offsets:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinData.offsets.decode.getD #[]
def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinData.pairs.decode.getD #[]
def start (i:ℕ):=(offsets[i]?.getD 0).toNat
def edges (l:L):=(List.range (start (l.val+1)-start l.val)).map (fun i:ℕ=>(pairs[start l.val+i]?.getD 0).toNat)
def checked (l:L) (g:I) (b:Bool):Bool:=
  let es:=edges l
  if es.isEmpty then true else
  let xs:=List.ofFn (fun t:I=>canonical l (inverse g b t))
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=12) 0 xs
  let y:=turn g b
  es.all fun e=> !(passes 0 xs q (y (first (e/144))) (y (last (e/144))) (y (first (e%144))) (y (last (e%144))))

private theorem circuit_shift_eq {w0 xs : List ℕ}
    {q1 q2 : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Matrix} {c : Pin} {g : I}
    (hq : ∀ u v : Pin,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q2 (c + u) (c + v) =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q1 u v -
        1000000000 * (((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16)))
    (hl : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 t)
    (hr : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 t)
    (i j h l : I) :
    circuit 0 xs q2 (g + i) (g + j) (g + h) (g + l) = circuit 0 w0 q1 i j h l := by
  unfold circuit fare
  dsimp only
  rw [hl i, hr j, hl h, hr l,
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.steps_shift,
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.steps_shift]
  set a := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 i
  set z := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 j
  set b := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 h
  set t := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 l
  by_cases hs : DiskCovering.N30.Lower.Classification.PinRodWindow.steps a z ≤ 9 ∧ DiskCovering.N30.Lower.Classification.PinRodWindow.steps b t ≤ 9
  · simp only [hs]
    apply decide_eq_decide.mpr
    have h1 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.seam_shift c a z
    have h2 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.seam_shift c b t
    have hq1 := hq z b
    have hq2 := hq t a
    rw [hq1, hq2]
    split_ifs at h1 h2 ⊢ <;> omega
  · simp only [hs, ite_false]

private theorem passes_shift_eq {w0 xs : List ℕ}
    {q1 q2 : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Matrix} {c : Pin} {g : I}
    (hq : ∀ u v : Pin,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q2 (c + u) (c + v) =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.bound q1 u v -
        1000000000 * (((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16)))
    (hl : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 t)
    (hr : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 t)
    (i j h l : I) :
    passes 0 xs q2 (g + i) (g + j) (g + h) (g + l) = passes 0 w0 q1 i j h l := by
  unfold passes
  rw [permitAt_shift_eq hq hl hr i j, permitAt_shift_eq hq hl hr j i,
    permitAt_shift_eq hq hl hr h l, permitAt_shift_eq hq hl hr l h,
    circuit_shift_eq hq hl hr i j h l, circuit_shift_eq hq hl hr i j l h,
    circuit_shift_eq hq hl hr j i h l, circuit_shift_eq hq hl hr j i l h]

private def checkedBase (l : L) (b : Bool) : Bool :=
  let es := edges l
  if es.isEmpty then true else
  let w0 := List.ofFn (fun t : I => canonical l (inverse 0 b t))
  let q0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0
  if diagNonneg q0 then
    let y0 := turn 0 b
    es.all fun e => !(passes 0 w0 q0 (y0 (first (e/144))) (y0 (last (e/144))) (y0 (first (e%144))) (y0 (last (e%144))))
  else
    (List.finRange 12).all fun g => checked l g b

set_option maxRecDepth 100000 in
private theorem all_checked_base : ∀ (l : L) (b : Bool), checkedBase l b = true := by native_decide

theorem all_checked : ∀(l:L)(g:I)(b:Bool),checked l g b=true := by
  intro l g b
  have hbase := all_checked_base l b
  unfold checkedBase at hbase
  dsimp only at hbase
  by_cases hempty : (edges l).isEmpty = true
  · unfold checked; dsimp only; rw [ite_eq_left hempty]
  · rw [ite_eq_right hempty] at hbase
    set w0 := List.ofFn (fun t : I => canonical l (inverse 0 b t))
    set q0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0
    by_cases hnn : diagNonneg q0 = true
    · rw [ite_eq_left hnn] at hbase
      have ⟨hq, hl, hr⟩ := close_shift_eq w0 (by simp [w0]) (word0_sum l b) g hnn
      unfold checked
      dsimp only
      rw [ite_eq_right hempty]
      rw [word_rot_eq l g b]
      apply List.all_eq_true.mpr
      intro e he
      have h0 := List.all_eq_true.mp hbase e he
      rw [turn_eq_add g b (first (e/144)), turn_eq_add g b (last (e/144)),
        turn_eq_add g b (first (e%144)), turn_eq_add g b (last (e%144)),
        passes_shift_eq hq hl hr]
      exact h0
    · rw [ite_eq_right hnn] at hbase
      exact List.all_eq_true.mp hbase g (List.mem_finRange g)

theorem forbidden (l:L) (e:ℕ) (present:e∈edges l):
    ¬Allowed (canonical l) (first (e/144)) (last (e/144)) (first (e%144)) (last (e%144)):=by
  rintro ⟨g,b,yes⟩
  have hne : (edges l).isEmpty = false := by cases h : edges l <;> simp_all
  have hchk := all_checked l g b
  simp only [checked, hne, Bool.false_eq_true, ↓reduceIte] at hchk
  have excluded:=List.all_eq_true.mp hchk e present
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.closeTest at yes
  simp at yes
  simp [yes] at excluded

def onFace (m:Fin 814) (u:U) (e:ℕ):Prop:=
  Hits (original m) shell (turn (shift u) (flip u) (first e)) (turn (shift u) (flip u) (last e))
instance (m:Fin 814) (u:U) (e:ℕ):Decidable (onFace m u e):=by unfold onFace;infer_instance

def Clear (m:Fin 814) (u:U):Prop:=∀e∈edges (leader u),onFace m u (e/144) → ¬onFace m u (e%144)

theorem clear (m:Fin 814) (u:U) (actual:DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.Rule (original m) shell (live u)):Clear m u:=by
  intro e he firstEdge secondEdge
  have yes:=actual (shift u) (flip u) (first (e/144)) (last (e/144)) (first (e%144)) (last (e%144)) firstEdge secondEdge
  rw [←DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.aligned u] at yes
  exact forbidden _ e he yes

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle
end
