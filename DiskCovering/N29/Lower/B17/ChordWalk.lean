module

public import DiskCovering.N29.Lower.B17.Unit22Geometry
meta import DiskCovering.N29.Lower.B17.Unit22Geometry

@[expose] public section

/-! A physical positive-turn lift for the 17 ordered original anchors, and a
rationally certified winding contradiction for a sequence of actual chords. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk
open Geometry.Basic (length vsub)

open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Fin.NatCast
open scoped BigOperators

structure Lift (p : Nat → Point) (u : Nat → ℝ) : Prop where
  point : ∀ j, p (j%17) = boundaryPoint (u j)
  gap : ∀ j, 0 ≤ u (j+1)-u j ∧ u (j+1)-u j ≤ (turnCap : ℝ)
  period : ∀ j, u (j+17) = u j+1

/-- The origin is chosen on the actual physical anchor. Rotation by the real
gap transports every lifted point, including through a second full turn. -/
theorem lift_of_gaps {p : Nat → Point} {g : Fin 17 → ℝ} (h : PhysicalGaps p g) :
    ∃ u, Lift p u := by
  obtain ⟨origin,_,ho⟩ := exists_boundary_turn_param (h.unit_length 0)
  change boundaryPoint origin = p 0 at ho
  let tau := 2*Real.pi
  have ht : 0 < tau := by dsimp [tau]; positivity
  have hs (n : Nat) : arc g n 0 = ∑ i ∈ Finset.range n, g (i : Fin 17) := by
    induction n with
    | zero => simp [arc]
    | succ n ih => simp [arc,ih,Finset.sum_range_succ]
  have once : arc g 17 0 = tau := by
    rw [hs, ← Fin.sum_univ_eq_sum_range (fun i : Nat => g (i : Fin 17)) 17]
    simpa only [Fin.cast_val_eq_self, tau] using h.winding
  have period (j : Nat) : arc g (j+17) 0 = arc g j 0+tau := by
    induction j with
    | zero => simpa [arc] using once
    | succ j ih =>
      rw [show j+1+17=(j+17)+1 by omega]
      change arc g (j+17) 0 + g (0+((j+17 : Nat) : Fin 17)) =
        arc g j 0 + g (0+(j : Fin 17)) + tau
      rw [ih, Nat.cast_add, show ((17 : Nat) : Fin 17) = 0 by decide +kernel, add_zero]
      ring
  let u := fun j => origin+arc g j 0/tau
  refine ⟨u,?_,?_,?_⟩
  · intro j
    have trans := arc_transport h j 0
    change p ((0+(j : Fin 17) : Fin 17).val) = turnPoint _ (p 0) at trans
    simp only [zero_add] at trans
    change p (j%17) = turnPoint (arc g j 0) (p 0) at trans
    rw [trans,← ho]
    have et : 2*Real.pi*(arc g j 0/tau) = arc g j 0 := by
      change tau*(arc g j 0/tau) = _
      field_simp [ht.ne']
    calc
      _ = rotatePoint (arc g j 0/tau) (boundaryPoint origin) := by simp [turnPoint,rotatePoint,et]
      _ = _ := rotatePoint_boundaryPoint _ _
  · intro j
    have diff : u (j+1)-u j = g (j : Fin 17)/tau := by
      change origin + (arc g j 0 + g (0+(j : Fin 17)))/tau - (origin + arc g j 0/tau) = _
      rw [zero_add, add_div]
      ring
    rw [diff]
    refine ⟨div_nonneg (h.bounded _).1 ht.le, (div_le_iff₀ ht).mpr ?_⟩
    calc
      g (j : Fin 17) ≤ tau*(turnCap : ℝ) := (h.bounded (j : Fin 17)).2
      _ = _ := mul_comm _ _
  · intro j
    dsimp [u]
    rw [period,add_div,div_self ht.ne']
    ring

def cost : Nat → ℚ
  | 2 => 71151/1000000
  | 4 => 146205/1000000
  | 6 => 231570/1000000
  | _ => 346988/1000000

private def sineCheck (k : Nat) : Bool :=
  Exact.Interval.RationalTrig.checkSinTurn (cost k/2) ((k : ℚ)*upperBound/2+1/10^12) 1

private theorem sine_rows : sineCheck 4 = true ∧ sineCheck 6 = true ∧ sineCheck 8 = true := by native_decide

theorem sine_margin {k : Nat} (hk : k=4 ∨ k=6 ∨ k=8) :
    (k : ℝ)*(upperBound : ℝ) < 2*Real.sin (Real.pi*(cost k : ℝ)) := by
  have h : sineCheck k = true := by
    rcases hk with rfl | rfl | rfl
    · exact sine_rows.1
    · exact sine_rows.2.1
    · exact sine_rows.2.2
  have hh := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h).1
  have ha : 2*Real.pi*((cost k/2 : ℚ) : ℝ) = Real.pi*(cost k : ℝ) := by push_cast; ring
  rw [ha] at hh
  push_cast at hh
  linarith only [hh]

def spanTotal (s : List (Nat × Nat)) : Nat := (s.map Prod.fst).sum
def costTotal (s : List (Nat × Nat)) : ℚ := (s.map fun a => cost a.2).sum

theorem lift_span {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (n d : Nat) :
    0 ≤ u (n+d)-u n ∧ u (n+d)-u n ≤ (d : ℝ)*(turnCap : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have g := h.gap (n+d)
    rw [Nat.add_succ]
    push_cast
    constructor <;> linarith [ih.1,ih.2,g.1,g.2]

def admissible (span k : Nat) : Bool :=
  decide ((k=4 ∨ k=6 ∨ k=8) ∧ 0 ≤ cost k ∧ cost k ≤ 1/2 ∧
    (span : ℚ)*turnCap < 1-cost k)

def trace (pool : Array Nat) (es : List (Nat × Nat)) :
    List (Nat × Nat) → Nat → Nat → Bool
  | [],_,digits => decide (digits=1)
  | (d,k)::xs,start,digits =>
    if k=2 then decide (d=1) && trace pool es xs (start+d) digits
    else admissible d k && checkPath es ⟨start%17,(start+d)%17,0,k⟩ (pool.getD (digits%65536) 0) &&
      trace pool es xs (start+d) (digits/65536)

theorem trace_sound {pool : Array Nat} {es : List (Nat × Nat)} {p : Nat → Point}
    {r : ℝ} {u : Nat → ℝ} (h : Lift p u) (hr : 0 ≤ r) (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ r)
    (xs : List (Nat × Nat)) (start digits : Nat) (ok : trace pool es xs start digits = true) :
    u (start+spanTotal xs)-u start ≤ (costTotal xs : ℝ) := by
  induction xs generalizing start digits with
  | nil => simp [spanTotal,costTotal]
  | cons seg xs ih =>
    obtain ⟨d,k⟩ := seg
    have step : u (start+d)-u start ≤ (cost k : ℝ) ∧
        u (start+d+spanTotal xs)-u (start+d) ≤ (costTotal xs : ℝ) := by
      by_cases two : k=2
      · simp only [trace,ite_eq_left two,Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨rfl,rest⟩ := ok
        rw [two]
        exact ⟨(h.gap start).2.trans (by norm_num [turnCap,cost]),ih _ _ rest⟩
      · simp only [trace,ite_eq_right two,Bool.and_eq_true] at ok
        obtain ⟨⟨domain,path⟩,rest⟩ := ok
        obtain ⟨which,h0,hhalf,branch⟩ := of_decide_eq_true domain
        have bound := checkPath_sound hr actual path
        change length (vsub (p (start%17)) (p ((start+d)%17))) ≤ (k : ℝ)*r at bound
        rw [h.point,h.point] at bound
        have hx := lift_span h start d
        have br : (d : ℝ)*(turnCap : ℝ) < 1-(cost k : ℝ) := by exact_mod_cast branch
        have h0r : 0 ≤ (cost k : ℝ) := by exact_mod_cast h0
        have hh : (cost k : ℝ) ≤ 1/2 := by
          simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
            (Rat.cast_le.mpr hhalf : (cost k : ℝ) ≤ ((1/2 : ℚ) : ℝ))
        exact ⟨(Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length k _ _ r _ _ h0r hh hu hx.1
          (by linarith [hx.2]) (lt_of_le_of_lt hx.2 br) bound (sine_margin which)).le,ih _ _ rest⟩
    simp only [spanTotal,costTotal,List.map_cons,List.sum_cons,Rat.cast_add] at step ⊢
    rw [← Nat.add_assoc]
    linarith [step.1,step.2]

def cycleCheck (pool : Array Nat) (es : List (Nat × Nat)) (seq : List (Nat × Nat)) (start digits : Nat) : Bool :=
  decide ((spanTotal seq = 17 ∧ costTotal seq < 1) ∨ (spanTotal seq = 34 ∧ costTotal seq < 2)) &&
    trace pool es seq start digits

theorem cycle_excludes {pool : Array Nat} {es : List (Nat × Nat)} {p : Nat → Point}
    {r : ℝ} {g : Fin 17 → ℝ} (hg : PhysicalGaps p g) (hr : 0 ≤ r) (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ r)
    {seq : List (Nat × Nat)} {start digits : Nat} (ok : cycleCheck pool es seq start digits = true) : False := by
  obtain ⟨u,h⟩ := lift_of_gaps hg
  obtain ⟨shape,steps⟩ := Bool.and_eq_true_iff.mp ok
  have ub := trace_sound h hr hu actual seq start digits steps
  rcases of_decide_eq_true shape with ⟨hs,hc⟩ | ⟨hs,hc⟩
  · rw [hs,h.period] at ub
    have : (costTotal seq : ℝ) < 1 := by exact_mod_cast hc
    linarith
  · rw [hs,show start+34=(start+17)+17 by omega,h.period,h.period] at ub
    have : (costTotal seq : ℝ) < 2 := by exact_mod_cast hc
    linarith

end DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk
