module

public import DiskCovering.N29.Lower.B17.Valence.Chord
meta import DiskCovering.N29.Lower.B17.Valence.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanSample Fan.B17Unit22.FanProduct Fan.B17Unit22.FanLedger Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanArcs Fan.B17Unit22.FanOrdinary Fan.B17Unit22.FanFine Exact.Interval

def Pack.capRange (s : Pack) (lo hi : Nat) := ((List.range' lo (hi+1-lo)).map s.top).foldr max 0
theorem range_covers (s : Pack) {lo hi k : Nat} (a : lo≤k) (b : k≤hi) : s.top k≤s.capRange lo hi := by
  have all (ls : List Nat) (x : Nat) (h : x∈ls) : x≤ls.foldr max 0 := by
    induction ls with
    | nil=>simp at h
    | cons v vs ih=>rcases List.mem_cons.mp h with rfl|m;exact le_max_left _ _;exact (ih m).trans (le_max_right _ _)
  apply all
  apply List.mem_map.mpr
  refine ⟨k,?_,rfl⟩
  rw [List.mem_range'_1];omega

def Pack.cheap (s : Pack) : Int := -23100000+min 0 ⌊s.delta*Exact.Interval.ScalarTrigInterval.piBounds.hi*unit⌋
def Pack.tariff (s : Pack) (t : Leaf) : Int := min (fareAt t t.lo) (fareAt t t.hi)-(s.capRange (Fan.B17Unit22.FanChord.sqSlot (dLow t)) (Fan.B17Unit22.FanChord.sqSlot (dHigh t)):Int)
def Pack.eligible (s : Pack) (jump : Bool) (t : Leaf) (rate : Int) := (decide (4<dLow t) || (!jump && normalBad t)) || decide (rate≤s.tariff t)
def Pack.priceCheck (s : Pack) (jump : Bool) (i j : Fin 128) (rate : Int) :=
  if !jump && decide (rate≤s.cheap) then true else
    let m := limit jump i j
    (List.range (active m)).all fun k=>s.eligible jump (sample i j m k) rate

theorem edge_leaf (s : Pack) (bank : s.bankOK=true) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    {j : Nat} (jm : j∈1::ordinary) (i h : Fin 128) (rate : Int)
    (receipt : s.priceCheck (decide (j=1)) i h rate=true)
    (left : Contains (window i) (length (scaled d label (chord j).1)))
    (right : Contains (window h) (length (scaled d label (chord j).2))) :
    (rate:ℝ)≤(unit:ℝ)*netFor (s.k:ℝ) w (scaled d label) j := by
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  let jump := decide (j=1)
  change s.priceCheck jump i h rate=true at receipt
  have positive : 0≤(unit:ℝ) := by norm_num [unit]
  by_cases cheap : (!jump && decide (rate≤s.cheap))=true
  · obtain ⟨notJ,floor⟩ := Bool.and_eq_true_iff.mp cheap
    have ordinary : j∈DiskCovering.N29.Lower.B17.B17Unit22.TipChain.ordinary := (List.mem_cons.mp jm).resolve_left
      (by intro eq;subst j;simp [jump] at notJ)
    have charged : (-23100000:ℝ)≤(unit:ℝ)*net w p j := by
      have base := mul_le_mul_of_nonneg_left (floor_of_word good L freq coarse cap order H real j ordinary) positive
      norm_num only [unit,Nat.cast_ofNat] at base ⊢
      exact base
    let ticks : ℤ := ⌊s.delta*Exact.Interval.ScalarTrigInterval.piBounds.hi*unit⌋
    have cut : (rate:ℝ)≤(-23100000:ℝ)+(min (0:ℤ) ticks:ℝ) := by
      have integer : rate≤ -23100000+min 0 ticks := of_decide_eq_true floor
      exact_mod_cast integer
    have β : shellAngle w p j∈Set.Icc (0:ℝ) Real.pi := Geometry.Basic.VectorAngle.angle_mem_Icc _ _
    have add : netFor (s.k:ℝ) w p j=net w p j+(s.delta:ℝ)*shellAngle w p j := by
      unfold net netFor Pack.k;push_cast;ring
    have up := Exact.Interval.ScalarTrigInterval.pi_contains.2
    have offset : (min (0:ℤ) ticks:ℝ)≤(unit:ℝ)*((s.delta:ℝ)*shellAngle w p j) := by
      by_cases sign : 0≤(s.delta:ℝ)
      · have off : (min (0:ℤ) ticks:ℝ)≤0 := by exact_mod_cast min_le_left (0:ℤ) ticks
        exact off.trans (mul_nonneg positive (mul_nonneg sign β.1))
      · have rounded : (ticks:ℝ)≤(s.delta:ℝ)*(Exact.Interval.ScalarTrigInterval.piBounds.hi:ℝ)*unit := by
          exact_mod_cast Int.floor_le (s.delta*Exact.Interval.ScalarTrigInterval.piBounds.hi*unit)
        have pay := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonpos_left (β.2.trans up) (le_of_not_ge sign)) positive
        calc
          _ ≤ (ticks:ℝ) := by exact_mod_cast min_le_right (0:ℤ) ticks
          _ ≤ _ := rounded
          _ ≤ _ := by rwa [mul_comm ((s.delta:ℝ)*(Exact.Interval.ScalarTrigInterval.piBounds.hi:ℝ)) (unit:ℝ)]
    change (rate:ℝ)≤(unit:ℝ)*netFor (s.k:ℝ) w p j
    rw [add,mul_add]
    exact cut.trans (add_le_add charged offset)
  let m := limit jump i h
  have every : (List.range (active m)).all (fun k => s.eligible jump (sample i h m k) rate)=true := by
    simpa [Pack.priceCheck,cheap,m] using receipt
  have D := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp good).1 real
  have turn := Fan.B17Unit22.FanOuter.consecutive_cross D L order H jm
  change 0<cross a b at turn
  have zero : 0≤angle p j := by
    change 0≤Geometry.Basic.SignedAngle.value a b
    rw [Geometry.Basic.SignedAngle.value,ite_eq_left turn.le]
    exact (Geometry.Basic.VectorAngle.angle_mem_Icc a b).1
  obtain ⟨k,km,lo,hi⟩ := angular_cell D jm i h left right zero
  change Real.pi*((phase m k).lo:ℝ)≤Geometry.Basic.SignedAngle.value a b at lo
  change Geometry.Basic.SignedAngle.value a b≤Real.pi*((phase m k).hi:ℝ) at hi
  let W := sample i h m k
  have owner_positive : ∀ f : Fin 128,0≤(window f).lo := by native_decide
  have domain : Domain W a b := by
    refine ⟨min_le_min (by omega) le_rfl, (Nat.min_le_right _ _).trans (limit_range jump i h).2,
      owner_positive i,owner_positive h,left,right,?_,?_⟩
    · dsimp only [W,sample]
      simpa only [phase,border,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using lo
    · dsimp only [W,sample]
      simpa only [phase,border,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hi
  have F := boxes domain
  have ok := Bool.or_eq_true_iff.mp (List.all_eq_true.mp every k km)
  rcases ok with excluded | paid
  · rcases Bool.or_eq_true_iff.mp excluded with diam | norm
    · obtain ⟨R,rl,ru,eq,_,_⟩ := face_charge_of_word good L freq cap real jm
      have upper : sqDist a b≤4 := diameter ⟨rl,ru⟩ eq
      have too : (4:ℝ)<dLow W := by exact_mod_cast of_decide_eq_true diam
      exact (not_lt_of_ge (F.distLo.trans upper) too).elim
    · obtain ⟨nj,bad⟩ := Bool.and_eq_true_iff.mp norm
      have ord := (List.mem_cons.mp jm).resolve_left (by intro eq;subst j;simp [jump] at nj)
      obtain ⟨pw,fail⟩ := of_decide_eq_true bad
      have pf : (0:ℝ)<slack W := by exact_mod_cast pw
      have impossible : (4-(dLow W:ℝ))*(areaHi W:ℝ)^2<(slack W:ℝ)^2*(dLow W:ℝ) := by exact_mod_cast fail
      have law := frame_test (frame_of_word (Bool.and_eq_true_iff.mp good).1 L freq cap order H real j ord) rfl
          (show (0:ℝ)≤dLow W by dsimp [dLow];exact_mod_cast le_max_left (0:ℚ) _) F.distLo F.wedge F.gram
          (show (slack W:ℝ)=(q:ℝ)^2-1-(gramHi W:ℝ) by dsimp [slack];push_cast;rfl) pf
      exact (not_lt_of_ge law impossible).elim
  · have pay : (rate:ℝ)≤(s.tariff W:ℝ) := by exact_mod_cast of_decide_eq_true paid
    have x := Fan.B17Unit22.FanChord.monotone_slot F.distLo
    have y := Fan.B17Unit22.FanChord.monotone_slot F.distHi
    rw [Fan.B17Unit22.FanChord.slot_cast] at x y
    have cap' := range_covers s x y
    have m : (s.top (Fan.B17Unit22.FanChord.physSlot (sqDist a b)):ℝ)≤
          (s.capRange (Fan.B17Unit22.FanChord.sqSlot (dLow W)) (Fan.B17Unit22.FanChord.sqSlot (dHigh W)):ℝ) := by exact_mod_cast cap'
    have ne : a≠b := by
      intro eq;change 0<cross a b at turn;rw [eq] at turn;dsimp [cross] at turn;nlinarith only [turn]
    have standard := chord_bound good L freq cap ne real jm s bank
    dsimp only [Pack.tariff] at pay;push_cast at pay
    change (unit:ℝ)*(length a*length b*Real.sin (Geometry.Basic.SignedAngle.value a b)/2-
      ((price:ℝ)-(eta:ℝ))*Geometry.Basic.SignedAngle.value a b)-(s.top (Fan.B17Unit22.FanChord.physSlot (sqDist a b)):ℝ)≤(unit:ℝ)*netFor (s.k:ℝ) w p j at standard
    have cost := F.cost
    linarith only [pay,cost,m,standard]

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
