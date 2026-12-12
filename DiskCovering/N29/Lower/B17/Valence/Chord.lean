module

public import DiskCovering.N29.Lower.B17.Valence.Segment

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
open Geometry.Basic (length length_sq sqDist_pos vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix Fan.B17Unit22.FanSample Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.B17Unit22.TipChain Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter Fan.B17Unit22.FanChord Fan.B17Unit22.FanLedger Classification.B17Unit22.FanTriangle Fan.B17Unit22.FanFine

structure Pack where
  delta : ℚ
  caps : Array Nat
  ordinaryEdges : Array Int
  deriving Inhabited,DecidableEq

def Pack.k (t : Pack) := eta-t.delta
def Pack.top (t : Pack) (i : Nat) := (t.caps[i/7]?.getD 0 >>> (26*(i%7)))%(2^26)
def Pack.checkTile (t : Pack) (i : Fin 2048) := (Fan.B17Unit22.FanChord.slots (Fan.B17Unit22.FanOrdinary.support (normBand i))).all fun j=>
  decide (numeratorAt t.k (normBand i)≤(t.top j:Int))

def Pack.bankOK (t : Pack) := decide (0≤t.k) && (List.finRange 2048).all t.checkTile

theorem chord_bound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n} {label : Fin 29 ↪ Fin n}
    {w : List Int} {j : Nat} (good : outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (ne : scaled d label (chord j).1≠scaled d label (chord j).2)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (jm : j∈1::ordinary)
    (s : Pack) (bank : s.bankOK=true) : let p := scaled d label
    let a := p (chord j).1; let b := p (chord j).2; let z := sqDist a b
    (unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j)-
      (s.top (physSlot z):ℝ)≤(unit:ℝ)*netFor (s.k:ℝ) w p j := by
  let p := scaled d label
  let a := p (chord j).1
  let b := p (chord j).2
  let β := shellAngle w p j
  let v := length (vsub a b)
  have vp : 0<v := Real.sqrt_pos.mpr (sqDist_pos ne)
  have d2 : v^2=sqDist a b := length_sq _
  obtain ⟨R,rl,ru,sq,_,paid⟩ := face_charge_of_word good L freq cap real jm
  have br : β∈Set.Ioo (0:ℝ) Real.pi := apex_interior ne (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) sq
  have rp : 0≤2*R*Real.sin β := mul_nonneg (by linarith only [rl]) (Real.sin_pos_of_pos_of_lt_pi br.1 br.2).le
  have side : v=2*R*Real.sin β := (sq_eq_sq₀ vp.le rp).mp (by change sqDist a b=4*R^2*(Real.sin β)^2 at sq;nlinarith only [sq,d2])
  obtain ⟨sign,rows⟩ := Bool.and_eq_true_iff.mp bank
  obtain ⟨i,mem,bd⟩ := transferAt s.k (of_decide_eq_true sign) vp ⟨rl,ru⟩ br side
  have tile := List.all_eq_true.mp rows i (List.mem_finRange i)
  have check : numeratorAt s.k (normBand i)≤(s.top (physSlot (v^2)):Int) :=
    of_decide_eq_true (List.all_eq_true.mp tile _ mem)
  have endpt : (numeratorAt s.k (normBand i):ℝ)≤(s.top (physSlot (sqDist a b)):ℝ) := by rw [←d2];exact_mod_cast check
  have upgrade : netFor (s.k:ℝ) w p j=net w p j+((eta:ℝ)-(s.k:ℝ))*β := by unfold netFor net;dsimp only [β];ring
  have scaled := mul_le_mul_of_nonneg_left paid (show 0≤(unit:ℝ) by norm_num [unit])
  change (unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j)-
    (s.top (physSlot (sqDist a b)):ℝ)≤(unit:ℝ)*netFor (s.k:ℝ) w p j
  rw [upgrade]
  change (unit:ℝ)*(length a*length b*Real.sin (angle p j)/2-((price:ℝ)-(eta:ℝ))*angle p j-
    R^2*(Real.sin (2*β)/2+Real.sin β)-(eta:ℝ)*β)≤(unit:ℝ)*net w p j at scaled
  linarith only [scaled,bd,endpt]

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.FanRate
