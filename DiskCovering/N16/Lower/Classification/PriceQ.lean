module

public import DiskCovering.N16.Lower.Classification.WeightedAnchor
meta import DiskCovering.N16.Lower.Classification.WeightedAnchor

@[expose] public section

/-! Exact near/far-anchor cells for the Q price. -/

set_option maxHeartbeats 0

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open DiskCovering.N16.Lower.Classification.Model
open scoped RealInnerProductSpace
open InnerProductGeometry

noncomputable section

structure QCell where
  lo : ℚ
  hi : ℚ
  weight : ℚ
  radial : ℚ
  normUpper : ℚ
  cosUpper : ℚ
  sinLower : ℚ

def qCellCheck (c : QCell) : Bool :=
  decide (113/600 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 21143/100000 ∧
    0 ≤ c.weight ∧ c.weight ≤ 1 ∧ 0 ≤ c.normUpper ∧ 0 ≤ c.sinLower ∧
    2*(37/120 : ℚ) < c.radial ∧ c.radial ≤ c.normUpper ∧
    c.weight^2+(1-c.weight)^2+2*c.weight*(1-c.weight)*c.cosUpper ≤ c.normUpper^2 ∧
    (9-8*c.weight)*(37/120 : ℚ)^2 < 1+c.radial^2-2*c.normUpper*c.radial ∧
    (37/120 : ℚ)^2 < (c.radial-37/120)^2*c.sinLower^2) &&
  Exact.Interval.RationalTrig.checkCosTurn c.lo (-2) c.cosUpper &&
  Exact.Interval.RationalTrig.checkSinTurn ((865/1000-3*c.hi)/2) c.sinLower 2

def qCells (i : Fin 28) : QCell :=
  match i.val with
  | 0 => ⟨113/600, 95997/500000, 183/200, 349748121/500000000, 950380521/1000000000, 377840787/1000000000, 788260409/1000000000⟩
  | 1 => ⟨95997/500000, 96973/500000, 223/250, 352631369/500000000, 935951589/1000000000, 178223551/500000000, 776807111/1000000000⟩
  | 2 => ⟨96973/500000, 39043/200000, 22/25, 70917789/100000000, 185650839/200000000, 344961409/1000000000, 12019063/15625000⟩
  | 3 => ⟨39043/200000, 19613/100000, 109/125, 712085371/1000000000, 230773339/250000000, 337466591/1000000000, 763681109/1000000000⟩
  | 4 => ⟨19613/100000, 49209/250000, 433/500, 357188973/500000000, 183845221/200000000, 166024593/500000000, 189842131/250000000⟩
  | 5 => ⟨49209/250000, 6169/31250, 431/500, 44766763/62500000, 916564363/1000000000, 32786169/100000000, 188962453/250000000⟩
  | 6 => ⟨6169/31250, 197889/1000000, 429/500, 717881093/1000000000, 182799437/200000000, 81116063/250000000, 23527309/31250000⟩
  | 7 => ⟨197889/1000000, 198307/1000000, 171/200, 143859793/200000000, 114003271/125000000, 32160407/100000000, 375137587/500000000⟩
  | 8 => ⟨198307/1000000, 4967/25000, 853/1000, 720578219/1000000000, 910629771/1000000000, 319116121/1000000000, 373973197/500000000⟩
  | 9 => ⟨4967/25000, 9951/50000, 851/1000, 28870261/40000000, 454633293/500000000, 316894153/1000000000, 745815591/1000000000⟩
  | 10 => ⟨9951/50000, 199337/1000000, 106/125, 14457287/20000000, 113425241/125000000, 314867251/1000000000, 46488877/62500000⟩
  | 11 => ⟨199337/1000000, 99819/500000, 423/500, 90490727/125000000, 5663009/6250000, 39122021/125000000, 741922949/1000000000⟩
  | 12 => ⟨99819/500000, 199929/1000000, 169/200, 144992143/200000000, 113162179/125000000, 38897423/125000000, 740081281/1000000000⟩
  | 13 => ⟨199929/1000000, 25027/125000, 843/1000, 36299417/50000000, 451997709/500000000, 77360309/250000000, 184564869/250000000⟩
  | 14 => ⟨25027/125000, 25063/125000, 841/1000, 145405523/200000000, 902695751/1000000000, 307725967/1000000000, 736425893/1000000000⟩
  | 15 => ⟨25063/125000, 200797/1000000, 839/1000, 728095207/1000000000, 225348529/250000000, 76500929/250000000, 73455491/100000000⟩
  | 16 => ⟨200797/1000000, 201101/1000000, 837/1000, 145842161/200000000, 900086891/1000000000, 38031317/125000000, 183151941/250000000⟩
  | 17 => ⟨201101/1000000, 201423/1000000, 167/200, 146080253/200000000, 898768441/1000000000, 302430447/1000000000, 45658673/62500000⟩
  | 18 => ⟨201423/1000000, 201769/1000000, 833/1000, 146339127/200000000, 448715973/500000000, 150250693/500000000, 728308063/1000000000⟩
  | 19 => ⟨201769/1000000, 4043/20000, 831/1000, 183283217/250000000, 896071219/1000000000, 149213587/500000000, 2903371/4000000⟩
  | 20 => ⟨4043/20000, 202579/1000000, 829/1000, 734769867/1000000000, 894675053/1000000000, 37017689/125000000, 361527823/500000000⟩
  | 21 => ⟨202579/1000000, 101537/500000, 413/500, 368342211/500000000, 178542647/200000000, 293565861/1000000000, 44989067/62500000⟩
  | 22 => ⟨101537/500000, 203663/1000000, 823/1000, 738996823/1000000000, 890684823/1000000000, 290591307/1000000000, 715960609/1000000000⟩
  | 23 => ⟨203663/1000000, 20439/100000, 819/1000, 741903901/1000000000, 888045881/1000000000, 287048229/1000000000, 71116031/100000000⟩
  | 24 => ⟨20439/100000, 20533/100000, 163/200, 2913093/3906250, 22131553/25000000, 282669607/1000000000, 704904137/1000000000⟩
  | 25 => ⟨20533/100000, 6457/31250, 101/125, 187804957/250000000, 440361543/500000000, 138499693/500000000, 139240303/200000000⟩
  | 26 => ⟨6457/31250, 208581/1000000, 4/5, 189970917/250000000, 109411563/125000000, 269178019/1000000000, 682843681/1000000000⟩
  | _ => ⟨208581/1000000, 21143/100000, 157/200, 775084889/1000000000, 865625143/1000000000, 257315621/1000000000, 165745841/250000000⟩

theorem qCell_representative : qCellCheck (qCells 0) = true := by
  native_decide

theorem qCells_checked : ∀ i, qCellCheck (qCells i) = true := by
  native_decide

theorem qCell_sound (c : QCell) (h : qCellCheck c = true) :
    (113/600 : ℝ) ≤ c.lo ∧ (c.lo : ℝ) ≤ c.hi ∧ (c.hi : ℝ) ≤ 21143/100000 ∧
    (0 : ℝ) ≤ c.weight ∧ (c.weight : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ c.normUpper ∧
    (0 : ℝ) ≤ c.sinLower ∧ 2*(37/120 : ℝ) < c.radial ∧
    (c.radial : ℝ) ≤ c.normUpper ∧
    (c.weight : ℝ)^2+(1-(c.weight : ℝ))^2+
      2*(c.weight : ℝ)*(1-(c.weight : ℝ))*(c.cosUpper : ℝ) ≤ (c.normUpper : ℝ)^2 ∧
    (9-8*(c.weight : ℝ))*(37/120 : ℝ)^2 <
      1+(c.radial : ℝ)^2-2*(c.normUpper : ℝ)*c.radial ∧
    (37/120 : ℝ)^2 < ((c.radial : ℝ)-37/120)^2*(c.sinLower : ℝ)^2 ∧
    Real.cos (2*Real.pi*(c.lo : ℝ)) ≤ c.cosUpper ∧
    (c.sinLower : ℝ) ≤ Real.sin (2*Real.pi*(((865/1000-3*c.hi)/2 : ℚ) : ℝ)) := by
  simp only [qCellCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, horder, hhi, hw0, hw1, hC0, hs0, hr, hTC, hnorm, hrad, hang⟩,
    hcos⟩, hsin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h' : (((113/600 : ℚ)) : ℝ) ≤ c.lo := by exact_mod_cast hlo
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast horder
  · have h' : (c.hi : ℝ) ≤ ((21143/100000 : ℚ) : ℝ) := by exact_mod_cast hhi
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hw0
  · exact_mod_cast hw1
  · exact_mod_cast hC0
  · exact_mod_cast hs0
  · have h' : ((2*(37/120 : ℚ) : ℚ) : ℝ) < c.radial := by exact_mod_cast hr
    norm_num at h' ⊢
    exact h'
  · exact_mod_cast hTC
  · have h' : ((c.weight^2+(1-c.weight)^2+2*c.weight*(1-c.weight)*c.cosUpper : ℚ) : ℝ) ≤
        ((c.normUpper^2 : ℚ) : ℝ) := by exact_mod_cast hnorm
    push_cast at h'
    exact h'
  · have h' : (((9-8*c.weight)*(37/120 : ℚ)^2 : ℚ) : ℝ) <
        ((1+c.radial^2-2*c.normUpper*c.radial : ℚ) : ℝ) := by exact_mod_cast hrad
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · have h' : (((37/120 : ℚ)^2 : ℚ) : ℝ) <
        (((c.radial-37/120)^2*c.sinLower^2 : ℚ) : ℝ) := by exact_mod_cast hang
    push_cast at h'
    norm_num at h' ⊢
    exact h'
  · exact (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hcos).2
  · exact (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hsin).1

theorem qCells_cover (a : ℝ) (ha : 113/600 ≤ a) (hb : a ≤ 21143/100000) :
    ∃ i : Fin 28, ((qCells i).lo : ℝ) ≤ a ∧ a ≤ ((qCells i).hi : ℝ) := by
  by_cases h1 : a ≤ 95997/500000
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h2 : a ≤ 96973/500000
  · refine ⟨1, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h3 : a ≤ 39043/200000
  · refine ⟨2, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h4 : a ≤ 19613/100000
  · refine ⟨3, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h5 : a ≤ 49209/250000
  · refine ⟨4, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h6 : a ≤ 6169/31250
  · refine ⟨5, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h7 : a ≤ 197889/1000000
  · refine ⟨6, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h8 : a ≤ 198307/1000000
  · refine ⟨7, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h9 : a ≤ 4967/25000
  · refine ⟨8, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h10 : a ≤ 9951/50000
  · refine ⟨9, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h11 : a ≤ 199337/1000000
  · refine ⟨10, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h12 : a ≤ 99819/500000
  · refine ⟨11, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h13 : a ≤ 199929/1000000
  · refine ⟨12, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h14 : a ≤ 25027/125000
  · refine ⟨13, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h15 : a ≤ 25063/125000
  · refine ⟨14, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h16 : a ≤ 200797/1000000
  · refine ⟨15, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h17 : a ≤ 201101/1000000
  · refine ⟨16, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h18 : a ≤ 201423/1000000
  · refine ⟨17, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h19 : a ≤ 201769/1000000
  · refine ⟨18, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h20 : a ≤ 4043/20000
  · refine ⟨19, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h21 : a ≤ 202579/1000000
  · refine ⟨20, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h22 : a ≤ 101537/500000
  · refine ⟨21, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h23 : a ≤ 203663/1000000
  · refine ⟨22, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h24 : a ≤ 20439/100000
  · refine ⟨23, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h25 : a ≤ 20533/100000
  · refine ⟨24, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h26 : a ≤ 6457/31250
  · refine ⟨25, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  by_cases h27 : a ≤ 208581/1000000
  · refine ⟨26, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith
  · refine ⟨27, ?_, ?_⟩ <;> norm_num [qCells] <;> linarith

end
end DiskCovering.N16.Lower.Classification
