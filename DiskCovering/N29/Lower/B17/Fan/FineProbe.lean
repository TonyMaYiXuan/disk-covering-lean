module

public import DiskCovering.N29.Lower.B17.Fan.FineProbeFalse
public import DiskCovering.N29.Lower.B17.Fan.FineProbeTrue
meta import DiskCovering.N29.Lower.B17.Fan.FineProbeFalse
meta import DiskCovering.N29.Lower.B17.Fan.FineProbeTrue

@[expose] public section

/-! The actual closed one-word transfer uses 16 original outer faces and the
same radius state at the beginning and the end. Both bounds on every fan
have continuous physical consumers. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary Exact.Interval

theorem radii_checked : ∀ jump : Bool,∀ i : Fin 128,rowCheck jump i=true := fun jump i => by
  cases jump
  · exact radii_checked_false i
  · exact radii_checked_true i

def rates (j : Nat) := edgeMatrix (decide (j=1))
def meetPort (A : Matrix 31) : Matrix 31 := Vector.ofFn fun a => Vector.ofFn fun b =>
  max (value A a b) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.sharpMatrix a b)
def twice := compose (edgeMatrix false) (edgeMatrix false)
def three := compose (edgeMatrix false) twice
def flatten (A : Matrix 31) : Array Int := A.toArray.flatMap Vector.toArray
def amounts := #[flatten (meetPort (edgeMatrix true)),flatten (meetPort (edgeMatrix false)),flatten (meetPort twice),flatten (meetPort three)]

theorem assembled : (∀ s∈steps,∀ a b : Fin 32,value (matrix 31 amounts s.table) a b=
      max (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.estimateFor rates s a b) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.sharpMatrix a b)) ∧
    lower (matrix 31 amounts first.table) (rest.map fun s => matrix 31 amounts s.table)=closedFloor ∧
    closedFloor= -369222667 ∧ (upper+881/10000:ℚ)<2*price*(31415/10000)+(closedFloor:ℚ)/unit := by native_decide

theorem exclude6516 {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1) : False := by
  let p := scaled d label
  obtain ⟨_,_,vf,split,_,perm,cycle,_⟩ := source_checked
  have D := from_original word freq L.covering cap H vf real
  have paid {j : Nat} (jm : j∈1::ordinary) (a b : Fin 32) (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (p (chord j).1)) a)
      (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (p (chord j).2)) b) : (value (rates j) a b:ℝ)≤(unit:ℝ)*net word p j := by
    obtain ⟨i,ix,ia⟩ := subbin a left
    obtain ⟨h,hx,ib⟩ := subbin b right
    have ratesOK := List.all_eq_true.mp (radii_checked (decide (j=1)) i) h (List.mem_finRange h)
    have a' : coarseOf i=a := Fin.ext ix
    have b' : coarseOf h=b := Fin.ext hx
    rw [a',b'] at ratesOK
    exact checked_price L freq coarse cap order H real jm i h _ ratesOK ia ib
  obtain ⟨idx,okay⟩ := owner_bins D L coarse 31
  have perm' : ((first::rest).flatMap slots).Perm (1::ordinary) := by rwa [split]
  have low := funded 31 D amounts idx first rest perm' cycle (by
    intro s sm
    have good : s∈steps := split ▸ sm
    rw [assembled.1 s good]
    push_cast
    apply max_le
    · exact DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.weighted_path L freq coarse cap order H real rates
        (fun j m a b left right => paid m a b left right) s good _ _ (okay _) (okay _)
    · exact DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.shared L freq coarse cap order H real s good _ _ (okay _) (okay _))
  rw [assembled.2.1] at low
  have bound := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar.actual_central L freq cap real
  have strict : (upper:ℝ)+881/10000<2*(price:ℝ)*(31415/10000)+(closedFloor:ℝ)/(unit:ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr assembled.2.2.2
    push_cast at h
    exact h
  have πlo := mul_le_mul_of_nonneg_left (show (31415/10000:ℝ)≤Real.pi by linarith only [Real.pi_gt_d4])
    (show 0≤2*(price:ℝ) by norm_num [price])
  linarith only [bound,low,strict,πlo]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
