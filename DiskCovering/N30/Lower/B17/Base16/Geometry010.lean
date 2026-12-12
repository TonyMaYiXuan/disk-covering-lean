module

public import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (IsolatedGap physical)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical Fin.NatCast
noncomputable section

def Description.width : Description→ℕ
  | .mixed _=>3 | _=>4

def Description.actualShift : Description→ℕ
  | .mixed k=>3+k.val | .plain k=>4+k.val | .marked k _=>4+k.val

def Description.reversed : Description→Bool
  | .mixed k=>decide (4<k.val)
  | .plain k=>decide (4<k.val)
  | .marked _ b=>b

def Description.address (d : Description) (j : Fin 16) : Fin 16:=
  if d.reversed then (d.width:Fin 16)-j else j

private theorem entry_offset (d : Description) :
    d.address (d.chart.2:Fin 16)=if d.reversed then ((d.actualShift+4:ℕ):Fin 16) else (d.actualShift:Fin 16) := by
  cases d with
  | mixed k=>fin_cases k <;> decide +kernel
  | plain k=>fin_cases k <;> decide +kernel
  | marked k e=>fin_cases k <;> cases e <;> decide +kernel

private theorem fin16_cast_sub {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : Fin 16) = (a : Fin 16) - (b : Fin 16) := by
  have hadd : ((a - b : ℕ) : Fin 16) + (b : Fin 16) = (a : Fin 16) := by
    apply Fin.ext
    simp [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel h]
  exact eq_sub_iff_add_eq.mpr hadd

theorem first_address (d : Description) {j : ℕ} (h : j≤d.width) :
    d.address (j:Fin 16)=((if d.reversed then d.width-j else j : ℕ):Fin 16) := by
  cases rev : d.reversed
  · simp [Description.address, rev]
  · simp [Description.address, rev, fin16_cast_sub h]

theorem second_address (d : Description) {j : ℕ} (h : j≤4) :
    d.address ((d.chart.2+j:ℕ):Fin 16)=
      (d.actualShift:Fin 16)+((if d.reversed then 4-j else j:ℕ):Fin 16) := by
  have base:=entry_offset d
  cases rev : d.reversed
  · simpa [Description.address,rev] using congrArg (·+(j:Fin 16)) base
  · simp only [Description.address,rev,ite_true,Nat.cast_add,Nat.cast_ofNat] at base ⊢
    rw [fin16_cast_sub h]
    calc
      (d.width:Fin 16)-((d.chart.2:Fin 16)+(j:Fin 16))=((d.width:Fin 16)-(d.chart.2:Fin 16))-j:=by abel
      _=((d.actualShift:Fin 16)+4)-j:=congrArg (·-(j:Fin 16)) base
      _=_:=by simp only [Nat.cast_ofNat]; abel

variable {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
def origin (i : Fin (original M).val.B) (d : Description) : Fin 16 :=
  Fin.cast hb i+(if d.reversed then (d.width:Fin 16) else 0)

theorem pin_phase (i : Fin (original M).val.B) (j : ℕ) :
    Fin.cast hb (afterPin M i j)=Fin.cast hb i+(j:Fin 16) := by
  apply Fin.ext
  change (((finRotate (original M).val.B)^[j] i).val)=_
  rw [finRotate_iterate_val,Fin.val_add]
  simp only [hb,Fin.val_cast,Fin.coe_natCast_eq_mod,Nat.add_mod_mod]

theorem chart_phase (i : Fin (original M).val.B) (d : Description) (j : Fin 16) :
    Fin.cast hb (idx M hb (origin M hb i d) d.reversed j)=Fin.cast hb i+d.address j := by
  cases rev : d.reversed
  · simp [idx,order,origin,Description.address,rev]
  · simp [idx,order,origin,Description.address,rev]; abel

/-- Both cap starts, ends and all intermediate anchor labels in the nineteen
charts use one dihedral reading of the original sixteen-cycle. -/
structure PinReading (i t : Fin (original M).val.B) (d : Description) : Prop where
  start : ∀ j≤d.width,
    idx M hb (origin M hb i d) d.reversed (j:Fin 16)=afterPin M i (if d.reversed then d.width-j else j)
  nextCap : ∀ j≤4,
    idx M hb (origin M hb i d) d.reversed ((d.chart.2+j:ℕ):Fin 16)=afterPin M t (if d.reversed then 4-j else j)

theorem original_reading (i t : Fin (original M).val.B) (d : Description)
    (hit : afterPin M i d.actualShift=t) : PinReading M hb i t d := by
  have inj : Function.Injective (Fin.cast hb):=(finCongr hb).injective
  constructor
  · intro j hj
    apply inj
    rw [chart_phase,pin_phase,first_address d hj]
  · intro j hj
    apply inj
    rw [chart_phase,pin_phase,second_address d hj,←hit,pin_phase]
    abel

variable {w : Leg (original M).val→ℝ}

theorem mixed_reading (G H : IsolatedGap M w) (ne : G.first≠H.first) (g : G.inside=1) (h : H.inside=2) :
    ∃ k : Fin 10,PinReading M hb G.first H.first (.mixed k) := by
  obtain ⟨k,loc,lo,hi⟩:=original_offset M G H ne
  let j : Fin 10:=⟨k.val-3,by omega⟩
  refine ⟨j,original_reading M hb _ _ _ ?_⟩
  have eq : (Description.mixed j).actualShift=k.val:=by change 3+(k.val-3)=_;omega
  rwa [eq]

theorem six_reading (G H : IsolatedGap M w) (ne : G.first≠H.first) (g : G.inside=2) (h : H.inside=2) :
    ∃ k : Fin 9,PinReading M hb G.first H.first (.plain k) ∧
      ∀ marked : Bool,PinReading M hb G.first H.first (.marked k marked) := by
  obtain ⟨k,loc,lo,hi⟩:=original_offset M G H ne
  let j : Fin 9:=⟨k.val-4,by omega⟩
  have eq : 4+j.val=k.val:=by change 4+(k.val-4)=_;omega
  have hit : afterPin M G.first (4+j.val)=H.first:=eq.symm ▸ loc
  exact ⟨j,original_reading M hb _ _ _ hit,fun _=>original_reading M hb _ _ _ hit⟩

def BothReadings (w : Leg (original M).val→ℝ) : Prop :=
  ∀ (G H : IsolatedGap M w),G.first≠H.first →
    (G.inside=1 → H.inside=2 → ∃ k : Fin 10,PinReading M hb G.first H.first (.mixed k)) ∧
    (G.inside=2 → H.inside=2 → ∃ k : Fin 9,PinReading M hb G.first H.first (.plain k) ∧
      ∀ marked : Bool,PinReading M hb G.first H.first (.marked k marked))

theorem all_readings (hB : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ BothReadings M hb w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hB
  exact ⟨w,S,fun G H ne=>⟨mixed_reading M hb G H ne,six_reading M hb G H ne⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end
