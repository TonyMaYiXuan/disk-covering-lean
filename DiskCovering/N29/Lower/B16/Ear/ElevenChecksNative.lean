module

public import DiskCovering.N29.Lower.B16.Ear.ElevenRows
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.B16.Ear.ElevenRows
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeIntervalBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (η)

open DiskCovering.N29.Lower.NativeKernel
open DiskCovering.N29.Lower.Classification.NativeBridge
open DiskCovering.N29.Lower.Classification.NativeIntervalBridge


/-! ### 5. `ElevenChecks` block and first-row runners -/

def testFast (b : Bool) (i j : Bin) : Bool :=
  TrigFast.matrixRunFast
    (ofRat (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b))
    (ofRat η)
    (ofRat DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope)
    (ofRat (threshold b i j))
    (ofBounds (cell i))
    (ofBounds (cell j))
    (ofBounds ⟨0, 1⟩) 40

theorem testFast_eq (b : Bool) (i j : Bin) : testFast b i j = test b i j :=
  DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.matrixRunFast_eq (DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.bonus b) η DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Matrix.slope (threshold b i j) (cell i) (cell j) ⟨0, 1⟩ 40 (by norm_num)

def firstRowFast (i : Fin 8) : Bool :=
  [false, true].all fun b => (List.finRange 384).all fun j => testFast b ⟨i.val, by omega⟩ j

def rowCheckFast (block : Fin 48) : Bool :=
  [false, true].all fun b => (List.finRange 8).all fun i => (List.finRange 384).all fun j =>
    testFast b ⟨8 * block.val + i.val, by omega⟩ j

theorem firstRow_of_fast {i : Fin 8} (h : firstRowFast i = true) : firstRow i := by
  unfold firstRowFast at h
  intro b j
  have h1 := List.all_eq_true.mp h b (by cases b <;> simp)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rwa [testFast_eq] at h2

theorem rowCheck_of_fast {block : Fin 48} (h : rowCheckFast block = true) : rowCheck block := by
  unfold rowCheckFast at h
  intro b i j
  have h1 := List.all_eq_true.mp h b (by cases b <;> simp)
  have h2 := List.all_eq_true.mp h1 i (List.mem_finRange i)
  have h3 := List.all_eq_true.mp h2 j (List.mem_finRange j)
  rwa [testFast_eq] at h3

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.Native
