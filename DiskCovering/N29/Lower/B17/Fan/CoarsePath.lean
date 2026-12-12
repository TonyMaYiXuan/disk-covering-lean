module

public import DiskCovering.N29.Lower.B17.Fan.CoarseEdge
meta import DiskCovering.N29.Lower.B17.Fan.CoarseEdge

@[expose] public section

/-! Integer lower transitions from continuous real charges on the original
chain of one, two or three SOOs, using one radius for both contacts of every
internal owner. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def makeMatrix (j : Nat) : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31 :=
  Vector.ofFn fun a => Vector.ofFn fun b => ⌊(unit:ℚ)*edge j a b⌋

def ordMat := makeMatrix 2
def jmpMat := makeMatrix 1
def tariff (j : Nat) := if j=1 then jmpMat else ordMat

private theorem get_ofFn {α : Type*} (f : Fin 32→α) (k : Fin 32) : (Vector.ofFn f).get k=f k := by
  change (Vector.ofFn f)[k.val]=f k
  exact Vector.getElem_ofFn k.isLt

theorem tariff_le (j : Nat) (a b : Fin 32) : (value (tariff j) a b:ℝ)≤(unit:ℝ)*(edge j a b:ℝ) := by
  have eq : value (tariff j) a b=⌊(unit:ℚ)*edge j a b⌋ := by
    by_cases yes : j=1
    · simp [tariff,yes,jmpMat,value,makeMatrix,get_ofFn]
    · simp [tariff,yes,ordMat,value,makeMatrix,get_ofFn,edge,slope,delta]
  rw [eq];exact_mod_cast (Int.floor_le ((unit:ℚ)*edge j a b))

def joinedSites (v : Nat) : List Nat→Nat→Bool
  | [],z => decide (v=z)
  | j::js,z => decide ((chord j).1=v) && joinedSites (chord j).2 js z

def pathOK (s : Step) := decide (s.first<17 ∧ s.last<17 ∧ slots s≠[] ∧
    joinedSites s.first (slots s) s.last=true ∧ ∀ j∈slots s,j∈1::ordinary ∧ (chord j).1<17 ∧ (chord j).2<17)

theorem actual_paths : ∀ s∈steps, s.first<17 ∧ s.last<17 ∧ slots s≠[] ∧
    joinedSites s.first (slots s) s.last=true ∧
    ∀ j∈slots s,j∈1::ordinary ∧ (chord j).1<17 ∧ (chord j).2<17 := by native_decide

def estimateFor (rates : Nat→DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31) (s : Step) (a b : Fin 32) : Int := match slots s with
  | [] => 0
  | j::js => value (accumulate (rates j) (js.map rates)) a b

def estimate := estimateFor tariff

theorem weighted_word_path_for (bill : Nat→ℝ) {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (_order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (s : Step) (sm : pathOK s=true) (rates : Nat→DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31)
    (physical : ∀ j∈slots s,∀ a b : Fin 32,
      DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a → DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b →
      (value (rates j) a b:ℝ)≤(unit:ℝ)*bill j)
    (a b : Fin 32)
    (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (estimateFor rates s a b:ℝ)≤(unit:ℝ)*((slots s).map bill).sum := by
  let p := scaled d label
  obtain ⟨sl,sr,non,chain,rowsOK⟩ := of_decide_eq_true sm
  simp only [owner,Nat.mod_eq_of_lt sl,Nat.mod_eq_of_lt sr] at left right
  have D := from_original w freq L.covering cap H good real
  obtain ⟨idx,bins⟩ := owner_bins D L coarse 31
  have run (tail : List Nat) (j : Nat) (z : Nat) (joined : joinedSites (chord j).2 tail z=true)
      (valid : ∀ h∈j::tail,h∈slots s ∧ (chord h).1<17 ∧ (chord h).2<17)
      (x y : Fin 32) (hx : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (p (chord j).1)) x) (hy : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (p z)) y) :
      (value (accumulate (rates j) (tail.map rates)) x y:ℝ)≤(unit:ℝ)*((j::tail).map bill).sum := by
    induction tail generalizing j x with
    | nil =>
      have eq : (chord j).2=z := of_decide_eq_true joined
      simpa [accumulate] using physical j (valid j (by simp)).1 x y hx (by simpa only [eq] using hy)
    | cons k ks ih =>
      obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp joined
      have eq : (chord k).1=(chord j).2 := of_decide_eq_true e
      have ha := valid j (by simp)
      let ix : Fin 17 := ⟨(chord j).2,ha.2.2⟩
      let mid := idx ix
      have inc : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (p (chord j).2)) mid := bins ix
      have head := physical j ha.1 x mid hx inc
      have rest := ih k t (fun i hi => valid i (by simp [hi])) mid (by simpa only [eq] using inc)
      have low := compose_le (rates j) (accumulate (rates k) (ks.map rates)) x mid y
      have cr : (value (compose (rates j) (accumulate (rates k) (ks.map rates))) x y:ℝ)≤
          (value (rates j) x mid:ℝ)+(value (accumulate (rates k) (ks.map rates)) mid y:ℝ) := by exact_mod_cast low
      simp only [List.map_cons,accumulate,List.sum_cons,mul_add] at rest ⊢
      linarith only [cr,head,rest]
  cases h : slots s with
  | nil => exact (non h).elim
  | cons j js =>
    rw [h] at chain
    obtain ⟨start,joined⟩ := Bool.and_eq_true_iff.mp chain
    have e : (chord j).1=s.first := of_decide_eq_true start
    have ready := run js j s.last joined (by
      intro k km
      have mem : k∈slots s := h.symm ▸ km
      exact ⟨mem,(rowsOK k mem).2⟩) a b (by simpa only [e] using left) right
    simpa only [estimateFor,h] using ready

theorem weighted_word_path {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (rates : Nat→DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31)
    (physical : ∀ j∈1::ordinary,∀ a b : Fin 32,
      DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a → DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b →
      (value (rates j) a b:ℝ)≤(unit:ℝ)*net w (scaled d label) j)
    (s : Step) (sm : pathOK s=true) (a b : Fin 32)
    (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (estimateFor rates s a b:ℝ)≤(unit:ℝ)*charge w (scaled d label) s :=
  weighted_word_path_for (net w (scaled d label)) good L freq coarse cap order H real s sm rates
    (fun j m=>physical j ((of_decide_eq_true sm).2.2.2.2 j m).1) a b left right

theorem weighted_path {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (rates : Nat→DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31)
    (physical : ∀ j∈1::ordinary,∀ a b : Fin 32,
      DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a → DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b →
      (value (rates j) a b:ℝ)≤(unit:ℝ)*net word (scaled d label) j)
    (s : Step) (sm : s∈steps) (a b : Fin 32)
    (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (estimateFor rates s a b:ℝ)≤(unit:ℝ)*charge word (scaled d label) s :=
  weighted_word_path (w:=word) source_checked.2.2.1 L freq coarse cap order H real rates physical
    s (decide_eq_true (actual_paths s sm)) a b left right

theorem real_path {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (s : Step) (sm : s∈steps) (a b : Fin 32)
    (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (estimate s a b:ℝ)≤(unit:ℝ)*charge word (scaled d label) s := by
  apply weighted_path L freq coarse cap order H real tariff _ s sm a b left right
  intro j ok x y hx hy
  exact (tariff_le j x y).trans (mul_le_mul_of_nonneg_left (physical_edge L freq cap order H real x y ok hx hy) (by norm_num [unit]))

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
