module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Actual
public import DiskCovering.Energy.Harmonic.HarmonicReplay
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.NativeKernel
meta import DiskCovering.N25.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N25.Lower.B15.DoubleFan DiskCovering.Exact Exact.Certificate
open DiskCovering.N25.Lower.Classification

structure Entry where
  stars : Nat
  edges : Nat
  buildStress : Unit → Stress stars edges
  pairs : (buildStress ()).response.pairs = DiskCovering.N25.Lower.B15.DoubleFan.pair
  ends : Fin edges → Fin (15+(25+stars)) × Fin (15+(25+stars))
  prices : Fin edges → ℚ
  ends_eq : (buildStress ()).response.edges = ends
  prices_eq : (buildStress ()).response.weights = prices

def Entry.stress (r : Entry) : Stress r.stars r.edges := r.buildStress ()

def cell (t lo hi sl sh cl ch lower k c s h : ℤ) : PhasePair :=
  ⟨⟨(t : ℚ)/10^9, ⟨(sl : ℚ)/10^12,(sh : ℚ)/10^12⟩, ⟨(cl : ℚ)/10^12,(ch : ℚ)/10^12⟩⟩,
    (lo : ℚ)/10^9, (hi : ℚ)/10^9, (k : ℚ)/10^13, (c : ℚ)/10^13,
    (s : ℚ)/10^13, (h : ℚ)/10^13, (lower : ℚ)/10^12⟩

def vector (v : Array ℚ) : DoubleFan.PhaseGram.Row := fun i => v[i.val]!

def pack (stars edges : Nat) (rods : Array (Fin (15+(25+stars)) × Fin (15+(25+stars))))
    (price : Array Nat) (total : Nat) (phase : Array PhasePair) (partition : DoubleFan.PhaseGram.Tree) : Entry :=
  let ends : Fin edges → Fin (15+(25+stars)) × Fin (15+(25+stars)) := fun j => rods[j.val]!
  let w : Fin edges → ℚ := fun j => (price[j.val]! : ℚ)/(total : ℚ)
  ⟨stars, edges,
    fun () =>
      let cert := DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.propose ends w DiskCovering.N25.Lower.B15.DoubleFan.pair (DiskCovering.Energy.Harmonic.Exact.HarmonicReplay.faceFirstOrder 25 (25+stars))
      ⟨cert, fun j => phase[j.val]!, partition⟩,
    rfl, ends, w, rfl, rfl⟩

def entryCheck (r : Entry) : Bool := r.stress.check

/-- Retain the input order and attach each entry's proof from the list check. -/
def certifyRows {α : Type*} (rows : List α) (accept : α → Bool)
    (checked : rows.all accept = true) : List {r : α // accept r = true} :=
  rows.attachWith (fun r => accept r = true) (List.all_eq_true.mp checked)

theorem certifyRows_length {α : Type*} (rows : List α) (accept : α → Bool)
    (checked : rows.all accept = true) : (certifyRows rows accept checked).length = rows.length :=
  List.length_attachWith

private def rawPhaseToPhase (p : DiskCovering.N25.Lower.NativeKernel.RawPhasePair) : PhasePair :=
  ⟨⟨p.arg, ⟨p.sinLo, p.sinHi⟩, ⟨p.cosLo, p.cosHi⟩⟩,
    p.lower, p.upper, p.rate, p.base, p.slope, p.quadratic, p.cosLower⟩

private def rawTermToTerm (t : DiskCovering.N25.Lower.NativeKernel.RawTerm) : DoubleFan.PhaseGram.Term :=
  ⟨t.weight, t.left, t.right⟩

private def rawTreeToTree : DiskCovering.N25.Lower.NativeKernel.RawTree → DoubleFan.PhaseGram.Tree
  | .leaf ts => .leaf (ts.map rawTermToTerm)
  | .split side l r => .split (vector side) (rawTreeToTree l) (rawTreeToTree r)

private def rawEnd (stars : Nat) (p : Nat × Nat) :
    Fin (15 + (25 + stars)) × Fin (15 + (25 + stars)) :=
  if h : p.1 < 15 + (25 + stars) ∧ p.2 < 15 + (25 + stars) then
    (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
  else (⟨0, by omega⟩, ⟨0, by omega⟩)

private def rawToEntry (r : DiskCovering.N25.Lower.NativeKernel.RawEntry) : Entry :=
  let ends : Fin r.edges → Fin (15 + (25 + r.stars)) × Fin (15 + (25 + r.stars)) :=
    fun j => rawEnd r.stars r.rods[j.val]!
  let w : Fin r.edges → ℚ := fun j => Rat.divInt (Int.ofNat r.price[j.val]!) r.total
  ⟨r.stars, r.edges,
    fun () =>
      let rc := DiskCovering.N25.Lower.NativeKernel.proposeHarmonic r.stars r.edges r.total r.rods r.price
      let cert : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate 15 (25 + r.stars) r.edges 105 :=
        { edges := ends
          weights := w
          response := fun i j => DiskCovering.N25.Lower.NativeKernel.matCell rc.1 i.val j.val
          pairs := DiskCovering.N25.Lower.B15.DoubleFan.pair
          coefficients := fun p => rc.2[p.val]! }
      ⟨cert, fun j => rawPhaseToPhase r.phase[j.val]!, rawTreeToTree r.tree⟩,
    rfl, ends, w, rfl, rfl⟩

/-! ### Soundness bridge from `NativeKernel.checkRawEntry` to `entryCheck` -/

private theorem allRangeAux_eq_true (n : Nat) (p : Nat → Bool) :
    ∀ m, DiskCovering.N25.Lower.NativeKernel.allRangeAux n p m = true → ∀ k < m, p k = true
  | 0, _, _, hk => by omega
  | m + 1, h, k, hk => by
      simp only [DiskCovering.N25.Lower.NativeKernel.allRangeAux, Bool.and_eq_true] at h
      by_cases hkm : k < m
      · exact allRangeAux_eq_true n p m h.1 k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        exact h.2

private theorem allRange_eq_true (n : Nat) (p : Nat → Bool)
    (h : DiskCovering.N25.Lower.NativeKernel.allRange n p = true) : ∀ k < n, p k = true :=
  allRangeAux_eq_true n p n h

private theorem all2D_eq_true (rows cols : Nat) (p : Nat → Nat → Bool)
    (h : DiskCovering.N25.Lower.NativeKernel.all2D rows cols p = true) :
    ∀ i < rows, ∀ j < cols, p i j = true := fun i hi j hj =>
  allRange_eq_true cols (fun j => p i j)
    (allRange_eq_true rows (fun i => DiskCovering.N25.Lower.NativeKernel.allRange cols (fun j => p i j)) h i hi) j hj

private theorem sumRangeAux_eq_finset (g : Nat → ℚ) :
    ∀ m, DiskCovering.N25.Lower.NativeKernel.sumRangeAux g m = ∑ k ∈ Finset.range m, g k
  | 0 => by simp [DiskCovering.N25.Lower.NativeKernel.sumRangeAux]
  | m + 1 => by
      rw [DiskCovering.N25.Lower.NativeKernel.sumRangeAux, Finset.sum_range_succ, sumRangeAux_eq_finset g m]

private theorem sumRange_eq_fin (n : Nat) (g : Nat → ℚ) :
    DiskCovering.N25.Lower.NativeKernel.sumRange n g = ∑ k : Fin n, g k.val := by
  rw [DiskCovering.N25.Lower.NativeKernel.sumRange, sumRangeAux_eq_finset, Fin.sum_univ_eq_sum_range]

private theorem ratLe_iff (a b : ℚ) : DiskCovering.N25.Lower.NativeKernel.ratLe a b = true ↔ a ≤ b := by
  unfold DiskCovering.N25.Lower.NativeKernel.ratLe
  change (!Rat.blt b a) = true ↔ Rat.blt b a = false
  simp

private theorem ratLe_eq_decide (a b : ℚ) : DiskCovering.N25.Lower.NativeKernel.ratLe a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.mpr (by rw [ratLe_iff, decide_eq_true_eq])

private theorem arr_getBang {α : Type*} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size) :
    a[i]! = a[i] := by
  simp [hi]

private theorem ofFn_getBang {α : Type*} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [arr_getBang _ _ (by rw [Array.size_ofFn]; exact i.isLt), Array.getElem_ofFn]

private theorem pairs15_eq (p : Fin 105) :
    DiskCovering.N25.Lower.NativeKernel.pairs15[p.val]! = ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).1.val, (DiskCovering.N25.Lower.B15.DoubleFan.pair p).2.val) := by
  revert p
  decide +kernel

private abbrev MatShape (n : Nat) (M : Array (Array ℚ)) : Prop :=
  M.size = n ∧ ∀ i (hi : i < M.size), M[i].size = n

private theorem matCell_eq_getBang {n : Nat} {M : Array (Array ℚ)} (hM : MatShape n M)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    DiskCovering.N25.Lower.NativeKernel.matCell M i j = (M[i]!)[j]! := by
  have hi' : i < M.size := hM.1.symm ▸ hi
  have hj' : j < M[i].size := (hM.2 i hi').symm ▸ hj
  simp [DiskCovering.N25.Lower.NativeKernel.matCell, hi', hj']

private theorem matCell_eq_get {n : Nat} {M : Array (Array ℚ)} (hM : MatShape n M)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    DiskCovering.N25.Lower.NativeKernel.matCell M i j = (M[i]'(hM.1.symm ▸ hi))[j]'((hM.2 i (hM.1.symm ▸ hi)).symm ▸ hj) := by
  have hi' : i < M.size := hM.1.symm ▸ hi
  have hj' : j < M[i].size := (hM.2 i hi').symm ▸ hj
  simp [DiskCovering.N25.Lower.NativeKernel.matCell, hi', hj']

private theorem addAt_size (row : Array ℚ) (idx : Nat) (d : ℚ) :
    (DiskCovering.N25.Lower.NativeKernel.addAt row idx d).size = row.size := by
  unfold DiskCovering.N25.Lower.NativeKernel.addAt
  split <;> simp

private theorem addAt_get (row : Array ℚ) (idx : Nat) (d : ℚ) (j : Nat) (hj : j < row.size) :
    (DiskCovering.N25.Lower.NativeKernel.addAt row idx d)[j]'(by rw [addAt_size]; exact hj) =
      row[j] + if idx = j then d else 0 := by
  unfold DiskCovering.N25.Lower.NativeKernel.addAt
  split
  · rename_i hidx
    by_cases h : idx = j
    · subst h; simp
    · rw [Array.getElem_set_ne hidx hj h]
      simp [h]
  · rename_i hidx
    have hne : idx ≠ j := fun h => hidx (h ▸ hj)
    simp [hne]

private theorem mkZeroMat_shape (n : Nat) : MatShape n (DiskCovering.N25.Lower.NativeKernel.mkZeroMat n n) :=
  ⟨by simp [DiskCovering.N25.Lower.NativeKernel.mkZeroMat], fun i hi => by simp [DiskCovering.N25.Lower.NativeKernel.mkZeroMat]⟩

private theorem mkZeroMat_matCell (n i j : Nat) :
    DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.mkZeroMat n n) i j = 0 := by
  unfold DiskCovering.N25.Lower.NativeKernel.matCell DiskCovering.N25.Lower.NativeKernel.mkZeroMat
  by_cases hi : i < n
  · by_cases hj : j < n <;> simp [hi, hj]
  · simp [hi]

private theorem setRow_shape {n : Nat} (L : Array (Array ℚ)) (hL : MatShape n L)
    (u : Nat) (f : Array ℚ → Array ℚ) (hf : ∀ r, r.size = n → (f r).size = n) :
    MatShape n (if hu : u < L.size then L.set u (f L[u]) else L) := by
  split
  · rename_i hu
    refine ⟨by simp [hL.1], fun i hi => ?_⟩
    by_cases hiu : u = i
    · subst hiu
      simp [hf _ (hL.2 u hu)]
    · rw [Array.getElem_set_ne hu (by simpa using hi) hiu]
      exact hL.2 i (by simpa using hi)
  · exact hL

private theorem setRow_matCell {n : Nat} (L : Array (Array ℚ)) (hL : MatShape n L)
    (u : Nat) (hu : u < n) (f : Array ℚ → Array ℚ) (hf : ∀ r, r.size = n → (f r).size = n)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    DiskCovering.N25.Lower.NativeKernel.matCell (if hu' : u < L.size then L.set u (f L[u]) else L) i j =
      if u = i then
        (f (L[i]'(hL.1.symm ▸ hi)))[j]'(by rw [hf _ (hL.2 i (hL.1.symm ▸ hi))]; exact hj)
      else DiskCovering.N25.Lower.NativeKernel.matCell L i j := by
  have huL : u < L.size := hL.1.symm ▸ hu
  have hiL : i < L.size := hL.1.symm ▸ hi
  have hsh := setRow_shape L hL u f hf
  rw [matCell_eq_get hsh hi hj]
  simp only [huL, ↓reduceDIte]
  by_cases hiu : u = i
  · subst hiu
    simp only [↓reduceIte, Array.getElem_set_self]
  · simp only [hiu, ↓reduceIte]
    rw [matCell_eq_get hL hi hj]
    have hrow : (L.set u (f L[u]))[i]'(by simpa using hiL) = L[i]'hiL :=
      Array.getElem_set_ne huL hiL hiu
    have hj1 : j < ((L.set u (f L[u]))[i]'(by simpa using hiL)).size := by
      rw [hrow, hL.2 i hiL]; exact hj
    have hj2 : j < (L[i]'hiL).size := by rw [hL.2 i hiL]; exact hj
    have hcell : ((L.set u (f L[u]))[i]'(by simpa using hiL))[j]'hj1 = (L[i]'hiL)[j]'hj2 := by
      simp [hrow]
    exact hcell

private theorem addEdgeLap_shape (n : Nat) (L : Array (Array ℚ)) (hL : MatShape n L)
    (u v : Nat) (w : ℚ) : MatShape n (DiskCovering.N25.Lower.NativeKernel.addEdgeLap L u v w) := by
  unfold DiskCovering.N25.Lower.NativeKernel.addEdgeLap
  split
  · exact hL
  · have hf : ∀ a b : Nat, ∀ wa wb : ℚ, ∀ r : Array ℚ, r.size = n →
        (DiskCovering.N25.Lower.NativeKernel.addAt (DiskCovering.N25.Lower.NativeKernel.addAt r a wa) b wb).size = n := by
      intro a b wa wb r hr; rw [addAt_size, addAt_size, hr]
    exact setRow_shape _ (setRow_shape L hL u _ (hf u v w (-w))) v _ (hf v u w (-w))

private theorem addEdgeLap_matCell (n : Nat) (L : Array (Array ℚ)) (hL : MatShape n L)
    (u v : Nat) (hu : u < n) (hv : v < n) (w : ℚ) (i j : Nat) (hi : i < n) (hj : j < n) :
    DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.addEdgeLap L u v w) i j =
    DiskCovering.N25.Lower.NativeKernel.matCell L i j +
      w * ((if u = i then (1 : ℚ) else 0) - (if v = i then 1 else 0)) *
        ((if u = j then (1 : ℚ) else 0) - (if v = j then 1 else 0)) := by
  by_cases huv : u = v
  · subst huv
    simp [DiskCovering.N25.Lower.NativeKernel.addEdgeLap]
  · have hbeq : (u == v) = false := beq_false_of_ne huv
    have hf : ∀ a b : Nat, ∀ wa wb : ℚ, ∀ r : Array ℚ, r.size = n →
        (DiskCovering.N25.Lower.NativeKernel.addAt (DiskCovering.N25.Lower.NativeKernel.addAt r a wa) b wb).size = n := by
      intro a b wa wb r hr; rw [addAt_size, addAt_size, hr]
    unfold DiskCovering.N25.Lower.NativeKernel.addEdgeLap
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    set L1 := if hu' : u < L.size then L.set u (DiskCovering.N25.Lower.NativeKernel.addAt (DiskCovering.N25.Lower.NativeKernel.addAt L[u] u w) v (-w)) else L
    have hL1 : MatShape n L1 := setRow_shape L hL u _ (hf u v w (-w))
    rw [setRow_matCell L1 hL1 v hv _ (hf v u w (-w)) i j hi hj]
    by_cases hvi : v = i
    · subst hvi
      have hne : u ≠ v := huv
      simp only [↓reduceIte]
      have hL1v : L1[v]'(hL1.1.symm ▸ hi) = L[v]'(hL.1.symm ▸ hi) := by
        have huL : u < L.size := hL.1.symm ▸ hu
        have hvL : v < L.size := hL.1.symm ▸ hi
        simp only [L1, huL, ↓reduceDIte]
        exact Array.getElem_set_ne huL hvL hne
      rw [addAt_get _ _ _ j (by rw [addAt_size, hL1.2 v _]; exact hj)]
      rw [addAt_get _ _ _ j (by rw [hL1.2 v _]; exact hj)]
      rw [matCell_eq_get hL hi hj]
      simp only [hL1v, hne, ↓reduceIte]
      by_cases hju : u = j <;> by_cases hjv : v = j
      · exact False.elim (hne (hju.trans hjv.symm))
      · simp [hju, hjv]
      · simp [hju, hjv]
      · simp [hju, hjv]
    · simp only [hvi, ↓reduceIte]
      rw [setRow_matCell L hL u hu _ (hf u v w (-w)) i j hi hj]
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte]
        rw [addAt_get _ _ _ j (by rw [addAt_size, hL.2 u _]; exact hj)]
        rw [addAt_get _ _ _ j (by rw [hL.2 u _]; exact hj)]
        rw [matCell_eq_get hL hi hj]
        by_cases hju : u = j <;> by_cases hjv : v = j
        · exact False.elim (huv (hju.trans hjv.symm))
        · simp [hju, hjv]
        · simp [hju, hjv]
        · simp [hju, hjv]
      · simp only [hui, ↓reduceIte, sub_self, mul_zero, zero_mul, add_zero]

private theorem buildLapLoop_shape (n : Nat) (edges : Array (Nat × Nat)) (weights : Array ℚ) :
    ∀ m, MatShape n (DiskCovering.N25.Lower.NativeKernel.buildLapLoop edges weights m (DiskCovering.N25.Lower.NativeKernel.mkZeroMat n n))
  | 0 => mkZeroMat_shape n
  | m + 1 => addEdgeLap_shape n _ (buildLapLoop_shape n edges weights m) _ _ _

private theorem buildLapLoop_matCell (n : Nat) (edges : Array (Nat × Nat)) (weights : Array ℚ) :
    ∀ m, (∀ k < m, (edges[k]!).1 < n ∧ (edges[k]!).2 < n) →
      ∀ i < n, ∀ j < n,
        DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.buildLapLoop edges weights m (DiskCovering.N25.Lower.NativeKernel.mkZeroMat n n)) i j =
          ∑ k ∈ Finset.range m, weights[k]! *
            ((if (edges[k]!).1 = i then (1 : ℚ) else 0) - (if (edges[k]!).2 = i then 1 else 0)) *
            ((if (edges[k]!).1 = j then (1 : ℚ) else 0) - (if (edges[k]!).2 = j then 1 else 0))
  | 0, _, i, _, j, _ => by
      simp [DiskCovering.N25.Lower.NativeKernel.buildLapLoop, mkZeroMat_matCell]
  | m + 1, hb, i, hi, j, hj => by
      simp only [DiskCovering.N25.Lower.NativeKernel.buildLapLoop]
      have hsh := buildLapLoop_shape n edges weights m
      have hbm := hb m (Nat.lt_succ_self m)
      rw [addEdgeLap_matCell n _ hsh _ _ hbm.1 hbm.2 _ i j hi hj]
      rw [buildLapLoop_matCell n edges weights m (fun k hk => hb k (Nat.lt_succ_of_lt hk)) i hi j hj]
      rw [Finset.sum_range_succ]

private theorem addOuter15_shape (G : Array (Array ℚ)) (hG : MatShape 15 G) (w : ℚ) (d : Array ℚ) :
    MatShape 15 (DiskCovering.N25.Lower.NativeKernel.addOuter15 G w d) := by
  refine ⟨by simp [DiskCovering.N25.Lower.NativeKernel.addOuter15], fun i hi => ?_⟩
  simp only [DiskCovering.N25.Lower.NativeKernel.addOuter15, Array.getElem_ofFn]
  have hi' : i < G.size := hG.1.symm ▸ (by simpa [DiskCovering.N25.Lower.NativeKernel.addOuter15] using hi)
  split
  · simp [hi', hG.2 i hi']
  · simp

private theorem addOuter15_matCell (G : Array (Array ℚ)) (hG : MatShape 15 G)
    (w : ℚ) (d : Array ℚ) (hd : d.size = 15) (i j : Nat) (hi : i < 15) (hj : j < 15) :
    DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.addOuter15 G w d) i j =
      DiskCovering.N25.Lower.NativeKernel.matCell G i j + w * (d[i]'(hd.symm ▸ hi)) * (d[j]'(hd.symm ▸ hj)) := by
  have hsh := addOuter15_shape G hG w d
  rw [matCell_eq_getBang hsh hi hj, matCell_eq_getBang hG hi hj]
  have hiG : i < G.size := hG.1.symm ▸ hi
  have hjG : j < G[i].size := (hG.2 i hiG).symm ▸ hj
  have hid : i < d.size := hd.symm ▸ hi
  have hjd : j < d.size := hd.symm ▸ hj
  unfold DiskCovering.N25.Lower.NativeKernel.addOuter15
  dsimp only
  rw [ofFn_getBang _ ⟨i, hi⟩]
  dsimp only
  simp only [hid, hiG, getElem?_pos, Option.getD_some, arr_getBang G i hiG]
  by_cases h1 : w * d[i] = 0
  · simp [h1]
  · have h1b : (w * d[i] == 0) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte]
    rw [ofFn_getBang _ ⟨j, hj⟩]
    dsimp only
    simp only [hjd, hjG, getElem?_pos, Option.getD_some, arr_getBang G[i] j hjG]
    by_cases h2 : d[j] = 0
    · simp [h2]
    · have h2b : (d[j] == 0) = false := beq_false_of_ne h2
      simp [h2b]

private theorem buildPhysGramLoop_shape (edges : Array (Nat × Nat)) (weights : Array ℚ)
    (resp : Array (Array ℚ)) :
    ∀ m, MatShape 15 (DiskCovering.N25.Lower.NativeKernel.buildPhysGramLoop edges weights resp m (DiskCovering.N25.Lower.NativeKernel.mkZeroMat 15 15))
  | 0 => mkZeroMat_shape 15
  | m + 1 => by
      simp only [DiskCovering.N25.Lower.NativeKernel.buildPhysGramLoop]
      split
      · exact buildPhysGramLoop_shape edges weights resp m
      · exact addOuter15_shape _ (buildPhysGramLoop_shape edges weights resp m) _ _

private theorem buildPhysGramLoop_matCell (edges : Array (Nat × Nat)) (weights : Array ℚ)
    (resp : Array (Array ℚ)) :
    ∀ m i, i < 15 → ∀ j, j < 15 →
      DiskCovering.N25.Lower.NativeKernel.matCell
        (DiskCovering.N25.Lower.NativeKernel.buildPhysGramLoop edges weights resp m (DiskCovering.N25.Lower.NativeKernel.mkZeroMat 15 15)) i j =
        ∑ k ∈ Finset.range m, weights[k]! *
          (DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k]!).1 i - DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k]!).2 i) *
          (DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k]!).1 j - DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k]!).2 j)
  | 0, i, _, j, _ => by
      simp [DiskCovering.N25.Lower.NativeKernel.buildPhysGramLoop, mkZeroMat_matCell]
  | m + 1, i, hi, j, hj => by
      simp only [DiskCovering.N25.Lower.NativeKernel.buildPhysGramLoop]
      rw [Finset.sum_range_succ, ← buildPhysGramLoop_matCell edges weights resp m i hi j hj]
      by_cases hw : weights[m]! = 0
      · simp [hw]
      · have hwb : (weights[m]! == 0) = false := beq_false_of_ne hw
        simp only [hwb, Bool.false_eq_true, ↓reduceIte]
        have hsh := buildPhysGramLoop_shape edges weights resp m
        rw [addOuter15_matCell _ hsh _ _ (by simp) i j hi hj]
        simp

private theorem fullRespAt_eq {f : Nat} (resp : Array (Array ℚ))
    (v : Fin (15 + f)) (j : Fin 15) :
    DiskCovering.N25.Lower.NativeKernel.fullRespAt resp v.val j.val =
      DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
        (fun (a : Fin f) (b : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp a.val b.val) v j := by
  unfold DiskCovering.N25.Lower.NativeKernel.fullRespAt DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
  refine Fin.addCases ?_ ?_ v
  · intro i
    simp only [Fin.addCases_left, Fin.val_castAdd, i.isLt, ↓reduceIte]
    by_cases h : i = j
    · subst h; simp
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [h, hv]
  · intro i
    have hge : ¬ (15 + i.val < 15) := by omega
    simp only [Fin.addCases_right, Fin.val_natAdd, hge, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl

private theorem checkHarmonic_sound (stars e : Nat)
    (edges : Array (Nat × Nat)) (weights : Array ℚ)
    (resp : Array (Array ℚ)) (coeffs : Array ℚ)
    (h : DiskCovering.N25.Lower.NativeKernel.checkHarmonic (25 + stars) e edges weights resp coeffs = true) :
    let f := 25 + stars
    let ends : Fin e → Fin (15 + f) × Fin (15 + f) := fun k => rawEnd stars edges[k.val]!
    let w : Fin e → ℚ := fun k => weights[k.val]!
    let T : Matrix (Fin f) (Fin 15) ℚ := fun i j => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val
    let c : Fin 105 → ℚ := fun p => coeffs[p.val]!
    DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check ⟨ends, w, T, DiskCovering.N25.Lower.B15.DoubleFan.pair, c⟩ = true := by
  dsimp only
  unfold DiskCovering.N25.Lower.NativeKernel.checkHarmonic at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hedgesSz, hweightsSz⟩, hcoeffsSz⟩, hallE⟩, hsumW⟩, hrest⟩
  have hE := allRange_eq_true e _ hallE
  have hbounds : ∀ k < e, (edges[k]!).1 < 15 + (25 + stars) ∧ (edges[k]!).2 < 15 + (25 + stars) := by
    intro k hk
    have hEk := hE k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEk
    exact ⟨hEk.1.1, hEk.1.2⟩
  have hwnn : ∀ k : Fin e, 0 ≤ weights[k.val]! := by
    intro k
    have hEk := hE k.val k.isLt
    simp only [Bool.and_eq_true] at hEk
    exact (ratLe_iff _ _).mp hEk.2
  have hends1 : ∀ k : Fin e, (rawEnd stars edges[k.val]!).1.val = (edges[k.val]!).1 := by
    intro k; have hb := hbounds k.val k.isLt; simp [rawEnd, hb.1, hb.2]
  have hends2 : ∀ k : Fin e, (rawEnd stars edges[k.val]!).2.val = (edges[k.val]!).2 := by
    intro k; have hb := hbounds k.val k.isLt; simp [rawEnd, hb.1, hb.2]
  have hsumW' : (∑ k : Fin e, weights[k.val]!) = 1 := by
    rw [← sumRange_eq_fin]
    exact hsumW
  set L := DiskCovering.N25.Lower.NativeKernel.buildLaplacian (15 + (25 + stars)) e edges weights
  have hLsh : MatShape (15 + (25 + stars)) L := buildLapLoop_shape _ edges weights e
  have hLval : ∀ i : Fin (15 + (25 + stars)), ∀ j : Fin (15 + (25 + stars)),
      DiskCovering.N25.Lower.NativeKernel.matCell L i.val j.val =
        DiskCovering.Energy.Harmonic.DirichletResponse.laplacian (fun k : Fin e => rawEnd stars edges[k.val]!)
          (fun k => weights[k.val]!) i j := by
    intro i j
    rw [show L = DiskCovering.N25.Lower.NativeKernel.buildLaplacian (15 + (25 + stars)) e edges weights from rfl,
      DiskCovering.N25.Lower.NativeKernel.buildLaplacian,
      buildLapLoop_matCell _ edges weights e hbounds i.val i.isLt j.val j.isLt]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : (rawEnd stars edges[k.val]!).1 = i ↔ (edges[k.val]!).1 = i.val := by
      rw [Fin.ext_iff, hends1 k]
    have h2 : (rawEnd stars edges[k.val]!).2 = i ↔ (edges[k.val]!).2 = i.val := by
      rw [Fin.ext_iff, hends2 k]
    have h3 : (rawEnd stars edges[k.val]!).1 = j ↔ (edges[k.val]!).1 = j.val := by
      rw [Fin.ext_iff, hends1 k]
    have h4 : (rawEnd stars edges[k.val]!).2 = j ↔ (edges[k.val]!).2 = j.val := by
      rw [Fin.ext_iff, hends2 k]
    simp only [DiskCovering.Energy.Harmonic.DirichletResponse.incidence, h1, h2, h3, h4]
  -- Split balanceOk and gram check
  split at hrest
  · simp at hrest
  · rename_i hnotbal
    have hbal : DiskCovering.N25.Lower.NativeKernel.all2D (25 + stars) 15 (fun i j =>
        let row := L[15 + i]!
        let s := DiskCovering.N25.Lower.NativeKernel.sumRange (25 + stars) (fun k =>
          let lik := row[15 + k]!
          if lik == 0 then 0 else lik * DiskCovering.N25.Lower.NativeKernel.matCell resp k j)
        s + row[j]! == 0) = true := by
      cases hc : DiskCovering.N25.Lower.NativeKernel.all2D (25 + stars) 15 (fun i j =>
        let row := L[15 + i]!
        let s := DiskCovering.N25.Lower.NativeKernel.sumRange (25 + stars) (fun k =>
          let lik := row[15 + k]!
          if lik == 0 then 0 else lik * DiskCovering.N25.Lower.NativeKernel.matCell resp k j)
        s + row[j]! == 0)
      · exact False.elim (hnotbal (by simpa [L] using hc))
      · rfl
    have hbalAll := all2D_eq_true (25 + stars) 15 _ hbal
    have hgramAll := all2D_eq_true 15 15 _ hrest
    unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hwnn, hsumW'⟩, ?_⟩, ?_⟩
    · rintro ⟨i, j⟩
      have hij := beq_iff_eq.mp (hbalAll i.val i.isLt j.val j.isLt)
      have hrow_j : (L[15 + i.val]!)[j.val]! =
          DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock (fun k : Fin e => rawEnd stars edges[k.val]!)
            (fun k => weights[k.val]!) i j := by
        rw [← matCell_eq_getBang hLsh (by omega) (by omega)]
        exact hLval (Fin.natAdd 15 i) (Fin.castAdd (25 + stars) j)
      let T : Matrix (Fin (25 + stars)) (Fin 15) ℚ :=
        fun a b => DiskCovering.N25.Lower.NativeKernel.matCell resp a.val b.val
      have hsum_eq : DiskCovering.N25.Lower.NativeKernel.sumRange (25 + stars) (fun k =>
            let lik := (L[15 + i.val]!)[15 + k]!
            if lik == 0 then 0 else lik * DiskCovering.N25.Lower.NativeKernel.matCell resp k j.val) =
          (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian (fun k : Fin e => rawEnd stars edges[k.val]!)
            (fun k => weights[k.val]!) * T) i j := by
        rw [sumRange_eq_fin, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        have hrow_k : (L[15 + i.val]!)[15 + k.val]! =
            DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian (fun m : Fin e => rawEnd stars edges[m.val]!)
              (fun m => weights[m.val]!) i k := by
          rw [← matCell_eq_getBang hLsh (by omega) (by omega)]
          exact hLval (Fin.natAdd 15 i) (Fin.natAdd 15 k)
        by_cases hz : (L[15 + i.val]!)[15 + k.val]! = 0
        · rw [hz] at hrow_k; simp [hz, ← hrow_k]
        · have hzb : ((L[15 + i.val]!)[15 + k.val]! == 0) = false := beq_false_of_ne hz
          dsimp only
          rw [hzb]; simp [hrow_k, T]
      change (DiskCovering.Energy.Harmonic.DirichletResponse.freeLaplacian (fun k : Fin e => rawEnd stars edges[k.val]!)
          (fun k => weights[k.val]!) * T +
          DiskCovering.Energy.Harmonic.DirichletResponse.boundaryBlock (fun k : Fin e => rawEnd stars edges[k.val]!)
            (fun k => weights[k.val]!)) i j = 0
      rw [Matrix.add_apply, ← hsum_eq, ← hrow_j]
      simpa only using hij
    · rintro ⟨a, b⟩
      have hab := beq_iff_eq.mp (hgramAll a.val a.isLt b.val b.isLt)
      have hphys : DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.buildPhysGram e edges weights resp) a.val b.val =
          DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram (fun k : Fin e => rawEnd stars edges[k.val]!)
            (fun k => weights[k.val]!)
            (DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
              (fun (i : Fin (25 + stars)) (j : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val)) a b := by
        rw [DiskCovering.N25.Lower.NativeKernel.buildPhysGram, buildPhysGramLoop_matCell edges weights resp e a.val a.isLt b.val b.isLt]
        rw [← Fin.sum_univ_eq_sum_range]
        unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
        apply Finset.sum_congr rfl
        intro k _
        have h1 : DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k.val]!).1 a.val =
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
              (fun (i : Fin (25 + stars)) (j : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val)
              (rawEnd stars edges[k.val]!).1 a := by
          rw [← fullRespAt_eq, hends1 k]
        have h2 : DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k.val]!).2 a.val =
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
              (fun (i : Fin (25 + stars)) (j : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val)
              (rawEnd stars edges[k.val]!).2 a := by
          rw [← fullRespAt_eq, hends2 k]
        have h3 : DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k.val]!).1 b.val =
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
              (fun (i : Fin (25 + stars)) (j : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val)
              (rawEnd stars edges[k.val]!).1 b := by
          rw [← fullRespAt_eq, hends1 k]
        have h4 : DiskCovering.N25.Lower.NativeKernel.fullRespAt resp (edges[k.val]!).2 b.val =
            DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.fullResponse
              (fun (i : Fin (25 + stars)) (j : Fin 15) => DiskCovering.N25.Lower.NativeKernel.matCell resp i.val j.val)
              (rawEnd stars edges[k.val]!).2 b := by
          rw [← fullRespAt_eq, hends2 k]
        rw [h1, h2, h3, h4]
      have hpair : DiskCovering.N25.Lower.NativeKernel.matCell (DiskCovering.N25.Lower.NativeKernel.buildLaplacian 15 105 DiskCovering.N25.Lower.NativeKernel.pairs15 coeffs) a.val b.val =
          DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram DiskCovering.N25.Lower.B15.DoubleFan.pair (fun p => coeffs[p.val]!)
            (1 : Matrix (Fin 15) (Fin 15) ℚ) a b := by
        have hpb : ∀ k < 105, (DiskCovering.N25.Lower.NativeKernel.pairs15[k]!).1 < 15 ∧ (DiskCovering.N25.Lower.NativeKernel.pairs15[k]!).2 < 15 := by
          intro k hk
          have heq := pairs15_eq ⟨k, hk⟩
          rw [heq]
          exact ⟨(DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).1.isLt, (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).2.isLt⟩
        rw [DiskCovering.N25.Lower.NativeKernel.buildLaplacian, buildLapLoop_matCell 15 DiskCovering.N25.Lower.NativeKernel.pairs15 coeffs 105 hpb a.val a.isLt b.val b.isLt]
        rw [← Fin.sum_univ_eq_sum_range]
        unfold DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.gram DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.difference
        apply Finset.sum_congr rfl
        intro p _
        have hp := pairs15_eq p
        rw [hp]
        simp only [Matrix.one_apply]
        have heq1 : ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).1.val = a.val) ↔ ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).1 = a) := Fin.ext_iff.symm
        have heq2 : ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).2.val = a.val) ↔ ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).2 = a) := Fin.ext_iff.symm
        have heq3 : ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).1.val = b.val) ↔ ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).1 = b) := Fin.ext_iff.symm
        have heq4 : ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).2.val = b.val) ↔ ((DiskCovering.N25.Lower.B15.DoubleFan.pair p).2 = b) := Fin.ext_iff.symm
        simp only [heq1, heq2, heq3, heq4]
      rw [← hphys, ← hpair]
      exact hab

/-! ### Phase pair checker soundness -/

private theorem sinTaylorState_eq (x : ℚ) :
    ∀ n, DiskCovering.N25.Lower.NativeKernel.sinTaylorState x n = Exact.Interval.RationalTrig.sinTaylorState x n
  | 0 => rfl
  | n + 1 => by
      simp only [DiskCovering.N25.Lower.NativeKernel.sinTaylorState, Exact.Interval.RationalTrig.sinTaylorState,
        sinTaylorState_eq x n, sq, Rat.ofInt_eq_cast, Int.ofNat_eq_natCast]
      push_cast
      rfl

private theorem cosTaylorState_eq (x : ℚ) :
    ∀ n, DiskCovering.N25.Lower.NativeKernel.cosTaylorState x n = Exact.Interval.RationalTrig.cosTaylorState x n
  | 0 => rfl
  | n + 1 => by
      simp only [DiskCovering.N25.Lower.NativeKernel.cosTaylorState, Exact.Interval.RationalTrig.cosTaylorState,
        cosTaylorState_eq x n, sq, Rat.ofInt_eq_cast, Int.ofNat_eq_natCast]
      push_cast
      rfl

private theorem piApprox_eq : DiskCovering.N25.Lower.NativeKernel.piApprox = Exact.Interval.RationalTrig.piApprox := by
  unfold DiskCovering.N25.Lower.NativeKernel.piApprox Exact.Interval.RationalTrig.piApprox
  rw [Rat.divInt_eq_div]
  norm_num

private theorem turnError_eq (u : ℚ) : DiskCovering.N25.Lower.NativeKernel.turnError u = Exact.Interval.RationalTrig.turnError u := by
  unfold DiskCovering.N25.Lower.NativeKernel.turnError Exact.Interval.RationalTrig.turnError
  rw [Rat.ofInt_eq_cast, Rat.divInt_eq_div]
  norm_num

private theorem checkSinTurn_eq (u lo hi : ℚ) :
    DiskCovering.N25.Lower.NativeKernel.checkSinTurn u lo hi = Exact.Interval.RationalTrig.checkSinTurn u lo hi := by
  simp only [DiskCovering.N25.Lower.NativeKernel.checkSinTurn, Exact.Interval.RationalTrig.checkSinTurn, Exact.Interval.RationalTrig.sinTurnBounds,
    Exact.Interval.RationalTrig.sinTurnCenter, Exact.Interval.RationalTrig.sinTaylor,
    ratLe_eq_decide, sinTaylorState_eq, piApprox_eq, turnError_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨decide_eq_true, of_decide_eq_true⟩

private theorem checkCosTurn_eq (u lo hi : ℚ) :
    DiskCovering.N25.Lower.NativeKernel.checkCosTurn u lo hi = Exact.Interval.RationalTrig.checkCosTurn u lo hi := by
  simp only [DiskCovering.N25.Lower.NativeKernel.checkCosTurn, Exact.Interval.RationalTrig.checkCosTurn, Exact.Interval.RationalTrig.cosTurnBounds,
    Exact.Interval.RationalTrig.cosTurnCenter, Exact.Interval.RationalTrig.cosTaylor,
    ratLe_eq_decide, cosTaylorState_eq, piApprox_eq, turnError_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨decide_eq_true, of_decide_eq_true⟩

private theorem cosineCurvatureCheck_eq (lo hi lower : ℚ) :
    DiskCovering.N25.Lower.NativeKernel.cosineCurvatureCheck lo hi lower = DiskCovering.Energy.Analytic.CosineCurvature.check lo hi lower := by
  have hhalf : Rat.divInt 1 2 = (1 / 2 : ℚ) := by rw [Rat.divInt_eq_div]; norm_num
  apply Bool.eq_iff_iff.mpr
  simp [DiskCovering.N25.Lower.NativeKernel.cosineCurvatureCheck, DiskCovering.Energy.Analytic.CosineCurvature.check, hhalf,
    ratLe_eq_decide, checkCosTurn_eq, and_assoc]

private theorem piLo_eq : DiskCovering.N25.Lower.NativeKernel.piLo = Exact.Interval.ScalarTrigInterval.piBounds.lo := by
  unfold DiskCovering.N25.Lower.NativeKernel.piLo Exact.Interval.ScalarTrigInterval.piBounds
  rw [Rat.divInt_eq_div]; norm_num

private theorem piHi_eq : DiskCovering.N25.Lower.NativeKernel.piHi = Exact.Interval.ScalarTrigInterval.piBounds.hi := by
  unfold DiskCovering.N25.Lower.NativeKernel.piHi Exact.Interval.ScalarTrigInterval.piBounds
  rw [Rat.divInt_eq_div]; norm_num

private theorem mulBounds_eq (x1 x2 y1 y2 : ℚ) :
    DiskCovering.N25.Lower.NativeKernel.mulBounds x1 x2 y1 y2 =
      ((Exact.Interval.mulBounds ⟨x1, x2⟩ ⟨y1, y2⟩).lo, (Exact.Interval.mulBounds ⟨x1, x2⟩ ⟨y1, y2⟩).hi) := rfl

private theorem scaleBounds_eq (x1 x2 q : ℚ) :
    DiskCovering.N25.Lower.NativeKernel.scaleBounds x1 x2 q =
      ((Exact.Interval.scaleBounds ⟨x1, x2⟩ q).lo, (Exact.Interval.scaleBounds ⟨x1, x2⟩ q).hi) := rfl

private theorem piSq_eq :
    (DiskCovering.N25.Lower.NativeKernel.piSqLo, DiskCovering.N25.Lower.NativeKernel.piSqHi) =
      ((Exact.Interval.mulBounds Exact.Interval.ScalarTrigInterval.piBounds Exact.Interval.ScalarTrigInterval.piBounds).lo,
       (Exact.Interval.mulBounds Exact.Interval.ScalarTrigInterval.piBounds Exact.Interval.ScalarTrigInterval.piBounds).hi) := by
  simp only [DiskCovering.N25.Lower.NativeKernel.piSqLo, DiskCovering.N25.Lower.NativeKernel.piSqHi, piLo_eq, piHi_eq, Exact.Interval.mulBounds]

private theorem phasePairCheck_sound (p : DiskCovering.N25.Lower.NativeKernel.RawPhasePair) (w : ℚ)
    (h : DiskCovering.N25.Lower.NativeKernel.phasePairCheck p w = true) :
    pairCheck (rawPhaseToPhase p) w = true := by
  unfold DiskCovering.N25.Lower.NativeKernel.phasePairCheck at h
  cases hs : DiskCovering.N25.Lower.NativeKernel.sampleCheck p with
  | false => simp [hs] at h
  | true =>
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hs' : (rawPhaseToPhase p).sample.check = true := by
      simpa only [DiskCovering.N25.Lower.NativeKernel.sampleCheck, DiskCovering.Energy.Graph.RoundedSchurAngles.Sample.check,
        rawPhaseToPhase, checkSinTurn_eq, checkCosTurn_eq] using hs
    have hval : DiskCovering.N25.Lower.NativeKernel.valueLo p.rate p =
        (DiskCovering.Energy.Graph.RoundedSchurAngles.valueBounds (rawPhaseToPhase p).rate (rawPhaseToPhase p).sample).lo := by
      rfl
    have htan : DiskCovering.N25.Lower.NativeKernel.tangentPayment p =
        DiskCovering.Energy.Graph.RoundedSchurAngles.tangentPayment (rawPhaseToPhase p).rate (rawPhaseToPhase p).slope
          (rawPhaseToPhase p).lower (rawPhaseToPhase p).upper (rawPhaseToPhase p).sample := by
      simp only [DiskCovering.N25.Lower.NativeKernel.tangentPayment, DiskCovering.N25.Lower.NativeKernel.slopeBounds,
        DiskCovering.Energy.Graph.RoundedSchurAngles.tangentPayment, DiskCovering.Energy.Graph.RoundedSchurAngles.slopeBounds,
        rawPhaseToPhase, piLo_eq, piHi_eq, mulBounds_eq, scaleBounds_eq,
        Exact.Interval.subBounds, Exact.Interval.addBounds, Exact.Interval.negBounds, Exact.Interval.pointBounds]
    have hcurv : DiskCovering.N25.Lower.NativeKernel.curvatureLo p = (rawPhaseToPhase p).curvature.lo := by
      have h1 : DiskCovering.N25.Lower.NativeKernel.piSqLo =
          (Exact.Interval.mulBounds Exact.Interval.ScalarTrigInterval.piBounds Exact.Interval.ScalarTrigInterval.piBounds).lo :=
        congrArg Prod.fst piSq_eq
      have h2 : DiskCovering.N25.Lower.NativeKernel.piSqHi =
          (Exact.Interval.mulBounds Exact.Interval.ScalarTrigInterval.piBounds Exact.Interval.ScalarTrigInterval.piBounds).hi :=
        congrArg Prod.snd piSq_eq
      simp only [DiskCovering.N25.Lower.NativeKernel.curvatureLo, DoubleFan.PhasePair.curvature, rawPhaseToPhase,
        h1, h2, scaleBounds_eq]
    split at h
    · simp at h
    · rename_i hcommon_not_false
      have hcommon : (DiskCovering.N25.Lower.NativeKernel.ratLe 0 p.rate && DiskCovering.N25.Lower.NativeKernel.ratLe p.rate w &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.lower p.arg && DiskCovering.N25.Lower.NativeKernel.ratLe p.arg p.upper &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.base (DiskCovering.N25.Lower.NativeKernel.valueLo p.rate p + DiskCovering.N25.Lower.NativeKernel.tangentPayment p) &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.quadratic (DiskCovering.N25.Lower.NativeKernel.curvatureLo p)) = true := by
        cases hc : (DiskCovering.N25.Lower.NativeKernel.ratLe 0 p.rate && DiskCovering.N25.Lower.NativeKernel.ratLe p.rate w &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.lower p.arg && DiskCovering.N25.Lower.NativeKernel.ratLe p.arg p.upper &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.base (DiskCovering.N25.Lower.NativeKernel.valueLo p.rate p + DiskCovering.N25.Lower.NativeKernel.tangentPayment p) &&
          DiskCovering.N25.Lower.NativeKernel.ratLe p.quadratic (DiskCovering.N25.Lower.NativeKernel.curvatureLo p))
        · simp [hc] at hcommon_not_false
        · rfl
      simp only [Bool.and_eq_true, ratLe_iff, hval, htan, hcurv] at hcommon
      rcases hcommon with ⟨⟨⟨⟨⟨hk, hw⟩, hl⟩, hu⟩, hbase⟩, hq⟩
      unfold pairCheck
      cases hcc : DiskCovering.N25.Lower.NativeKernel.cosineCurvatureCheck p.lower p.upper p.cosLower with
      | true =>
        apply Bool.or_eq_true_iff.mpr; left
        have hcc' : DiskCovering.Energy.Analytic.CosineCurvature.check (rawPhaseToPhase p).lower (rawPhaseToPhase p).upper
            (rawPhaseToPhase p).cosLower = true := by
          simpa only [cosineCurvatureCheck_eq, rawPhaseToPhase] using hcc
        simp only [DoubleFan.PhasePair.check, hs', hcc', Bool.and_self, Bool.true_and, decide_eq_true_eq]
        exact ⟨hk, hw, hl, hu, hbase, hq⟩
      | false =>
        apply Bool.or_eq_true_iff.mpr; right
        simp only [hcc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ratLe_iff] at h
        have hrem (z : ℚ) : DiskCovering.N25.Lower.NativeKernel.remainderAtLo p z = (remainderAt (rawPhaseToPhase p) z).lo := by
          simp only [DiskCovering.N25.Lower.NativeKernel.remainderAtLo, remainderAt, rawPhaseToPhase,
            scaleBounds_eq, Exact.Interval.subBounds, Exact.Interval.addBounds, Exact.Interval.negBounds,
            Exact.Interval.pointBounds, sq]
        have hrlo : (DiskCovering.N25.Lower.NativeKernel.scaleBounds DiskCovering.N25.Lower.NativeKernel.piLo DiskCovering.N25.Lower.NativeKernel.piHi (2 * (p.lower - p.arg))).1 =
            (radian ((rawPhaseToPhase p).lower - (rawPhaseToPhase p).sample.argument)).lo := by
          simp only [radian, rawPhaseToPhase, piLo_eq, piHi_eq, scaleBounds_eq]
        have hrhi : (DiskCovering.N25.Lower.NativeKernel.scaleBounds DiskCovering.N25.Lower.NativeKernel.piLo DiskCovering.N25.Lower.NativeKernel.piHi (2 * (p.upper - p.arg))).2 =
            (radian ((rawPhaseToPhase p).upper - (rawPhaseToPhase p).sample.argument)).hi := by
          simp only [radian, rawPhaseToPhase, piLo_eq, piHi_eq, scaleBounds_eq]
        rw [hrem, hrem, hrlo, hrhi] at h
        simp only [integralCheck, hs', Bool.true_and, decide_eq_true_eq]
        exact ⟨hk, hw, hl, hu, h.1, h.2, hbase, hq⟩

private theorem capRat_eq : DiskCovering.N25.Lower.NativeKernel.capRat = DoubleFan.PhaseGram.cap := by
  unfold DiskCovering.N25.Lower.NativeKernel.capRat DoubleFan.PhaseGram.cap
  rw [Rat.divInt_eq_div]; norm_num

private theorem lowerSpanRat_eq (j : Fin 105) :
    DiskCovering.N25.Lower.NativeKernel.lowerSpanRat j.val = DiskCovering.N25.Lower.B15.DoubleFan.lowerSpan j := by
  unfold DiskCovering.N25.Lower.NativeKernel.lowerSpanRat DiskCovering.N25.Lower.NativeKernel.pairSpan DiskCovering.N25.Lower.B15.DoubleFan.lowerSpan
  dsimp only
  rw [pairs15_eq j, capRat_eq, Rat.ofInt_eq_cast]
  simp [DoubleFan.PhaseGram.cap]

private theorem upperSpanRat_eq (j : Fin 105) :
    DiskCovering.N25.Lower.NativeKernel.upperSpanRat j.val = DiskCovering.N25.Lower.B15.DoubleFan.upperSpan j := by
  unfold DiskCovering.N25.Lower.NativeKernel.upperSpanRat DiskCovering.N25.Lower.NativeKernel.pairSpan DiskCovering.N25.Lower.B15.DoubleFan.upperSpan
  dsimp only
  rw [pairs15_eq j, capRat_eq, Rat.ofInt_eq_cast]
  simp [DoubleFan.PhaseGram.cap]

private theorem checkPhases_sound (phase : Array DiskCovering.N25.Lower.NativeKernel.RawPhasePair) (coeffs : Array ℚ)
    (h : DiskCovering.N25.Lower.NativeKernel.checkPhases phase coeffs = true) :
    (List.finRange 105).all (fun j =>
      pairCheck (rawPhaseToPhase phase[j.val]!) coeffs[j.val]! &&
      decide ((rawPhaseToPhase phase[j.val]!).lower ≤ DiskCovering.N25.Lower.B15.DoubleFan.lowerSpan j ∧
        DiskCovering.N25.Lower.B15.DoubleFan.upperSpan j ≤ (rawPhaseToPhase phase[j.val]!).upper)) = true := by
  unfold DiskCovering.N25.Lower.NativeKernel.checkPhases at h
  simp only [Bool.and_eq_true] at h
  have hall := allRange_eq_true 105 _ h.2
  rw [List.all_eq_true]
  intro j _
  have hj := hall j.val j.isLt
  simp only [Bool.and_eq_true, ratLe_iff] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨phasePairCheck_sound _ _ hj.1.1, ?_, ?_⟩
  · simpa [rawPhaseToPhase, lowerSpanRat_eq] using hj.1.2
  · simpa [rawPhaseToPhase, upperSpanRat_eq] using hj.2

/-! ### PhaseGram matrix, tree, LDL, and Gram domination soundness -/

private theorem floorSquaredRat_eq : DiskCovering.N25.Lower.NativeKernel.floorSquaredRat = DoubleFan.PhaseGram.floorSquared := by
  unfold DiskCovering.N25.Lower.NativeKernel.floorSquaredRat DoubleFan.PhaseGram.floorSquared
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, sq]
  norm_num

private theorem shiftVec_eq (i j : Fin 15) (p : DiskCovering.N25.Lower.NativeKernel.RawPhasePair) (a : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.shiftVec i.val j.val p.arg)[a.val]! =
      DoubleFan.PhaseGram.shift i j (rawPhaseToPhase p) a := by
  have ha : a.val < (DiskCovering.N25.Lower.NativeKernel.shiftVec i.val j.val p.arg).size := by
    simp [DiskCovering.N25.Lower.NativeKernel.shiftVec]
  rw [arr_getBang _ _ ha]
  simp only [DiskCovering.N25.Lower.NativeKernel.shiftVec, Array.getElem_ofFn, DoubleFan.PhaseGram.shift, DoubleFan.PhaseGram.minus,
    DoubleFan.PhaseGram.plus, DoubleFan.PhaseGram.times, DoubleFan.PhaseGram.angle, DoubleFan.PhaseGram.one, rawPhaseToPhase]
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : ∀ k : Fin 15, (if k = 0 then (fun _ => (0 : ℚ)) else DoubleFan.PhaseGram.basis k) 0 = 0 := by
      intro k; by_cases hk : k = 0
      · simp [hk]
      · simp [hk, DoubleFan.PhaseGram.basis, eq_comm]
    simp [h0, DoubleFan.PhaseGram.basis]
  · have ha0v : (a.val == 0) = false := beq_false_of_ne (fun he => ha0 (Fin.ext he))
    simp only [ha0, ha0v, Bool.false_eq_true, ↓reduceIte, DoubleFan.PhaseGram.basis, mul_zero, add_zero]
    have hjv : (a.val == j.val) = decide (a = j) := by
      by_cases h : a = j
      · subst h; simp
      · simp [h, beq_false_of_ne (fun he => h (Fin.ext he))]
    have hiv : (a.val == i.val) = decide (a = i) := by
      by_cases h : a = i
      · subst h; simp
      · simp [h, beq_false_of_ne (fun he => h (Fin.ext he))]
    rw [hjv, hiv]
    by_cases hje : j = 0 <;> by_cases hie : i = 0 <;> by_cases haj : a = j <;> by_cases hai : a = i
    all_goals simp [DoubleFan.PhaseGram.basis, hje, hie, haj, hai, ha0]
    all_goals try (subst_vars; exact False.elim (ha0 rfl))
    all_goals split_ifs <;> ring

private theorem addPairForm_shape (Q : Array (Array ℚ)) (i j : Nat) (p : DiskCovering.N25.Lower.NativeKernel.RawPhasePair) :
    MatShape 15 (DiskCovering.N25.Lower.NativeKernel.addPairForm Q i j p) :=
  ⟨by simp [DiskCovering.N25.Lower.NativeKernel.addPairForm], fun a ha => by simp [DiskCovering.N25.Lower.NativeKernel.addPairForm]⟩

private theorem addPairForm_get (Q : Array (Array ℚ))
    (i j : Fin 15) (p : DiskCovering.N25.Lower.NativeKernel.RawPhasePair) (a b : Fin 15) :
    ((DiskCovering.N25.Lower.NativeKernel.addPairForm Q i.val j.val p)[a.val]!)[b.val]! =
      (Q[a.val]!)[b.val]! + DoubleFan.PhaseGram.pairForm i j (rawPhaseToPhase p) a b := by
  unfold DiskCovering.N25.Lower.NativeKernel.addPairForm
  dsimp only
  rw [ofFn_getBang _ a, ofFn_getBang _ b]
  have hd_a := shiftVec_eq i j p a
  have hd_b := shiftVec_eq i j p b
  rw [hd_a, hd_b]
  dsimp only [DoubleFan.PhaseGram.pairForm, DiskCovering.Energy.Graph.JointQuadraticForm.outer,
    DiskCovering.Energy.Graph.JointQuadraticForm.symOuter, DoubleFan.PhaseGram.one, DoubleFan.PhaseGram.basis, rawPhaseToPhase]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · subst ha0; subst hb0
    simp only [Fin.val_zero, beq_self_eq_true, Bool.and_true, ↓reduceIte]
    ring
  · subst ha0
    have hb0v : (b.val == 0) = false := beq_false_of_ne (fun he => hb0 (Fin.ext he))
    simp only [Fin.val_zero, beq_self_eq_true, hb0, hb0v, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    ring
  · subst hb0
    have ha0v : (a.val == 0) = false := beq_false_of_ne (fun he => ha0 (Fin.ext he))
    simp only [Fin.val_zero, beq_self_eq_true, ha0, ha0v, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    ring
  · have ha0v : (a.val == 0) = false := beq_false_of_ne (fun he => ha0 (Fin.ext he))
    have hb0v : (b.val == 0) = false := beq_false_of_ne (fun he => hb0 (Fin.ext he))
    simp only [ha0, hb0, ha0v, hb0v, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    ring

private theorem buildPhaseMatrixLoop_get (phase : Array DiskCovering.N25.Lower.NativeKernel.RawPhasePair) :
    ∀ m (_hm : m ≤ 105) (a b : Fin 15),
      ((DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrixLoop phase m (DiskCovering.N25.Lower.NativeKernel.mkZeroMat 15 15))[a.val]!)[b.val]! =
        ∑ k ∈ Finset.range m,
          if hk : k < 105 then
            DoubleFan.PhaseGram.pairForm (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).1 (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).2
              (rawPhaseToPhase phase[k]!) a b
          else 0
  | 0, _, a, b => by
      have hsh := mkZeroMat_shape 15
      simp only [DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrixLoop, Finset.range_zero, Finset.sum_empty]
      rw [← matCell_eq_getBang hsh a.isLt b.isLt, mkZeroMat_matCell]
  | m + 1, hm, a, b => by
      have hm' : m < 105 := by omega
      simp only [DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrixLoop]
      have hpr := pairs15_eq ⟨m, hm'⟩
      rw [hpr]
      rw [addPairForm_get _
        (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨m, hm'⟩).1 (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨m, hm'⟩).2 phase[m]! a b]
      rw [buildPhaseMatrixLoop_get phase m (by omega) a b, Finset.sum_range_succ, dite_eq_left hm']

private theorem buildPhaseMatrix_shape (phase : Array DiskCovering.N25.Lower.NativeKernel.RawPhasePair) :
    MatShape 15 (DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix phase) :=
  ⟨by simp [DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix], fun a ha => by simp [DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix]⟩

private theorem buildPhaseMatrix_get (phase : Array DiskCovering.N25.Lower.NativeKernel.RawPhasePair) (a b : Fin 15) :
    ((DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix phase)[a.val]!)[b.val]! =
      DoubleFan.PhaseGram.matrix DiskCovering.N25.Lower.B15.DoubleFan.pair (fun j => rawPhaseToPhase phase[j.val]!) a b := by
  unfold DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix
  dsimp only
  rw [ofFn_getBang _ a, ofFn_getBang _ b]
  have hloop := buildPhaseMatrixLoop_get phase 105 (le_refl 105) a b
  have hsum : (∑ k ∈ Finset.range 105,
        if hk : k < 105 then
          DoubleFan.PhaseGram.pairForm (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).1 (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).2
            (rawPhaseToPhase phase[k]!) a b
        else 0) =
      ∑ e : Fin 105,
        DoubleFan.PhaseGram.pairForm (DiskCovering.N25.Lower.B15.DoubleFan.pair e).1 (DiskCovering.N25.Lower.B15.DoubleFan.pair e).2
          (rawPhaseToPhase phase[e.val]!) a b := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      if hk : k < 105 then
        DoubleFan.PhaseGram.pairForm (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).1 (DiskCovering.N25.Lower.B15.DoubleFan.pair ⟨k, hk⟩).2
          (rawPhaseToPhase phase[k]!) a b
      else 0) 105]
    apply Finset.sum_congr rfl
    intro e _
    simp [e.isLt]
  rw [hsum] at hloop
  unfold DoubleFan.PhaseGram.matrix DiskCovering.Energy.Graph.JointQuadraticForm.outer DoubleFan.PhaseGram.one DoubleFan.PhaseGram.basis
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · subst ha0; subst hb0
    simpa [floorSquaredRat_eq] using congrArg (· - DoubleFan.PhaseGram.floorSquared) hloop
  · subst ha0
    have hb0v : (b.val == 0) = false := beq_false_of_ne (fun he => hb0 (Fin.ext he))
    simpa [hb0, hb0v] using hloop
  · subst hb0
    have ha0v : (a.val == 0) = false := beq_false_of_ne (fun he => ha0 (Fin.ext he))
    simpa [ha0, ha0v] using hloop
  · have ha0v : (a.val == 0) = false := beq_false_of_ne (fun he => ha0 (Fin.ext he))
    simpa [ha0, hb0, ha0v] using hloop

private def RowsMatch (n : Nat) (R : Array (Array ℚ)) (R_fn : DoubleFan.PhaseGram.Rows) : Prop :=
  R.size = n ∧ (∀ j, (DiskCovering.N25.Lower.NativeKernel.getRow R j).size = 15) ∧
  ∀ j (i : Fin 15), (DiskCovering.N25.Lower.NativeKernel.getRow R j)[i.val]! = R_fn j i

private theorem zeroRow15_get (i : Fin 15) : DiskCovering.N25.Lower.NativeKernel.zeroRow15[i.val]! = 0 := by
  simp [DiskCovering.N25.Lower.NativeKernel.zeroRow15]

private theorem basisRow_get (a : Fin 15) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.basisRow a.val)[i.val]! = DoubleFan.PhaseGram.basis a i := by
  have hi : i.val < (DiskCovering.N25.Lower.NativeKernel.basisRow a.val).size := by simp [DiskCovering.N25.Lower.NativeKernel.basisRow]
  rw [arr_getBang _ _ hi]
  simp only [DiskCovering.N25.Lower.NativeKernel.basisRow, Array.getElem_ofFn, DoubleFan.PhaseGram.basis]
  by_cases h : i = a
  · subst h; simp
  · have hv : i.val ≠ a.val := fun he => h (Fin.ext he)
    simp [h, beq_false_of_ne hv]

private theorem angleRow_get (a : Fin 15) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.angleRow a.val)[i.val]! = DoubleFan.PhaseGram.angle a i := by
  unfold DiskCovering.N25.Lower.NativeKernel.angleRow DoubleFan.PhaseGram.angle
  by_cases ha : a = 0
  · subst ha; simp [zeroRow15_get]
  · have hav : (a.val == 0) = false := beq_false_of_ne (fun he => ha (Fin.ext he))
    simp [ha, hav, basisRow_get]

private theorem plusRow_get (u v : Array ℚ) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.plusRow u v)[i.val]! = u[i.val]! + v[i.val]! := by
  have hi : i.val < (DiskCovering.N25.Lower.NativeKernel.plusRow u v).size := by simp [DiskCovering.N25.Lower.NativeKernel.plusRow]
  rw [arr_getBang _ _ hi]
  simp [DiskCovering.N25.Lower.NativeKernel.plusRow]

private theorem timesRow_get (c : ℚ) (v : Array ℚ) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.timesRow c v)[i.val]! = c * v[i.val]! := by
  have hi : i.val < (DiskCovering.N25.Lower.NativeKernel.timesRow c v).size := by simp [DiskCovering.N25.Lower.NativeKernel.timesRow]
  rw [arr_getBang _ _ hi]
  simp [DiskCovering.N25.Lower.NativeKernel.timesRow]

private theorem minusRow_get (u v : Array ℚ) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.minusRow u v)[i.val]! = u[i.val]! + (-1) * v[i.val]! := by
  simp [DiskCovering.N25.Lower.NativeKernel.minusRow, plusRow_get, timesRow_get]

private theorem basisRow0_get (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.basisRow 0)[i.val]! = DoubleFan.PhaseGram.basis 0 i := basisRow_get 0 i

private theorem gapRow_get (k : Fin 15) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.gapRow k.val)[i.val]! = DoubleFan.PhaseGram.gap k i := by
  unfold DiskCovering.N25.Lower.NativeKernel.gapRow DoubleFan.PhaseGram.gap DoubleFan.PhaseGram.plus DoubleFan.PhaseGram.minus DoubleFan.PhaseGram.times
  rw [plusRow_get, minusRow_get]
  have hk1 : (k + 1).val = (k.val + 1) % 15 := rfl
  rw [← hk1, angleRow_get, angleRow_get]
  by_cases hk : k = 14
  · subst hk
    simp [DoubleFan.PhaseGram.one, DoubleFan.PhaseGram.plus, basisRow0_get]
  · have hkv : (k.val == 14) = false := beq_false_of_ne (fun he => hk (Fin.ext he))
    simp [hk, hkv, DoubleFan.PhaseGram.plus, zeroRow15_get]

private theorem initialRows_size : DiskCovering.N25.Lower.NativeKernel.initialRows.size = 31 := by
  unfold DiskCovering.N25.Lower.NativeKernel.initialRows; exact Array.size_ofFn

private theorem initialRows_getElem (j : Nat) (hj : j < 31) :
    DiskCovering.N25.Lower.NativeKernel.initialRows[j]'(initialRows_size.symm ▸ hj) =
      if j == 0 then DiskCovering.N25.Lower.NativeKernel.basisRow 0
      else if j ≤ 15 then DiskCovering.N25.Lower.NativeKernel.gapRow (j - 1)
      else DiskCovering.N25.Lower.NativeKernel.minusRow (DiskCovering.N25.Lower.NativeKernel.timesRow DiskCovering.N25.Lower.NativeKernel.capRat (DiskCovering.N25.Lower.NativeKernel.basisRow 0))
        (DiskCovering.N25.Lower.NativeKernel.gapRow (j - 16)) := by
  unfold DiskCovering.N25.Lower.NativeKernel.initialRows
  exact Array.getElem_ofFn _

private theorem initialRows_match : RowsMatch 31 DiskCovering.N25.Lower.NativeKernel.initialRows DoubleFan.PhaseGram.initial := by
  refine ⟨initialRows_size, ?_, ?_⟩
  · intro j
    unfold DiskCovering.N25.Lower.NativeKernel.getRow
    by_cases hj : j < 31
    · have hj' : j < DiskCovering.N25.Lower.NativeKernel.initialRows.size := initialRows_size.symm ▸ hj
      rw [dite_eq_left hj', initialRows_getElem j hj]
      by_cases h0 : j = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte, DiskCovering.N25.Lower.NativeKernel.basisRow, Array.size_ofFn]
      · have h0b : (j == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : j ≤ 15
        · simp only [h1, ↓reduceIte, DiskCovering.N25.Lower.NativeKernel.gapRow, DiskCovering.N25.Lower.NativeKernel.plusRow, Array.size_ofFn]
        · simp only [h1, ↓reduceIte, DiskCovering.N25.Lower.NativeKernel.minusRow, DiskCovering.N25.Lower.NativeKernel.plusRow, Array.size_ofFn]
    · have hj' : ¬ j < DiskCovering.N25.Lower.NativeKernel.initialRows.size := initialRows_size.symm ▸ hj
      rw [dite_eq_right hj']
      simp only [DiskCovering.N25.Lower.NativeKernel.zeroRow15, Array.size_replicate]
  · intro j i
    unfold DiskCovering.N25.Lower.NativeKernel.getRow DoubleFan.PhaseGram.initial
    by_cases hj : j < 31
    · have hj' : j < DiskCovering.N25.Lower.NativeKernel.initialRows.size := initialRows_size.symm ▸ hj
      rw [dite_eq_left hj', initialRows_getElem j hj]
      by_cases h0 : j = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte]
        exact basisRow0_get i
      · have h0b : (j == 0) = false := beq_false_of_ne h0
        by_cases h1 : j ≤ 15
        · simp only [h0, h0b, h1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          exact gapRow_get ⟨j - 1, by omega⟩ i
        · have h2 : j ≤ 30 := by omega
          simp only [h0, h0b, h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          rw [minusRow_get, timesRow_get, basisRow0_get i, gapRow_get ⟨j - 16, by omega⟩ i]
          simp only [DoubleFan.PhaseGram.minus, DoubleFan.PhaseGram.plus, DoubleFan.PhaseGram.times, DoubleFan.PhaseGram.one, capRat_eq]
    · have hj' : ¬ j < DiskCovering.N25.Lower.NativeKernel.initialRows.size := initialRows_size.symm ▸ hj
      have h0 : j ≠ 0 := by omega
      have h1 : ¬ j ≤ 15 := by omega
      have h2 : ¬ j ≤ 30 := by omega
      rw [dite_eq_right hj']
      simp only [h0, h1, h2]
      exact zeroRow15_get i

private theorem combinationRow_get {n : Nat} {R : Array (Array ℚ)} {R_fn : DoubleFan.PhaseGram.Rows}
    (hR : RowsMatch n R R_fn) (ps : List (Nat × ℚ)) (i : Fin 15) :
    (DiskCovering.N25.Lower.NativeKernel.combinationRow R ps)[i.val]! = DoubleFan.PhaseGram.combination R_fn ps i := by
  induction ps with
  | nil =>
      simp [DiskCovering.N25.Lower.NativeKernel.combinationRow, DoubleFan.PhaseGram.combination, zeroRow15_get]
  | cons hd tl ih =>
      rcases hd with ⟨idx, p⟩
      simp only [DiskCovering.N25.Lower.NativeKernel.combinationRow, DoubleFan.PhaseGram.combination, DoubleFan.PhaseGram.plus, DoubleFan.PhaseGram.times]
      by_cases hmp : max 0 p = 0
      · simp [hmp, ih]
      · have hmpb : (max 0 p == 0) = false := beq_false_of_ne hmp
        simp only [hmpb, Bool.false_eq_true, ↓reduceIte, plusRow_get, timesRow_get, hR.2.2 idx i, ih]

private theorem paidMatrix_shape (R : Array (Array ℚ)) (ts : List DiskCovering.N25.Lower.NativeKernel.RawTerm) :
    MatShape 15 (DiskCovering.N25.Lower.NativeKernel.paidMatrix R ts) := by
  cases ts with
  | nil => exact mkZeroMat_shape 15
  | cons t ts' =>
      exact ⟨by simp [DiskCovering.N25.Lower.NativeKernel.paidMatrix], fun a ha => by simp [DiskCovering.N25.Lower.NativeKernel.paidMatrix]⟩

private theorem paidMatrix_get {n : Nat} {R : Array (Array ℚ)} {R_fn : DoubleFan.PhaseGram.Rows}
    (hR : RowsMatch n R R_fn) (ts : List DiskCovering.N25.Lower.NativeKernel.RawTerm) (i j : Fin 15) :
    ((DiskCovering.N25.Lower.NativeKernel.paidMatrix R ts)[i.val]!)[j.val]! =
      DoubleFan.PhaseGram.paid R_fn (ts.map rawTermToTerm) i j := by
  induction ts with
  | nil =>
      have hsh := mkZeroMat_shape 15
      rw [DiskCovering.N25.Lower.NativeKernel.paidMatrix, ← matCell_eq_getBang hsh i.isLt j.isLt, mkZeroMat_matCell]
      rfl
  | cons t ts' ih =>
      have hsh := paidMatrix_shape R (t :: ts')
      rw [← matCell_eq_getBang hsh i.isLt j.isLt, matCell_eq_get hsh i.isLt j.isLt]
      simp only [DiskCovering.N25.Lower.NativeKernel.paidMatrix, Array.getElem_ofFn, List.map_cons, DoubleFan.PhaseGram.paid,
        DoubleFan.PhaseGram.productMatrix, DiskCovering.Energy.Graph.JointQuadraticForm.symOuter,
        Exact.Certificate.FiniteTable.vector_get_ofFn, rawTermToTerm]
      rw [combinationRow_get hR t.left i, combinationRow_get hR t.left j,
          combinationRow_get hR t.right i, combinationRow_get hR t.right j, ih]

private theorem subMat15_shape (Q P : Array (Array ℚ)) :
    MatShape 15 (DiskCovering.N25.Lower.NativeKernel.subMat15 Q P) :=
  ⟨by simp [DiskCovering.N25.Lower.NativeKernel.subMat15], fun a ha => by simp [DiskCovering.N25.Lower.NativeKernel.subMat15]⟩

private theorem subMat15_get (Q P : Array (Array ℚ)) (i j : Fin 15) :
    ((DiskCovering.N25.Lower.NativeKernel.subMat15 Q P)[i.val]!)[j.val]! = (Q[i.val]!)[j.val]! - (P[i.val]!)[j.val]! := by
  have hsh := subMat15_shape Q P
  rw [← matCell_eq_getBang hsh i.isLt j.isLt, matCell_eq_get hsh i.isLt j.isLt]
  simp [DiskCovering.N25.Lower.NativeKernel.subMat15]

private theorem sumRange_lt_fin15 (k : Nat) (hk : k ≤ 15) (g : Fin 15 → ℚ) :
    DiskCovering.N25.Lower.NativeKernel.sumRange k (fun j => if hj : j < 15 then g ⟨j, hj⟩ else 0) =
      ∑ j : Fin 15, if j.val < k then g j else 0 := by
  rw [DiskCovering.N25.Lower.NativeKernel.sumRange, sumRangeAux_eq_finset]
  have hrhs : (∑ j : Fin 15, if j.val < k then g j else 0) =
      ∑ x ∈ Finset.range 15, if hx : x < 15 then (if x < k then g ⟨x, hx⟩ else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => if hx : x < 15 then (if x < k then g ⟨x, hx⟩ else 0) else 0) 15]
    apply Finset.sum_congr rfl
    intro j _
    simp [j.isLt]
  rw [hrhs]
  have hsplit : Finset.range 15 = Finset.range k ∪ (Finset.range 15 \ Finset.range k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    omega
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hzero : ∑ x ∈ Finset.range 15 \ Finset.range k,
      (if hx : x < 15 then (if x < k then g ⟨x, hx⟩ else 0) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_range] at hx
    have hnot : ¬ x < k := hx.2
    simp [hx.1, hnot]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  have hxk : x < k := Finset.mem_range.mp hx
  have hx15 : x < 15 := lt_of_lt_of_le hxk hk
  simp [hx15, hxk]

private theorem ldlRun_spec (A : Array (Array ℚ)) (A_fn : Matrix (Fin 15) (Fin 15) ℚ)
    (hA : ∀ i j : Fin 15, (A[i.val]!)[j.val]! = A_fn i j) :
    ∀ k, k ≤ 15 →
      let lp := DiskCovering.N25.Lower.NativeKernel.ldlRun A k
      MatShape 15 lp.1 ∧ lp.2.size = 15 ∧
      (∀ i j : Fin 15, (lp.1[i.val]!)[j.val]! = (Exact.Matrix.RationalLDL.run A_fn k).lower i j) ∧
      (∀ i : Fin 15, lp.2[i.val]! = (Exact.Matrix.RationalLDL.run A_fn k).pivots i)
  | 0, _ => by
      refine ⟨⟨by simp [DiskCovering.N25.Lower.NativeKernel.ldlRun, DiskCovering.N25.Lower.NativeKernel.ldlInitL],
        fun i hi => by simp [DiskCovering.N25.Lower.NativeKernel.ldlRun, DiskCovering.N25.Lower.NativeKernel.ldlInitL]⟩,
        by simp [DiskCovering.N25.Lower.NativeKernel.ldlRun], ?_, ?_⟩
      · intro i j
        have hsh : MatShape 15 DiskCovering.N25.Lower.NativeKernel.ldlInitL :=
          ⟨by simp [DiskCovering.N25.Lower.NativeKernel.ldlInitL], fun a ha => by simp [DiskCovering.N25.Lower.NativeKernel.ldlInitL]⟩
        rw [DiskCovering.N25.Lower.NativeKernel.ldlRun, ← matCell_eq_getBang hsh i.isLt j.isLt, matCell_eq_get hsh i.isLt j.isLt]
        simp only [DiskCovering.N25.Lower.NativeKernel.ldlInitL, Array.getElem_ofFn, Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial,
          Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, beq_false_of_ne h]
      · intro i
        have hi : i.val < (Array.replicate 15 (0 : ℚ)).size := by simp
        simp only [DiskCovering.N25.Lower.NativeKernel.ldlRun, Exact.Matrix.RationalLDL.run, Exact.Matrix.RationalLDL.initial]
        rw [arr_getBang _ _ hi]
        simp
  | k + 1, hk => by
      have hprev := ldlRun_spec A A_fn hA k (by omega)
      have hk15 : k < 15 := by omega
      set prev := DiskCovering.N25.Lower.NativeKernel.ldlRun A k
      let kf : Fin 15 := ⟨k, hk15⟩
      have hpk_sum : DiskCovering.N25.Lower.NativeKernel.sumRange k (fun j =>
            let lkj := (prev.1[k]!)[j]!
            if lkj == 0 then 0 else lkj * lkj * prev.2[j]!) =
          ∑ j : Fin 15, if j.val < k then
            (Exact.Matrix.RationalLDL.run A_fn k).lower kf j * (Exact.Matrix.RationalLDL.run A_fn k).lower kf j *
              (Exact.Matrix.RationalLDL.run A_fn k).pivots j else 0 := by
        rw [← sumRange_lt_fin15 k (by omega)]
        rw [DiskCovering.N25.Lower.NativeKernel.sumRange, DiskCovering.N25.Lower.NativeKernel.sumRange, sumRangeAux_eq_finset, sumRangeAux_eq_finset]
        apply Finset.sum_congr rfl
        intro j hj
        have hj15 : j < 15 := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
        simp only [hj15, ↓reduceDIte]
        have hL : (prev.1[k]!)[j]! = (Exact.Matrix.RationalLDL.run A_fn k).lower kf ⟨j, hj15⟩ := hprev.2.2.1 kf ⟨j, hj15⟩
        have hP : prev.2[j]! = (Exact.Matrix.RationalLDL.run A_fn k).pivots ⟨j, hj15⟩ := hprev.2.2.2 ⟨j, hj15⟩
        by_cases hz : (prev.1[k]!)[j]! = 0
        · rw [hz] at hL; simp [hz, ← hL]
        · have hzb : ((prev.1[k]!)[j]! == 0) = false := beq_false_of_ne hz
          rw [hzb]; simp [hL, hP]
      have hpk : (A[k]!)[k]! - DiskCovering.N25.Lower.NativeKernel.sumRange k (fun j =>
            let lkj := (prev.1[k]!)[j]!
            if lkj == 0 then 0 else lkj * lkj * prev.2[j]!) =
          (Exact.Matrix.RationalLDL.step A_fn (Exact.Matrix.RationalLDL.run A_fn k) kf).pivots kf := by
        have hAkk : (A[k]!)[k]! = A_fn kf kf := hA kf kf
        rw [Exact.Matrix.RationalLDL.step]
        simp only [Function.update_self, kf, ← hpk_sum, ← hAkk]
      have hLshape : MatShape 15 (DiskCovering.N25.Lower.NativeKernel.ldlStep A prev.1 prev.2 k).1 := by
        refine ⟨by simp [DiskCovering.N25.Lower.NativeKernel.ldlStep], fun i hi => ?_⟩
        have hi15 : i < 15 := by simpa [DiskCovering.N25.Lower.NativeKernel.ldlStep] using hi
        have hiPrev : i < prev.1.size := hprev.1.1.symm ▸ hi15
        have hrowSize : (prev.1[i]!).size = 15 := by
          rw [arr_getBang _ _ hiPrev]
          exact hprev.1.2 i hiPrev
        simp only [DiskCovering.N25.Lower.NativeKernel.ldlStep, Array.getElem_ofFn]
        split
        · simp [hrowSize]
        · split <;> simp [hrowSize]
      have hPsize : (DiskCovering.N25.Lower.NativeKernel.ldlStep A prev.1 prev.2 k).2.size = 15 := by
        simp [DiskCovering.N25.Lower.NativeKernel.ldlStep, hprev.2.1]
      simp only [DiskCovering.N25.Lower.NativeKernel.ldlRun, hk15, ↓reduceIte, Exact.Matrix.RationalLDL.run, ↓reduceDIte]
      refine ⟨hLshape, hPsize, ?_, ?_⟩
      · intro i j
        have hiPrev : i.val < prev.1.size := hprev.1.1.symm ▸ i.isLt
        have hrowSize : (prev.1[i.val]!).size = 15 := by
          rw [arr_getBang _ _ hiPrev]; exact hprev.1.2 i.val hiPrev
        have hkRow : k < (prev.1[i.val]!).size := hrowSize.symm ▸ hk15
        have hjRow : j.val < (prev.1[i.val]!).size := hrowSize.symm ▸ j.isLt
        have hrow_set : ∀ v : ℚ, ((prev.1[i.val]!).set! k v)[j.val]! =
            if k = j.val then v else (Exact.Matrix.RationalLDL.run A_fn k).lower i j := by
          intro v
          have hjS : j.val < ((prev.1[i.val]!).set! k v).size := by
            simpa [Array.set!_eq_setIfInBounds] using hjRow
          rw [arr_getBang _ _ hjS]
          simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hkRow, ↓reduceDIte]
          by_cases hkj : k = j.val
          · subst hkj; simp [Array.getElem_set_self]
          · rw [Array.getElem_set_ne hkRow hjRow hkj, ← arr_getBang _ _ hjRow]
            simp [hkj, hprev.2.2.1 i j]
        unfold DiskCovering.N25.Lower.NativeKernel.ldlStep
        dsimp only
        rw [ofFn_getBang _ i]
        change (if (i.val == k) = true then (prev.1[i.val]!).set! k 1
            else if k < i.val then
              (prev.1[i.val]!).set! k (((A[i.val]!)[k]! - DiskCovering.N25.Lower.NativeKernel.sumRange k (fun m =>
                let lij := (prev.1[i.val]!)[m]!
                if lij == 0 then 0
                else
                  let lkj := (prev.1[k]!)[m]!
                  if lkj == 0 then 0 else lij * lkj * prev.2[m]!)) /
                ((A[k]!)[k]! - DiskCovering.N25.Lower.NativeKernel.sumRange k (fun j =>
                  let lkj := (prev.1[k]!)[j]!
                  if lkj == 0 then 0 else lkj * lkj * prev.2[j]!)))
            else (prev.1[i.val]!).set! k 0)[j.val]! =
          (Exact.Matrix.RationalLDL.step A_fn (Exact.Matrix.RationalLDL.run A_fn k) kf).lower i j
        unfold Exact.Matrix.RationalLDL.step
        dsimp only
        by_cases hjk : j = kf
        · subst hjk
          have hkeq : k = kf.val := rfl
          by_cases hik : i = kf
          · subst hik
            simp only [kf, beq_self_eq_true, ↓reduceIte]
            rw [hrow_set 1]
            simp [hkeq]
          · have hikv : (i.val == k) = false := beq_false_of_ne (fun he => hik (Fin.ext he))
            simp only [hik, hikv, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : kf < i
            · have hltv : k < i.val := hlt
              simp only [hlt, hltv, ↓reduceIte]
              rw [hrow_set _]
              simp only [hkeq, ↓reduceIte]
              have hsum_i : DiskCovering.N25.Lower.NativeKernel.sumRange k (fun m =>
                    let lij := (prev.1[i.val]!)[m]!
                    if lij == 0 then 0
                    else
                      let lkj := (prev.1[k]!)[m]!
                      if lkj == 0 then 0 else lij * lkj * prev.2[m]!) =
                  ∑ m : Fin 15, if m.val < k then
                    (Exact.Matrix.RationalLDL.run A_fn k).lower i m *
                      (Exact.Matrix.RationalLDL.run A_fn k).lower kf m *
                      (Exact.Matrix.RationalLDL.run A_fn k).pivots m else 0 := by
                rw [← sumRange_lt_fin15 k (by omega)]
                rw [DiskCovering.N25.Lower.NativeKernel.sumRange, DiskCovering.N25.Lower.NativeKernel.sumRange, sumRangeAux_eq_finset, sumRangeAux_eq_finset]
                apply Finset.sum_congr rfl
                intro m hm
                have hm15 : m < 15 := lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)
                simp only [hm15, ↓reduceDIte]
                have hLi : (prev.1[i.val]!)[m]! = (Exact.Matrix.RationalLDL.run A_fn k).lower i ⟨m, hm15⟩ :=
                  hprev.2.2.1 i ⟨m, hm15⟩
                have hLk : (prev.1[k]!)[m]! = (Exact.Matrix.RationalLDL.run A_fn k).lower kf ⟨m, hm15⟩ :=
                  hprev.2.2.1 kf ⟨m, hm15⟩
                have hPm : prev.2[m]! = (Exact.Matrix.RationalLDL.run A_fn k).pivots ⟨m, hm15⟩ :=
                  hprev.2.2.2 ⟨m, hm15⟩
                by_cases h1 : (prev.1[i.val]!)[m]! = 0
                · rw [h1] at hLi; simp [h1, ← hLi]
                · have h1b : ((prev.1[i.val]!)[m]! == 0) = false := beq_false_of_ne h1
                  by_cases h2 : (prev.1[k]!)[m]! = 0
                  · rw [h2] at hLk; rw [h1b]; simp [h2, ← hLk]
                  · have h2b : ((prev.1[k]!)[m]! == 0) = false := beq_false_of_ne h2
                    rw [h1b, h2b]; simp [hLi, hLk, hPm]
              have hAik : (A[i.val]!)[k]! = A_fn i kf := hA i kf
              have hAkk : (A[k]!)[k]! = A_fn kf kf := hA kf kf
              rw [hsum_i, hpk_sum, hAik, hAkk]
            · have hltv : ¬ k < i.val := hlt
              simp only [hlt, hltv, ↓reduceIte]
              rw [hrow_set 0]
              simp only [hkeq, ↓reduceIte]
        · have hjne : k ≠ j.val := fun he => hjk (Fin.ext he.symm)
          simp only [hjk, ↓reduceIte]
          split
          · rw [hrow_set 1]; simp [hjne]
          · split
            · rw [hrow_set _]; simp [hjne]
            · rw [hrow_set 0]; simp [hjne]
      · intro i
        have hiP : i.val < (DiskCovering.N25.Lower.NativeKernel.ldlStep A prev.1 prev.2 k).2.size := hPsize.symm ▸ i.isLt
        have hkP : k < prev.2.size := hprev.2.1.symm ▸ hk15
        have hiPrev : i.val < prev.2.size := hprev.2.1.symm ▸ i.isLt
        rw [arr_getBang _ _ hiP]
        simp only [DiskCovering.N25.Lower.NativeKernel.ldlStep, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hkP, ↓reduceDIte]
        by_cases hik : i = kf
        · subst hik
          simpa [kf, Array.getElem_set_self] using hpk
        · have hne : k ≠ i.val := fun he => hik (Fin.ext he.symm)
          have hik' : i ≠ ⟨k, hk15⟩ := hik
          rw [Array.getElem_set_ne hkP hiPrev hne]
          rw [← arr_getBang prev.2 i.val hiPrev, hprev.2.2.2 i]
          simp [Exact.Matrix.RationalLDL.step, hik']

private theorem gramDomCheck_sound (A L : Array (Array ℚ)) (pivots : Array ℚ)
    (A_fn : Matrix (Fin 15) (Fin 15) ℚ)
    (hA : ∀ i j : Fin 15, (A[i.val]!)[j.val]! = A_fn i j)
    (hL : ∀ i j : Fin 15, (L[i.val]!)[j.val]! = (Exact.Matrix.RationalLDL.final A_fn).lower i j)
    (hP : ∀ k : Fin 15, pivots[k.val]! = (Exact.Matrix.RationalLDL.final A_fn).pivots k)
    (hc : DiskCovering.N25.Lower.NativeKernel.gramDomCheck A L pivots = true) :
    DiskCovering.Energy.Graph.GramDomination.check A_fn (DoubleFan.PhaseGram.gram A_fn) = true := by
  unfold DiskCovering.N25.Lower.NativeKernel.gramDomCheck at hc
  simp only [Bool.and_eq_true] at hc
  have hpAll := allRange_eq_true 15 _ hc.1
  have hmAll := all2D_eq_true 15 15 _ hc.2
  unfold DiskCovering.Energy.Graph.GramDomination.check DoubleFan.PhaseGram.gram
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · intro i j
    have hij := beq_iff_eq.mp (hmAll i.val i.isLt j.val j.isLt)
    rw [hA i j, sumRange_eq_fin] at hij
    rw [hij]
    apply Finset.sum_congr rfl
    intro k _
    have h1 := hL i k
    have h2 := hL j k
    have h3 := hP k
    by_cases hz1 : (L[i.val]!)[k.val]! = 0
    · rw [hz1] at h1; simp [hz1, ← h1]
    · have hz1b : ((L[i.val]!)[k.val]! == 0) = false := beq_false_of_ne hz1
      by_cases hz2 : (L[j.val]!)[k.val]! = 0
      · rw [hz2] at h2; rw [hz1b]; simp [hz2, ← h2]
      · have hz2b : ((L[j.val]!)[k.val]! == 0) = false := beq_false_of_ne hz2
        rw [hz1b, hz2b]; simp [h1, h2, h3]
  · intro k
    have hk := (ratLe_iff _ _).mp (hpAll k.val k.isLt)
    rwa [hP k] at hk

private theorem rowsMatch_push {n : Nat} {R : Array (Array ℚ)} {R_fn : DoubleFan.PhaseGram.Rows}
    (hR : RowsMatch n R R_fn) (v : Array ℚ) (hv : v.size = 15) (v_fn : DoubleFan.PhaseGram.Row)
    (heq : ∀ i : Fin 15, v[i.val]! = v_fn i) :
    RowsMatch (n + 1) (R.push v) (DoubleFan.PhaseGram.extend n R_fn v_fn) := by
  have hpushSz : (R.push v).size = R.size + 1 := Array.size_push v
  refine ⟨by rw [hpushSz, hR.1], ?_, ?_⟩
  · intro j
    unfold DiskCovering.N25.Lower.NativeKernel.getRow
    by_cases hj : j < R.size + 1
    · have hj' : j < (R.push v).size := hpushSz.symm ▸ hj
      simp only [hj', ↓reduceDIte]
      by_cases hlt : j < R.size
      · rw [Array.getElem_push_lt hlt]
        have := hR.2.1 j
        simpa [DiskCovering.N25.Lower.NativeKernel.getRow, hlt] using this
      · have hjeq : j = R.size := by omega
        subst hjeq
        rw [Array.getElem_push_eq]
        exact hv
    · have hj' : ¬ j < (R.push v).size := hpushSz.symm ▸ hj
      simp only [hj', ↓reduceDIte, DiskCovering.N25.Lower.NativeKernel.zeroRow15, Array.size_replicate]
  · intro j i
    unfold DiskCovering.N25.Lower.NativeKernel.getRow DoubleFan.PhaseGram.extend
    by_cases hjeq : j = n
    · subst hjeq
      have hj' : R.size < (R.push v).size := by rw [hpushSz]; omega
      simp only [← hR.1, hj', ↓reduceDIte, ↓reduceIte, Array.getElem_push_eq]
      exact heq i
    · by_cases hlt : j < n
      · have hltR : j < R.size := hR.1.symm ▸ hlt
        have hj' : j < (R.push v).size := by rw [hpushSz]; omega
        simp only [hj', ↓reduceDIte, Array.getElem_push_lt hltR, hjeq, ↓reduceIte]
        have := hR.2.2 j i
        simpa [DiskCovering.N25.Lower.NativeKernel.getRow, hltR] using this
      · have hj' : ¬ j < (R.push v).size := by rw [hpushSz, hR.1]; omega
        have hltR : ¬ j < R.size := by rw [hR.1]; exact hlt
        simp only [hj', ↓reduceDIte, hjeq, ↓reduceIte]
        have := hR.2.2 j i
        simpa [DiskCovering.N25.Lower.NativeKernel.getRow, hltR] using this

private theorem checkTree_sound (Q : Array (Array ℚ)) (Q_fn : DoubleFan.PhaseGram.MatrixQ)
    (hQ : ∀ i j : Fin 15, (Q[i.val]!)[j.val]! = Q_fn i j)
    (tree : DiskCovering.N25.Lower.NativeKernel.RawTree) :
    ∀ (n : Nat) (R : Array (Array ℚ)) (R_fn : DoubleFan.PhaseGram.Rows),
      RowsMatch n R R_fn →
      DiskCovering.N25.Lower.NativeKernel.checkTree Q R tree = true →
      DoubleFan.PhaseGram.Tree.check Q_fn R_fn n (rawTreeToTree tree) = true := by
  induction tree with
  | leaf ts =>
      intro n R R_fn hR hc
      simp only [DiskCovering.N25.Lower.NativeKernel.checkTree] at hc
      simp only [rawTreeToTree, DoubleFan.PhaseGram.Tree.check, Exact.Certificate.FiniteTable.materialize_get]
      set A_fn : Matrix (Fin 15) (Fin 15) ℚ := fun i j => Q_fn i j - DoubleFan.PhaseGram.paid R_fn (ts.map rawTermToTerm) i j
      have hA : ∀ i j : Fin 15,
          ((DiskCovering.N25.Lower.NativeKernel.subMat15 Q (DiskCovering.N25.Lower.NativeKernel.paidMatrix R ts))[i.val]!)[j.val]! = A_fn i j := by
        intro i j
        rw [subMat15_get, hQ i j, paidMatrix_get hR ts i j]
      have hldl := ldlRun_spec _ A_fn hA 15 (le_refl 15)
      exact gramDomCheck_sound _ _ _ A_fn hA hldl.2.2.1 hldl.2.2.2 hc
  | split side left right ihL ihR =>
      intro n R R_fn hR hc
      simp only [DiskCovering.N25.Lower.NativeKernel.checkTree, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨hsz, hcL⟩, hcR⟩
      simp only [rawTreeToTree, DoubleFan.PhaseGram.Tree.check, Bool.and_eq_true]
      refine ⟨ihL (n + 1) _ _ (rowsMatch_push hR side hsz (vector side) (fun _ => rfl)) hcL, ?_⟩
      apply ihR (n + 1) _ _ _ hcR
      exact rowsMatch_push hR (DiskCovering.N25.Lower.NativeKernel.timesRow (-1) side)
        (by simp [DiskCovering.N25.Lower.NativeKernel.timesRow]) (DoubleFan.PhaseGram.times (-1) (vector side))
        (fun i => by simp [timesRow_get, DoubleFan.PhaseGram.times, vector])

private theorem checkRawEntry_sound (r : DiskCovering.N25.Lower.NativeKernel.RawEntry)
    (h : DiskCovering.N25.Lower.NativeKernel.checkRawEntry r = true) :
    entryCheck (rawToEntry r) = true := by
  unfold DiskCovering.N25.Lower.NativeKernel.checkRawEntry at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hharm, hphase⟩, htree⟩
  unfold entryCheck Entry.stress rawToEntry Stress.check phaseCheck
  simp only [Bool.and_eq_true]
  set rc := DiskCovering.N25.Lower.NativeKernel.proposeHarmonic r.stars r.edges r.total r.rods r.price
  have hw_eq : ∀ k : Fin r.edges,
      (DiskCovering.N25.Lower.NativeKernel.entryWeights r.edges r.total r.price)[k.val]! =
        Rat.divInt (Int.ofNat r.price[k.val]!) r.total := by
    intro k
    have hk : k.val < (DiskCovering.N25.Lower.NativeKernel.entryWeights r.edges r.total r.price).size := by
      simp [DiskCovering.N25.Lower.NativeKernel.entryWeights]
    rw [arr_getBang _ _ hk]
    simp [DiskCovering.N25.Lower.NativeKernel.entryWeights]
  have h1 := checkHarmonic_sound r.stars r.edges r.rods
    (DiskCovering.N25.Lower.NativeKernel.entryWeights r.edges r.total r.price) rc.1 rc.2 hharm
  have hwfun : (fun k : Fin r.edges => (DiskCovering.N25.Lower.NativeKernel.entryWeights r.edges r.total r.price)[k.val]!) =
      (fun k : Fin r.edges => Rat.divInt (Int.ofNat r.price[k.val]!) r.total) := funext hw_eq
  rw [hwfun] at h1
  refine ⟨h1, checkPhases_sound r.phase rc.2 hphase, ?_⟩
  simp only [Exact.Certificate.FiniteTable.materialize_get]
  exact checkTree_sound (DiskCovering.N25.Lower.NativeKernel.buildPhaseMatrix r.phase)
    (DoubleFan.PhaseGram.matrix DiskCovering.N25.Lower.B15.DoubleFan.pair (fun j => rawPhaseToPhase r.phase[j.val]!))
    (buildPhaseMatrix_get r.phase) r.tree 31 DiskCovering.N25.Lower.NativeKernel.initialRows DoubleFan.PhaseGram.initial
    initialRows_match htree

/-- Decode a compact block of exterior harmonic entries. -/
@[no_expose] def decodeEntries (p : Exact.Certificate.CompactStream.Payload) : Option (List Entry) :=
  (DiskCovering.N25.Lower.NativeKernel.decodeRawEntries p.size p.encoded).map (fun rs => rs.toList.map rawToEntry)

/-- Check that a compact payload decodes to `count` entries passing `entryCheck`. -/
@[no_expose] def checkPayload (count : Nat) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  DiskCovering.N25.Lower.NativeKernel.checkPayloadNative count p.size p.encoded

theorem decodeEntries_sound (count : Nat) (p : Exact.Certificate.CompactStream.Payload)
    (h : checkPayload count p = true) :
    let rs := (decodeEntries p).getD []
    rs.length = count ∧ rs.all entryCheck = true := by
  unfold checkPayload DiskCovering.N25.Lower.NativeKernel.checkPayloadNative at h
  unfold decodeEntries
  cases hd : DiskCovering.N25.Lower.NativeKernel.decodeRawEntries p.size p.encoded with
  | none => simp [hd] at h
  | some raws =>
      simp only [hd, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨by simpa using h.1, ?_⟩
      rw [List.all_map, List.all_eq_true]
      intro r hr
      have hall : ∀ i (hi : i < raws.size), DiskCovering.N25.Lower.NativeKernel.checkRawEntry raws[i] = true :=
        (Array.all_eq_true).mp h.2
      rcases Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr) with ⟨i, hi, rfl⟩
      exact checkRawEntry_sound raws[i] (hall i hi)

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
