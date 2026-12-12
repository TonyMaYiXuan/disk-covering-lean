module

public import DiskCovering.N29.Lower.B15.K11.DispatchPort

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open scoped Classical BigOperators
def markedTriCode (t : Tri) : Nat := t.1.val + 14 * (t.2.1.val + 14 * t.2.2.val)

def markedRawBare (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) : Bool :=
  (List.finRange 15).all fun k =>
    let t := rawTriangle i k
    decide (11 ≤ t.1.val ∨ 11 ≤ t.2.1.val ∨ 11 ≤ t.2.2.val)

structure MarkedCand where
  n : Responses.Wallet.Index
  v : Fin 3
  isKind5 : Bool
  sel : List Tri
  selCodes : List Nat
  selLen : Nat
  selBound : List (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14)

def markedRingMaps : List (Bool × DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S × Vector (Fin 14) 14) :=
  [false, true].flatMap fun b => (List.finRange 11).map fun s =>
    (b, s, Vector.ofFn (toRing b s))

def markedRimEdges : List (Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14) :=
  Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.rim DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.shellSite true

def markedSurfaceOf (raw : Vector Tri 15) (ori : Nat) (b : Bool) (rmap : Vector (Fin 14) 14) : List Tri :=
  List.ofFn fun k : Fin 15 =>
    let r := raw[k]
    let t : Tri := (rmap[r.1], rmap[r.2.1], rmap[r.2.2])
    let minus := ori.testBit k.val
    cycle (if b != minus then (t.1, t.2.2, t.2.1) else t)

private theorem markedTriCode_inj {t₁ t₂ : Tri} (h : markedTriCode t₁ = markedTriCode t₂) : t₁ = t₂ := by
  unfold markedTriCode at h
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  have ha := a₁.isLt; have ha' := a₂.isLt
  have hb := b₁.isLt; have hb' := b₂.isLt
  have hc := c₁.isLt; have hc' := c₂.isLt
  have h1 : a₁ = a₂ := Fin.ext (by dsimp only at *; omega)
  have h2 : b₁ = b₂ := Fin.ext (by dsimp only at *; omega)
  have h3 : c₁ = c₂ := Fin.ext (by dsimp only at *; omega)
  simp [h1, h2, h3]

private theorem bare_of_markedRawBare {i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id} (h : markedRawBare i = true) : bare i := by
  intro f hf
  rw [← DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.triangles i] at hf
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
  have hk := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_finRange k))
  change 11 ≤ (unpack (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i k)).1.val ∨
      11 ≤ (unpack (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i k)).2.1.val ∨
      11 ≤ (unpack (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.token i k)).2.2.val at hk
  rcases hk with h0 | h1 | h2
  · exact ⟨DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId i k 0, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simpa [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId, unpack] using h0⟩
  · exact ⟨DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId i k 1, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simpa [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId, unpack] using h1⟩
  · exact ⟨DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId i k 2, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      by simpa [DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.cornerId, unpack] using h2⟩

private theorem markedSurfaceOf_eq (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S) :
    markedSurfaceOf (Vector.ofFn (rawTriangle i)) (orientation.getD i.val 0).toNat b
      (Vector.ofFn (toRing b s)) = surface i b s := by
  unfold markedSurfaceOf surface
  congr 1
  funext k
  simp [act]

/-- Degree-three shell tips are eliminated separately by the physical four-clique obstruction. -/
def markedOK (j : Fin 19) : Bool :=
  let w := markedWord j
  let z := DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt w)
  let cut := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.cutoff (4 + z)
  let deadCodes := (List.finRange 11).filterMap fun r =>
    if DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt w (r + 1) == 0 then some (markedTriCode (cycle (ear r))) else none
  let cands : List MarkedCand := (menu w).flatMap fun n =>
    if word n == w && kind n < 6 then
      let isK5 := decide (kind n == 5)
      let nLen := (named n).length
      (List.finRange 3).filterMap fun v =>
        let s := selected n v
        if decide s.Nodup then
          some ⟨n, v, isK5, s, s.map markedTriCode, nLen, s.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary⟩
        else none
    else []
  (List.finRange 1296).all fun i =>
    !decide (cut ≤ DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.ceiling i) ||
      let bareI := markedRawBare i
      let raw := Vector.ofFn (rawTriangle i)
      let ori := (orientation.getD i.val 0).toNat
      markedRingMaps.all fun (b, _, rmap) =>
        let fs := markedSurfaceOf raw ori b rmap
        let fsCodes := fs.map markedTriCode
        deadCodes.any (fun ec => fsCodes.contains ec) ||
          cands.any fun c =>
            (!c.isKind5 || bareI) &&
            c.selCodes.all (fun tc => fsCodes.contains tc) &&
            let rst := fs.filter (fun t => !c.sel.contains t)
            rst.length + c.selLen == 15 &&
              Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.cancel (rst.flatMap Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary ++ c.selBound ++ markedRimEdges) [] == []

theorem from_mark {j : Fin 19} (ok : markedOK j = true) {i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id} (b : Bool) (s : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.S)
    (q : qualifies i (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.zeroes (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.gAt (markedWord j)))) :
    dead (markedWord j) (surface i b s) ∨ ∃ (n : Responses.Wallet.Index) (v : Fin 3), fits (markedWord j) i (surface i b s) n v := by
  dsimp only [markedOK] at ok
  have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
  rw [Bool.or_eq_true_iff] at hi
  have hi' := hi.resolve_left (by simpa [qualifies] using q)
  have hmem : (b, s, Vector.ofFn (toRing b s)) ∈ markedRingMaps := by
    refine List.mem_flatMap.mpr ⟨b, by cases b <;> simp, ?_⟩
    exact List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
  have hcell := List.all_eq_true.mp hi' (b, s, Vector.ofFn (toRing b s)) hmem
  dsimp only at hcell
  rw [markedSurfaceOf_eq] at hcell
  rcases Bool.or_eq_true_iff.mp hcell with hdead | hfit
  · obtain ⟨ec, hec, hfs⟩ := List.any_eq_true.mp hdead
    obtain ⟨r, _, hrc⟩ := List.mem_filterMap.mp hec
    split at hrc
    · rename_i hzero
      simp only [Option.some.injEq] at hrc
      subst hrc
      obtain ⟨t, ht, htc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hfs)
      obtain rfl := markedTriCode_inj htc
      exact Or.inl ⟨r, by simpa using hzero, ht⟩
    · simp at hrc
  · obtain ⟨c, hc_mem, hchk⟩ := List.any_eq_true.mp hfit
    obtain ⟨n, _, hc_n⟩ := List.mem_flatMap.mp hc_mem
    split at hc_n
    · rename_i hnw
      obtain ⟨hw, hklt⟩ := Bool.and_eq_true_iff.mp hnw
      obtain ⟨v, _, hc_v⟩ := List.mem_filterMap.mp hc_n
      split at hc_v
      · rename_i hnodup
        simp only [Option.some.injEq] at hc_v
        subst hc_v
        dsimp only at hchk
        obtain ⟨h12, h34⟩ := Bool.and_eq_true_iff.mp hchk
        obtain ⟨hbare, hsub⟩ := Bool.and_eq_true_iff.mp h12
        obtain ⟨hlen, hcan⟩ := Bool.and_eq_true_iff.mp h34
        refine Or.inr ⟨n, v, of_decide_eq_true hw, of_decide_eq_true hklt, ?_,
          of_decide_eq_true hnodup, ?_, beq_iff_eq.mp hlen, ?_⟩
        · intro hk5
          have hbi : markedRawBare i = true := by simpa [hk5] using hbare
          exact bare_of_markedRawBare hbi
        · intro t ht
          have htc : ((surface i b s).map markedTriCode).contains (markedTriCode t) = true :=
            List.all_eq_true.mp hsub (markedTriCode t) (List.mem_map_of_mem ht)
          obtain ⟨t', ht', heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp htc)
          exact markedTriCode_inj heq ▸ ht'
        · have heq := beq_iff_eq.mp hcan
          simpa [rest, markedRimEdges, List.flatMap_append, List.append_assoc] using heq
      · simp at hc_v
    · simp at hc_n

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
