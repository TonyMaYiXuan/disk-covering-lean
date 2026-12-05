module

public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepOuter

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleEleven

def atFormat (i : Fin 12088) : Bool :=
  let w := (B15ElevenSupportData.table.word 3) i
  B15OneDeepOuter.elevenFormat w

open B15HighAnnulus B15OneDeepOuter Exact FiniteDirectedCycles

private theorem supportFace_incidence (a b : Fin 15) (j p q : Fin 11) :
    (a.val ∈ ({15 + p.val, 15 + q.val, b.val} : Finset Nat) ∧
      15 + j.val ∈ ({15 + p.val, 15 + q.val, b.val} : Finset Nat)) ↔
    b = a ∧ (p = j ∨ q = j) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_left_cancel_iff]
  simp only [← Fin.val_inj]
  omega

private theorem mixedFace_incidence (a b c : Fin 15) (j p : Fin 11) :
    (a.val ∈ ({b.val, c.val, 15 + p.val} : Finset Nat) ∧
      15 + j.val ∈ ({b.val, c.val, 15 + p.val} : Finset Nat)) ↔
    (b = a ∨ c = a) ∧ p = j := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_left_cancel_iff]
  simp only [← Fin.val_inj]
  omega

/-- The two kinds of collar face give exactly the two clauses of `collarRelated`. -/
private theorem near_collar (S : Finset (Fin 15)) (w : Word 11)
    (h : GoodSupport S w) (a : Fin 15) (j : Fin 11) :
    a ∈ near (collarFaces (by decide) S w) j ↔
      ∃ i : Fin S.card, subsetOrder S i = a ∧
        collarRelated (rankSupport S w h) (color (by decide) S w) i j := by
  have rank_label (q : Fin 11) : subsetOrder S (rankSupport S w h q) = support w q :=
    subsetOrder_rank S (support w q) (h q)
  unfold near
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, collarFaces, Finset.mem_union, collarRelated,
    supportFaces, mixedFaces, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, ha, hj⟩
    rcases hf with hs | hm
    · obtain ⟨q, rfl⟩ := hs
      obtain ⟨label, shell⟩ := (supportFace_incidence a (support w q) j q
        (finRotate 11 q)).mp ⟨ha, hj⟩
      exact ⟨rankSupport S w h q, (rank_label q).trans label, Or.inr ⟨q, shell, rfl⟩⟩
    · obtain ⟨p, rfl⟩ := hm
      obtain ⟨owner, shell⟩ := (mixedFace_incidence a (subsetOrder S p)
        (subsetOrder S (finRotate S.card p)) j (color (by decide) S w p)).mp ⟨ha, hj⟩
      rcases owner with owner | owner
      · exact ⟨p, owner, Or.inl ⟨p, Or.inl rfl, shell⟩⟩
      · exact ⟨finRotate S.card p, owner, Or.inl ⟨p, Or.inr rfl, shell⟩⟩
  · rintro ⟨i, hi, hm | hs⟩
    · obtain ⟨p, owner, shell⟩ := hm
      have labels := owner.imp (fun e => (congrArg (subsetOrder S) e).trans hi)
        (fun e => (congrArg (subsetOrder S) e).trans hi)
      obtain ⟨ha, hj⟩ := (mixedFace_incidence a (subsetOrder S p)
        (subsetOrder S (finRotate S.card p)) j (color (by decide) S w p)).mpr ⟨labels, shell⟩
      exact ⟨_, Or.inr ⟨p, rfl⟩, ha, hj⟩
    · obtain ⟨q, shell, owner⟩ := hs
      have label := (rank_label q).symm.trans ((congrArg (subsetOrder S) owner).trans hi)
      obtain ⟨ha, hj⟩ := (supportFace_incidence a (support w q) j q
        (finRotate 11 q)).mpr ⟨label, shell⟩
      exact ⟨_, Or.inl ⟨q, rfl⟩, ha, hj⟩

/-- Compute the boundary check using one table of ranks and one table of colors. -/
private def geometryCheckFast (S : Finset (Fin 15)) (w : Word 11) : Bool :=
  if h : GoodSupport S w then
    let ranks := Vector.ofFn (rankSupport S w h)
    let colors := Vector.ofFn (color (by decide) S w)
    collarBoundaryCheck ranks.get colors.get
  else false

private theorem geometryCheckFast_eq (S : Finset (Fin 15)) (w : Word 11) :
    geometryCheckFast S w = geometryCheck (by decide) S w := by
  by_cases h : GoodSupport S w
  · simp only [geometryCheckFast, geometryCheck, dite_eq_left h, FiniteTable.vector_get_ofFn,
      decide_eq_true (near_collar S w h), Bool.and_true]
  · simp only [geometryCheckFast, geometryCheck, dite_eq_right h]

private def elevenFormatFast (w : Word 11) : Bool :=
  decide (6 ≤ (Finset.univ.image (support w)).card ∧
    ∀ e : EarChoice, GoodSupport (present e) w → geometryCheckFast (present e) w = true) &&
  decide (∀ e : EarChoice, GoodSupport (present e) w →
    outerFaces w (elevenState e) = annulus (by decide) w e)

private theorem elevenFormatFast_eq (w : Word 11) :
    elevenFormatFast w = elevenFormat w := by
  simp only [elevenFormatFast, geometryCheckFast_eq, elevenFormat, B15HighAnnulus.format]

/-- The format gate only needs the original targets. Share the decoded digits
within each word check and leave the route and search-key catalogue untouched. -/
@[no_expose] def atFormatFast (i : Fin 12088) : Bool :=
  let code := B15ElevenSupportData.targets[i.val]!
  let digits := Vector.ofFn (OrderedSupportCatalogue.decode (k := 11) 3 code)
  elevenFormatFast digits.get

@[csimp] theorem atFormat_eq_fast : atFormat = atFormatFast := by
  funext i
  simp only [atFormat, atFormatFast, OrderedSupportCatalogue.Table.word,
    B15ElevenSupportData.targets_binding, FiniteTable.vector_get_ofFn, elevenFormatFast_eq]

end DiskCovering.N27.Classification.B15SingleEleven
