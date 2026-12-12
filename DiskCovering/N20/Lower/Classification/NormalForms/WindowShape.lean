module

public import DiskCovering.N20.Lower.Classification.NormalForms.Windows

@[expose] public section

/-! Successful window propagation retains a square B by B matrix.  This
separate shape theorem supplies the exact shape gate used by originAccept. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.Windows

open Residual.Forest DiskCovering.N20.Lower.Classification.NormalForms.OriginLens

theorem base_shape (B : ℕ) {M : RawMatrix} (h : base B = some M) : MatrixShape B M := by
  unfold base at h
  split_ifs at h
  cases h
  constructor
  · simp
  · intro i
    simp [Array.getD,i.isLt]

theorem add_shape (B : ℕ) (M : RawMatrix) (p : ℤ) (span : ℕ) (c : ℤ)
    (hshape : MatrixShape B M) {out : RawMatrix}
    (h : add B M p span c = some out) : MatrixShape B out := by
  unfold add at h
  split_ifs at h
  unfold closedEdge at h
  rw [hshape.1] at h
  exact DiskCovering.N20.Lower.Classification.NormalForms.OriginLens.closedEdge_shape B M _ _ _ hshape h

theorem capStep_shape (B : ℕ) (s : State) (c : Cap)
    (hshape : MatrixShape B s.matrix) {out : State}
    (h : capStep B s c = some out) : MatrixShape B out.matrix := by
  unfold capStep at h
  dsimp only at h
  cases hfirst : (if 0 < c.removed then
      add B s.matrix s.position (c.removed+1) C4 else some s.matrix) with
  | none => rw [hfirst] at h; contradiction
  | some M₁ =>
    rw [hfirst] at h
    change (if 0 < s.previous then
        add B M₁ ((s.position : ℤ)-(s.previous : ℤ))
          (s.previous+(c.removed+1)) C6 else some M₁).bind
        (fun M => some ⟨M,s.position+(c.removed+1),c.removed+1,
          if s.first = 0 then c.removed+1 else s.first⟩) = some out at h
    have hs₁ : MatrixShape B M₁ := by
      by_cases he : 0 < c.removed
      · exact add_shape B s.matrix s.position (c.removed+1) C4 hshape
          (by simpa [he] using hfirst)
      · have hm : s.matrix = M₁ := by simpa [he] using hfirst
        simpa [←hm] using hshape
    cases hsecond : (if 0 < s.previous then
        add B M₁ ((s.position : ℤ)-(s.previous : ℤ))
          (s.previous+(c.removed+1)) C6 else some M₁) with
    | none => rw [hsecond] at h; contradiction
    | some M₂ =>
      rw [hsecond] at h
      have hs₂ : MatrixShape B M₂ := by
        by_cases he : 0 < s.previous
        · exact add_shape B M₁ ((s.position : ℤ)-(s.previous : ℤ))
            (s.previous+(c.removed+1)) C6 hs₁ (by simpa [he] using hsecond)
        · have hm : M₁ = M₂ := by simpa [he] using hsecond
          simpa [←hm] using hs₁
      have he : out = ⟨M₂,s.position+(c.removed+1),c.removed+1,
          if s.first = 0 then c.removed+1 else s.first⟩ := by
        exact Option.some.inj h.symm
      simpa [he] using hs₂

theorem processCaps_shape (B : ℕ) (s : State) (fan : Fan)
    (hshape : MatrixShape B s.matrix) {out : State}
    (h : processCaps B s fan = some out) : MatrixShape B out.matrix := by
  induction fan generalizing s with
  | nil =>
    have he : s = out := by simpa [processCaps] using h
    simpa [←he] using hshape
  | cons cap rest ih =>
    cases hstep : capStep B s cap with
    | none => simp [processCaps,hstep] at h
    | some next =>
      exact ih next (capStep_shape B s cap hshape hstep)
        (by simpa [processCaps,hstep] using h)

theorem child_shape (B : ℕ) (s : State) (fan : Fan)
    (hshape : MatrixShape B s.matrix) {out : State}
    (h : child B s fan = some out) : MatrixShape B out.matrix := by
  cases hstep : add B s.matrix s.position (weight fan) C6 with
  | none => simp [child,hstep] at h
  | some M =>
    exact processCaps_shape B ⟨M,s.position,s.previous,s.first⟩ fan
      (add_shape B s.matrix s.position (weight fan) C6 hshape hstep)
      (by simpa [child,hstep] using h)

theorem close_shape (B : ℕ) (s : State) (hshape : MatrixShape B s.matrix)
    {M : RawMatrix} (h : close B s = some M) : MatrixShape B M := by
  unfold close at h
  split_ifs at h
  exact add_shape B s.matrix ((B : ℤ)-(s.previous : ℤ))
    (s.previous+s.first) C6 hshape h

theorem finishRows_shape (B : ℕ) (s : State) (fans : FanRow)
    (hshape : MatrixShape B s.matrix) {M : RawMatrix}
    (h : finishRows B s fans = some M) : MatrixShape B M := by
  induction fans generalizing s with
  | nil => exact close_shape B s hshape h
  | cons fan rest ih =>
    cases hstep : child B s fan with
    | none => simp [finishRows,hstep] at h
    | some next =>
      exact ih next (child_shape B s fan hshape hstep)
        (by simpa [finishRows,hstep] using h)

theorem run_shape (B : ℕ) (fans : FanRow) {M : RawMatrix}
    (h : run B fans = some M) : MatrixShape B M := by
  cases hbase : base B with
  | none => simp [run,hbase] at h
  | some initial =>
    exact finishRows_shape B ⟨initial,0,0,0⟩ fans (base_shape B hbase)
      (by simpa [run,hbase] using h)

end DiskCovering.N20.Lower.Classification.NormalForms.Windows
