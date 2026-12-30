module

public import DiskCovering.N30.Lower.NativeKernel

/-!
# N30 `n30SBetaCache48` Field Equation Lemmas

Isolates the unfolding of `NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48`
into a compact module importing only `NativeKernel`, consumed by
`Oracles.FastBoundarySoundness`.
-/

@[expose] public section

namespace DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas

open DiskCovering.N30.Lower

theorem nk48_buildN30SBeta48Aux_spec (qIv q2p1 twoQ alphaIv : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (step : Int64) :
    ∀ (rem k : Nat) (acc : Array NativeKernel.VoronoiK2.Iv48Core.SBetaPt48),
      acc.size = k →
      (∀ j (hj : j < acc.size),
        some acc[j] = NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat j) * step) ∨
        NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat j) * step) = none) →
      ∀ j (hj : j < (NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step rem k acc).size),
        some (NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step rem k acc)[j] =
          NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat j) * step) ∨
        NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat j) * step) = none
  | 0, _, _, _, hacc, j, hj => hacc j hj
  | rem + 1, k, acc, hsz, hacc, j, hj => by
    unfold NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux at hj ⊢
    refine nk48_buildN30SBeta48Aux_spec qIv q2p1 twoQ alphaIv step rem (k + 1) _ (by rw [Array.size_push, hsz]) (fun i hi => ?_) j hj
    by_cases hlt : i < acc.size
    · rw [Array.getElem_push_lt hlt]; exact hacc i hlt
    · have heq : i = acc.size := by rw [Array.size_push] at hi; omega
      subst heq; rw [Array.getElem_push_eq, hsz]
      cases NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat k) * step) with
      | none => exact Or.inr rfl
      | some v => exact Or.inl rfl

theorem nk48_buildN30SBeta48Aux_size (q1 q2 t1 a1 : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (st : Int64) : ∀ (rem k : Nat) (acc : Array NativeKernel.VoronoiK2.Iv48Core.SBetaPt48),
      (NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux q1 q2 t1 a1 st rem k acc).size = acc.size + rem
  | 0, _, _ => by simp [NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux]
  | r + 1, k, acc => by
    simp [NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux, nk48_buildN30SBeta48Aux_size q1 q2 t1 a1 st r (k + 1)]; omega

theorem nk48_n30SBetaCache48_of_mk (qIv q2p1 twoQ alphaIv dMaxIv : NativeKernel.VoronoiK2.Iv48Core.Iv48)
    (dGrid step : Int64) (N : Nat) :
    let pts := NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step N 0 (Array.emptyWithCapacity N)
    let dMaxPt := match NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi with
      | some v => v | none => default
    let c : NativeKernel.VoronoiK2.Iv48Core.N30SBetaCache48 := ⟨step, dGrid, dMaxIv.hi, dMaxPt, pts⟩
    c.step = step ∧ c.dGrid = dGrid ∧ c.dMaxHi = dMaxIv.hi ∧ c.pts.size = N ∧
    (some c.dMaxPt = NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi ∨
     NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi = none) ∧
    ∀ k (hk : k < c.pts.size),
      some c.pts[k] = NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat k) * step) ∨
      NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat k) * step) = none := by
  intro pts dMaxPt c
  refine ⟨rfl, rfl, rfl, by change pts.size = N; rw [nk48_buildN30SBeta48Aux_size]; simp, ?_, ?_⟩
  · change some dMaxPt = _ ∨ _
    dsimp only [dMaxPt]
    cases NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi with
    | none => exact Or.inr rfl
    | some v => exact Or.inl rfl
  · intro k hk
    exact nk48_buildN30SBeta48Aux_spec qIv q2p1 twoQ alphaIv step N 0 _ (by simp) (fun _ h => by simp at h) k hk

theorem nk48_n30SBetaCache48_fields {sc : NativeKernel.VoronoiK2.ScaleConsts}
    (hsc : NativeKernel.VoronoiK2.n30ScaleConsts = some sc) :
    let qIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv
    let q2p1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1
    let twoQ := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ
    let alphaIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv
    let dMaxIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.dMaxIv
    let r := (dMaxIv.hi.toUInt64 % (2048 : UInt64)).toInt64
    let dGrid := if r == (0 : Int64) then dMaxIv.hi else dMaxIv.hi + ((2048 : Int64) - r)
    let step := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 dGrid 2048
    NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.step = step ∧
    NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.dGrid = dGrid ∧
    NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.dMaxHi = dMaxIv.hi ∧
    NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.pts.size = 2049 ∧
    (some NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.dMaxPt =
      NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi ∨
     NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi = none) ∧
    ∀ k (hk : k < NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.pts.size),
      some NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.pts[k] =
        NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat k) * step) ∨
      NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv (Int64.ofInt (Int.ofNat k) * step) = none := by
  intro qIv q2p1 twoQ alphaIv dMaxIv r dGrid step
  have hdef : NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48 =
      let qIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.qIv
      let q2p1 := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.q2p1
      let twoQ := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.twoQ
      let alphaIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.alphaIv
      let dMaxIv := NativeKernel.VoronoiK2.Iv48Core.Iv48.ofFixedIv sc.dMaxIv
      let r := (dMaxIv.hi.toUInt64 % (2048 : UInt64)).toInt64
      let dGrid := if r == (0 : Int64) then dMaxIv.hi else dMaxIv.hi + ((2048 : Int64) - r)
      let step := NativeKernel.VoronoiK2.Iv48Core.fdivPos64 dGrid 2048
      let pts := NativeKernel.VoronoiK2.Iv48Core.buildN30SBeta48Aux qIv q2p1 twoQ alphaIv step 2049 0 (Array.emptyWithCapacity 2049)
      let dMaxPt := match NativeKernel.VoronoiK2.Iv48Core.evalSBetaPt48Raw qIv q2p1 twoQ alphaIv dMaxIv.hi with
        | some v => v
        | none => default
      ⟨step, dGrid, dMaxIv.hi, dMaxPt, pts⟩ := by
    rw [NativeKernel.VoronoiK2.Iv48Core.n30SBetaCache48.eq_def, hsc]; rfl
  rw [hdef]
  exact nk48_n30SBetaCache48_of_mk qIv q2p1 twoQ alphaIv dMaxIv dGrid step 2049

end DiskCovering.N30.Lower.Residual.Oracles.BetaCache48Lemmas
