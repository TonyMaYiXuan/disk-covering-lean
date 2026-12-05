module

public import DiskCovering.Energy.Graph.GramDomination
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

/-! A compact producer for rectangular Gram proposals. No correctness of
the producer is assumed: every resulting factor is rechecked by the
existing GramDomination.check inside the full continuous source checker. -/
namespace DiskCovering.Exact.GramReplay
open scoped BigOperators
open DiskCovering.FiniteTable

def propose {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : GramDomination.Certificate n r :=
  let state := RationalLDL.final (fun i j => A (keep i) (keep j))
  { factor := fun k i => ∑ j, state.lower j k*lift j i
    pivot := state.pivots }

@[noinline] def proposeCached {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : GramDomination.Certificate n r :=
  let AM := materialize A
  let keepV := Vector.ofFn keep
  let liftM := materialize lift
  let state := RationalLDL.finalCached (fun i j => AM.get (keepV.get i) (keepV.get j))
  let factorM := materialize (fun k i => ∑ j, state.lower j k * liftM.get j i)
  { factor := factorM.get
    pivot := state.pivots }

theorem proposeCached_eq {n r : ℕ} (A : Fin n → Fin n → ℚ) (keep : Fin r → Fin n)
    (lift : Fin r → Fin n → ℚ) : proposeCached A keep lift = propose A keep lift := by
  unfold proposeCached propose
  dsimp only
  simp only [materialize_get, vector_get_ofFn]
  have hs : RationalLDL.finalCached (fun i j => A (keep i) (keep j)) =
      RationalLDL.final (fun i j => A (keep i) (keep j)) :=
    RationalLDL.finalCached_eq _
  rw [hs]

@[csimp] theorem propose_eq_cached : @propose = @proposeCached := by
  funext n r A keep lift
  exact (proposeCached_eq A keep lift).symm

end DiskCovering.Exact.GramReplay
