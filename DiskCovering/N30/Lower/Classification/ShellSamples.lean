module

public import DiskCovering.N30.Lower.Classification.PhysicalRim
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.Classification.PhysicalRim
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.Classification.SampleTable
meta import DiskCovering.N30.Lower.Classification.SampleTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShellSamples
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (sqNorm vsmul)
open DiskCovering.Geometry.Radial (radialProjectionAt)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical

noncomputable def sample (i : Fin 15) : Point := ((sampleQ i).1,(sampleQ i).2)

theorem unit (i : Fin 15) : sqNorm (sample i) = 1 := by
  change ((sampleQ i).1 : ℝ)^2+((sampleQ i).2 : ℝ)^2=1
  exact_mod_cast unit_q i

theorem apart {i j : Fin 15} (h : far i j = true) : 31/50 < sqDist (sample i) (sample j) := by
  have hu : (31/50:ℚ) < ((sampleQ i).1-(sampleQ j).1)^2+
    ((sampleQ i).2-(sampleQ j).2)^2 := of_decide_eq_true h
  have hreal := (Rat.cast_lt (K := ℝ)).2 hu
  push_cast at hreal
  exact hreal

noncomputable def served (c : Point) (r : ℝ) : Finset (Fin 15) :=
  Finset.univ.filter fun i => sqDist (sample i) c ≤ r^2

theorem at_most_two (c : Point) {r : ℝ} (hr : 4*r^2 ≤ 31/50) :
    (served c r).card ≤ 2 := by
  classical
  by_contra! hn
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hn
  have no_pair (a b : Fin 15) (ha : a ∈ served c r) (hb : b ∈ served c r)
      (hfar : far a b = true) : False :=
    (apart hfar).not_ge ((DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).trans hr)
  rcases separated i j k hij hik hjk with hf | hf | hf
  · exact no_pair i j hi hj hf
  · exact no_pair i k hi hk hf
  · exact no_pair j k hj hk hf

theorem eight_le {n : ℕ} [NeZero n] {c : Fin n → Point} {r : ℝ}
    (A : CutData c) (hc : covers n c r) (hr : r < upperRadius) : 8 ≤ A.blockShell.card := by
  let L := (14/25 : ℝ)
  let T := A.blockShell
  let P := fun i => vsmul (1/L) (radialProjectionAt L (c i))
  let u := r/L
  let H := fun i => served (P i) u
  have hL : 0 < L := by norm_num [L]
  have hru : r < (219/1000:ℝ) := hr.trans (by norm_num [upperRadius,upperRadiusQ])
  have hC := projected_circle_cover A hc hL (by norm_num [L])
    (by dsimp [L]; linarith) (fun j hj => by linarith [shell_far hc hj])
  have hg : T.biUnion H = Finset.univ := by
    ext s
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨i,hi,hd⟩ := hC (sample s) (unit s)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
  have hu : 4*u^2 ≤ 31/50 := by
    dsimp [u,L]
    have hsq := pow_le_pow_left₀ hc.1 hru.le 2
    linarith only [hsq]
  have hsum : (T.biUnion H).card ≤ 2*T.card :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum (s:=T)
      (fun i _ => at_most_two (P i) hu)).trans (le_of_eq (by simp [Nat.mul_comm])))
  rw [hg] at hsum
  have h15 : 15 ≤ 2*T.card := by simpa using hsum
  change 8 ≤ T.card
  omega

end DiskCovering.N30.Lower.Classification.ShellSamples
