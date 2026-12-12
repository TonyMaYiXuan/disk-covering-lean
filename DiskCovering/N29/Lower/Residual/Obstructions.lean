module

public import DiskCovering.N29.Lower.Residual.Transport
public import DiskCovering.N29.Lower.Residual.Rows.Row01
public import DiskCovering.N29.Lower.Residual.Rows.Row02
public import DiskCovering.N29.Lower.Residual.Rows.Row04
public import DiskCovering.N29.Lower.Residual.Rows.Row11
public import DiskCovering.N29.Lower.Residual.Rows.Row12
public import DiskCovering.N29.Lower.Residual.Rows.Row14
public import DiskCovering.N29.Lower.Residual.Rows.Row15
public import DiskCovering.N29.Lower.Residual.Rows.Row18
meta import DiskCovering.N29.Lower.Residual.Transport
meta import DiskCovering.N29.Lower.Residual.Rows.Row01
meta import DiskCovering.N29.Lower.Residual.Rows.Row02
meta import DiskCovering.N29.Lower.Residual.Rows.Row04
meta import DiskCovering.N29.Lower.Residual.Rows.Row11
meta import DiskCovering.N29.Lower.Residual.Rows.Row12
meta import DiskCovering.N29.Lower.Residual.Rows.Row14
meta import DiskCovering.N29.Lower.Residual.Rows.Row15
meta import DiskCovering.N29.Lower.Residual.Rows.Row18

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open DiskCovering.N29.Lower.Residual.Rows.Receiver
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification

private theorem same00 : table (canonicalMark.get 0) = DiskCovering.N29.Lower.Residual.Receiver00.faces := by native_decide

private theorem other_checks (j : Fin 8) : checkRow j.succ = true := by
  fin_cases j
  · exact checked01
  · exact checked02
  · exact checked04
  · exact checked11
  · exact checked12
  · exact checked14
  · exact checked15
  · exact checked18

theorem exclude_canonical (s : Row) {z : Node → Point} {g : Anchor → ℝ} {r : ℝ}
    (hr : 0≤r) (hU : r≤(endpoint : ℝ))
    (hg : OrderedAnchors (fun i => z (anchor i)) g)
    (hrod : ∀ e, sqDist (z (edges s e).1) (z (edges s e).2) ≤ r^2) : False := by
  cases s using Fin.cases with
  | zero =>
    apply DiskCovering.N29.Lower.Residual.Receiver00.exclude hr hU hg
    simpa only [edges,same00,labelledEdge] using hrod
  | succ j => exact exclude_checked _ (other_checks j) hr hU hg hrod

/-- Every classified noncandidate marking is excluded on the original
diagram. Membership of its 17 directed edges and 39 faces is the entire
upstream combinatorial hypothesis. -/
theorem exclude_mark {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} (freq : Recurs d mark r K) (hc : covers n d r)
    (hU : r ≤ (Root.cap : ℝ)) {m : Mark} {s : Row} (hrow : route.get m = some s)
    {label : Fin 29 ↪ Fin n} (hit : MarkMatch m K label) : False := by
  obtain ⟨z,g,ha,_,hrod⟩ := realize_mark freq hc hU hit
  have hm : representative m = canonicalMark.get s := by simp [representative,hrow]
  apply exclude_canonical s hc.1 (by simpa only [Root.cap,endpoint] using hU) (mapped_order m ha)
  simpa only [hm,edges] using canonical_rods m z r hrod

end DiskCovering.N29.Lower.Residual.Receiver
