module

public import DiskCovering.N17.Lower.Classification.CompleteTable
public import DiskCovering.N17.Lower.Classification.ExpandedExclusion
public import DiskCovering.N17.Lower.Classification.ActualWeakScalarDispatch

@[expose] public section

/-! Consume the actual collar table and all of its real rods.

These branch theorems start with the original arbitrary prepared cover,
not a supplied vector network.  The real boundary count is explicitly
bound to the certificate's node numbering in the bare branches.
-/

namespace DiskCovering.N17.Lower.Classification.PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem bare_excluded (S : SupportedCycle G)
    (hB : G.boundary.count=11 ∨ G.boundary.count=13)
    (hBB : G.OuterEdgesAreBoundary) : False := by
  obtain ⟨p,hcount,hp,T,_hcomplete⟩ := G.actual_bare_complete_table S hB hBB
  let X := T.toBare hcount.symm
  exact DiskCovering.N17.Lower.Classification.WeakScalar.lifted_excludes p hp X G.radius_nonneg G.radius_upper
    (fun i _ => T.toBare_norm hcount.symm i)

theorem eleven_excluded (S : SupportedCycle G) (hB : G.boundary.count=11) : False :=
  G.bare_excluded S (Or.inl hB) (G.outerEdgesAreBoundary_eleven hB)

theorem twelve_excluded (S : SupportedCycle G) (hB : G.boundary.count=12) : False := by
  obtain ⟨p,hp,T,_hcomplete⟩ := G.actual_b12_complete_table S hB
  let X := T.toDirect hB
  exact DiskCovering.N17.Lower.Classification.ExpandedDomain.realized_parameter_excluded p hp G.radius_nonneg G.radius_lt X
    (fun i _ => T.toDirect_norm hB i)

end DiskCovering.N17.Lower.Classification.PreparedCover
