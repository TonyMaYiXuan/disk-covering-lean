module

public import DiskCovering.N18.Lower.Candidate.Tree
public import DiskCovering.N18.Lower.Residual.DirectData

@[expose] public section

namespace DiskCovering.N18.Lower.Candidate
open Residual.Forest

/-- The candidate uses the same discrete tree and domain interpreter as the
noncandidate forest. Its leaf reader keeps force and LOCAL leaves distinct. -/
def materializeCandidate (domains : DirectDomains) (leaf : Nat → Option CandidateLeaf)
    (raw : Option (Array DirectData)) : Option CandidateRecord := do
  let rows ← raw
  if rows.size ≠ 1 then none else
    let r ← rows[0]?
    if r.index ≠ 5058 || r.anchors ≠ 11 then none else
      return ⟨⟨r.faces⟩, ← domains.matrix 12 r.matrix, ← domains.box 12 r.root,
        ← r.tree.materialize (a := 11) domains leaf⟩

def emptyCandidate : CandidateRecord :=
  ⟨⟨[]⟩, fun _ _ => 0, ⟨fun _ => 0, fun _ => 0⟩,
    .empty ⟨fun _ => 0, fun _ => 0⟩ ⟨fun _ => 0, fun _ => 0⟩ 0⟩

theorem emptyCandidate_rejected : emptyCandidate.check = false := by
  simp [CandidateRecord.check, emptyCandidate, Residual.Forest.Graph.check]

end DiskCovering.N18.Lower.Candidate
