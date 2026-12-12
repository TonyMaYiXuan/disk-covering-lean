module

public import DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.Graph
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Placement

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile (edge inner inner_range)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius upperRadius)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile PathNet.Classification.SixteenProfile DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile DiskCovering.N30.Lower.Classification.OwnerRealizations
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}

def site (r : OrientedRim M P) (d : Fin 3→Fin M.diagram.m) (v : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node) : Fin M.diagram.m :=
  if v.val<42 then P.vertex (r.edge (ten (v.val-32))) else d ⟨(v.val-42)%3,by omega⟩

/-- All face witnesses are original Voronoi faces of the same diagram. -/
structure Inner (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (s : Fin 4) where
  rim : OrientedRim M P
  deep : Fin 3→Fin M.diagram.m
  witness : Fin 14→M.diagram.Face
  marks : ∀ (h : Fin 14) (b : Fin 3),site rim deep (inner s h.val b.val)∈(witness h).val

theorem physical {s : Fin 4} (I : Inner M P s) (whole : originalBlock M.root=Q M.diagram)
    (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16 ∧ ∃ (z : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node→Point) (p : Fin 16→ℝ),
      (∀ i : Fin 16,z (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node i.val)=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.circle (2*Real.pi*p i)) ∧
      (∀ i,0≤DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i ∧ DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i≤7/100) ∧
      (∀ k,sqDist (z ((edge s t k).1)) (z ((edge s t k).2))≤upperRadius^2) := by
  let D:=M.diagram
  obtain ⟨C⟩:=PathNet.Classification.SixteenProfile.collar M P I.rim whole hn hb
  let G : Placement M P:=⟨I.rim,C,I.deep,I.witness⟩
  have leg (k : Fin 152) : Incident D (G.read (edge s C.word k).1) (G.read (edge s C.word k).2):=by
    by_cases low : k.val<32
    · simpa only [edge,ite_eq_left low] using G.anchor hb ⟨k.val,low⟩
    let f:=(k.val-32)/3
    let b : Fin 3:=⟨(k.val-32)%3,by omega⟩
    have endbound:=k.isLt
    have h : f<40:=by dsimp only [f];omega
    rw [edge,ite_eq_right low]
    change Incident D (G.read (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+f))) (G.read (if f<26 then DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.face 0 C.word f b.val else inner s (f-26) b.val))
    by_cases outer : f<26
    · rw [ite_eq_left outer,G.face_node f h]
      by_cases left : f<16
      · exact G.outer_member 0 hb ⟨f,left⟩ b
      let i : Fin 10:=⟨f-16,by omega⟩
      have eq : 16+i.val=f:=by change 16+(f-16)=f;omega
      exact eq ▸ G.collar_member 0 hb i b
    · let j : Fin 14:=⟨f-26,by omega⟩
      have eq : f=26+j.val:=by change f=26+(f-26);omega
      have bounds:=inner_range s j b
      rw [ite_eq_right outer]
      change Incident D (G.read (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+f))) (G.read (inner s j.val b.val))
      have src : G.read (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node (45+f))=.joint (I.witness j):=by
        rw [eq];exact G.inner_joint j
      rw [src,G.interior _ bounds.1 bounds.2]
      exact Incident.face _ _ (I.marks j b)
  refine ⟨C.word,C.total,fun j=>(G.read j).point,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.pinTurns D hb (C.start.cast hb),?_,
    DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.pin_bounds D hb (D.rho_lt.trans radius_lt_upperRadius) _,?_⟩
  · intro i
    dsimp only
    rw [G.pin _ i.isLt,G.period hb]
    dsimp only [D,G]
    rw [←DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.pin_path M.diagram hb C.start i]
    exact DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.pin_coordinate M.diagram hb _ _
  · intro k;exact (leg k).bound.trans (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le _)

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
