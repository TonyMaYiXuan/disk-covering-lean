module

public import DiskCovering.N25.Lower.B15.K8.One.Actual
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block004
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block005
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block006
public import DiskCovering.N25.Lower.B15.K8.One.Plane.Block007
public import DiskCovering.N25.Lower.B15.K8.One.Wheel.Physical

@[expose] public section

namespace DiskCovering.N25.B15.EightOne

open Classification Classification.B16CandidateSource

/-- Only the generator is checked. Each application rotates the same eight
original faces and reduces the index of the one repeated support by one. -/
private theorem wheel_shift : CatalogPlacement.Stabilizes 21 1 false := by decide +kernel

private theorem marked_wheel {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    {frame : EightHub.Source C 15} (n : Nat) (hn : n<8) :
    ∀ P : CatalogPlacement C hB frame, P.row=21 → P.repeats={⟨n,hn⟩} → False := by
  induction n with
  | zero =>
    intro P key hm
    exact Plane.Block007.impossible P key hm
  | succ n ih =>
    intro P key hm
    have hn₀ : n<8 := by omega
    have ok : CatalogPlacement.Stabilizes P.row 1 false := by rw [key]; exact wheel_shift
    let Q := P.reframe 1 false ok
    have moved : CatalogPlacement.move 1 false ⟨n,hn₀⟩=⟨n+1,hn⟩ := by
      apply Fin.ext
      simp [CatalogPlacement.move,B16CoreModel.turnVertex,hn₀,Nat.mod_eq_of_lt,hn,Nat.add_comm]
    have hm' : Q.repeats={⟨n,hn₀⟩} := by
      apply P.mask_reframe 1 false ok (some ⟨n,hn₀⟩)
      simpa [moved] using hm
    exact ih hn₀ Q key hm'

/-- Both original count alternatives, including the single satellite, are
excluded using their own eight-shell one-deep source from the frozen bridge. -/
theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (p : EightOneCoreActual.Parameters C) : False := by
  obtain ⟨P,role⟩ := locate (hB:=hB) p
  rcases role with ⟨key,hm⟩ | ⟨key,hm | hm⟩ | key
  · exact Plane.Block004.impossible P key hm
  · exact Plane.Block006.impossible P key hm
  · exact Plane.Block005.impossible P key hm
  · rcases P.mask_alternatives with hm | ⟨i,hm⟩
    · exact Wheel.distinct_impossible P key hm
    · exact marked_wheel i.val i.isLt P key hm

end DiskCovering.N25.B15.EightOne
