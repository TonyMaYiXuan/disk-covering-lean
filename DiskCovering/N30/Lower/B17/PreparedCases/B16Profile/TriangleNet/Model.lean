module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.InnerFaces
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Reduction
public import DiskCovering.N30.Lower.Classification.B16Profile.OnePairing

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile (bands count edge name shade)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (upperRadius)
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile (ten_three)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

/-- A 29-site, sixteen-owner strict model determines one of the four numbered
triangle networks, with all 152 rods and its actual cyclic switch directions. -/
theorem model_network (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    ∃ (s : Fin 4) (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word),DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16 ∧ ∃ (z : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node→Point) (p : Fin 16→ℝ),
      (∀ i : Fin 16,z (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.node i.val)=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.circle (2*Real.pi*p i)) ∧
      (∀ i,0≤DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i ∧ DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i≤7/100) ∧
      (∀ k,sqDist (z ((edge s t k).1)) (z ((edge s t k).2))≤upperRadius^2) := by
  let D:=M.diagram
  obtain ⟨P,_,whole,hk,_,_,_⟩:=ten_three M hn hb
  obtain ⟨W⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.exists_word M P hn hb whole hk
  have available:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.tour M P hn hb whole hk
  cases physical_mother M hn hb with
  | bare t dt free x hx seven other =>
    have nt : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P=∅:=Finset.card_eq_zero.mp (by rw [(DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.count M P hn hb whole hk).1,free,Finset.card_empty])
    obtain ⟨T⟩:Nonempty (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) 10):=by simpa only [free,Finset.card_empty,Nat.sub_zero] using available
    have trace:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.triangle_trace M P W T hn hb whole hk (Or.inr rfl) t dt
    obtain ⟨H⟩:=bands M P W T (Or.inr rfl) t dt trace x hx seven other
    obtain ⟨F,eq⟩:=bareFrame M P T nt H.offset
    obtain ⟨I⟩:=from_frame H F eq trace
    exact ⟨0,physical I whole hn hb⟩
  | tipped t dt one six =>
    obtain ⟨T⟩:Nonempty (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) 9):=by simpa only [one] using available
    obtain ⟨U⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.one_pairing M P W hn hb whole hk one
    let x:=W.apex U.base
    have hx : x∈t.val:=dt.symm ▸ W.depth U.base
    have trace:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.triangle_trace M P W T hn hb whole hk (Or.inl rfl) t dt
    obtain ⟨H⟩:=bands M P W T (Or.inl rfl) t dt trace x hx (six x hx) (fun v hv _=>six v hv)
    obtain ⟨a,ha⟩:=(DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index_bijective T).2 U.base
    obtain ⟨i,hi⟩:=(rotateAt_bijective H.offset).2 a
    have base : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (rotateAt H.offset i)=U.base:=by rw [hi,ha]
    have name:=H.colors i
    rw [base] at name
    have c : shade i=0:=H.injective (name.symm.trans H.zero.symm)
    have positions : ∀ i : Fin 9,shade i=0 → i.val<3:=by decide +kernel
    let e : Fin 3:=⟨i.val,positions i c⟩
    obtain ⟨s,_,F,eq⟩:=earFrame M P W T hk U H.offset e base
    obtain ⟨I⟩:=from_frame H F eq trace
    exact ⟨s,physical I whole hn hb⟩

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
