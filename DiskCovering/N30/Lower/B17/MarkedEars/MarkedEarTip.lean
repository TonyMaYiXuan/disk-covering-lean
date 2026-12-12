module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarTip
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (net : Mesh M P hk hb p r.word)
variable (valid : genuine (k:=k) r) (tip : trueTip M P hk hb p r)
local notation "D" => M.diagram
local notation "C" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip
local notation "z" => point D hb C
local notation "shell" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k
local notation "sh" => Unmarked.Model.ZeroFaceSign.physical M P hk p
local notation "u" => Unmarked.Model.ZeroFaceSign.vertex M P hk p
local notation "hull" => List.map shell (List.range k)

theorem index (sz : k=10 ∨ k=11) (j : Fin k) :
    shell (j.val+k-1)=34+(j-1).val ∧ shell j.val=34+j.val ∧ shell (j.val+1)=34+(j+1).val ∧
    spliced hull (shell (j.val+k-1)) (shell j.val) (shell (j.val+1)):=by
  rcases sz with rfl|rfl <;> (have hi : ‹NeZero _› = Nat.instNeZeroSucc := Subsingleton.elim _ _; rw [hi]; revert j; decide)

theorem selected (sz : k=10 ∨ k=11) (nonzero : r.tip≠0) (limit : r.tip≤k) :
    ∃f∈DiskCovering.N30.Lower.B17.Leaf.core M, f.val⊆shellSites M.diagram.center ∧
     eval z (cycle 1 ((((List.range k).map (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k)).erase) (shell (r.tip-1))))=
       B16.Individual.RimFlux.flux D P/2-M.diagram.rho^2*area f M.diagram.rho:=by
  let j:Fin k:=⟨r.tip-1,by omega⟩
  let t:Triangle:=(shell (j.val+k-1),shell j.val,shell (j.val+1))
  obtain ⟨f,inside,labels⟩:=tip t (by simp [MarkedEarRows.Price.tipFaces,nonzero,t,j])
  obtain ⟨a,b,c,edges⟩:=index sz j
  have trueLabels:f.val={u (j-1),u j,u (j+1)}:=by
    simpa only [t,Unmarked.ZeroLocal.names,Finset.image_insert,Finset.image_singleton,a,b,c,Unmarked.ZeroLocal.rimName] using labels
  have pay:=Unmarked.Model.ZeroFaceSign.cap M P hk p (j-1) j (j+1) f (Finset.mem_filter.mp inside).2 trueLabels (Or.inr (Or.inl rfl))
  have sc:∀i,u i∈shellSites M.diagram.center:=fun _=>(Finset.mem_inter.mp (P.vertex_mem _)).2
  refine ⟨f,inside,by rw [trueLabels];simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,sc],?_⟩
  rw [removal z hull _ _ _ edges]
  have geometry:=frameArea M P hk hb p r net valid tip sz
  change eval z (cycle 1 hull)=_ at geometry
  rw [geometry,Leaves.K9.LeafNineOriented.one,a,b,c,center,center,center]
  norm_num only [Rat.cast_one];linarith only [pay]

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarTip
