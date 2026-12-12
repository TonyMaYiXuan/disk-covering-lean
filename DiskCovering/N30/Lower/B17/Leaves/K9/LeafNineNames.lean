module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDomain
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNames
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size)

include A in
theorem injective (hk : P.size=9) : Set.InjOn (name M P V i) (Set.Ico 17 44):=by
  intro u hu v hv eq
  have us:=hu.1
  have ut:=hu.2
  have vs:=hv.1
  have vt:=hv.2
  have sh (j : ℕ) : site M P i j∈M.diagram.interiorSites:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem _)).1
  have notLeaf (j : ℕ) : site M P i j≠x:=fun e=>outside M A (e ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1)
  have inner (a : ℕ) (ha : 34≤a) : name M P V i a∈M.diagram.interiorSites:=by
    by_cases leaf:a=43
    · subst a;exact A.leaf.leaf_mem
    · simpa only [name,ite_eq_right (Nat.not_lt.mpr ha),ite_eq_right leaf] using sh (a-34)
  have outer (a : ℕ) (h : a<34) : name M P V i a∉M.diagram.interiorSites:=by
    rw [name,ite_eq_left h]
    exact fun mem=>DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp mem (M.diagram.boundary.owner_boundary _)
  by_cases ownU:u<34
  · by_cases ownV:v<34
    · simp only [name,ite_eq_left ownU,ite_eq_left ownV] at eq
      have hb:=A.boundary
      have e:=path_injOn D V.a (k:=17) (by omega) (Finset.mem_range.mpr (by omega : u-17<17))
        (Finset.mem_range.mpr (by omega : v-17<17)) (M.diagram.boundary.owner_injective eq)
      omega
    · exact False.elim (outer u ownU (eq.symm ▸ inner v (by omega)))
  by_cases ownV:v<34
  · exact False.elim (outer v ownV (eq ▸ inner u (by omega)))
  by_cases lastU:u=43
  · by_cases lastV:v=43
    · omega
    · simp only [name,ite_eq_right ownU,ite_eq_right ownV,ite_eq_left lastU,ite_eq_right lastV] at eq
      exact False.elim (notLeaf _ eq.symm)
  by_cases lastV:v=43
  · simp only [name,ite_eq_right ownU,ite_eq_right ownV,ite_eq_right lastU,ite_eq_left lastV] at eq
    exact False.elim (notLeaf _ eq)
  simp only [name,ite_eq_right ownU,ite_eq_right ownV,ite_eq_right lastU,ite_eq_right lastV] at eq
  have same:=B15.PositiveCells.ShellFan.shifted_inj M P i.val false (u:=u-34) (v:=v-34)
    (by omega) (by omega) (P.vertex.injective eq)
  omega

theorem parent {B : Band M P V 8 i} : name M P V i 34=p:=by
  change name M P V i (34+0)=p
  rw [shell_name M P V i _ (by decide)]
  change P.vertex (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i 0)=p
  have h : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar.advance M P i 0=i:=by
    apply Fin.ext;change (0+i.val)%P.size=i.val;simp [Nat.mod_eq_of_lt i.isLt]
  exact h.symm ▸ B.root

theorem owner_out (v : ℕ) (hi : v<34) : name M P V i v∉originalBlock M.root:=by
  rw [name,ite_eq_left hi]
  intro mem
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root mem) (M.diagram.boundary.owner_boundary _)

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNames
