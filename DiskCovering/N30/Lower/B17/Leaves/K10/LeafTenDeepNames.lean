module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames
open K9.LeafNineTariff K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNumbering K9.LeafNineBand
open K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle
open DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)
variable (Z : Deeps M)

abbrev outer (n : ℕ) := Q.rawToSite (exteriorName Q.k Q.back n)
def number (n : ℕ) : Fin M.diagram.m := if 45≤n then Z.site (n-45:ℕ) else outer Q n

theorem short_outer {n : ℕ} (limit : n<45) : number Q Z n=outer Q n:=by simp [number,show ¬45≤n by omega]

theorem switches (j : Fin 17) : number Q Z (17+j.val)=M.diagram.boundary.owner
    (ownerIndex D A.boundary (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh.base M Q.roles A.boundary Q.k Q.back) Q.back j):=by
  rw [short_outer Q Z (by have h:=j.isLt;omega)]
  cases b:Q.back
  · simpa [outer,exteriorName,b,DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh.base] using DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenForward.alignment M P Q.roles Q.i A.boundary j
  · simpa [outer,exteriorName,b,DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh.base] using DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.owners M P Q.roles Q.i A.boundary (role Q.k).sum j

theorem outer_not_deep (n : ℕ) : outer Q n∉deepSites M.diagram.center:=by
  let a:=exteriorName Q.k Q.back n
  change name M P Q.roles Q.i a∉_
  by_cases own:a<34
  · intro d
    exact DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNames.owner_out M P Q.roles Q.i a own (K9.LeafNineWalk.deep M A d)
  by_cases tip:a=44
  · rw [tip,leaf_name]
    exact fun d=>outside M A (K9.LeafNineWalk.deep M A d)
  · rw [name,ite_eq_right own,ite_eq_right tip]
    exact fun d=>(Finset.mem_sdiff.mp d).2 (Finset.mem_inter.mp (P.vertex_mem _)).2

theorem injective : Set.InjOn (number Q Z) (Set.Ico 17 47):=by
  intro a ha b hb eq
  obtain ⟨aLow,aHigh⟩:=ha;obtain ⟨bLow,bHigh⟩:=hb
  by_cases left : 45≤a
  · by_cases right : 45≤b
    · simp only [number,ite_eq_left left,ite_eq_left right] at eq
      have same:=congrArg Fin.val (Z.site.injective eq)
      have ax : a-45<2:=by omega
      have bx : b-45<2:=by omega
      simp only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt ax,Nat.mod_eq_of_lt bx] at same
      omega
    · simp only [number,ite_eq_left left,ite_eq_right right] at eq
      exact False.elim (outer_not_deep Q b (eq ▸ Z.mem _))
  · by_cases right : 45≤b
    · simp only [number,ite_eq_right left,ite_eq_left right] at eq
      exact False.elim (outer_not_deep Q a (eq.symm ▸ Z.mem _))
    · simp only [number,ite_eq_right left,ite_eq_right right] at eq
      have ar : a∈Set.Ico 17 45:=⟨aLow,by omega⟩
      have br : b∈Set.Ico 17 45:=⟨bLow,by omega⟩
      exact permutation Q.k Q.back ar br (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNames.injective M P A Q.roles Q.i Q.size
        (maps_to ar) (maps_to br) eq)

theorem shell (j : Fin 10) : number Q Z (34+j.val)=
    P.vertex ((K9.LeafNinePay.shifted (Q.i.cast Q.size) Q.back j).cast Q.size.symm):=by
  have lim:=j.isLt
  rw [short_outer Q Z (by omega)]
  cases b:Q.back
  · change name M P Q.roles Q.i (exteriorName Q.k Q.back (34+j.val))=_
    rw [exteriorName,b];simp only [Bool.false_eq_true,ite_false,shell_name M P Q.roles Q.i j.val lim]
    apply congrArg P.vertex;apply Fin.ext
    change (j.val+Q.i.val)%P.size=_
    simp only [K9.LeafNinePay.shifted,Bool.false_eq_true,ite_false,Fin.val_cast,Fin.val_add,Q.size,Nat.add_comm]
  · change name M P Q.roles Q.i (exteriorName Q.k Q.back (34+j.val))=_
    rw [exteriorName,b]
    simp only [ite_true,DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.label,ite_eq_right (by omega : ¬34+j.val<34),
      ite_eq_right (by omega : 34+j.val≠44),Nat.add_sub_cancel_left,Nat.mod_eq_of_lt lim,
      shell_name M P Q.roles Q.i _ (Nat.mod_lt _ (by decide : 0<10))]
    apply congrArg P.vertex;apply Fin.ext
    change ((10-j.val)%10+Q.i.val)%P.size=_
    simp only [K9.LeafNinePay.shifted,ite_true,Fin.val_cast,Fin.val_sub,Q.size]
    have il : Q.i.val < 10 := Q.size ▸ Q.i.isLt
    omega

theorem inner (j : Fin 2) : number Q Z (45+j.val)=Z.site j:=by
  simp [number,show 45≤45+j.val by omega]

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames
