module

public import DiskCovering.N30.Lower.Classification.B16Profile.FanTrace

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

def shade {r : ℕ} (i : Fin r) : Fin 3 :=
  if i.val<r-6 then 0 else if i.val<r-3 then 1 else 2

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (W : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Word M P) {r : ℕ} (T : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r)

/-- Relative to the designated deep site, the three bands are contiguous
in the original oriented tour. The other two sites are named in tour order. -/
structure Bands (t : M.diagram.Face) (x : Fin M.diagram.m) where
  offset : Fin r
  deep : Fin 3 → Fin M.diagram.m
  zero : deep 0=x
  injective : Function.Injective deep
  colors : ∀ i,W.apex (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (rotateAt offset i))=deep (shade i)
  patch : t.val={deep 0,deep 1,deep 2}

def name {α : Type*} (x y z : α) (j : Fin 3) : α :=
  if j=0 then x else if j=1 then y else z

private theorem name_inj {α : Type*} {x y z : α} (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Function.Injective (name x y z) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [name,xy,xy.symm,xz,xz.symm,yz,yz.symm]

private theorem rotate_add {n : ℕ} (b i : Fin n) : rotateAt b i=b+i := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Fin.val_add]

/-- Two disjoint length-three intervals fill the complement of the initial
run. The enumeration concerns their relative starting sites only. -/
private theorem place {n : ℕ} (size : n=9 ∨ n=10) (u v : Fin n)
    (ux : ∀ i : Fin n,i.val<n-6 → ¬(i-u).val<3)
    (vx : ∀ i : Fin n,i.val<n-6 → ¬(i-v).val<3)
    (uv : ∀ i : Fin n,(i-u).val<3 → ¬(i-v).val<3) :
    (∀ i : Fin n,(shade i=1 ↔ (i-u).val<3) ∧ (shade i=2 ↔ (i-v).val<3)) ∨
    (∀ i : Fin n,(shade i=1 ↔ (i-v).val<3) ∧ (shade i=2 ↔ (i-u).val<3)) := by
  revert u v
  rcases size with rfl|rfl <;> decide +kernel

theorem bands (size : r=9 ∨ r=10) (t : M.diagram.Face) (deep : t.val=deepSites M.diagram.center)
    (tr : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.TriangleTrace M P W T t) (x : Fin M.diagram.m) (hx : x∈t.val)
    (dx : (neighbors M.diagram.center x).card=r-3)
    (rest : ∀ v∈t.val,v≠x → (neighbors M.diagram.center v).card=6) :
    Nonempty (Bands M P W T t x) := by
  let : NeZero r:=⟨by omega⟩
  have card : (t.val.erase x).card=2:=by rw [Finset.card_erase_of_mem hx,t.card]
  obtain ⟨y,z,yz,eq⟩:=Finset.card_eq_two.mp card
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp (show y∈t.val.erase x by rw [eq];simp)
  obtain ⟨zx,hz⟩:=Finset.mem_erase.mp (show z∈t.val.erase x by rw [eq];simp)
  have lab : t.val={x,y,z}:=by rw [←Finset.insert_erase hx,eq]
  obtain ⟨b,bX⟩:=tr.runs x (deep ▸ hx)
  obtain ⟨c,cY⟩:=tr.runs y (deep ▸ hy)
  obtain ⟨d,dZ⟩:=tr.runs z (deep ▸ hz)
  let col:=fun i=>W.apex (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T i)
  have X (i : Fin r) : col (b+i)=x ↔ i.val<r-6:=by
    simpa only [rotate_add,dx,Nat.sub_sub] using bX i
  let u:=c-b
  let v:=d-b
  have Y (i : Fin r) : col (b+i)=y ↔ (i-u).val<3:=by
    have shift : c+(i-u)=b+i:=by dsimp only [u];abel
    simpa only [rotate_add,rest y hy yx,shift] using cY (i-u)
  have Z (i : Fin r) : col (b+i)=z ↔ (i-v).val<3:=by
    have shift : d+(i-v)=b+i:=by dsimp only [v];abel
    simpa only [rotate_add,rest z hz zx,shift] using dZ (i-v)
  have split:=place size u v (fun i a h=>yx (((Y i).mpr h).symm.trans ((X i).mpr a)))
    (fun i a h=>zx (((Z i).mpr h).symm.trans ((X i).mpr a)))
    (fun i a h=>yz (((Y i).mpr a).symm.trans ((Z i).mpr h)))
  have build (y' z' : Fin M.diagram.m) (xy' : x≠y') (xz' : x≠z') (yz' : y'≠z')
      (labels : t.val={x,y',z'})
      (ys : ∀ i : Fin r,shade i=1 ↔ col (b+i)=y')
      (zs : ∀ i : Fin r,shade i=2 ↔ col (b+i)=z') : Nonempty (Bands M P W T t x):=by
    refine ⟨⟨b,name x y' z',rfl,name_inj xy' xz' yz',?_,labels⟩⟩
    intro i
    rw [rotate_add]
    change col (b+i)=name x y' z' (shade i)
    by_cases first : i.val<r-6
    · simpa [shade,first,name] using (X i).mpr first
    by_cases second : i.val<r-3
    · have h : shade i=1:=by simp [shade,first,second]
      rw [h]; exact (ys i).mp h
    · have h : shade i=2:=by simp [shade,first,second]
      rw [h]; exact (zs i).mp h
  rcases split with h|h
  · exact build y z yx.symm zx.symm yz lab (fun i=>((h i).1.trans (Y i).symm))
      (fun i=>((h i).2.trans (Z i).symm))
  · apply build z y zx.symm yx.symm yz.symm (by rw [lab]; ext j; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
    · exact fun i=>(h i).1.trans (Z i).symm
    · exact fun i=>(h i).2.trans (Y i).symm

end
end DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile
