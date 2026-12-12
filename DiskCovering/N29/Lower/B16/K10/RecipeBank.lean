module

public import DiskCovering.N29.Lower.B16.K10.PlacementBlocks.Group00
public import DiskCovering.N29.Lower.B16.K10.PlacementBlocks.Group01
public import DiskCovering.N29.Lower.B16.K10.DiskAngleKeys
public import DiskCovering.N29.Lower.B16.K10.DiskArea
public import DiskCovering.N29.Lower.B15.Four.MeshPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
abbrev Block := Fin 40
abbrev Index := Fin 2209
def bankArray : Array DiskCovering.Exact.Certificate.CompactStream.Payload := #[PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block000.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block001.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block002.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block003.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block004.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block005.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block006.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block007.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block008.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block009.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block010.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block011.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block012.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block013.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block014.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block015.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block016.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block017.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block018.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block019.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block020.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block021.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block022.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block023.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block024.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block025.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block026.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block027.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block028.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block029.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block030.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block031.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block032.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block033.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block034.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block035.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block036.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block037.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block038.data,
  PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block039.data]
def bank (b : Block) : DiskCovering.Exact.Certificate.CompactStream.Payload := bankArray[b.val]'(by exact b.isLt)
def sizeArray : Array Nat := #[56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,25]
def size (b : Block) : Nat := sizeArray[b.val]'(by exact b.isLt)
theorem checked (b : Block) : blockOK (bank b) (size b)=true := by
  fin_cases b
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block000.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block001.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block002.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block003.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block004.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block005.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block006.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block007.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block008.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block009.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block010.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block011.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block012.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block013.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block014.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block015.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block016.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block017.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block018.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block019.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block020.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block021.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block022.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block023.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block024.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block025.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block026.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block027.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block028.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block029.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block030.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block031.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block032.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block033.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block034.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block035.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block036.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block037.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block038.checked
  · exact PlacementBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.Block039.checked
def segment (i : Index) : Block := ⟨i.val/56,by omega⟩
def samples : Vector (Array Layout) 40 := Vector.ofFn (fun b=>(readBlock (bank b)).getD #[])
def fetch (i : Index) := (samples[(segment i).val])[i.val%56]?
theorem fetch_valid {i : Index} {l : Layout} (h : fetch i=some l) : valid l=true := by
  apply valid_at (checked (segment i)) (slot:=i.val%56)
  simpa [fetch,samples] using h
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators
open scoped Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
variable {W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {hk:k=10}
theorem distributed (L:Placement D Q W hk) (j:Fin 3) (f:Face):
    (∑ u∈f,(price (point j u):ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.map L.label) (L.label u)/100)=
      ∑ z:Fin 3,(deepp j z:ℝ)/100*corner L f z:=by
  let A:=fun u=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.map L.label) (L.label u)
  have elem (u:Site):(price (point j u):ℝ)*A u/100=
        ∑ z:Fin 3,if u=deepSite z then (deepp j z:ℝ)/100*A (deepSite z) else 0:=by
    rw [weights];push_cast
    rw [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl;intro z _
    by_cases eq:u=deepSite z <;> simp [eq]; ring
  change (∑ t∈f,(price (point j t):ℝ)*A t/100)=_
  simp_rw [elem]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro z _
  by_cases mem:deepSite z∈f <;> simp [A,corner,mem]

theorem at_face (L:Placement D Q W hk) (j:Fin 3) (M:CappedMinimum 29 n r d)
    {s:ℝ} (sp:0<s) (unit:s*r≤1) (T:Orientation D.labels) (pos:∀ g,0<tripleArea d (T.val g))
    {f:Face} (hit:f∈source L.index):
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (f.map L.label)+(∑ z:Fin 3,(deepp j z:ℝ)/100*corner L f z)≤(fee (rank j f):ℝ)/10^9:=by
  have mapped:=Finset.mem_image_of_mem (fun g:Face=>g.map L.label) hit
  rw [L.faces] at mapped
  have real:=(Finset.mem_filter.mp mapped).1
  have card:f.card=3:=by simpa using (D.incidences.faces (f.map L.label) real).1
  obtain ⟨a,b,c,ab,ac,bc,eq⟩:=Finset.card_eq_three.mp card
  rw [←distributed]
  let A:=fun u=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.map L.label) (L.label u)
  have am:a∈f:=by rw [eq];simp
  have bm:b∈f:=by rw [eq];simp
  have cm:c∈f:=by rw [eq];simp
  have bound:=B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical (tariffs (point j a) (point j b) (point j c)) sp unit M T pos real
    (Finset.mem_map.mpr ⟨_,am,rfl⟩) (Finset.mem_map.mpr ⟨_,bm,rfl⟩) (Finset.mem_map.mpr ⟨_,cm,rfl⟩)
    (L.label.injective.ne ab) (L.label.injective.ne ac) (L.label.injective.ne bc)
  have rank_eq:rank j f=flag (point j a)+flag (point j b)+flag (point j c):=by simp [rank,eq,ab,ac,bc,add_assoc]
  rw [rank_eq]
  have sum:(∑ u∈f,(price (point j u):ℝ)*A u/100)=
      (price (point j a):ℝ)*A a/100+(price (point j b):ℝ)*A b/100+(price (point j c):ℝ)*A c/100:=by
    rw [eq];simp [ab,ac,bc,add_assoc]
  change DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d _+(∑ u∈f,(price (point j u):ℝ)*A u/100)≤_
  rw [sum];dsimp only [A];linarith only [bound]
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax
