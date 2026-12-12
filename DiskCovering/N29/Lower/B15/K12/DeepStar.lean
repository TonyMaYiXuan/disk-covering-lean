module

public import DiskCovering.N29.Lower.B15.Four.RepairExit
public import DiskCovering.N29.Lower.B15.Four.MaskAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def exposed (P : ShellPatch (positiveOwners d) Q D.labels.1) (x : Fin n) :=
  (Finset.univ.filter (fun i=>x∈P.inside i)).card

private theorem shell_vertex (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (i : Fin P.size) : P.vertices i∈shell Q (positiveOwners d) D.labels.1 := by
  change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
  rw [←P.vertex_set]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem one_slot (P : ShellPatch (positiveOwners d) Q D.labels.1) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    {f : Finset (Fin n)} (fm : f∈D.labels.1) {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1)
    (xf : x∈f) : (slots P f).card≤1 := by
  have notShell (i) : P.vertices i≠x:=by
    intro eq
    exact (Finset.mem_sdiff.mp deep).2 (eq ▸ shell_vertex P i)
  have outside (i) (h : i∈slots P f) : (ends i).image P.vertices=f.erase x:=by
    have eq:=(Finset.mem_filter.mp h).2
    have sub : (ends i).image P.vertices⊆f.erase x:=by
      intro y ym
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp ym
      exact Finset.mem_erase.mpr ⟨notShell _,eq ▸ edge_sub P i (Finset.mem_image_of_mem _ hk)⟩
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_erase_of_mem xf,(D.incidences.faces _ fm).1,Finset.card_image_of_injective _ P.vertices.injective,
      ends,Finset.card_pair (cycle.1 i).1]
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact cycle.2.1 ((Finset.image_injective P.vertices.injective) ((outside _ hi).trans (outside _ hj).symm))

theorem single (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)} (fm : f∈D.labels.1) {x} (xf : x∈f) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(66/100)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤2081/1000:=by
  have two : (f.erase x).card=2:=by rw [Finset.card_erase_of_mem xf,(D.incidences.faces _ fm).1]
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp two
  have im:=Finset.mem_erase.mp (show i∈f.erase x by rw [pair];simp)
  have jm:=Finset.mem_erase.mp (show j∈f.erase x by rw [pair];simp)
  have qpos : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by
    norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
  have paid:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.one_grid qpos unit M T pos fm im.2 jm.2 xf ij im.1 jm.1
  rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T fm] at paid
  norm_num [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.simplexCaps,Vector.get] at paid
  linarith only [paid]

theorem invoice (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) {f : Finset (Fin n)}
    (fm : f∈onBlock D.labels.1 Q) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+
      (if x∈f then 66/100*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)≤
      13/10+((slots P f).card:ℝ)*clusterUnit+
      (if x∈f then (781/1000:ℝ)-(349/2500)*((slots P f).card:ℝ) else 0) := by
  by_cases xf : x∈f
  · simp only [ite_eq_left xf]
    have zero : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
      fun z hz=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 hz)
    have eq : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f:=by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp zero]
    rw [eq]
    have N:=one_slot P cycle (Finset.mem_filter.mp fm).1 deep xf
    by_cases empty : (slots P f).card=0
    · have paid:=single M cap T pos (Finset.mem_filter.mp fm).1 xf
      rw [Finset.card_eq_zero.mp empty]
      norm_num
      linarith only [paid]
    · obtain ⟨i,eqs⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
      have actual:=(Finset.mem_filter.mp (show i∈slots P f by rw [eqs];simp)).2
      have dis (j) : x≠P.vertices j:=fun e=>(Finset.mem_sdiff.mp deep).2 (e.symm ▸ shell_vertex P j)
      have paid:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Paired119.actual P A M cap T pos cycle i (actual.symm ▸ xf) (dis _) (dis _)
      rw [actual] at paid
      rw [eqs]
      norm_num [clusterUnit]
      linarith only [paid]
  · simpa only [ite_eq_right xf,add_zero] using cluster_cost P A M cap T pos cycle f fm

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
