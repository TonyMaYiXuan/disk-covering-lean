module

public import DiskCovering.N29.Lower.B15.K12.StarExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (invoice)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem multi (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {f U : Finset (Fin n)} (fm : f∈D.labels.1) (sub : U⊆f) (more : 2≤U.card) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(66/100)*(∑ x∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤1399/1000+(U.card:ℝ)*(682/1000) := by
  have size:=(D.incidences.faces _ fm).1
  by_cases two : U.card=2
  · obtain ⟨a,b,ab,pair⟩:=Finset.card_eq_two.mp two
    have am : a∈U:=pair.symm ▸ Finset.mem_insert_self _ _
    have bm : b∈U:=pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    obtain ⟨c,cm,miss⟩:=Finset.not_subset.mp (show ¬f⊆U by intro e;have:=Finset.card_le_card e;omega)
    have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
    have h:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.two_grid qp unit M T pos fm cm (sub am) (sub bm)
      (fun z=>miss (z.symm ▸ am)) (fun z=>miss (z.symm ▸ bm)) ab
    rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T fm] at h
    rw [two,pair,Finset.sum_pair ab]
    norm_num [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.simplexCaps,Vector.get] at h ⊢;linarith only [h]
  · have bound:=Finset.card_le_card sub
    have same:=Finset.eq_of_subset_of_card_le sub (by omega : f.card≤U.card)
    rw [same,size,DiskCovering.N29.Lower.Classification.OriginalAngles.face D M fm]
    have ar:=DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap fm
    norm_num;linarith only [ar,Real.pi_lt_d6]

theorem no_slot (P : ShellPatch (positiveOwners d) Q D.labels.1) (cycle : AnnularPrice.Cluster.Frame P.size)
    {f U : Finset (Fin n)} (fm : f∈D.labels.1) (uf : U⊆f) (deep : U⊆Q\shell Q (positiveOwners d) D.labels.1)
    (count : 2≤U.card) : slots P f=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have eq:=(Finset.mem_filter.mp hi).2
  let e:=(ends i).image P.vertices
  have ein : e⊆f:=eq ▸ edge_sub P i
  have es : e.card=2 := by
    dsimp only [e]
    rw [Finset.card_image_of_injective _ P.vertices.injective,ends,Finset.card_pair (cycle.1 i).1]
  have dis : Disjoint e U:=Finset.disjoint_left.mpr (by
    intro x h xu
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
    apply (Finset.mem_sdiff.mp (deep xu)).2
    change P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have impossible:=Finset.card_le_card (Finset.union_subset ein uf)
  rw [Finset.card_union_of_disjoint dis,es,(D.incidences.faces _ fm).1] at impossible
  omega

/-- A common upper bound for all possible allocations of up to three deep-angle
fees and both boundary slots of one real central triangle. -/
theorem marked_face (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size)
    (Z : Finset (Fin n)) (deep : Z⊆Q\shell Q (positiveOwners d) D.labels.1)
    {f : Finset (Fin n)} (fm : f∈onBlock D.labels.1 Q) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+
      (66/100)*(∑ x∈f∩Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤
        1399/1000+((slots P f).card:ℝ)*(4991/10000)+((f∩Z).card:ℝ)*(682/1000):=by
  let U:=f∩Z
  have sub : U⊆f:=Finset.inter_subset_left
  have bound:=slots_le_two P (Finset.mem_filter.mp fm).1 cycle
  by_cases none : U.card=0
  · have e : f∩Z=∅:=Finset.card_eq_zero.mp none
    rw [e]
    have h:=cluster_cost P A M cap T pos cycle f fm
    have lim : ((slots P f).card:ℝ)≤2:=by exact_mod_cast bound
    norm_num [clusterUnit] at h ⊢;linarith only [h,lim]
  by_cases one : U.card=1
  · obtain ⟨x,ex⟩:=Finset.card_eq_one.mp one
    have xm : x∈U := by rw [ex]; exact Finset.mem_singleton_self x
    obtain ⟨xf,xz⟩:=Finset.mem_inter.mp xm
    have z:=invoice P A M cap T pos cycle (deep xz) fm
    simp only [ite_eq_left xf] at z
    change f∩Z={x} at ex
    rw [ex]
    norm_num [clusterUnit] at z ⊢
    have nn : 0≤((slots P f).card:ℝ):=Nat.cast_nonneg _
    linarith only [z,nn]
  have two : 2≤U.card:=by omega
  have e:=no_slot P cycle (Finset.mem_filter.mp fm).1 sub (fun _ h=>deep (Finset.mem_inter.mp h).2) two
  have charge:=multi M cap T pos (Finset.mem_filter.mp fm).1 sub two
  have dis : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
    fun x xf=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 xf)
  rw [e]
  simpa [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis,U] using charge

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar
