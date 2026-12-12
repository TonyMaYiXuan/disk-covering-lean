module

public import DiskCovering.N29.Lower.B15.JointHighRates

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
open K12.Classification.OwnerAnnulus.Fifteen.TwelveStar (one_slot)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem single_invoice (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size)
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) {f : Finset (Fin n)}
    (fm : f∈onBlock D.labels.1 Q) (xf : x∈f) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(∑ i∈slots P f,pay T (outerFace P i))+(-66/100)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤
      693/1000+((slots P f).card:ℝ)*(602/1000) := by
  have N:=one_slot P cycle (Finset.mem_filter.mp fm).1 deep xf
  by_cases empty : (slots P f).card=0
  · have two : (f.erase x).card=2:=by rw [Finset.card_erase_of_mem xf,(D.incidences.faces _ (Finset.mem_filter.mp fm).1).1]
    obtain ⟨i,j,ij,ijset⟩:=Finset.card_eq_two.mp two
    have im:=Finset.mem_erase.mp (show i∈f.erase x by rw [ijset];simp)
    have jm:=Finset.mem_erase.mp (show j∈f.erase x by rw [ijset];simp)
    have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
    have bill:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical one_grid qp unit M T pos (Finset.mem_filter.mp fm).1 xf im.2 jm.2 im.1.symm jm.1.symm ij
    rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T (Finset.mem_filter.mp fm).1] at bill
    rw [Finset.card_eq_zero.mp empty]
    norm_num [oneCap,Vector.get] at bill ⊢;linarith only [bill]
  · obtain ⟨i,side⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
    have src:=(Finset.mem_filter.mp (show i∈slots P f by rw [side];simp)).2
    have away (j) : x≠P.vertices j := by
      intro e
      apply (Finset.mem_sdiff.mp deep).2
      rw [e]
      change P.vertices j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [←P.vertex_set]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have bound:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.PairCap.actual endpoints P A M cap T pos cycle i (src.symm ▸ xf) (away _) (away _)
    rw [src] at bound
    rw [side];norm_num;linarith only [bound]

private theorem many (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {f U : Finset (Fin n)} (fm : f∈D.labels.1) (sub : U⊆f) (more : 2≤U.card) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(-66/100)*(∑ x∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤1374/1000+(U.card:ℝ)*(-681/1000) := by
  have size:=(D.incidences.faces _ fm).1
  by_cases two : U.card=2
  · obtain ⟨a,b,ab,pair⟩:=Finset.card_eq_two.mp two
    have am : a∈U:=pair.symm ▸ Finset.mem_insert_self _ _
    have bm : b∈U:=pair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨c,cm,miss⟩:=Finset.not_subset.mp (show ¬f⊆U by intro e;have:=Finset.card_le_card e;omega)
    have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
    have h:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical two_grid qp unit M T pos fm cm (sub am) (sub bm)
      (fun z=>miss (z.symm ▸ am)) (fun z=>miss (z.symm ▸ bm)) ab
    rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T fm] at h
    rw [two,pair,Finset.sum_pair ab]
    norm_num [twoCap,Vector.get] at h ⊢;linarith only [h]
  · have bound:=Finset.card_le_card sub
    have same:=Finset.eq_of_subset_of_card_le sub (by omega : f.card≤U.card)
    rw [same,size,DiskCovering.N29.Lower.Classification.OriginalAngles.face D M fm]
    have ar:=DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M cap fm
    norm_num;linarith only [ar,Real.pi_gt_d6]

/-- All four face types are read from the actual marked vertices and the
original shell edges. DDS gets one joint two-angle price and no exterior slot. -/
theorem invoice (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : AnnularPrice.Cluster.Frame P.size)
    (Z : Finset (Fin n)) (deep : Z⊆Q\shell Q (positiveOwners d) D.labels.1)
    {f : Finset (Fin n)} (fm : f∈onBlock D.labels.1 Q) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+(-66/100)*(∑ x∈f∩Z,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)≤
      1374/1000+((slots P f).card:ℝ)*(602/1000)+((f∩Z).card:ℝ)*(-681/1000) := by
  let U:=f∩Z
  have sub : U⊆f:=Finset.inter_subset_left
  have dis : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
    fun x hx=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 hx)
  have raw : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f:=by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
  by_cases none : U.card=0
  · have e : f∩Z=∅:=Finset.card_eq_zero.mp none
    rw [e]
    have h:=cluster_cost P A M cap T pos cycle f fm
    have nn : (0:ℝ)≤(slots P f).card:=Nat.cast_nonneg _
    norm_num [clusterUnit] at h ⊢;linarith only [h,nn]
  by_cases one : U.card=1
  · obtain ⟨x,ex⟩:=Finset.card_eq_one.mp one
    have xm : x∈U := by rw [ex]; exact Finset.mem_singleton_self x
    obtain ⟨xf,xz⟩:=Finset.mem_inter.mp xm
    have h:=single_invoice P A M cap T pos cycle (deep xz) fm xf
    change f∩Z={x} at ex
    rw [raw,ex];norm_num;linarith only [h]
  have more : 2≤U.card:=by omega
  have e:=no_slot P cycle (Finset.mem_filter.mp fm).1 sub (fun _ h=>deep (Finset.mem_inter.mp h).2) more
  have h:=many M cap T pos (Finset.mem_filter.mp fm).1 sub more
  rw [raw,e]
  simpa [U] using h

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh
