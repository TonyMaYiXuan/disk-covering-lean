module

public import DiskCovering.N29.Lower.B15.Four.RepairFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open Index.Domain.Witness B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem collect (B : Supplemental 119 D Q) :
    Function.Injective (fun i=>(face i).image B.site) ∧
    Finset.univ.image (fun i=>(face i).image B.site)=central D Q:=by
  have eq:=B.faces
  rw [←row,disk,Finset.image_image] at eq
  exact ⟨(Finset.image_injective B.site.injective).comp unique,eq⟩

theorem stars (B : Supplemental 119 D Q) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (all : Q∪positiveOwners d=Finset.univ) (j : Fin 4) :
    (∑ i : Fin 16,if deepId j∈face i then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d ((face i).image B.site) (B.site (deepId j)) else 0)=2*Real.pi:=by
  let z:=B.site (deepId j)
  have no : z∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp (B.deep j)).1
  have freeze : (central D Q).filter (fun f=>z∈f)=D.labels.1.filter (fun f=>z∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f fm
      obtain ⟨mf,zm⟩:=Finset.mem_filter.mp fm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mf).1,zm⟩
    · rw [(original_degree D no).2,(block_degree D A all (B.deep j)).2]
  have mem (i : Fin 16) : z∈(face i).image B.site ↔ deepId j∈face i:=by
    constructor
    · intro h;obtain ⟨x,xm,eq⟩:=Finset.mem_image.mp h;exact B.site.injective eq ▸ xm
    · exact Finset.mem_image_of_mem _
  obtain ⟨inj,onto⟩:=collect B
  have actual:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
  rw [←freeze,Finset.sum_filter,←onto,Finset.sum_image inj.injOn] at actual
  simpa only [mem] using actual

/-- Account for each of the 16 actual central faces, its assigned SSO
slots, and the full physical stars of the three charged deep centers. -/
theorem bill (B : Supplemental 119 D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (all : Q∪positiveOwners d=Finset.univ) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size) :
    (∑ f∈central D Q,pay T f)+(∑ i,pay T (outerFace P i))+(198/100)*(2*Real.pi)≤45681/1250:=by
  let F:=fun i=>(face i).image B.site
  let ang:=fun (i : Fin 16) (j : Fin 4)=>if deepId j∈face i then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F i) (B.site (deepId j)) else 0
  let charge:=fun i : Fin 16=>∑ j : Fin 4,(weights.get j:ℝ)/100*ang i j
  have byFace (i : Fin 16) : pay T (F i)+(∑ h∈slots P (F i),pay T (outerFace P h))+charge i≤(roof i:ℝ):=by
    have e:=price_id (i:=i) (fun z=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (F i) (B.site z))
    change charge i=_ at e
    rw [e]
    exact pay_face B P A M hu T pos cycle i
  have allStars (j) : (∑ i : Fin 16,ang i j)=2*Real.pi:=stars B M A all j
  have angular : (∑ i,charge i)=(198/100)*(2*Real.pi):=by
    dsimp only [charge]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,allStars]
    norm_num [Fin.sum_univ_succ,weights,Vector.get]; ring
  obtain ⟨inj,onto⟩:=collect B
  have bySlot : (∑ f∈central D Q,∑ i∈slots P f,pay T (outerFace P i))=∑ i,pay T (outerFace P i):=
    Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(Finset.univ : Finset (Fin P.size)))=>P.inside_mem i) _
  have totals : (∑ i : Fin 16,(roof i:ℝ))=45681/1250:=by
    have eq := congrArg (fun x : ℚ => (x:ℝ)) budget
    push_cast at eq
    exact eq
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>byFace i)
  simp only [Finset.sum_add_distrib,angular,totals] at paid
  rw [←bySlot,←onto,Finset.sum_image inj.injOn,Finset.sum_image inj.injOn]
  exact paid

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
