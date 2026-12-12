module

public import DiskCovering.N29.Lower.B15.TwoStepBoxRing
public import DiskCovering.N29.Lower.B15.TwoStepBoxAll
public import DiskCovering.N29.Lower.B15.Four.RepairExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PairLabels PhysicalDiagram Rim cycleNext positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index Measured side)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open Geometry.Basic.VectorAngle DiskCovering.N29.Lower.B15.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice B16.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- The original 15-pair signed polygon, the fifteen original SOO faces and
all remaining physical triangles are priced at the same fixed 3609/800 scale. -/
theorem remainder_of {lower : ℝ} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (ring : lower≤∑ j : O,bareFee (owner D hb j) (owner D hb (j+1)) (p d (v (B.side j))))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    ∃ K⊆row D 2,K.card=(positiveOwners d).card ∧ lower+2*Real.pi*(99/8+77/100)≤∑ f∈D.labels.1\K,pay T f := by
  let X:=ownerAt D hb;let Z:=fun j : O=>v (B.side j)
  let f:=fun j : O=>side D A.third (slot hb j)
  let K:=Finset.univ.image f
  let flux:=fun j : O=>cross (p d (X j)) (p d (X (j+1)))/2
  let turn:=fun j : O=>angle (p d (X j)) (p d (X (j+1)))
  let net:=fun j : O=>bareFee (p d (X j)) (p d (X (j+1))) (p d (Z j))
  have named (j : O) : f j={X j,X (j+1),Z j}:=by
    have next : cycleNext (slot hb j)=slot hb (j+1) := slot_next hb j
    change ({A.third (slot hb j),D.owner (slot hb j),D.owner (cycleNext (slot hb j))}:Finset (Fin n))=
      {X j,X (j+1),Z j}
    rw [R.address.rim j,next]
    ext x
    simp only [X,Z,ownerAt,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have present (j : O) : f j∈D.labels.1:=A.rimFaces _
  have own (j : O) : X j∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have isQ (j : O) : Z j∈Q:=(Finset.mem_filter.mp (A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))).1
  have non (j : O) : Z j∉positiveOwners d:=Finset.disjoint_left.mp apart (isQ j)
  have ab (j : O) : X j≠X (j+1):=D.listed.1.ne ((slot hb).injective.ne ((by decide : ∀ j : O,j≠j+1) j))
  have blank (j : O) : f j\positiveOwners d={Z j}:=by
    ext x;rw [named];simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|rfl|rfl,hm⟩
      · exact (hm (own j)).elim
      · exact (hm (own _)).elim
      · rfl
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),non j⟩
  have inj : Function.Injective f:=A.distinctRim.comp (slot hb).injective
  have card : K.card=15:=by simp [K,Finset.card_image_of_injective _ inj]
  have sub : K⊆D.labels.1:=by intro h hm;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm;exact present j
  have rows : K⊆row D 2:=by
    intro h hh;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hh
    have count:=Finset.card_sdiff_add_card_inter (f j) (positiveOwners d)
    rw [blank,Finset.card_singleton,(D.incidences.faces _ (present j)).1] at count
    exact Finset.mem_filter.mpr ⟨present j,by omega⟩
  have eq (j : O) : net j=flux j-pay T (f j)-(99/8)*turn j-(77/100)*Real.pi:=by
    have triangle:=named j
    have fm :=present j
    have positive : 0<orient (p d (X j)) (p d (X (j+1))) (p d (Z j)) :=
      (source_fixed R M cap apart measured j).1.2
    have areaEq : DiskCovering.N29.Lower.Classification.OriginalArea.area T d (f j)=orient (p d (X j)) (p d (X (j+1))) (p d (Z j))/2:=by
      rw [triangle];have a:=area_three T pos (triangle ▸ fm)
      change _=|orient (p d (X j)) (p d (X (j+1))) (p d (Z j))|/2 at a
      simpa only [abs_of_pos positive] using a
    have face:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M fm
    have split : DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) (Z j)+ownerAngle d (f j)=Real.pi:=by
      have ar : (∑ x∈(f j)\positiveOwners d,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f j) x)+ownerAngle d (f j)=Real.pi:=by
        rw [ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter];exact face
      rwa [blank,Finset.sum_singleton] at ar
    have fit (k) (h : k∈({X j,X (j+1),Z j}:Finset (Fin n))) : k∈f j:=triangle.symm ▸ h
    have ang:=angle_original M fm (fit (Z j) (by simp)) (fit (X j) (by simp)) (fit (X (j+1)) (by simp))
      (fun h=>non j (h.symm ▸ own j)) (fun h=>non j (h.symm ▸ own (j+1))) (ab j)
    change baseAngle (p d (Z j)) (p d (X j)) (p d (X (j+1)))=_ at ang
    unfold net bareFee flux turn pay
    rw [ang,areaEq];norm_num only [clusterRate,Rat.cast_div,Rat.cast_ofNat]
    linarith only [split]
  let cost:=fun e : Fin n×Fin n=>cross (p d e.1) (p d e.2)/2
  let c:=fun j : Index d=>cost (D.owner j,D.owner (cycleNext j))
  let t:=fun j : Index d=>angle (p d (D.owner j)) (p d (D.owner (cycleNext j)))
  have rim : (∑ j,flux j)=∑ e∈D.labels.2,cost e:=by
    have pull:=(slot hb).sum_comp c
    have atj (j : O) : c (slot hb j)=flux j:=by
      dsimp only [c,flux,cost,X,ownerAt,slot]
      rw [slot_next hb j]
    simp only [atj] at pull;rw [pull,←D.listed.2.2,PairLabels,Finset.sum_image]
    intro i _ j _ e;exact D.listed.1 (congrArg Prod.fst e)
  have advance : 2*Real.pi≤∑ j,turn j:=by
    have pull:=(slot hb).sum_comp t
    have atj (j : O) : t (slot hb j)=turn j:=by
      dsimp only [t,turn,X,ownerAt,slot]
      rw [slot_next hb j]
    simp only [atj] at pull;rw [pull];exact owner_turns D M (by omega)
  have required:=ring
  change lower≤∑ j,net j at required
  simp_rw [eq] at required
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rim] at required
  have complement:=Finset.sum_sdiff (f:=pay T) sub
  rw [show (∑ h∈K,pay T h)=(∑ i,pay T (f i)) from Finset.sum_image inj.injOn] at complement
  have total:=owner_total (D:=D) M
  let I:=Finset.univ\positiveOwners d
  change (∑ f∈D.labels.1,ownerAngle d f)=((D.labels.1.card:ℝ)-2*(I.card:ℝ))*Real.pi at total
  have iu:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
  change I.card+(positiveOwners d).card=_ at iu;rw [Finset.card_univ,Fintype.card_fin,hb] at iu
  have fc:=D.incidences.face_count
  change D.labels.1.card+(positiveOwners d).card+2=2*n at fc;rw [hb] at fc
  have count : D.labels.1.card=2*I.card+13:=by omega
  have cast : (D.labels.1.card:ℝ)=2*(I.card:ℝ)+13:=by exact_mod_cast count
  have fluxes:=stokes T d
  change (∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)=∑ e∈D.labels.2,cost e at fluxes
  have all : (∑ f∈D.labels.1,pay T f)=(∑ e∈D.labels.2,cost e)-(77/100)*(13*Real.pi):=by
    simp only [pay,Finset.sum_sub_distrib,←Finset.mul_sum,fluxes,total,cast]
    norm_num [clusterRate]
  rw [all] at complement
  exact ⟨K,rows,card.trans hb.symm,by linarith only [required,complement,advance]⟩

theorem remainder_at {k : ℕ} {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (ring : RingAt k (hb:=hb) A B)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    ∃ K⊆row D 2,K.card=(positiveOwners d).card ∧ fanFloor k+2*Real.pi*(99/8+77/100)≤∑ f∈D.labels.1\K,pay T f :=
  remainder_of R M cap apart measured (ring full_checked) T pos

theorem remainder {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (ring : Ring (hb:=hb) A B)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    ∃ K⊆row D 2,K.card=(positiveOwners d).card ∧ ringFloor m+2*Real.pi*(99/8+77/100)≤∑ f∈D.labels.1\K,pay T f :=
  remainder_at R M cap apart measured ring T pos

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
