module

public import DiskCovering.N29.Lower.B16.Sole.FanPrice
public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
public import DiskCovering.N29.Lower.B16.Sole.NineSum

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open B17.Fan.B17Unit22.FanLedger (eta price)
open B17.K10.Classification.SeventeenTen.FanLength (slope)
open B15.Classification.AnnularPrice.Cluster (charged aggregate_at)
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

/-- Price all true retained faces in one scaled disk. Each support triangle
in the perimeter sum is an SOO from the same filled complex. -/
theorem balance (A : Full D Q v o) (B : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (size : P.size=12) (q13 : Q.card=13) (hn : n=29) :
    (∑ i,debit A hb T i)+2*(price:ℝ)*Real.pi≤12*(13/10+(seam:ℝ)) := by
  let F:=D.labels.1
  let S:=Finset.univ.image (triangle A hb)
  let owner:=ownerAt D hb
  let wedge:=fun i : O=>cross (pointAt D hb i) (pointAt D hb (i+1))/2
  have inj : Function.Injective (triangle A hb):=A.distinctRim.comp (slot hb).injective
  have nS : S.card=16 := by
    change (Finset.univ.image (triangle A hb)).card = 16
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have clip (i : O) : triangle A hb i\positiveOwners d={apex A hb i} ∧
      triangle A hb i∩positiveOwners d={owner i,owner (i+1)}:=by
    have oz (k : O) : owner k∈positiveOwners d:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have non:=outside A B (hb:=hb) i
    rw [(actual A i).1];constructor <;> ext z <;>
      simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,owner] at * <;> grind
  have sub : S⊆row D 2:=by
    intro f h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨(actual A i).2,by rw [(clip i).2];simp [owner,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ j : O,j≠j+1) i)]⟩
  have cut : S⊆F:=fun _ h=>(Finset.mem_filter.mp (sub h)).1
  have sumId (f : Finset (Fin n)→ℝ) : (∑ i,f (triangle A hb i))=∑ h∈S,f h:=(Finset.sum_image inj.injOn).symm
  have sep:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.remaining P B size q13 hn hb T eta sub (nS.trans hb.symm)
  have capAll:=aggregate_at P tariff B M cap T pos (size.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12)
  have fc:=P.face_count
  have pc : (onBlock D.labels.1 Q).card=12:=by omega
  have ceiling : (∑ f∈F\S,charged eta T f)≤12*(13/10+(seam:ℝ)):=by
    rw [sep]
    change (∑ f∈onBlock D.labels.1 Q,area T d f)+(∑ i,charged eta T (B15.Classification.AnnularPrice.Cluster.outerFace P i))≤_
    change (∑ f∈onBlock D.labels.1 Q,area T d f)+(∑ i,charged eta T (B15.Classification.AnnularPrice.Cluster.outerFace P i))≤
      ((onBlock D.labels.1 Q).card:ℝ)*(13/10)+(P.size:ℝ)*(seam:ℝ) at capAll
    have sizeReal : (P.size : ℝ) = 12 := by exact_mod_cast size
    rw [pc,sizeReal] at capAll
    push_cast at capAll
    linarith only [capAll]
  have ang (i : O) : corner d (triangle A hb i) (apex A hb i)=Real.pi-ownerAngle d (triangle A hb i):=by
    have total:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (actual A (hb := hb) i).2
    have split : (∑ z∈triangle A hb i\positiveOwners d,corner d (triangle A hb i) z)+ownerAngle d (triangle A hb i)=Real.pi:=by
      rw [ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter];exact total
    rw [(clip i).1,Finset.sum_singleton] at split;linarith
  have wSum : (∑ i,wedge i)=∑ ij∈D.labels.2,cross (p d ij.1) (p d ij.2)/2:=by
    rw [(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image (fun _ _ _ _ h=>(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h))]
    rfl
  have st:=stokes T d
  have ac:=Finset.sum_sdiff (f:=area T d) cut
  have totalAng:=DiskCovering.N29.Lower.Classification.OriginalArea.owner_total (D:=D) M
  have sizeF:=D.incidences.face_count
  have nF : F.card=40:=by change D.labels.1.card=40;omega
  have nI:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
  rw [Finset.card_univ,Fintype.card_fin] at nI
  have inside : (Finset.univ\positiveOwners d).card=13:=by omega
  change (∑ f∈F,ownerAngle d f)=((F.card:ℝ)-2*((Finset.univ\positiveOwners d).card:ℝ))*Real.pi at totalAng
  rw [nF,inside] at totalAng
  have total : (∑ f∈F,ownerAngle d f)=14*Real.pi:=by norm_num at totalAng;exact totalAng
  have oa:=Finset.sum_sdiff (f:=ownerAngle d) cut
  have turns:=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.rim_turns D hb M
  have paid:=mul_le_mul_of_nonneg_left turns (by norm_num [B17.K10.Classification.SeventeenTen.FanLength.slope] : (0:ℝ)≤B17.K10.Classification.SeventeenTen.FanLength.slope)
  have rewriteCost (i : O) : debit A hb T i=wedge i-area T d (triangle A hb i)-(B17.K10.Classification.SeventeenTen.FanLength.slope:ℝ)*DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i-
      (eta:ℝ)*(Real.pi-ownerAngle d (triangle A hb i)):=by unfold debit;rw [ang i]
  simp only [rewriteCost,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    wSum,←st,sumId] 
  unfold charged at ceiling
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at ceiling
  norm_num [B17.K10.Classification.SeventeenTen.FanLength.slope,eta,B17.Fan.B17Unit22.FanLedger.price] at paid ceiling ⊢
  change (∑ f∈F\S,area T d f)+(∑ f∈S,area T d f)=∑ f∈D.labels.1,area T d f at ac
  linarith only [ac,oa,total,paid,ceiling]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
