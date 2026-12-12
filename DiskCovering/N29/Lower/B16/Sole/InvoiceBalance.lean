module

public import DiskCovering.N29.Lower.B16.Sole.Tariff
public import DiskCovering.N29.Lower.B16.Sole.FanLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (cross)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

/-- A single directed physical SOO edge at the length scale of the central surface. -/
def step (A : Full D Q v o) (hb : (positiveOwners d).card=16) (s : ℝ) (T : Orientation D.labels) (i : O) : ℝ :=
  s^2*(cross (d (ownerAt D hb i)) (d (ownerAt D hb (i+1)))/2)-DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (triangle A hb i)-
    (213/20)*DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i-(13/20)*corner d (triangle A hb i) (apex A hb i)

theorem balance (A : Full D Q v o) (B : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (M : CappedMinimum 29 n r d)
    (s : ℝ) (T : Orientation D.labels) (size : m=12) (sz : P.size=12) (q13 : Q.card=13) (hn : n=29) :
    113/5*Real.pi+(∑ i,step A hb s T i)≤DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.net D Q s T := by
  let F:=D.labels.1
  let S:=Finset.univ.image (triangle A hb)
  let owner:=ownerAt D hb
  let wedge:=fun i : O=>s^2*(cross (d (owner i)) (d (owner (i+1)))/2)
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
  have part:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.partition P B sz q13 hn hb sub (nS.trans hb.symm)
  rw [DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central.actualRows A B hb P size sz] at part
  let G:=DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts.F D Q
  let U:=row D 1
  have clear {f} (mem : f∈G) : f∩positiveOwners d=∅:=Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_left.mpr (fun _ fm=>Finset.disjoint_left.mp B.nonowners ((Finset.mem_filter.mp mem).2 fm)))
  have dis : Disjoint G U:=Finset.disjoint_left.mpr (fun f g u=>by
    have one:=(Finset.mem_filter.mp u).2
    rw [clear g,Finset.card_empty] at one;omega)
  have sumRest (f : Finset (Fin n)→ℝ) : (∑ h∈F\S,f h)=(∑ h∈G,f h)+(∑ h∈U,f h):=by
    rw [←part,Finset.sum_union dis]
  have zeroAng : (∑ f∈G,ownerAngle d f)=0:=Finset.sum_eq_zero (fun f h=>by simp [ownerAngle,clear h])
  have ang (i : O) : corner d (triangle A hb i) (apex A hb i)=Real.pi-ownerAngle d (triangle A hb i):=by
    have total:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M (actual A (hb := hb) i).2
    have split : (∑ z∈triangle A hb i\positiveOwners d,corner d (triangle A hb i) z)+ownerAngle d (triangle A hb i)=Real.pi:=by
      rw [ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter];exact total
    rw [(clip i).1,Finset.sum_singleton] at split;linarith
  have wRaw : (∑ i : O,cross (d (owner i)) (d (owner (i+1)))/2)=∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2:=by
    rw [(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2,Finset.sum_image (fun _ _ _ _ h=>(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1 (congrArg Prod.fst h))]
    rfl
  have wSum : (∑ i,wedge i)=∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f := by
    simp only [wedge,DiskCovering.N29.Lower.Classification.OriginalScaled.value,←Finset.mul_sum,wRaw]
    change _ = s^2 * (∑ f ∈ D.labels.1,raw T d f)
    rw [raw_stokes]
  have ac:=Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d) cut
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
  rw [sumRest,zeroAng,zero_add] at oa
  rw [sumRest] at ac
  have each (i : O) : step A hb s T i=wedge i-DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (triangle A hb i)-
      (213/20)*DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i-(13/20)*(Real.pi-ownerAngle d (triangle A hb i)):=by
    unfold step;rw [ang i]
  change _≤(∑ f∈G,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f)+∑ f∈U,(DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f-(13/20)*ownerAngle d f)
  simp only [each,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,wSum,sumId]
  linarith only [turns,ac,oa,total]

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
