module

public import DiskCovering.N29.Lower.B16.Ear.TenBondEdges
meta import DiskCovering.N29.Lower.B16.Ear.TenBondEdges

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed η)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

theorem no_slots (H : Observed D Q hb P i R) (ten : P.size=10) {f : Finset (Fin n)}
    (hf : f∈onBlock D.labels.1 Q) (hi : 1<(incid H f).card) : slots P f=∅ := by
  have frame : Frame P.size:=by rw [ten];unfold Frame Function.Injective;native_decide
  apply Finset.eq_empty_iff_forall_notMem.mpr;intro s sm
  obtain ⟨j,jm⟩:=Finset.card_pos.mp (show 0<(incid H f).card by omega)
  have one:=(deep_slot H frame f hf jm).2 s sm
  rw [one,Finset.card_singleton] at hi;omega

theorem local_bound (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (ten : P.size=10) (H : Observed D Q hb P i R)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin n)}
    (mf : f∈onBlock D.labels.1 Q) :
    area T d f+(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path.rate:ℝ)*starCharge H Finset.univ f+(∑ s∈slots P f,charged η T (outerFace P s))+
      adjustment H f+(if f=tripleFace H then (saving:ℝ) else 0)≤(ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path Finset.univ (kind H f):ℝ) := by
  let U:=incid H f
  have hf:=(Finset.mem_filter.mp mf).1
  have mark : markedSites H Finset.univ f=U:=Finset.univ_inter _
  have ktype : (kind H f).1=U:=rfl
  by_cases isTri : f=tripleFace H
  · subst f
    have full : U=Finset.univ:=marks_triple H
    have three : U.card=3:=by rw [full];decide
    have empty:=no_slots H ten mf (show 1<U.card by omega)
    have tri:=charge ddd_checked M cap T pos hf (a:=H.site 0) (b:=H.site 1) (c:=H.site 2)
      (by simp [tripleFace]) (by simp [tripleFace]) (by simp [tripleFace]) (H.injective.ne (by decide))
      (H.injective.ne (by decide)) (H.injective.ne (by decide))
    have angles:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M hf
    have star : starCharge H Finset.univ (tripleFace H)=Real.pi:=by
      unfold starCharge;rw [mark,full]
      rw [←angles];simp [tripleFace,Fin.sum_univ_succ,H.injective.ne (by decide : (0:Fin 3)≠1),
        H.injective.ne (by decide : (1:Fin 3)≠2),H.injective.ne (by decide : (0:Fin 3)≠2)]
    have piU : Real.pi≤(DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp:ℝ):=by norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp];linarith only [Real.pi_lt_d6]
    rw [empty,Finset.sum_empty,add_zero,star,ite_eq_left rfl]
    simp only [adjustment,marks_triple,kinds.2.2]
    have bill : ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path Finset.univ (kind H (tripleFace H))=13/10+DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path.rate*DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.piUp:=by
      simp [ceilingFor,kind,marks_triple]
    rw [bill];push_cast
    norm_num [ddd] at tri
    norm_num [extra,mass,saving,delta,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path,Fin.sum_univ_succ]
    linarith only [tri,piU]
  rw [ite_eq_right isTri,add_zero]
  by_cases small : U.card<2
  · have zero : adjustment H f=0:=by
      unfold adjustment;rw [ite_eq_right isTri,kinds.1 U small,Finset.sum_empty,sub_zero]
    rw [zero,add_zero]
    exact local_at DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path_valid A M cap ten H Finset.univ T pos mf
  have notU : U≠Finset.univ:=fun z=>isTri ((triple_iff H hf).mp z)
  have bound : U.card<3:=by
    have atMost : U.card≤3:=by simpa using Finset.card_le_univ U
    exact lt_of_le_of_ne atMost (fun k=>notU (Finset.eq_univ_of_card U (by simpa using k)))
  obtain ⟨j,marks,ed⟩:=kinds.2.1 U (by omega)
  let x:=H.site j;let y:=H.site (j+1)
  have diff : j≠j+1:=((show ∀ j:Fin 3,j≠j+1 by decide) j)
  have xy : x≠y:=H.injective.ne diff
  have xm : x∈f:=(Finset.mem_filter.mp (marks.symm ▸ Finset.mem_insert_self j {j+1} : j∈U)).2
  have ym : y∈f:=(Finset.mem_filter.mp (marks.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _) : j+1∈U)).2
  have sz:=(D.incidences.faces _ hf).1
  have included : ({x,y}:Finset (Fin n))⊆f :=
    Finset.insert_subset_iff.mpr ⟨xm,Finset.singleton_subset_iff.mpr ym⟩
  have card:=Finset.card_sdiff_add_card_eq_card included
  rw [Finset.card_pair xy,sz] at card
  obtain ⟨z,one⟩:=Finset.card_eq_one.mp (show (f\{x,y}).card=1 by omega)
  have zm:=Finset.mem_sdiff.mp (one.symm ▸ Finset.mem_singleton_self z : z∈f\{x,y})
  have nz : z≠x ∧ z≠y:=by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using zm.2
  have fee:=charge dds_checked M cap T pos hf xm ym zm.1 xy nz.1.symm nz.2.symm
  have empty:=no_slots H ten mf (show 1<U.card by omega)
  have star : starCharge H Finset.univ f=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x+DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f y:=by
    unfold starCharge;rw [mark,marks];simp [diff,x,y]
  have bill : ceilingFor DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path Finset.univ (kind H f)=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path.double:=by
    simp [ceilingFor,ktype,marks,diff]
  have assign : adjustment H f=extra H j:=by unfold adjustment;rw [ed,Finset.sum_singleton,ite_eq_right isTri,sub_zero]
  rw [star,empty,Finset.sum_empty,add_zero,assign,bill]
  norm_num [dds] at fee
  norm_num [extra,mass,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve.path,delta];dsimp only [x,y] at fee ⊢
  linarith only [fee]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
