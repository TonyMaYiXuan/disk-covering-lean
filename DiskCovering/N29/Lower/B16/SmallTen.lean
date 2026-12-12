module

public import DiskCovering.N29.Lower.B16.SmallEleven
public import DiskCovering.N29.Lower.B15.ClusterPayment
meta import DiskCovering.N29.Lower.B16.SmallEleven
meta import DiskCovering.N29.Lower.B15.ClusterPayment

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (owners rim_required turns)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ten16_checked : DiskCovering.N29.Lower.Classification.AnnularPrice.run ten16 owners owners turns 42=true := by native_decide

private def smallTariff : Tariff where
  rate := ten16.rate
  unit := tenUnit
  nonnegative := by norm_num [ten16]
  upper b _ lo hi := by
    have inside : Exact.Interval.Contains ⟨0,11/7⟩ _ := ⟨by simpa using lo,by push_cast;linarith only [hi,Real.pi_lt_d6]⟩
    apply DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster.run_sound 24 inside lo hi
    cases b
    · exact ten16_one
    · exact ten16_two

private theorem ten_frame : Frame 10 := by unfold Frame Function.Injective;native_decide

/-- Ten real outer shell faces are paired to their incident inner faces
on the same 28-centre complex, with either one or two shell edges charged
at each adjacent inner triangle. This pays all twelve central triangles. -/
theorem small16_ten {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=28) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=10) (hq : Q.card=12)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : False := by
  let C := onBlock D.labels.1 Q
  let U := Finset.univ.image (outerFace P)
  have pc := P.face_count
  have fc := D.incidences.face_count
  have central : C.card=12 := by dsimp [C];omega
  have total : D.labels.1.card=38 := by omega
  have cycle : Frame P.size := hs.symm ▸ ten_frame
  have inj := outer_injective P A cycle
  have u10 : U.card=10 := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,hs]
  obtain ⟨a,pa⟩ := D.incidences.recurs.original_orientation M
  obtain ⟨S,rows,sc,necessary⟩ := rim_required ten16 42 (by norm_num [ten16])
    ten16_checked M coarse hu (by omega) none a pa
  have c0 {f : Finset (Fin n)} (hf : f∈C) : Disjoint f (positiveOwners d) :=
    Finset.disjoint_left.mpr (fun j h => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp hf).2 h))
  have zero {f : Finset (Fin n)} (hf : f∈C) : (f∩positiveOwners d).card=0 := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp (c0 hf),Finset.card_empty]
  have ur {f : Finset (Fin n)} (hf : f∈U) : f∈row D 1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact row_one P A j
  have dis : Disjoint C U := Finset.disjoint_left.mpr (fun f c u => by
    have w:=zero c;have v:=(Finset.mem_filter.mp (ur u)).2;omega)
  have subS : S⊆D.labels.1 := fun f h => (Finset.mem_filter.mp (rows h)).1
  have part : C∪U=D.labels.1\S := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      rcases Finset.mem_union.mp h with c|u
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp c).1,fun h => ?_⟩
        have w := zero c;have v := (Finset.mem_filter.mp (rows h)).2;omega
      · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (ur u)).1,fun h => ?_⟩
        have w := (Finset.mem_filter.mp (ur u)).2;have v := (Finset.mem_filter.mp (rows h)).2;omega
    · have tally := Finset.card_sdiff_add_card_eq_card subS
      rw [Finset.card_union_of_disjoint dis,central,u10]
      omega
  have body : (∑ f∈C,charged ten16.rate a f)=∑ f∈C,area a d f := by
    apply Finset.sum_congr rfl
    intro f hf
    simp [charged,ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp (c0 hf)]
  have edgeSum : (∑ f∈U,charged ten16.rate a f)=∑ i,charged ten16.rate a (outerFace P i) :=
    Finset.sum_image (fun _ _ _ _ e => inj e)
  have pair := aggregate_at P smallTariff A M hu a pa cycle
  change (∑ f∈C,area a d f)+(∑ i,charged ten16.rate a (outerFace P i))≤
      (C.card:ℝ)*(13/10)+(P.size:ℝ)*tenUnit at pair
  change 2*Real.pi*((ten16.slope:ℝ)+ten16.rate)+((positiveOwners d).card:ℝ)*ten16.intercept≤
      ∑ f∈D.labels.1\S,charged ten16.rate a f at necessary
  rw [hb,←part,Finset.sum_union dis,body,edgeSum] at necessary
  have price : (P.size : ℝ) * (tenUnit : ℝ) = 10 * (tenUnit : ℝ) := by rw [hs]; norm_num
  rw [central, price] at pair
  norm_num [ten16,tenUnit] at necessary pair
  linarith only [necessary,pair,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B16.Classification.AnnularPrice
