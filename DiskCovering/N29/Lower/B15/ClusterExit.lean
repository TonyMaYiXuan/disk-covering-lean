module

public import DiskCovering.N29.Lower.B15.ClusterPayment
public import DiskCovering.N29.Lower.B15.AnnularExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.B15.Classification.AnnularPrice AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- In the actual thirteen-SSO case all 11 or all 13 real shell sides
are paired. Group their neighboring faces before summing, then add the
unpaired SSO faces. The 13 original all-nonowner faces are spent once. -/
theorem at_most_twelve (checked : DiskCovering.N29.Lower.Classification.AnnularPrice.run paired15 owners owners turns 70=true)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (o : Outside D Q)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (counts : (row D 1).card=if Q.card=14 then P.size else P.size+2)
    (lim : (row D 1).card≤13) : (row D 1).card≤12 := by
  by_contra! high
  have thirteen : (row D 1).card=13 := by omega
  let F := D.labels.1
  let C := onBlock F Q
  let U := row D 1
  let V := Finset.univ.image (outerFace P)
  have pc := P.face_count
  have sizes : (P.size=11 ∨ P.size=13) ∧ C.card=13 := by
    rcases o with ⟨q,_⟩|⟨q,_⟩ <;> simp [q] at counts <;> dsimp only [C,F] <;> rw [q] at pc <;> omega
  have cycle := frame sizes.1
  have Fsize := D.incidences.face_count
  have F41 : F.card=41 := by dsimp [F];omega
  obtain ⟨a,pa⟩ := D.incidences.recurs.original_orientation M
  obtain ⟨S,rows,sc,necessary⟩ := rim_required paired15 70 (by norm_num [paired15,clusterSlope])
    checked M coarse hu (by omega) noOOO a pa
  have S15 : S.card=15 := sc.trans hb
  have subS : S⊆F := fun _ h => (Finset.mem_filter.mp (rows h)).1
  have subC : C⊆F := Finset.filter_subset _ _
  have subU : U⊆F := Finset.filter_subset _ _
  have zero (f) (m : f∈C) : (f∩positiveOwners d).card=0 := by
    have empty : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr
      (fun i hi => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp m).2 hi))
    rw [Finset.disjoint_iff_inter_eq_empty.mp empty,Finset.card_empty]
  have dis : Disjoint C U := Finset.disjoint_left.mpr (fun f c u => by
    have z:=zero f c
    have one := (Finset.mem_filter.mp u).2
    omega)
  have partition : C∪U=F\S := by
    apply Finset.eq_of_subset_of_card_le
    · intro f m
      obtain left|right := Finset.mem_union.mp m
      · refine Finset.mem_sdiff.mpr ⟨subC left,fun hs => ?_⟩
        have z:=zero f left
        have y:=(Finset.mem_filter.mp (rows hs)).2
        omega
      · refine Finset.mem_sdiff.mpr ⟨subU right,fun hs => ?_⟩
        have z:=(Finset.mem_filter.mp right).2
        have y:=(Finset.mem_filter.mp (rows hs)).2
        omega
    · have all := Finset.card_sdiff_add_card_eq_card subS
      rw [Finset.card_union_of_disjoint dis,sizes.2,show U.card=13 from thirteen]
      omega
  have subV : V⊆U := by
    intro f m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact row_one P A i
  have countV : V.card=P.size := by
    dsimp only [V]
    rw [Finset.card_image_of_injective _ (outer_injective P A cycle), Finset.card_univ, Fintype.card_fin]
  have remaining := Finset.card_sdiff_add_card_eq_card subV
  change (U\V).card+V.card=U.card at remaining
  rw [countV,show U.card=13 from thirteen] at remaining
  have toC : ∀ i∈(Finset.univ : Finset (Fin P.size)),P.inside i∈C := fun i _ => P.inside_mem i
  have val : (∑ f∈C,∑ i∈slots P f,pay a (outerFace P i))=∑ i,pay a (outerFace P i) :=
    Finset.sum_fiberwise_of_maps_to toC _
  have cardN : P.size=∑ f∈C,(slots P f).card := by
    simpa only [slots, Finset.card_univ, Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise
      (s:=Finset.univ) (t:=C) (f:=P.inside) (fun i _ => P.inside_mem i)
  have cardR : (∑ f∈C,((slots P f).card:ℝ))=(P.size:ℝ) := by exact_mod_cast cardN.symm
  have cluster := Finset.sum_le_sum (s:=C) (fun f h => cluster_cost P A M hu a pa cycle f h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,val,←Finset.sum_mul,cardR,
    Finset.sum_const,sizes.2] at cluster
  have sumV : (∑ f∈V,pay a f)=∑ i,pay a (outerFace P i) := Finset.sum_image (fun _ _ _ _ h => outer_injective P A cycle h)
  rw [←sumV] at cluster
  have other : (∑ f∈U\V,pay a f)≤((U\V).card:ℝ)*clusterSingle := by
    calc
      _ ≤ ∑ _f∈U\V,(clusterSingle:ℝ) := by
        apply Finset.sum_le_sum
        intro f m
        have u:= (Finset.mem_sdiff.mp m).1
        obtain ⟨i,im⟩ := Finset.card_pos.mp (show 0<(f∩positiveOwners d).card by
          rw [(Finset.mem_filter.mp u).2];decide)
        exact one_price a pa M hu (by norm_num [clusterRate]) cluster_single (subU u)
          (Finset.mem_inter.mp im).1 (Finset.mem_inter.mp im).2
      _ = _ := by simp
  have sumU := Finset.sum_sdiff (f:=pay a) subV
  change 2*Real.pi*((clusterSlope:ℝ)+clusterRate)+((positiveOwners d).card:ℝ)*clusterIntercept≤∑ f∈F\S,pay a f at necessary
  rw [hb,←partition,Finset.sum_union dis,←sumU] at necessary
  have remainingCount : (U\V).card = 13 - P.size := by omega
  rw [remainingCount] at other
  rcases sizes.1 with size|size
  all_goals
    rw [size] at cluster other
    norm_num [clusterSingle,clusterUnit,clusterRate,clusterSlope,clusterIntercept] at necessary cluster other
    linarith only [necessary,cluster,other,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
