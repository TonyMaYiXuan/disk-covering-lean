module

public import DiskCovering.N29.Lower.B17.ThreeEarsWalk

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length sqNorm)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea Exact.Interval
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear SeventeenEleven.Ear.Compound
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

/-- The common center is taken from the original ear face. -/
theorem skip (data : OwnerRadii D hb) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Slot}
    (actual : i∈origins D hb) :
    let Z := fun k => scaled d (ownerAt D hb k)
    let g := ownerTurn D hb i+ownerTurn D hb (i+1)
    Geometry.Basic.SignedAngle.value (Z i) (Z (i+2))=g ∧ g≤Real.arcsin (1/length (Z i))+Real.arcsin (1/length (Z (i+2))) := by
  let Z := fun k => scaled d (ownerAt D hb k)
  let o := ownerAt D hb
  have oi := (rim17 D hb).1
  have gen := (Finset.mem_filter.mp actual).2
  have set : triangle D hb i=({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by
    simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel]
  have m : ({o i,o (i+1),o (i+2)}:Finset (Fin n))∈D.labels.1 := set ▸ gen
  have neq := (by decide : ∀ i : Slot,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
  obtain ⟨w,e1,e2,leg⟩ := K11.Classification.SeventeenEleven.Domain.circle L cap m (i:=o i) (j:=o (i+1)) (k:=o (i+2))
    (by simp) (by simp) (by simp) (oi.ne neq.1) (oi.ne neq.2.1) (oi.ne neq.2.2)
  have large (j : Slot) : 1<length (Z j) := by
    linarith only [radius_large data j]
  have left : sqDist w (Z i)≤(1:ℝ)^2 := by simpa using leg
  have mid : sqDist w (Z (i+1))≤(1:ℝ)^2 := by simpa using e1 ▸ leg
  have right : sqDist w (Z (i+2))≤(1:ℝ)^2 := by simpa using e2 ▸ leg
  have dot (j : Slot) (v : sqDist w (Z j)≤(1:ℝ)^2) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (by norm_num : 0≤(1:ℝ)) (large j) v
  have wp : 0<Geometry.Basic.dot w w := by simpa [Geometry.Basic.dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos (dot i left)
  have chain := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) (dot _ mid) (dot _ right)
  have center := Geometry.Basic.SignedAngle.value_add_of_halfPlane (dot i left) wp (dot _ right)
  have a := (owner_step_of_large D L cap hb large i).2.1
  have b := (owner_step_of_large D L cap hb large (i+1)).2.1
  change Geometry.Basic.SignedAngle.value (Z i) (Z (i+1))=ownerTurn D hb i at a
  change Geometry.Basic.SignedAngle.value (Z (i+1)) (Z (i+1+1))=ownerTurn D hb (i+1) at b
  rw [show i+1+1=i+2 by abel] at b
  have l := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large i) left
  have r := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (large _) right
  have pl := le_abs_self (Geometry.Basic.SignedAngle.value (Z i) w)
  have pr := le_abs_self (Geometry.Basic.SignedAngle.value w (Z (i+2)))
  rw [Geometry.Basic.SignedAngle.abs_value] at pl
  rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm w _] at pr
  exact ⟨by linarith only [chain,a,b],by linarith only [l,r,pl,pr,center,chain,a,b]⟩

theorem at_most_two (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n≤29) :
    (origins D hb).card≤2 := by
  by_contra! many
  obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq (show 3≤(origins D hb).card by omega)
  have separated (i : Slot) (ii : i∈S) : i+1∉S := by
    intro ne
    have yes := (Finset.mem_filter.mp (sub ne)).2
    have z := (by decide : ∀ i : Slot,i+1≠i+3 ∧ i+3≠i ∧ i+3≠i+2) i
    let o := ownerAt D hb
    have keys : triangle D hb (i+1)=({o (i+1),o (i+2),o (i+3)}:Finset (Fin n)) := by
      simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel,show i+2+1=i+3 by abel]
    have tri := keys ▸ yes
    have actual : o (i+3)∈neighbors D.labels.1 (o (i+1)) :=
      adjacent_of_face tri ((rim17 D hb).1.ne z.1) (by simp) (by simp)
    rcases isolated_tip D (sub ii) _ actual with a|c
    · exact z.2.1 ((rim17 D hb).1 a)
    · exact z.2.2 (by simpa [nextOwner,tip,show i+1+1=i+2 by abel] using (rim17 D hb).1 c)
  obtain ⟨a,good⟩ := schedules S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩) separated
  let o := ownerAt D hb
  let Z := fun k => scaled d (o k)
  let R := fun k => length (Z k)
  let δ := ownerTurn D hb
  let v := fun i j : Slot => cross (Z i) (Z j)/2
  let old := fun i : Slot => v i (i+1)
  let g := fun i : Slot => ∑ t∈tile S i,δ t
  let A := fun i : Slot => v i (next S i)
  have data := owner_radii D hb M coarse cap
  choose bin hit using (fun i : Slot => cover (data i))
  have pos (i : Slot) : 0≤δ i := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have ne (i : Slot) : i≠i+1 := (by decide : ∀ i : Slot,i≠i+1) i
  have bound (i : Slot) :
      (rate:ℝ)*g i+(weight (decide (i∈S)) (bin i) (bin (next S i)):ℝ)/10000≤A i := by
    by_cases m : i∈S
    · have want := skip data M cap (sub m)
      have sum : g i=δ i+δ (i+1) := by simp [g,tile,m,ne]
      have s : next S i=i+2 := by simp [next,m]
      have h := physical_edge (b:=true) (hit i) (hit (i+2)) (add_nonneg (pos i) (pos (i+1))) want.2
      have angle : Geometry.Basic.SignedAngle.value (Z i) (Z (i+2))=δ i+δ (i+1) := want.1
      simp only [A,v,s,decide_eq_true m,sum,Geometry.Basic.SignedAngle.cross_value,angle]
      change (rate:ℝ)*(δ i+δ (i+1))+(weight true (bin i) (bin (i+2)):ℝ)/10000≤
        R i*R (i+2)*Real.sin (δ i+δ (i+1))/2
      change _≤R i*R (i+2)/2*Real.sin (δ i+δ (i+1)) at h
      linarith only [h]
    · obtain ⟨_,ang,lim⟩ := owner_step_of_large D M cap hb (fun k => by linarith only [radius_large data k]) i
      have h := physical_edge (b:=false) (hit i) (hit (i+1)) (pos i) lim
      change Geometry.Basic.SignedAngle.value (Z i) (Z (i+1))=δ i at ang
      simp only [A,v,next,ite_eq_right m,show decide (i∈S)=false by simp [m],g,tile,Finset.sum_singleton,Geometry.Basic.SignedAngle.cross_value,ang]
      change (rate:ℝ)*δ i+(weight false (bin i) (bin (i+1)):ℝ)/10000≤R i*R (i+1)*Real.sin (δ i)/2
      change _≤R i*R (i+1)/2*Real.sin (δ i) at h
      linarith only [h]
  have turn : (∑ j : Fin 14,g (walk S a j.val))=∑ i,δ i := tile_sum good δ
  have lower := path (fun j => decide (walk S a j.val∈S)) (remains S a) (fun j => bin (walk S a j.val))
    good.2.2.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
    (fun j => g (walk S a j.val)) (fun j => A (walk S a j.val)) (turn.symm ▸ border_turn D hb M)
    (fun j => bound (walk S a j.val))
  obtain ⟨ori,orient⟩ := D.incidences.recurs.original_orientation M
  let cost := fun i => DiskCovering.N29.Lower.Classification.OriginalArea.area ori d (triangle D hb i)
  have surgery (i : Slot) : A i+(if i∈S then cost i else 0)=∑ k∈tile S i,old k := by
    by_cases m : i∈S
    · have set : triangle D hb i=({o i,o (i+1),o (i+2)}:Finset (Fin n)) := by
        simp [triangle,start,tip,nextOwner,o,show i+1+1=i+2 by abel]
      have row := set ▸ (Finset.mem_filter.mp (sub m)).2
      have adjacent := (by decide : ∀ i : Slot,i≠i+2 ∧ i+1≠i+2) i
      have rim : (o i,o (i+1))∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have cut := rim_area ori orient ((rim17 D hb).1.ne (ne i)) ((rim17 D hb).1.ne adjacent.1) ((rim17 D hb).1.ne adjacent.2) rim row
      have reverse : cross (Z (i+2)) (Z i)= -cross (Z i) (Z (i+2)) := by dsimp [cross];ring
      change DiskCovering.N29.Lower.Classification.OriginalArea.area ori d ({o i,o (i+1),o (i+2)}:Finset (Fin n))=
        (cross (Z i) (Z (i+1))+cross (Z (i+1)) (Z (i+2))+cross (Z (i+2)) (Z i))/2 at cut
      have distinct : i∉({i+1}:Finset Slot) := fun hit => ne i (Finset.mem_singleton.mp hit)
      simp only [A,v,next,m,ite_true,cost,set,cut,tile,Finset.sum_insert distinct,
        Finset.sum_singleton,old,show i+1+1=i+2 by abel]
      change cross (Z i) (Z (i+2))/2+(cross (Z i) (Z (i+1))+cross (Z (i+1)) (Z (i+2))+cross (Z (i+2)) (Z i))/2=_
      rw [reverse];ring
    · simp [A,old,next,tile,m]
  have total : (∑ k : Fin 14, (A (walk S a k.val)+(if walk S a k.val∈S then cost (walk S a k.val) else 0)))=
      ∑ k : Fin 14,∑ i∈tile S (walk S a k.val),old i := Finset.sum_congr rfl (fun j _ => surgery (walk S a j.val))
  rw [Finset.sum_add_distrib,marked_sum good cost,tile_sum good old] at total
  let F := D.labels.1
  let U := S.image (triangle D hb)
  have subset : U⊆F := by
    intro f mem;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp mem;exact (Finset.mem_filter.mp (sub hi)).2
  have distinct : Function.Injective (triangle D hb) := (Finset.image_injective (rim17 D hb).1).comp (by decide : Function.Injective start)
  have su : U.card=3 := (Finset.card_image_of_injective S distinct).trans sz
  have gone : (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalArea.area ori d f)=∑ i∈S,cost i := Finset.sum_image distinct.injOn
  have incid := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at incid
  have rest := Finset.card_sdiff_add_card_eq_card subset
  have size : (F\U).card≤36 := by omega
  have count : ((F\U).card:ℝ)≤36 := by exact_mod_cast size
  have upper := Finset.sum_le_sum (s:=F\U) (fun f m => DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap ori orient M cap (Finset.mem_sdiff.mp m).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have all := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalArea.area ori d) subset
  rw [gone,DiskCovering.N29.Lower.Classification.OriginalArea.stokes] at all
  let V := fun t : Fin n×Fin n => cross (scaled d t.1) (scaled d t.2)/2
  have oo : (∑ k,old k)=∑ e∈D.labels.2,V e := by
    rw [(rim17 D hb).2.2,Finset.sum_image]
    · rfl
    · intro k _ t _ eq;exact (rim17 D hb).1 (congrArg Prod.fst eq)
  change _=∑ e∈D.labels.2,V e at all
  rw [←oo] at all
  linarith only [all,total,upper,count,lower]

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
