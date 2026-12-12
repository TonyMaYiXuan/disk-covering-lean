module

public import DiskCovering.N29.Lower.B17.K11.Flux

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing ringDebit ringFace)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem no_ear_sum (D : PhysicalDiagram d mark r) (T : Original D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=11)
    (hn : n=29) (hb : (positiveOwners d).card=17) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (w : Slot→Fin n)
    (non : ∀ i,w i∉positiveOwners d) (faces : ∀ i,rimTriple D hb w i∈D.labels.1)
    (a : Orientation D.labels) :
    (∑ j,faceFlux D a T.x (shellFace T j))+(∑ i,faceFlux D a T.x (rimTriple D hb w i))=0 := by
  let A := onBlock D.labels.1 Q
  let B := Finset.univ.image (shellFace T)
  let C := Finset.univ.image (rimTriple D hb w)
  let O := positiveOwners d
  let o := ownerAt D hb
  have vQ (j) : T.v j∈Q := (Finset.mem_filter.mp (T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have qO (i) : i∈Q ↔ i∉O := by simp [full,O]
  have owns (i) : o i∈O := by
    change ownerAt D hb i ∈ positiveOwners d
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have pown (j) : T.o j∈O := T.labels.2.2.1 j
  have viewB (j) : (shellFace T j).filter (·∈Q)={T.v j,T.v (finRotate 11 j)} := by
    have h : T.o j∉Q := fun e => (qO _).mp e (pown j)
    simp [shellFace,Finset.filter_insert,Finset.filter_singleton,vQ,h]
  have viewC (i) : (rimTriple D hb w i).filter (·∈Q)={w i} := by
    change ({w i,o i,o (nextOwner i)}:Finset (Fin n)).filter _=_
    have first : w i ∈ Q := (qO _).mpr (non i)
    have second : o i ∉ Q := fun h => (qO _).mp h (owns i)
    have third : o (nextOwner i) ∉ Q := fun h => (qO _).mp h (owns _)
    simp only [Finset.filter_insert,Finset.filter_singleton,first,second,third,ite_true,ite_false]
    rfl
  have cs (i) : (rimTriple D hb w i).filter (·∈O)={o i,o (nextOwner i)} := by
    change ({w i,o i,o (nextOwner i)}:Finset (Fin n)).filter _=_
    have first : w i ∉ O := non i
    simp only [Finset.filter_insert,Finset.filter_singleton,first,owns,ite_true,ite_false]
  have Bpure : Function.Injective (shellFace T) := by
    intro i j e
    apply (show Function.Injective (fun i : Fin 11 => ({i,finRotate 11 i}:Finset (Fin 11))) by decide)
    apply Finset.image_injective T.labels.1
    simpa only [viewB,Finset.image_insert,Finset.image_singleton] using congrArg (fun t : Finset (Fin n) => t.filter (·∈Q)) e
  have Cpure : Function.Injective (rimTriple D hb w) := by
    intro i j e
    apply (show Function.Injective (fun i : Slot => ({i,nextOwner i}:Finset Slot)) by decide)
    apply Finset.image_injective (rim17 D hb).1
    simpa only [cs,Finset.image_insert,Finset.image_singleton,o] using congrArg (fun t : Finset (Fin n) => t.filter (·∈O)) e
  have AB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro f hf hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
    exact (qO _).mp ((Finset.mem_filter.mp hf).2 (by simp [shellFace])) (pown j)
  have AC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro f hf hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
    exact (qO _).mp ((Finset.mem_filter.mp hf).2 (by simp [rimTriple,o])) (owns j)
  have BC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro f fs fr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp fs
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp fr
    have diff := T.labels.1.ne ((show ∀ j : Fin 11,j≠finRotate 11 j by decide) j)
    have cap := congrArg (fun t : Finset (Fin n) => (t.filter (·∈Q)).card) eq
    change ((rimTriple D hb w i).filter (·∈Q)).card = ((shellFace T j).filter (·∈Q)).card at cap
    rw [viewC,viewB,Finset.card_singleton,Finset.card_pair diff] at cap
    omega
  have dis := Finset.disjoint_union_left.mpr ⟨AC,BC⟩
  have total : A∪B∪C=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      rcases Finset.mem_union.mp hf with left|right
      · rcases Finset.mem_union.mp left with g|b
        · exact (Finset.mem_filter.mp g).1
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp b; exact T.labels.2.2.2 j
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp right; exact faces i
    · have c := D.incidences.face_count
      have p := P.face_count
      change A.card+P.size+2=2*Q.card at p
      rw [Finset.card_union_of_disjoint dis,Finset.card_union_of_disjoint AB]
      dsimp only [B,C]
      rw [Finset.card_image_of_injective _ Bpure,Finset.card_image_of_injective _ Cpure]
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
  have coreZero : (∑ f∈A,faceFlux D a T.x f)=0 := Finset.sum_eq_zero (fun _ hf =>
    zero_on_core D a T.x (Finset.disjoint_left.mpr (fun i hi => (qO i).mp hi)) hf)
  have eq := telescope D a T.x
  rw [←total,Finset.sum_union dis,Finset.sum_union AB,coreZero,zero_add] at eq
  dsimp only [B,C] at eq
  rw [Finset.sum_image (fun _ _ _ _ h => Bpure h),Finset.sum_image (fun _ _ _ _ h => Cpure h)] at eq
  exact eq

def ringShellNet (a : Orientation D.labels) (T : MarkedRing D Q k) (i : Fin k) :=
  (cost 1:ℝ)+faceFlux D a T.x (ringFace T i)-ringDebit T i
def ringRimNet (a : Orientation D.labels) (T : MarkedRing D Q k) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) := (cost 0:ℝ)+faceFlux D a T.x (rimTriple D hb w i)-
      (adv:ℝ)*ownerTurn D hb i-ownerPay (length (scaled d (ownerAt D hb i)))

def shellNet (a : Orientation D.labels) (T : Original D Q) (i : Fin 11) :=
  (cost 1:ℝ)+faceFlux D a T.x (shellFace T i)-shellDebit T i
def rimNet (a : Orientation D.labels) (T : Original D Q) (hb : (positiveOwners d).card=17)
    (w : Slot→Fin n) (i : Slot) := (cost 0:ℝ)+faceFlux D a T.x (rimTriple D hb w i)-
      (adv:ℝ)*ownerTurn D hb i-ownerPay (length (scaled d (ownerAt D hb i)))

/-- On the actual original 28 annular faces, some individual marked chart
would have to violate its published tolerance. All global budgets, supplies,
and potential cancellation have already been discharged. -/
theorem no_ear_failed_face (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d)
    (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=11)
    (hn : n=29) (hb : (positiveOwners d).card=17) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (h : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (a : Orientation D.labels) :
    ∃ w : Slot→Fin n,(∀ i,w i∉positiveOwners d) ∧ (∀ i,rimTriple D hb w i∈D.labels.1) ∧
      ((∃ i,shellNet a T i < -(tol 1:ℝ)) ∨ ∃ i,rimNet a T hb w i < -(tol 0:ℝ)) := by
  obtain ⟨w,non,faces,_⟩ := rim_thirds_of_no_owner_face D hb h
  refine ⟨w,non,faces,?_⟩
  by_contra! ok
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ok.1 i)
  have O := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ok.2 i)
  simp only [shellNet,rimNet,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at S O
  have tel := no_ear_sum D T P hs hn hb q full w non faces a
  have qO : Disjoint Q (positiveOwners d) := Finset.disjoint_left.mpr (fun i hi => (Finset.mem_sdiff.mp (full ▸ hi)).2)
  have b := needed T.mass (qO.mono_left (Finset.filter_subset _ _))
  rw [←debits D T hb] at b
  have pay := mul_le_mul_of_nonneg_left (border_turn D hb L) (show 0≤(adv:ℝ) by norm_num [adv,advancePrice])
  have price := price_checks.2.2.2.1
  change (17:ℚ)*(cost 0+tol 0)+11*(cost 1+tol 1)+0*(cost 2+tol 2)+0*fixedCap ownerBox-
    (3141592/1000000)*(2*adv+demand)<0 at price
  have close : (17:ℝ)*((cost 0:ℝ)+tol 0)+11*((cost 1:ℝ)+tol 1)<
      (3141592/1000000)*(2*(adv:ℝ)+demand) := by
    have closeRat : (17:ℚ)*(cost 0+tol 0)+11*(cost 1+tol 1) <
        (3141592/1000000)*(2*adv+demand) := by linarith only [price]
    have castClose := Rat.cast_lt (K:=ℝ).mpr closeRat
    push_cast at castClose
    norm_num at castClose ⊢
    exact castClose
  have pi := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le
    (show 0≤2*(adv:ℝ)+demand by exact_mod_cast price_checks.2.2.1)
  norm_num at S O
  norm_num at pi close
  nlinarith only [close,pi,pay,tel,S,O,b]
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
