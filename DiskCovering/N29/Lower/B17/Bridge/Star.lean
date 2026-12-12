module

public import DiskCovering.N29.Lower.B17.Bridge.CornerPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (sqDist_pos vsmul vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.Classification.OriginalAngles Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

def Star (D : PhysicalDiagram d mark r) (z p : Fin n) : Prop :=
  ∀ A∈positiveOwners d,∀ B∈positiveOwners d,A≠B →
    ∀ (_L : ({z,p,A}:Finset (Fin n))∈D.labels.1) (_R : ({z,p,B}:Finset (Fin n))∈D.labels.1),
    let F := sideFaces D.labels.1 (positiveOwners d) z
    D.labels.1.filter (fun f => z∈f)=insert {z,p,A} (insert {z,p,B} F) ∧
    (∑ f∈F,corner d f z)=omega (scaled d p) (scaled d A) (scaled d z) (scaled d B)+
      corner d {z,p,A} A+corner d {z,p,B} B

/-- Subtract the angles of exactly the two original parent faces from the
full angle of the leaf. Both parent corners belong to the same two-leg
price used on the replacement chord. -/
theorem star (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {z p : Fin n}
    (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (mass : (sideFaces D.labels.1 (positiveOwners d) z).card+2=(neighbors D.labels.1 z).card) : Star D z p := by
  intro A ao B bo ab lf rf
  let O := positiveOwners d
  let side := sideFaces D.labels.1 O z
  let all := D.labels.1.filter (fun f => z∈f)
  let L : Finset (Fin n) := {z,p,A}
  let R : Finset (Fin n) := {z,p,B}
  have za : z≠A := fun e => zo (e.symm ▸ ao)
  have zb : z≠B := fun e => zo (e.symm ▸ bo)
  have pa : p≠A := fun e => po (e.symm ▸ ao)
  have pb : p≠B := fun e => po (e.symm ▸ bo)
  have lr : L≠R := by
    intro e
    have m : A∈R := e ▸ (by simp [L] : A∈L)
    simp [R,za.symm,pa.symm,ab] at m
  have exclusion (v : Fin n) : ({z,p,v}:Finset (Fin n))∉side := by
    intro h
    exact po ((Finset.mem_filter.mp h).2.2 (Finset.mem_erase.mpr ⟨zp.symm,by simp⟩))
  have left : L∉side := exclusion A
  have right : R∉side := exclusion B
  have left' : L∉insert R side := by simp [lr,left]
  have sub : insert L (insert R side)⊆all := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨lf,by simp [L]⟩,?_⟩
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨rf,by simp [R]⟩,?_⟩
    intro f hf;obtain ⟨h,zf,_⟩ := Finset.mem_filter.mp hf;exact Finset.mem_filter.mpr ⟨h,zf⟩
  have degree := (original_degree D zo).2
  have exactSet : all=insert L (insert R side) := (Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem left',Finset.card_insert_of_notMem right]
    change all.card=(neighbors D.labels.1 z).card at degree
    change side.card+2=(neighbors D.labels.1 z).card at mass;omega)).symm
  refine ⟨exactSet,?_⟩
  have original := DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z zo
  change (∑ f∈all,corner d f z)=2*Real.pi at original
  rw [exactSet,Finset.sum_insert left',Finset.sum_insert right] at original
  have triple (k : Fin n) (zk : z≠k) (pk : p≠k) (m : ({z,p,k}:Finset (Fin n))∈D.labels.1) :
      corner d {z,p,k} z+corner d {z,p,k} p+corner d {z,p,k} k=Real.pi := by
    have faces := DiskCovering.N29.Lower.Classification.OriginalAngles.face D M m
    simp only [Finset.sum_insert (show z∉({p,k}:Finset (Fin n)) by simp [zp,zk]),
      Finset.sum_insert (show p∉({k}:Finset (Fin n)) by simpa using pk),Finset.sum_singleton] at faces
    linarith only [faces]
  have leftFace := triple A za pa lf
  have rightFace := triple B zb pb rf
  have phi (i j : Fin n) (ip : i≠p) (jp : j≠p) :
      angle (vsub (scaled d i) (scaled d p)) (vsub (scaled d j) (scaled d p))=
        angle (vsub (d i) (d p)) (vsub (d j) (d p)) := by
    have disp (k : Fin n) : vsub (scaled d k) (scaled d p)=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (vsub (d k) (d p)) := by
      ext <;> dsimp [scaled,vsub,vsmul] <;> ring
    rw [disp,disp]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul (by norm_num [B18.Classification.Eighteen.Chord.q]) (by norm_num [B18.Classification.Eighteen.Chord.q])
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne ip))) (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne jp)))
  have lp : corner d L p=angle (vsub (d A) (d p)) (vsub (d z) (d p)) := by
    have same : L={p,A,z} := by ext i;simp [L];tauto
    rw [same];exact corner_three d pa zp.symm za.symm
  have rp : corner d R p=angle (vsub (d z) (d p)) (vsub (d B) (d p)) := by
    have same : R={p,z,B} := by ext i;simp [R];tauto
    rw [same];exact corner_three d zp.symm pb zb
  have angles : omega (scaled d p) (scaled d A) (scaled d z) (scaled d B)=corner d L p+corner d R p := by
    rw [omega,phi A z pa.symm zp,phi z B zp pb.symm,lp,rp]
  change corner d L z+corner d L p+corner d L A=Real.pi at leftFace
  change corner d R z+corner d R p+corner d R B=Real.pi at rightFace
  change (∑ f∈side,corner d f z)=_+corner d L A+corner d R B
  rw [angles]
  linarith only [original,leftFace,rightFace]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
