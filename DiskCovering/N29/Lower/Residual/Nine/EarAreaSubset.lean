module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaAccounting

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {marking : Fin n→Rim} {A : PhysicalDiagram d marking r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

theorem measured (K : Canonical B) (loss : ℚ) (hn : n=29) (T : Orientation A.labels)
    (budget : ∀ F : FaceSet n,F⊆A.labels.1 → (∑ g∈F,raw T d g)≤F.card*(faceCap:ℝ)*r^2 ∧
      (F.card*(faceCap:ℝ)-(loss:ℝ))*r^2≤∑ g∈F,raw T d g)
    (valid : accounting K.w) : Measured K loss := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w
  let R:=Finset.univ.image (f K t)
  let G:=A.labels.1\R
  let N:=Finset.univ.image (fun j : S => f K t (tailSlot j))
  have tail : Function.Injective tailSlot := (by decide : Function.Injective tailSlot)
  have inj : Function.Injective (f K t) := (Finset.image_injective (label_inj K)).comp valid.1.2.1
  have inR : R⊆A.labels.1 := by
    intro g m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact K.faces (valid.1.1 j)
  have inN : N⊆R := by
    intro g hg;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg;exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inG : G⊆A.labels.1 := Finset.sdiff_subset
  have dis : Disjoint G N := Finset.disjoint_left.mpr (fun _ hg hn => (Finset.mem_sdiff.mp hg).2 (inN hn))
  have all39 : A.labels.1.card=39 := by have h:=A.incidences.face_count;omega
  have n26 : R.card=26 := by simp [R,Finset.card_image_of_injective _ inj]
  have n9 : N.card=9 := by
    change (Finset.univ.image (f K t∘tailSlot)).card=9
    rw [Finset.card_image_of_injective _ (inj.comp tail)]
    exact Fintype.card_fin 9
  have n13 : G.card=13 := by rw [Finset.card_sdiff_of_subset inR,all39,n26]
  have n22 : (G∪N).card=22 := by rw [Finset.card_union_of_disjoint dis,n13,n9]
  have s26 : ∑ g∈R,raw T d g=∑ j : Face,raw T d (f K t j) :=
    Finset.sum_image (fun _ _ _ _ eq => inj eq)
  have s9 : ∑ g∈N,raw T d g=strip K := by
    rw [port_stokes K T valid];exact Finset.sum_image (fun _ _ _ _ eq => (inj.comp tail) eq)
  have s13 : ∑ g∈G,raw T d g=shell K := by
    have total:=Finset.sum_sdiff (f:=raw T d) inR
    change (∑ g∈G,raw T d g)+(∑ g∈R,raw T d g)=_ at total
    rw [s26,←rim_stokes K T] at total
    linarith only [total,shell_stokes K T valid]
  have total:=budget A.labels.1 (Finset.Subset.refl _)
  have core:=budget G inG
  have strip9:=budget N (inN.trans inR)
  have join22:=budget (G∪N) (Finset.union_subset inG (inN.trans inR))
  rw [all39,←rim_stokes K T] at total
  rw [n13,s13] at core
  rw [n9,s9] at strip9
  rw [n22,Finset.sum_union dis,s13,s9] at join22
  have gap : (lowerFace:ℝ)≤(faceCap:ℝ) := by norm_num [lowerFace,faceCap]
  have low {m : ℝ} (pos : 0≤m) : (m*(lowerFace:ℝ)-(loss:ℝ))*r^2≤(m*(faceCap:ℝ)-(loss:ℝ))*r^2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left gap pos) _) (sq_nonneg _)
  push_cast at total core strip9 join22
  exact ⟨total.1,core.1,join22.1,(low (by norm_num)).trans join22.2,(low (by norm_num)).trans core.2,
    (low (by norm_num)).trans strip9.2⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
