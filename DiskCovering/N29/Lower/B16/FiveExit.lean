module

public import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
public import DiskCovering.N29.Lower.Classification.SharpShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.FiveLink
open DiskCovering.N29.Lower.Classification.FiveLink (Ordered edge edge_inj pair_paid single_paid starFace)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FivePrice
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {z : Fin n}

private theorem star_inj (J : Ordered D.labels.1 z) : Function.Injective (starFace J) := by
  have nz (k : Fin 5) : z≠J.label k := fun eq => not_self _ _ (eq.symm ▸ J.adjacent k)
  have out (i : Fin 5) : z∉edge J i := by simp [edge,nz]
  intro i j eq
  apply edge_inj J
  have rm := congrArg (fun f : Finset (Fin n) => f.erase z) eq
  simpa only [starFace,Finset.erase_insert (out i),Finset.erase_insert (out j)] using rm

/-- The two opposite faces are charged exactly once together with their
corresponding star slots. Six other original faces remain unpaired. -/
theorem seven_pay (J : Patch D Q z) {k : ℕ} (card : (onBlock D.labels.1 Q).card=k+7)
    (a θ : Finset (Fin n)→ℝ) (cap : ℝ)
    (each : ∀ f∈onBlock D.labels.1 Q,a f≤cap)
    (one : ∀ i,a (starFace J.order i)+(rate:ℝ)*θ (starFace J.order i)≤(single:ℝ))
    (leftPair : a (starFace J.order J.first)+a J.left+(rate:ℝ)*θ (starFace J.order J.first)≤(pair:ℝ))
    (rightPair : a (starFace J.order J.second)+a J.right+(rate:ℝ)*θ (starFace J.order J.second)≤(pair:ℝ))
    (five : ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card=5)
    (turn : (∑ f∈(onBlock D.labels.1 Q).filter (fun f => z∈f),θ f)=2*Real.pi) :
    (∑ f∈onBlock D.labels.1 Q,a f)≤(k:ℝ)*cap+3*(single:ℝ)+2*(pair:ℝ)-2*(rate:ℝ)*Real.pi := by
  let F := onBlock D.labels.1 Q
  let V := starFace J.order
  let S := Finset.univ.image V
  let U := insert J.left (insert J.right S)
  let fee := fun i => a (V i)+(rate:ℝ)*θ (V i)
  have vi : Function.Injective V := star_inj J.order
  have sc : S.card=5 := by simp [S,Finset.card_image_of_injective _ vi]
  have img : S=F.filter (fun f => z∈f) := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨J.star i,Finset.mem_insert_self _ _⟩
    · change ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card≤S.card
      rw [sc,five]
  have nleft : J.left∉S := fun h => by
    have m : J.left∈F.filter (fun f => z∈f) := img ▸ h
    exact J.left_face.2.2 (Finset.mem_filter.mp m).2
  have nright : J.right∉S := fun h => by
    have m : J.right∈F.filter (fun f => z∈f) := img ▸ h
    exact J.right_face.2.2 (Finset.mem_filter.mp m).2
  have nlr : J.left∉insert J.right S := by simp [J.unequal,nleft]
  have usub : U⊆F := Finset.insert_subset_iff.mpr ⟨J.left_face.1,Finset.insert_subset_iff.mpr
    ⟨J.right_face.1,by rw [img];exact Finset.filter_subset _ _⟩⟩
  have uc : U.card=7 := by simp [U,nlr,nright,sc]
  have rc : (F \ U).card=k := by rw [Finset.card_sdiff_of_subset usub,uc,card];omega
  have res := Finset.sum_le_sum (s:=F \ U) (fun f hf =>
    each f (Finset.mem_sdiff.mp hf).1)
  change (∑ f∈F \ U,a f)≤∑ _f∈F \ U,cap at res
  simp only [Finset.sum_const,rc,nsmul_eq_mul] at res
  have dA := Finset.sum_sdiff (f:=a) usub
  change (∑ f∈F \ U,a f)+(∑ f∈U,a f)=∑ f∈F,a f at dA
  simp only [U,Finset.sum_insert nlr,Finset.sum_insert nright] at dA
  have sumFee : (∑ i,fee i)=(∑ f∈S,a f)+(rate:ℝ)*(2*Real.pi) := by
    have angles : (∑ i,θ (V i))=2*Real.pi := by
      rw [←Finset.sum_image vi.injOn]
      rw [show Finset.univ.image V=S from rfl,img]
      exact turn
    simp only [fee,Finset.sum_add_distrib,←Finset.mul_sum,angles]
    rw [show (∑ f∈S,a f)=∑ i,a (V i) from Finset.sum_image vi.injOn]
  let I := (Finset.univ : Finset (Fin 5)).erase J.first
  have jmem : J.second∈I := Finset.mem_erase.mpr ⟨J.distinct.symm,Finset.mem_univ _⟩
  have C3 : (I.erase J.second).card=3 := by
    rw [Finset.card_erase_of_mem jmem];simp [I]
  have rem := Finset.sum_le_sum (s:=I.erase J.second) (fun i _ => one i)
  change (∑ i∈I.erase J.second,fee i)≤∑ _i∈I.erase J.second,(single:ℝ) at rem
  simp only [Finset.sum_const,C3,nsmul_eq_mul,Nat.cast_ofNat] at rem
  have a₀ := Finset.sum_erase_add (Finset.univ : Finset (Fin 5)) fee (Finset.mem_univ J.first)
  have a₁ := Finset.sum_erase_add I fee jmem
  change (∑ i∈I,fee i)+fee J.first=∑ i,fee i at a₀
  have p₀ : fee J.first+a J.left≤(pair:ℝ) := by
    dsimp only [fee,V];linarith only [leftPair]
  have p₁ : fee J.second+a J.right≤(pair:ℝ) := by
    dsimp only [fee,V];linarith only [rightPair]
  change (∑ f∈F,a f)≤_
  linarith only [res,dA,sumFee,rem,a₀,a₁,p₀,p₁]

theorem thirteen_faces (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (J : Patch D Q z) (F13 : (onBlock D.labels.1 Q).card=13)
    (five : ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card=5)
    (turn : (∑ f∈(onBlock D.labels.1 Q).filter (fun f => z∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi) :
    (∑ f∈onBlock D.labels.1 Q,area T d f)≤6*(13/10)+3*(single:ℝ)+2*(pair:ℝ)-2*(rate:ℝ)*Real.pi := by
  apply seven_pay (k:=6) J F13 (area T d) (fun f => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z) (13/10)
    (fun f hf => DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M hu (Finset.mem_filter.mp hf).1)
    (single_paid M hu T pos J.order)
    (pair_paid M hu T pos J.order J.first J.left_face)
    (pair_paid M hu T pos J.order J.second J.right_face) five turn

theorem six_or_more (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    {v : Fin 9→Fin n} (lower : 41412263/2500000<DiskCovering.N29.Lower.Classification.SharpShell.total d v)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (identity : DiskCovering.N29.Lower.Classification.SharpShell.total d v=∑ f∈onBlock D.labels.1 Q,area T d f)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (block : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (q12 : Q.card=12) (k9 : P.size=9) (hz : z∈B15.Classification.FifteenOuter.deep D Q)
    (low : 5≤(neighbors D.labels.1 z).card)
    (patch : (neighbors D.labels.1 z).card=5 → Nonempty (Patch D Q z)) :
    6≤(neighbors D.labels.1 z).card := by
  by_contra! bad
  have deg : (neighbors D.labels.1 z).card=5 := by omega
  obtain ⟨J⟩ := patch deg
  have cnt := P.face_count
  have size : (onBlock D.labels.1 Q).card=13 := by omega
  have star := block.star z hz
  have pay := thirteen_faces M hu T pos J size (star.2.1.trans deg) star.2.2
  rw [identity] at lower
  norm_num [single,pair,rate] at pay
  linarith only [lower,pay,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B16.Classification.FiveLink
