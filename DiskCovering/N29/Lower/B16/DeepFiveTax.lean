module

public import DiskCovering.N29.Lower.B16.DeepFourTax
public import DiskCovering.N29.Lower.B16.FiveExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Five
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch cover_radius_pos onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea B17.K10.Classification.SeventeenTen DiskCovering.N29.Lower.B16.Classification.FiveLink DiskCovering.N29.Lower.Classification.FiveLink DiskCovering.N29.Lower.Classification.FivePrice
open scoped BigOperators Classical
noncomputable section
variable {n:ℕ} {r:ℝ} {d:Fin n→Point} {mark:Fin n→Rim} {D:PhysicalDiagram d mark r}
variable {Q:Finset (Fin n)} {x:Fin n}

def face (J:Ordered D.labels.1 x) (i:Fin 5):↥(StarSet D x):=
  ⟨starFace J i,Finset.mem_filter.mpr ⟨J.face i,Finset.mem_insert_self _ _⟩⟩

theorem opposite (S:PairedStar D x) (J:Ordered D.labels.1 x) (i:Fin 5) :
    edge J i⊆S.opposite (face (D:=D) J i) := by
  have notin:x∉edge J i:=by have h:=edge_diff J i;simp [edge,h.1,h.2.1]
  exact (show (face (D:=D) J i).val.erase x=edge J i by simp [face,starFace,notin]) ▸ S.shared _

/-- Package two specified distinct real link slots, keeping the opposite witnesses on the same sites. -/
theorem patch (S:PairedStar D x) (J:Ordered D.labels.1 x) {i j:Fin 5} (diff:i≠j)
    (stars:∀ t,starFace J t⊆Q) (one:S.opposite (face (D:=D) J i)⊆Q)
    (two:S.opposite (face (D:=D) J j)⊆Q) : Nonempty (Patch D Q x):=by
  let e:=fun a:Fin 5=>S.opposite (face (D:=D) J a)
  have pair (t:Fin 5) (inQ:e t⊆Q):Opposite (Q:=Q) J t (e t):=
    ⟨Finset.mem_filter.mpr ⟨S.actual _,inQ⟩,opposite S J t,S.outside _⟩
  have h1:=pair i one;have h2:=pair j two
  exact ⟨⟨J,i,j,diff,e i,e j,h1,h2,different_opposites J diff h1 h2,
    fun a=>Finset.mem_filter.mpr ⟨J.face a,stars a⟩⟩⟩

theorem physical (M:CappedMinimum 29 n r d) (J:Patch D Q x) (hk:7≤(onBlock D.labels.1 Q).card)
    (five:((onBlock D.labels.1 Q).filter (fun f=>x∈f)).card=5)
    (turn:(∑ f∈(onBlock D.labels.1 Q).filter (fun f=>x∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=2*Real.pi) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D (onBlock D.labels.1 Q) (333/1000):=by
  intro T pos
  have rp:=cover_radius_pos M.covering
  have sp:=inv_pos.mpr rp
  have unit:r⁻¹*r≤1:=by simp [rp.ne']
  let F:=onBlock D.labels.1 Q
  let k:=F.card-7
  have size:F.card=k+7:=by dsimp [k,F];omega
  let a:=DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d
  have bill:=seven_pay J size a (fun f=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x) (faceCap:ℝ)
    (fun _ m=>DiskCovering.N29.Lower.Classification.OriginalScaled.cap sp unit M T (Finset.mem_filter.mp m).1)
    (fun i=>DiskCovering.N29.Lower.Classification.OriginalScaled.at_vertex sp unit M T pos (J.order.face i) (Finset.mem_insert_self _ _))
    (DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J.order J.first J.left_face)
    (DiskCovering.N29.Lower.Classification.OriginalScaled.across sp unit M T pos J.order J.second J.right_face) five turn
  have lim:(∑ f∈F,a f)≤(F.card:ℝ)*(faceCap:ℝ)-333/1000:=by
    rw [size,Nat.cast_add,Nat.cast_ofNat]
    norm_num [rate,single,pair,faceCap] at bill ⊢
    linarith only [bill,Real.pi_gt_d6]
  change (∑ f∈F,r⁻¹^2*raw T d f)≤_ at lim
  rw [←Finset.mul_sum,inv_pow] at lim
  have res:=mul_le_mul_of_nonneg_right lim (sq_nonneg r)
  rwa [mul_comm ((r^2)⁻¹) _,mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 rp.ne'),mul_one] at res

theorem full (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q) (deep:x∈B15.Classification.FifteenOuter.deep D Q)
    (deg:(neighbors D.labels.1 x).card=5) (size:7≤D.labels.1.card) : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D D.labels.1 (333/1000):=by
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨J⟩:=ordered D no deg
  obtain ⟨S⟩:=paired_star M A deep
  obtain ⟨G⟩:=patch (Q:=Finset.univ) S J (i:=0) (j:=1) (by decide)
    (fun _=>Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _)
  have eq:onBlock D.labels.1 Finset.univ=D.labels.1:=by simp [onBlock]
  have turn:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x no
  have count:=(original_degree D no).2.trans deg
  have h:=physical M G (eq.symm ▸ size) (by simpa only [eq] using count) (by simpa only [eq] using turn)
  simpa only [eq] using h

/-- A real deep neighbor lies on two consecutive link edges. Both exterior triangles are central. -/
theorem central (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (M:CappedMinimum 29 n r d) (A:Autonomous d mark r D.labels Q) (deep:x∈B15.Classification.FifteenOuter.deep D Q)
    (deg:(neighbors D.labels.1 x).card=5) (size:7≤(onBlock D.labels.1 Q).card)
    {y:Fin n} (other:y∈B15.Classification.FifteenOuter.deep D Q) (adj:y∈neighbors D.labels.1 x) :
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D (onBlock D.labels.1 Q) (333/1000):=by
  have no:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  obtain ⟨J⟩:=ordered D no deg
  obtain ⟨S⟩:=paired_star M A deep
  have image:Finset.univ.image J.label=neighbors D.labels.1 x:=by
    apply Finset.eq_of_subset_of_card_le
    · rintro z m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact J.adjacent j
    · simp [Finset.card_image_of_injective _ J.label.injective,deg]
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (image.symm ▸ adj)
  let i:=j-1
  have prev:i+1=j:=by simp [i]
  have diff:i≠j:=by
    have code:∀ a:Fin 5,a-1≠a:=by decide
    exact code j
  have sites (a:Fin 5) (hit:y∈edge J a): S.opposite (face (D:=D) J a)⊆Q:=
    B.incident_in A other (S.actual _) (opposite S J a hit)
  obtain ⟨G⟩:=patch S J diff (fun a=>B.incident_in A deep (J.face a) (Finset.mem_insert_self _ _))
    (sites i (by simp [edge,prev,eq])) (sites j (by simp [edge,eq]))
  exact physical M G size ((B.star x deep).2.1.trans deg) (B.star x deep).2.2
end
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Five
