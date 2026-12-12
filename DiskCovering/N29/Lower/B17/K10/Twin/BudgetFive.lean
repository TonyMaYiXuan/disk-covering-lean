module

public import DiskCovering.N29.Lower.B17.K10.Twin.BudgetFiveData
public import DiskCovering.N29.Lower.B17.K10.Twin.Budget

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.TwinFive
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows inside_count)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model in
theorem draw (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (inner : Inner D Q)
    (lo : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5) (hi : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=5) : Nonempty (Diagram 0 D Q) := by
  let e:=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose
  let label : Node 0 ↪ Fin n:=⟨e∘site C.key,e.injective.comp (cards C.key lo hi).1⟩
  have middle (i : Fin 12) (mem : i=10 ∨ i=11) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key i=5 := by
    rcases mem with rfl|rfl
    · have l:=min_le_left (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)
      have h:=le_max_left (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)
      change Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤_ at l;change _≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key at h;omega
    · have l:=min_le_right (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)
      have h:=le_max_right (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)
      change Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key≤_ at l;change _≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key at h;omega
  have v:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 10 (by decide)
  have u:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner 11 (by decide)
  have leftId : label (left 0)=e 10 := by simp [label,site]
  have rightId : label (right 0)=e 11 := by simp [label,site,show right 0≠left 0 by decide]
  refine ⟨⟨label,?_,by rw [leftId];exact v.1,by rw [rightId];exact u.1,?_,?_⟩⟩
  · intro j
    have mem:=Finset.mem_image_of_mem (fun f : Finset (Fin 12)=>f.map e) ((cards C.key lo hi).2 j)
    have transport : (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key).image (fun f => f.map e) = onBlock D.labels.1 Q := by
      simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model, Central.Classification.SeventeenCentral.Network.wordAt, e] using Central.Classification.SeventeenCentral.Catalog.transport C.labels C.key C.pose C.agrees
    rw [transport] at mem
    simpa [label,Finset.map_eq_image,Finset.image_image,Function.comp_def] using mem
  · rw [leftId];exact v.2.symm.trans (middle 10 (Or.inl rfl))
  · rw [rightId];exact u.2.symm.trans (middle 11 (Or.inr rfl))

private theorem inj (K : Diagram 0 D Q) : Function.Injective (faceSet K) :=
  (Finset.image_injective K.label.injective).comp (simple 0).1

private theorem turns (K : Diagram 0 D Q) (u : Node 0) (no : K.label u∉positiveOwners d)
    (M : CappedMinimum 29 n r d)
    (count : ((Finset.univ : Finset (Face 0)).filter fun j => u∈vertices 0 j).card=
      (neighbors D.labels.1 (K.label u)).card) :
    (∑ j : Face 0,∑ h : Fin 3,if triple 0 j h=u then corner K j h else 0)=2*Real.pi := by
  let F:=Finset.univ.filter (fun j : Face 0=>u∈vertices 0 j)
  let U:=D.labels.1.filter (fun f=>K.label u∈f)
  have sub : F.image (faceSet K)⊆U := by
    rintro f mem;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp mem
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (K.face j)).1,Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).2⟩
  have eq : F.image (faceSet K)=U:=Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ (inj K),show F.card=_ from count];exact (original_degree D no).2.le)
  have turn:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M (K.label u) no
  change (∑ f∈U,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (K.label u))=2*Real.pi at turn
  rw [←eq,Finset.sum_image (inj K).injOn,Finset.sum_filter] at turn
  refine Eq.trans (Finset.sum_congr rfl (fun j _=>?_)) turn
  by_cases mem : u∈vertices 0 j
  · obtain ⟨h,_,yes⟩:=Finset.mem_image.mp mem
    have key (k : Fin 3) : triple 0 j k=u ↔ k=h := by rw [←yes];exact ((simple 0).2.1 j).eq_iff
    simp only [ite_eq_left mem,key,Finset.sum_ite_eq',Finset.mem_univ,ite_true,corner]
    change DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (faceSet K j) (K.label (triple 0 j h)) = _
    rw [yes]
  · have off (h : Fin 3) : triple 0 j h≠u := fun eq=>mem (eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [off,mem]

theorem eight (K : Diagram 0 D Q) (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    (∑ j : Face 0,area T d (faceSet K j)) < 8*(12990381056/10000000000:ℝ)-9/10 := by
  have no₀:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp K.deep₀).1
  have no₁:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp K.deep₁).1
  have x:=turns K (left 0) no₀ M ((simple 0).2.2.1.trans K.degree₀.symm)
  have y:=turns K (right 0) no₁ M ((simple 0).2.2.2.trans K.degree₁.symm)
  have ab : left 0≠right 0:=by decide
  have weights (j : Face 0) (h : Fin 3) : (rate 0 j h:ℝ)*corner K j h =
      (apex 0 false:ℝ)*(if triple 0 j h=left 0 then corner K j h else 0)+
      (apex 0 true:ℝ)*(if triple 0 j h=right 0 then corner K j h else 0) := by
    by_cases a : triple 0 j h=left 0 <;> by_cases b : triple 0 j h=right 0
    · exact (ab (a.symm.trans b)).elim
    all_goals simp [rate,a,b,ab,ab.symm]
  have angle : (∑ j,∑ h,(rate 0 j h:ℝ)*corner K j h)=2*Real.pi*((apex 0 false:ℝ)+(apex 0 true:ℝ)) := by
    simp_rw [weights,Finset.sum_add_distrib,←Finset.mul_sum,x,y];ring
  have rods:=rod_cancel 0 (fun e=>sqDist (points K e.1) (points K e.2))
  change (∑ j,∑ h,(rod 0 j h:ℝ)*sqSide K j h)=0 at rods
  have priced:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>paid_face K j (all_paid 0 j) M T pos)
  simp only [Finset.sum_add_distrib,angle,rods,add_zero] at priced
  have pi:=mul_le_mul_of_nonneg_right (show 2*(3141592/1000000:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (show (0:ℝ)≤(apex 0 false:ℝ)+(apex 0 true:ℝ) by simpa only [Rat.cast_zero, Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr row_price.1)
  have fee : (∑ j : Face 0,(Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.limit 0 j:ℝ))-2*(3141592/1000000)*((apex 0 false:ℝ)+(apex 0 true:ℝ)) <
      8*(12990381056/10000000000:ℝ)-9/10 := by
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr row_price.2
  have rp:=cover_radius_pos M.covering
  have qr : (B18.Classification.Eighteen.Chord.q:ℝ)≤r⁻¹ := by
    rw [←one_div];apply (le_div_iff₀ rp).mpr
    have h:=mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q] : 0≤(B18.Classification.Eighteen.Chord.q:ℝ))
    norm_num [Root.cap,B18.Classification.Eighteen.Chord.q] at h ⊢;linarith
  have order (j : Face 0) : area T d (faceSet K j) ≤ DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d (faceSet K j) := by
    have mem : faceSet K j ∈ D.labels.1 := (Finset.mem_filter.mp (K.face j)).1
    have non : 0≤DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faceSet K j) := by rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left mem];exact div_nonneg (pos ⟨_,mem⟩).le (by norm_num)
    have sc : area T d (faceSet K j)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faceSet K j) := by
      rw [area,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left mem,dite_eq_left mem];simp only [tripleArea,p,scaled_orient]
      change (B18.Classification.Eighteen.Chord.q:ℝ)^2*_/2=(B18.Classification.Eighteen.Chord.q:ℝ)^2*(_/2);ring
    rw [sc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num [B18.Classification.Eighteen.Chord.q]) qr 2) non
  have scale:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>order j)
  linarith only [scale,priced,pi,fee]

theorem excludes (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (inner : Inner D Q)
    (ec : (origins D hb).card=2) : ¬(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=5 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=5) := by
  rintro ⟨lo,hi⟩
  obtain ⟨K⟩:=draw C inner lo hi
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let S:=Finset.univ.image (faceSet K)
  let F:=innerRows D
  have ss : S.card=8 := by simp [S,Finset.card_image_of_injective _ (inj K)]
  have inF : S⊆F := by
    intro f hf;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨real,members⟩:=Finset.mem_filter.mp (K.face j)
    have dis : Disjoint (faceSet K j) (positiveOwners d):=Finset.disjoint_left.mpr (fun i ig=>Finset.disjoint_left.mp A.nonowners (members ig))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨real,by simp [Finset.disjoint_iff_inter_eq_empty.mp dis]⟩)
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun i j edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have fs:=inside_count A P hb hn short
  have count : (F\S).card=14 := by
    have v:=Finset.card_sdiff_add_card_eq_card inF;change F.card=22 at fs;omega
  have real : F⊆D.labels.1 := by
    intro f mem;rcases Finset.mem_union.mp mem with a|b
    · exact (Finset.mem_filter.mp a).1
    · exact (Finset.mem_filter.mp b).1
  have high:=Finset.sum_le_sum (s:=F\S) (fun f hf=>absolute_cap T pos M cap (real (Finset.mem_sdiff.mp hf).1))
  simp only [Finset.sum_const,nsmul_eq_mul,count] at high
  have sum:=Finset.sum_sdiff (f:=area T d) inF
  have chart : (∑ f∈S,area T d f)=∑ j : Face 0,area T d (faceSet K j) := Finset.sum_image (inj K).injOn
  rw [chart] at sum
  have lower:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.TwinBudget.lower_area D M A P hb hn coarse cap T pos ec
  change 22*(12990381056/10000000000:ℝ)-33/40<∑ f∈F,area T d f at lower
  linarith only [eight K M A cap T pos,lower,high,sum]

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.TwinFive
