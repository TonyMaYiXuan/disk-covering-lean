module

public import DiskCovering.N29.Lower.B16.Ear.TenJoined
meta import DiskCovering.N29.Lower.B16.Ear.TenJoined

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed demand single single_cap η)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def linked (e : Fin 3→Fin 3→Bool) := ∃ a b c : Fin 3,a≠b ∧ a≠c ∧ b≠c ∧ e a b=true ∧ e b c=true

private theorem graph : ∀ e : Fin 3→Fin 3→Bool,(∀ a b,e a b=e b a) → ¬linked e →
    ∀ a b c k,a≠b → c≠k → e a b=true → e c k=true → ({a,b}:Finset (Fin 3))={c,k} := by
  unfold linked;native_decide

def incid (H : Observed D Q hb P i R) (f : Finset (Fin n)) :=
  Finset.univ.filter (fun j : Fin 3=>H.site j∈f)

theorem deep_slot (H : Observed D Q hb P i R) (frame : Frame P.size) (f : Finset (Fin n))
    (mf : f∈onBlock D.labels.1 Q) {x : Fin 3} (xf : x∈incid H f) : (slots P f).card≤1 ∧
    (∀ s∈slots P f,incid H f={x}) := by
  have deepj (j : Fin 3) : H.site j∈deep D Q:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have miss (j:Fin 3) (a:Fin P.size) : H.site j≠P.vertices a:=fun eq=>(Finset.mem_sdiff.mp (deepj j)).2
    (eq.symm ▸ (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have source (s) (sm:s∈slots P f) : ({H.site x,P.vertices s,P.vertices (finRotate P.size s)}:Finset (Fin n))=f := by
    have st:=(Finset.mem_filter.mp sm).2
    have faces:=st ▸ P.inside_edge s
    exact pos_three (Finset.mem_filter.mp mf).1 (Finset.mem_filter.mp xf).2 faces.1 faces.2 (miss x s) (miss x _) (P.vertices.injective.ne (frame.1 _).1)
  have same (s) (sm:s∈slots P f) : (ends s).image P.vertices=f.erase (H.site x) := by
    rw [←source s sm];simp [ends,miss]
  refine ⟨Finset.card_le_one.mpr (fun s sm t tm=>frame.2.1 (Finset.image_injective P.vertices.injective ((same s sm).trans (same t tm).symm))),?_⟩
  intro s sm;ext j
  simp only [incid,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  rw [←source s sm]
  simp [miss,H.injective.eq_iff]

theorem connected (A : Autonomous d m r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (one : DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i) (ten : P.size=10)
    (H : Observed D Q hb P i R) :
    ∃ a b c : Fin 3,a≠b ∧ a≠c ∧ b≠c ∧ H.site b∈neighbors D.labels.1 (H.site a) ∧ H.site c∈neighbors D.labels.1 (H.site b) := by
  let e:=fun a b:Fin 3=>decide (H.site b∈neighbors D.labels.1 (H.site a))
  by_contra noPath
  have sparse : ¬linked e := by simpa [linked,e] using noPath
  have sym (a b:Fin 3) : e a b=e b a := by
    have same : H.site b∈neighbors D.labels.1 (H.site a) ↔ H.site a∈neighbors D.labels.1 (H.site b):=⟨neighbor_symm,neighbor_symm⟩
    simp only [e,propext same]
  obtain ⟨a,b,ab,edge⟩:=one_edge M coarse cap one ten H
  let C:=onBlock D.labels.1 Q
  let Z:=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces C (H.site a) (H.site b)
  have zcard : Z.card=2 := by simpa [Z,C,edge] using H.pairs a b ab
  have ids {f} (mf:f∈C) {x y:Fin 3} (mx:x∈incid H f) (my:y∈incid H f) (ne:x≠y) :
      ({x,y}:Finset (Fin 3))={a,b} :=
    graph e sym sparse x y a b ne ab (decide_eq_true
      (adjacent_of_face (Finset.mem_filter.mp mf).1 (H.injective.ne ne) (Finset.mem_filter.mp mx).2 (Finset.mem_filter.mp my).2))
      (decide_eq_true edge)
  have classification (f) (mf:f∈C) :
      incid H f=∅ ∨ (∃ j,incid H f={j}) ∨ (incid H f={a,b} ∧ f∈Z) := by
    by_cases empty : (incid H f).card=0
    · exact Or.inl (Finset.card_eq_zero.mp empty)
    by_cases singleton : (incid H f).card=1
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp singleton))
    obtain ⟨j,mj,k,mk,jk⟩:=Finset.one_lt_card.mp (show 1<(incid H f).card by omega)
    have first:=ids mf mj mk jk
    have deepSet : incid H f={j,k} := by
      ext h;constructor
      · intro mh
        by_cases eq:j=h
        · simp [eq]
        have other:({j,h}:Finset (Fin 3))={j,k}:=(ids mf mj mh eq).trans first.symm
        exact other ▸ Finset.mem_insert_of_mem (b := j) (Finset.mem_singleton_self h)
      · intro m;rcases Finset.mem_insert.mp m with same|same
        · exact same.symm ▸ mj
        · exact (Finset.mem_singleton.mp same).symm ▸ mk
    have eq:=deepSet.trans first
    have aa:=Finset.mem_filter.mp (eq.symm ▸ Finset.mem_insert_self a {b} : a∈incid H f)
    have bb:=Finset.mem_filter.mp (eq.symm ▸ Finset.mem_insert_of_mem (b := a) (Finset.mem_singleton_self b) : b∈incid H f)
    exact Or.inr (Or.inr ⟨eq,Finset.mem_filter.mpr ⟨mf,aa.2,bb.2⟩⟩)
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have frame : Frame P.size:=by rw [ten];unfold Frame Function.Injective;native_decide
  let fee:=fun s=>charged η T (outerFace P s)
  let tax:=fun f=>∑ j∈incid H f,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j)
  have solo (s : Fin P.size) : fee s≤706/1000 := by
    have price := DiskCovering.N29.Lower.Classification.AnnularPrice.one_price T pos M cap (by norm_num [η]) single_cap (P.outside s)
      (show P.supporter s∈outerFace P s by simp [outerFace]) (P.genuine_owner s)
    change fee s≤_ at price
    norm_num [single] at price ⊢
    exact price
  have «local» (f) (mf:f∈C) :
      area T d f+tax f/2+(∑ s∈slots P f,fee s)≤188/100+((slots P f).card:ℝ)*(60/100)+(if f∈Z then 55/100 else 0) := by
    have hf:=(Finset.mem_filter.mp mf).1
    have positive : 0≤(if f∈Z then 55/100 else (0:ℝ)) := by split <;> norm_num
    rcases classification f mf with empty|⟨j,singleton⟩|⟨two,both⟩
    · have pay:=Finset.sum_le_sum (s:=slots P f) (fun j _=>solo j)
      rw [Finset.sum_const,nsmul_eq_mul] at pay
      have cnt : ((slots P f).card:ℝ)≤2 := by exact_mod_cast slots_le_two P hf frame
      have none : tax f=0 := by simp [tax,empty]
      rw [none,zero_div,add_zero]
      linarith only [absolute_cap T pos M cap hf,pay,cnt,positive]
    · have jm : j∈incid H f:=singleton.symm ▸ Finset.mem_singleton_self j
      have deepj : H.site j∈deep D Q:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have xf:=(Finset.mem_filter.mp jm).2
      have h:=deep_slot H frame f mf jm
      have price : tax f=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) := by simp [tax,singleton]
      by_cases z : slots P f=∅
      · simp only [z,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,price]
        linarith only [Joined.one_corner M cap T pos hf xf,positive]
      · obtain ⟨s,ss⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by
          have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr z);omega)
        have same : P.inside s=f:=(Finset.mem_filter.mp (ss.symm ▸ Finset.mem_singleton_self s : s∈slots P f)).2
        have v:=Joined.one_pair A M cap T pos frame s deepj (same.symm ▸ xf)
        rw [same] at v
        simp only [ss,Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,price]
        dsimp only [fee];linarith only [v,positive]
    · have aj:=two.symm ▸ Finset.mem_insert_self a {b}
      have bj:=two.symm ▸ Finset.mem_insert_of_mem (b := a) (Finset.mem_singleton_self b)
      have h:=deep_slot H frame f mf aj
      have z:slots P f=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr;intro s sm
        have err:({a,b}:Finset (Fin 3))={a}:=two.symm.trans (h.2 s sm)
        have hit:=err ▸ Finset.mem_insert_of_mem (b := a) (Finset.mem_singleton_self b)
        exact ab (Finset.mem_singleton.mp hit).symm
      have pr:=Joined.double_corner M cap T pos hf (Finset.mem_filter.mp aj).2 (Finset.mem_filter.mp bj).2 (H.injective.ne ab)
      simp only [tax,two,Finset.sum_insert (by simpa only [Finset.mem_singleton] using ab : a∉({b}:Finset (Fin 3))),
        Finset.sum_singleton,z,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero,ite_eq_left both]
      linarith only [pr]
  have cx : (∑ f∈C,tax f/2)=3*Real.pi := by
    simp only [tax,incid,Finset.sum_filter,←Finset.sum_div]
    rw [Finset.sum_comm]
    have each (j:Fin 3) : (∑ f∈C,if H.site j∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (H.site j) else 0)=2*Real.pi := by
      simpa only [Finset.sum_filter] using (H.stars j).2
    simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
  have shell : (∑ f∈C,∑ s∈slots P f,fee s)=∑ s,fee s :=
    Finset.sum_fiberwise_of_maps_to (fun s (_ : s∈(Finset.univ:Finset (Fin P.size)))=>P.inside_mem s) _
  have sz : (∑ f∈C,((slots P f).card:ℝ))=10 := by
    exact_mod_cast (Sole.Classification.SixteenSole.RimCounts.total_arity P).trans ten
  have zs : Z⊆C := Finset.filter_subset _ _
  have split : C.filter (fun f=>f∈Z)=Z := by ext f;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨zs h,h⟩⟩
  have two : (∑ f∈C,if f∈Z then (55/100:ℝ) else 0)=2*(55/100) := by
    rw [←Finset.sum_filter,split,Finset.sum_const,nsmul_eq_mul,zcard];norm_num
  have c14 : C.card=14:=H.core
  have all:=Finset.sum_le_sum «local»
  simp only [Finset.sum_add_distrib,cx,shell,two,←Finset.sum_mul,sz,Finset.sum_const,nsmul_eq_mul,c14,Nat.cast_ofNat] at all
  have bill:=H.outside_fee T pos
  change demand R T=(∑ f∈C,area T d f)+∑ s,fee s at bill
  have floor:=rim_floor M coarse cap one R T pos
  norm_num [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Eleven.unit] at floor
  linarith only [floor,bill,all,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten
