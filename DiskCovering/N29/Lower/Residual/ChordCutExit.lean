module

public import DiskCovering.N29.Lower.Residual.ChordTip
public import DiskCovering.N29.Lower.Residual.ChordCutPrice
public import DiskCovering.N29.Lower.B15.K9
meta import DiskCovering.N29.Lower.Residual.ChordTip
meta import DiskCovering.N29.Lower.Residual.ChordCutPrice
meta import DiskCovering.N29.Lower.B15.K9

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
open Bridge.Receiver.BridgeLeaf (NoChord Slot nextOwner ownerAt rim17 rim_edge steps)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {Q : Finset (Fin n)}

def role (i j k : Slot) : Role := if outside i j k then 0 else if k=i ∨ k=j then 1 else 2
def distance (s : Bool) : ℕ := if s then 3 else 2
def ordinaryBudget (s : Bool) : ℚ :=
  let T := price s
  (if s then 13 else 14)*T.outer+2*T.ends+(if s then 2 else 1)*T.omitted

private theorem seats : ∀ (s : Bool) (i j : Slot),steps i j=distance s →
    (∑ k,base (price s) (role i j k))=ordinaryBudget s := by native_decide

private theorem ends : ∀ s i j,steps i j=distance s →
    i≠j ∧ ¬outside i j i ∧ ¬outside i j j := by native_decide

private theorem tipRole : ∀ i j k,steps i j=2 → role i j k=2 → k=i+1 := by native_decide

private theorem real_group (ck : Checks) (s : Bool) (t : Role) {u : ℝ}
    (domain : (Classification.EightPrice.q:ℝ)-1≤u ∧ u≤Classification.EightPrice.q)
    (F : Finset (Fin 9)) (δ area : Fin 9→ℝ) (size : F.card≤2)
    (allowed : F.Nonempty → s=true ∨ t≠2)
    (angle : ∀ l∈F,0≤δ l ∧ δ l≤41/50)
    (rod : ∀ l∈F,∃ x W : ℝ,area l=x^2*Real.sin (δ l) ∧ Classification.EightPrice.Face x W u (δ l))
    (pair : ∀ l∈F,∀ k∈F,l≠k → δ l+δ k≤2*Real.arcsin (2/u)) :
    ownerCharge (price s) t u+((price s).gain:ℝ)/2*(∑ l∈F,δ l)-(∑ l∈F,area l)/2 ≤
      (base (price s) t:ℝ)+(F.card:ℝ)*(price s).edge := by
  obtain ⟨j,hj⟩ := stripe_cover domain
  have work (m : Fin 3) (hm : m≠0) (l) (hl : l∈F) :
      ownerCharge (price s) t u+(discount s m j:ℝ)*Real.arcsin (2/u)+
        (m.val:ℝ)*((((price s).gain:ℝ)-discount s m j)*δ l/2-area l/2) ≤
        (base (price s) t:ℝ)+(m.val:ℝ)*(price s).edge := by
    obtain ⟨x,W,hx,f⟩ := rod l hl
    rw [hx]
    exact per_edge ck s t m j (allowed ⟨l,hl⟩) hm hj (angle l hl) f
  rcases (show F.card=0 ∨ F.card=1 ∨ F.card=2 by omega) with z|one|two
  · simpa [Finset.card_eq_zero.mp z] using unused ck s t domain
  · obtain ⟨l,eq⟩ := Finset.card_eq_one.mp one
    have h := work 1 (by decide) l (eq.symm ▸ (by simp))
    norm_num [discount] at h
    simp [eq]
    linarith only [h]
  · obtain ⟨l,k,ne,eq⟩ := Finset.card_eq_two.mp two
    have lf : l∈F := eq.symm ▸ (by simp)
    have kf : k∈F := eq.symm ▸ (by simp)
    have x := work 2 (by decide) l lf
    have y := work 2 (by decide) k kf
    have pos : 0≤(discount s 2 j:ℝ) := by
      have p : 0≤(price s).gain := by cases s <;> norm_num [price]
      have rat : 0≤discount s 2 j := by simp only [discount,rate]; positivity
      exact_mod_cast rat
    have cone := mul_le_mul_of_nonneg_left (pair l lf k kf ne) pos
    norm_num [show (2:Fin 3).val=2 by rfl] at x y
    simp [eq,ne]
    linarith only [x,y,cone]

private theorem charge_sum (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (s : Bool) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (st : steps i j=distance s) :
    ((price s).full+2*(price s).cut:ℝ)*Real.pi ≤
      ∑ k,ownerCharge (price s) (role i j k) (Classification.EightPrice.radial d (ownerAt D hb k)) := by
  let T := price s
  let B := stepFoot D hb
  let J := jumpFoot D hb
  let C := fun k => (if outside i j k then 2*B k else 0)+(if k=i then B i+J i else 0)+(if k=j then B j+J j else 0)
  obtain ⟨ne,oi,oj⟩ := ends s i j st
  have eq (k : Slot) : ownerCharge T (role i j k) (Classification.EightPrice.radial d (ownerAt D hb k))=
      (T.full:ℝ)*B k+(T.cut:ℝ)*C k := by
    by_cases atI : k=i
    · subst k; simp [role,oi,ne,C,ownerCharge,weight,jumpWeight,B,J,stepFoot,jumpFoot,Classification.EightPrice.footprint]; ring
    by_cases atJ : k=j
    · subst k; simp [role,oj,ne.symm,C,ownerCharge,weight,jumpWeight,B,J,stepFoot,jumpFoot,Classification.EightPrice.footprint]; ring
    by_cases O : outside i j k <;>
      simp [role,O,atI,atJ,C,ownerCharge,weight,jumpWeight,B,J,stepFoot,jumpFoot,Classification.EightPrice.footprint]; ring
  have step : steps i j=2 ∨ steps i j=3 := by cases s <;> simp [distance] at st <;> omega
  have cut : 2*Real.pi≤∑ k,C k := by
    simpa [C,B,J,Finset.sum_add_distrib,add_assoc] using pruned_budget D hb M hu edge step
  have qr : (Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Classification.EightPrice.q,Root.cap] at hu ⊢; linarith
  have original := Classification.EightPrice.target_sum M qr
  rw [←(rim17 D hb).2.1,Finset.sum_image (rim17 D hb).1.injOn] at original
  have full : Real.pi≤∑ k,B k := original
  have fpos : 0≤(T.full:ℝ) := by cases s <;> norm_num [T,price]
  have cpos : 0≤(T.cut:ℝ) := by cases s <;> norm_num [T,price]
  change _ ≤ ∑ k,ownerCharge T _ _
  simp_rw [eq]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change ((T.full:ℝ)+2*T.cut)*Real.pi≤_
  linarith only [mul_le_mul_of_nonneg_left full fpos,mul_le_mul_of_nonneg_left cut cpos]

/-- Both short internal OO distances are impossible on the very same
eleven-point, nine-shell original block. The retained costs are charged
to the original extremal diagram and its actual repeated support fibers. -/
theorem no_cut_of_eleven (ck : Checks) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n≤29) (hs : P.size=9) (hq : Q.card=11)
    (s : Bool) {i j : Slot} (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
    (st : steps i j=distance s) : False := by
  let T := price s
  let source := ownerAt D hb
  let u := fun k => Classification.EightPrice.radial d (source k)
  have sh : (shell Q (positiveOwners d) D.labels.1).card=9 := by
    change (ownerShell _ _ _).card=9
    rw [←P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective]; simp [hs]
  obtain ⟨v,o,a,L,G,faceArea,pos,_⟩ := original_nine_positive A hu (by omega) (by omega) sh
    (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ => trivial)
  let δ := fun l : Fin 9 => (a l).val
  let area := fun l : Fin 9 => Classification.EightPrice.radial d (v l)*Classification.EightPrice.radial d (v (finRotate 9 l))*Real.sin (δ l)
  obtain ⟨inj,actual,_⟩ := rim17 D hb
  have own (k : Slot) : source k∈positiveOwners d := actual ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have select (l : Fin 9) : ∃ k,source k=o l := by
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (actual.symm ▸ L.2.2.1 l)
    exact ⟨k,eq⟩
  choose f label using select
  let tag := fun k : Slot => (⟨source k,own k⟩ : ↥(positiveOwners d))
  have fib (k : Slot) : Classification.NinePair.fiber f k=Classification.NinePair.fiber (Classification.NinePair.Typed o L.2.2.1) (tag k) := by
    ext l
    simp only [Classification.NinePair.fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro eq; apply Subtype.ext; exact (label l).symm.trans (congrArg source eq)
    · intro eq; exact inj ((label l).trans (congrArg Subtype.val eq))
  have qr : (Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Classification.EightPrice.q,Root.cap] at hu ⊢; linarith
  have admits (k : Slot) (use : (Classification.NinePair.fiber f k).Nonempty) : s=true ∨ role i j k≠2 := by
    cases s
    · apply Or.inr
      intro bad
      have two : steps i j=2 := st
      have key := tipRole i j k two bad
      obtain ⟨l,hit⟩ := use
      have who : o l=source (i+1) := (label l).symm.trans (congrArg source ((Finset.mem_filter.mp hit).2.trans key))
      have vs := Finset.mem_image_of_mem v (Finset.mem_univ l)
      rw [L.2.1] at vs
      have non : v l∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp vs).1
      have ne : o l≠v l := fun e => non (e ▸ L.2.2.1 l)
      have h := adjacent_of_face (L.2.2.2 l) ne (by simp) (by simp)
      rw [who] at h
      rcases ear_tip D hb edge two (v l) h with e|e <;> exact non (e.symm ▸ own _)
    · exact Or.inl rfl
  have bound := step_limit (D:=D) M W hu L G (Classification.SignedShellArea.shell_pos (D:=D) L M W hu)
  have sum (k : Slot) :
      ownerCharge T (role i j k) (u k)+(T.gain:ℝ)/2*(∑ l∈Classification.NinePair.fiber f k,δ l)-
      (∑ l∈Classification.NinePair.fiber f k,area l)/2 ≤ (base T (role i j k):ℝ)+((Classification.NinePair.fiber f k).card:ℝ)*T.edge := by
    apply real_group ck s (role i j k) (Classification.EightPrice.owner_domain M qr (own k))
    · rw [fib]; exact Classification.NinePair.fiber_le_two (D:=D) M W hu L G _
    · exact admits k
    · intro l _; exact ⟨pos l,by linarith only [(abs_le.mp (bound l)).2]⟩
    · intro l hl
      obtain ⟨x,R,hx,_,F⟩ := Classification.SignedShellArea.face (D:=D) L G M qr l
      have oo := (label l).symm.trans (congrArg source (Finset.mem_filter.mp hl).2)
      exact ⟨x,R,by rw [hx],by simpa only [u,oo] using F⟩
    · intro l hl z hz ne
      rw [fib] at hl hz
      exact (Classification.NinePair.two_angles (D:=D) M W hu L G ne (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hz).2).1
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => sum k)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,
    ←Finset.sum_mul,Classification.NinePair.sum_fiber,Classification.NinePair.count_fiber] at all
  have cost : (∑ k,(base T (role i j k):ℝ))=(ordinaryBudget s:ℝ) := by exact_mod_cast seats s i j st
  have gain := charge_sum (D:=D) (hb:=hb) M hu s edge st
  change ((T.full:ℝ)+2*T.cut)*Real.pi ≤ ∑ k,ownerCharge T (role i j k) (u k) at gain
  have ang : (∑ l,δ l)=2*Real.pi := G.1
  rw [ang,cost] at all
  rw [hq] at faceArea
  have cap : (∑ l,area l)≤11*(26/10:ℝ) := by simpa [area,δ] using Classification.SignedShellArea.scaled G faceArea M.covering.1 qr
  cases s <;> norm_num [T,ordinaryBudget,price] at all gain <;> linarith only [all,gain,cap,Real.pi_gt_d4]

/-- In this physical eleven-site branch every edge between two of the
seventeen boundary owners is precisely an edge of their directed rim. -/
theorem eleven_no_chord {hb : (positiveOwners d).card=17} (ck : Checks) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hn : n≤29) (hs : P.size=9) (hq : Q.card=11) :
    NoChord D := by
  let o := ownerAt D hb
  have actual := (rim17 D hb).2.1
  intro edge E S
  obtain ⟨f,_,pair⟩ := Finset.mem_biUnion.mp E
  obtain ⟨_,card⟩ := Finset.mem_powersetCard.mp pair
  obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
  subst edge
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ S (Finset.mem_insert_self x _))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ S (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  have adj := mem_neighbors.mpr E
  have side (i j : Slot) (ne : i≠j) (adj : o j∈neighbors D.labels.1 (o i)) (short : steps i j≤3) :
      ({o i,o j}:Finset (Fin n))∈rimEdges D.labels.2 := by
    rcases (by native_decide : ∀ i j : Slot,i≠j → steps i j≤3 → j=nextOwner i ∨ steps i j=2 ∨ steps i j=3)
      i j ne short with one|two|three
    · rw [one]; exact rim_edge D hb i
    · exact (no_cut_of_eleven ck A M W hu P hn hs hq false adj two).elim
    · exact (no_cut_of_eleven ck A M W hu P hn hs hq true adj three).elim
  have ne : i≠j := fun h => xy (congrArg o h)
  rcases three_shell_chord A M W hu P hn hs adj with a|b
  · exact side i j ne adj a
  · rw [Finset.pair_comm]; exact side j i ne.symm (neighbor_symm adj) b

end
end DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut
