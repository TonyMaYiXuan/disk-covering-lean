module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatternBill

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Energy.Schur.Exact.HermitianSchur
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17)
variable (s : Pattern) (C : Chart D hb (exteriorSource s))

private theorem peg (q : Fin 17) :
    C.site (own q.val)=D.boundary.owner (ownerIndex D hb C.start C.back q):=by
  simpa [own,Nat.mod_eq_of_lt q.isLt] using C.owner q

private theorem following (q : Fin 17) : own (q.val+1)=own (q+1).val:=by
  unfold own;congr 1
  simp [Fin.val_add]

theorem one (hr : D.rho≤(U:ℝ)) (q : Fin 17) (v : ℕ) (f : D.Face)
    (range : 17≤v ∧ v<(exteriorSource s).witnessStart)
    (af : C.site (own q.val)∈f.val) (bf : C.site (own (q.val+1))∈f.val) (vf : C.site v∈f.val)
    (na : C.site v≠C.site (own q.val)) (nb : C.site v≠C.site (own (q.val+1))) :
    eval (point D hb C) (softBlock q.val v (own q.val) (own (q.val+1))).1≤(28/5:ℝ)*(U:ℝ)^2 := by
  let anchor:=pinIndex D hb C.start C.back q
  have first := C.first
  have small (i : ℕ) : 17≤own i ∧ own i<(exteriorSource s).witnessStart:=by unfold own;omega
  rw [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft.value,site D hb C _ range.1 range.2,pin D hb C q,site D hb C _ (small _).1 (small _).2,
    site D hb C _ (small _).1 (small _).2,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft.reflected,dist_mirror,dist_mirror,following q,peg,peg]
  rw [following q,peg] at bf nb
  rw [peg] at af na
  rcases endpoints D hb C.start q C.back with ⟨before,after⟩|⟨before,after⟩
  · simp only [before,after] at af bf na nb ⊢
    exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft.physical D hr anchor f af bf vf na nb
  · simp only [before,after] at af bf na nb ⊢
    have h:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft.physical D hr anchor f bf af vf nb na
    have swap (A B Q : Point) : B16.Individual.ReflectedSlack.other A B Q=B16.Individual.ReflectedSlack.other B A Q:=by
      ext <;> dsimp [B16.Individual.ReflectedSlack.other] <;> ring
    rw [swap,add_comm (sqDist _ _) (sqDist _ _)]
    exact h

def triangleSlots (t : Triangle) := [t.1,t.2.1,t.2.2]

/-- Recover the third physical vertex of a true boundary face directly from its
three installed labels. The two swapped owner orientations share the same switch. -/
theorem all (hr : D.rho≤(U:ℝ)) (original : ∀t∈selected s,∃f : D.Face,
    f.val={C.site t.1,C.site t.2.1,C.site t.2.2}) (b : Block) (member : b∈extras s) :
    eval (point D hb C) b.1≤(b.2:ℝ)*(U:ℝ)^2 := by
  unfold extras at member
  by_cases soft : s.soft
  · rw [ite_eq_left soft] at member
    obtain ⟨t,trow,entry⟩:=List.mem_flatMap.mp member
    obtain ⟨q,qmem,choice⟩:=List.mem_filterMap.mp entry
    let i:=own q
    let j:=own (q+1)
    let nodes:=triangleSlots t
    let third:=(nodes.filter (fun n=>n != i && n != j)).headD 0
    change (if i∈nodes ∧ j∈nodes then some (softBlock q third i j) else none)=some b at choice
    split at choice
    next hit=>
      have eq:=Option.some.inj choice
      subst b
      let u : Fin 17:=⟨q,List.mem_range.mp qmem⟩
      obtain ⟨f,labels⟩:=original t trow
      have order:=List.mem_iff_get.mp trow
      obtain ⟨k,kf⟩:=order
      have index : (t,k.val)∈(exteriorSource s).faces.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr
        (by change (selected s)[k.val]?=some t;rw [List.getElem?_eq_getElem k.isLt];exact congrArg some kf)
      have slots (a : ℕ) (h : a∈nodes) : 17≤a ∧ a<(exteriorSource s).witnessStart:=
        ⟨(C.corners t k.val index a h).1,(C.corners t k.val index a h).2.1⟩
      have inside (a : ℕ) (h : a∈nodes) : C.site a∈f.val:=by
        rw [labels];simp only [nodes,triangleSlots,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> simp
      have allNe {a b c : Fin D.m} (card : ({a,b,c}:Finset _).card=3) :
          a≠b ∧ a≠c ∧ b≠c:=by
        constructor
        · intro e
          have h : ({b,c}:Finset _).card≤2:=Finset.card_le_two
          rw [e,Finset.insert_idem] at card;omega
        constructor
        · intro e
          have h : ({c,b}:Finset _).card≤2:=Finset.card_le_two
          rw [e,show ({c,b,c}:Finset _)={c,b} by ext y;simp [or_comm]] at card
          omega
        · intro e
          have h : ({a,c}:Finset _).card≤2:=Finset.card_le_two
          rw [e,show ({a,c,c}:Finset _)={a,c} by ext y;simp] at card;omega
      have count:=f.card
      rw [labels] at count
      have distinct:=allNe count
      have different : i≠j:=by
        dsimp [i,j,own];have h:=u.isLt
        change q<17 at h
        omega
      have inA:=hit.1
      have inB:=hit.2
      obtain ⟨a,b',c⟩:=t
      change i∈[a,b',c] ∧ j∈[a,b',c] at hit
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      have neq : C.site a≠C.site b' ∧ C.site a≠C.site c ∧ C.site b'≠C.site c:=by
        exact distinct
      have ab : a≠b':=fun e=>neq.1 (congrArg C.site e)
      have ac : a≠c:=fun e=>neq.2.1 (congrArg C.site e)
      have bc : b'≠c:=fun e=>neq.2.2 (congrArg C.site e)
      have ok : third∈nodes ∧ C.site third≠C.site i ∧ C.site third≠C.site j:=by
        rcases hit with ⟨hi|hi|hi,hj|hj|hj⟩ <;>
          first
          | exact absurd (hi.trans hj.symm) different
          | simp [third,nodes,triangleSlots,hi,hj,ab,ab.symm,ac,ac.symm,bc,bc.symm,
              neq.1,neq.1.symm,neq.2.1,neq.2.1.symm,neq.2.2,neq.2.2.symm]
      have h1 := one D hb s C hr u third f (slots _ ok.1) (inside _ inA) (inside _ inB)
        (inside _ ok.1) ok.2.1 ok.2.2
      simpa only [softBlock,u,i,j,Rat.cast_div,Rat.cast_ofNat] using h1
    next=>simp at choice
  · simp [soft] at member

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount
