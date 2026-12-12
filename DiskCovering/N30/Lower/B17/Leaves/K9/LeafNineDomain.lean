module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDomain
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section
private theorem bit_zero : ∀m : Fin 16,(∀t : Fin 4,m.val.testBit t.val=false) → m.val=0:=by decide
private theorem bit_one : ∀(m : Fin 16) (a : Fin 4),m.val.testBit a.val=true →
    (∀t : Fin 4,m.val.testBit t.val=true → t=a) → m.val=2^a.val:=by decide

private theorem count_fours {n : ℕ} (w : Fin n→ℕ) :
    count 4 (List.ofFn w)=(Finset.univ.filter (fun i=>w i=4)).card:=by
  unfold count;rw [←List.countP_eq_length_filter]
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.ofFn_succ,List.countP_cons,Fin.card_filter_univ_succ,ih]
    by_cases h:w 0=4 <;> simp [h]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (B : Band M P V 8 i)
local notation "W" => word M P V i B

theorem digit (k : Fin 4) (r : Bool) (kind : allocation k r=[V.l,V.q,V.r]) :
    ((word M P V i B).body)∈digits 8 (17-(role k).sum):=by
  have h:=congrArg List.sum kind
  have count:=B.total
  have size : 17-(role k).sum=((word M P V i B).body.sum):=by
    cases r <;> simp [allocation] at h <;> change _=(List.ofFn B.width).sum <;> omega
  have small : ∀n∈((word M P V i B).body),n≤4:=by intro n hn;obtain ⟨j,eq⟩:=List.mem_ofFn.mp hn;exact eq ▸ B.widths j
  rw [size];simpa [word] using DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.digit_mem ((word M P V i B).body) small

include A in
theorem masks_actual (size : P.size=9) (k : Fin 4) (r : Bool) (kind : allocation k r=[V.l,V.q,V.r]) :
    ((word M P V i B).ears)∈rawMasks k ((word M P V i B).body) := by
  let Fs:=Finset.univ.filter (fun j : Fin 8=>B.width j=4)
  have all (j : Fin 8) (four : B.width j=4) :=
    DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry.four_breaks M P A V B four size
  have hcount : count 4 ((word M P V i B).body)=Fs.card:=count_fours B.width
  have unique : Fs.card≤1:=Finset.card_le_one_iff.mpr (fun {j v} hj hv=>
    (all j (Finset.mem_filter.mp hj).2).2.1 v (Finset.mem_filter.mp hv).2)
  have m : (role k).sum=V.l+V.q+V.r:=by
    have h:=congrArg List.sum kind
    cases r <;> simpa [allocation,Nat.add_assoc] using h
  have one : 0<Fs.card→(role k).sum=2:=by
    intro pos;obtain ⟨j,mem⟩:=Finset.card_pos.mp pos
    exact m.trans (all j (Finset.mem_filter.mp mem).2).1
  have allowed : ¬(1<count 4 ((word M P V i B).body) ∨ 0<count 4 ((word M P V i B).body) ∧ (role k).sum≠2):=by rw [hcount];omega
  rw [rawMasks,maskChoices,ite_eq_right allowed]
  by_cases witness:∃(j : Fin 8) (t : Fin 4),(B.mask j).testBit t.val=true
  · obtain ⟨j,t,bit⟩:=witness
    have bound:=(B.markAt j t bit).1
    have masks_eq (a : Fin 8) : B.mask a=if a=j then 2^t.val else 0:=by
      by_cases aj:a=j
      · subst a;simp only [ite_true]
        exact bit_one ⟨_,B.maskBound j⟩ t bit (fun v hv=>(DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry.one_mark M P A V B hv bit).2)
      · rw [ite_eq_right aj]
        apply bit_zero ⟨_,B.maskBound a⟩
        intro v;apply Bool.eq_false_iff.mpr;intro hv
        exact aj (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSpanGeometry.one_mark M P A V B hv bit).1
    have list : ((word M P V i B).ears)=(List.replicate 8 0).set j.val (2^t.val):=by
      apply List.ext_getElem (by simp [word])
      intro n h₁ h₂
      have lt : n<8:=by simpa [word] using h₁
      let v : Fin 8:=⟨n,lt⟩
      simp only [word,List.getElem_ofFn]
      by_cases e:n=j.val
      · simp [masks_eq,e]
      · have u : v≠j:=fun h=>e (congrArg Fin.val h)
        rw [List.getElem_set_ne (Ne.symm e),List.getElem_replicate]
        simp [v,masks_eq,u]
    have ok : ¬(0<count 4 ((word M P V i B).body) ∧ B.width j≠4):=by
      rintro ⟨positive,neq⟩
      rw [hcount] at positive
      obtain ⟨a,am⟩:=Finset.card_pos.mp positive
      have four:=(Finset.mem_filter.mp am).2
      exact neq (((all a four).2.2 j t bit) ▸ four)
    refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨(B.width j,j.val),?_,?_⟩))
    · apply List.mk_mem_zipIdx_iff_getElem?.mpr
      simp only [word,List.getElem?_ofFn,j.isLt,↓reduceDIte]
    · dsimp only
      rw [ite_eq_right ok]
      exact List.mem_map.mpr ⟨t.val,List.mem_range.mpr (by omega),list.symm⟩
  · have masks_eq (a : Fin 8) : B.mask a=0:=bit_zero ⟨_,B.maskBound a⟩
      (fun t=>Bool.eq_false_iff.mpr (fun ht=>witness ⟨a,t,ht⟩))
    have eq : ((word M P V i B).ears)=List.replicate 8 0:=by simp [word,masks_eq]
    exact List.mem_cons.mpr (Or.inl eq)

def reading (rev : Bool) (w : Word) := if rev then backwards w else w

include A in
/-- Normalize the pendant and its entire exterior together. The chosen orientation
respects a one-step parent prefix or suffix and the offset of the leaf ear. -/
theorem dispatch (size : P.size=9) :
    ∃(k : Fin 4) (r : Bool),allocation k r=[V.l,V.q,V.r] ∧ leafMask k r=B.leafMask ∧
      (((word M P V i B).ears)∈masks k ((word M P V i B).body) ∨ ∃(rev : Bool) (ps : List Pick),patch k ps∈bank ∧
        (rev=true→k.val=0 ∨ k.val=2) ∧ admissible k (reading (r.xor rev) W) ps=true) := by
  obtain ⟨k,r,kind,mark⟩:=kinds M P V i B
  have d:=digit M P V i B k r kind
  have m:=masks_actual M P A V i B size k r kind
  refine ⟨k,r,kind,mark,?_⟩
  cases r
  · simpa [reading] using route k W d m
  · obtain ⟨length,sum,ears,involution,rings⟩:=orientation k W d m
    have cost : ((word M P V i B).body.sum)=17-(role k).sum:=by
      have pos:=congrArg List.sum kind
      have root:=B.total
      simp [allocation] at pos
      change (List.ofFn B.width).sum=_;omega
    have small : ∀n∈(backwards W).body,n≤4:=by
      intro n nm
      obtain ⟨j,e⟩:=List.mem_ofFn.mp (List.mem_reverse.mp nm);exact e ▸ B.widths j
    have d':=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.digit_mem (backwards W).body small
    rw [length,sum,cost] at d'
    rcases route k (backwards W) d' ears with ring|⟨rev,ps,banked,side,fits⟩
    · exact Or.inl (rings.mp ring)
    · refine Or.inr ⟨rev,ps,banked,side,?_⟩
      cases rev <;> simpa [reading,involution] using fits

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDomain
