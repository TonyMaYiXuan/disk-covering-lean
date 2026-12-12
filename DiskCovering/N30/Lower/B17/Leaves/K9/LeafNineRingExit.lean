module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

def allocation (k : Fin 4) (reverse : Bool) :=
  if reverse then (role k).reverse else role k
def leafMask (k : Fin 4) (reverse : Bool) : ℕ :=
  if k.val=3 then (if reverse then 2 else 1) else 0

def raw (k : Fin 4) := (digits 8 (17-(role k).sum)).flatMap (fun b=>(masks k b).map (LeafNineWords.Word.mk b))

def eligible (k : Fin 4) (w : Word) := k.val≠0 ∧ k.val≠2 ∨ ordinal w≤ordinal (reflected w)
instance (k : Fin 4) (w : Word) : Decidable (eligible k w) := inferInstanceAs (Decidable (_ ∨ _))

private theorem check_mirror : ∀k : Fin 4,(raw k).all (fun w=>
    decide ((reflected w).ears∈masks k (reflected w).body ∧
    (reflected w).body.length=8 ∧ (reflected w).body.sum=w.body.sum ∧
    reflected (reflected w)=w))=true:=by native_decide

private theorem symmetric : ∀k : Fin 4,¬(k.val≠0 ∧ k.val≠2) →
    allocation k false=allocation k true ∧ leafMask k false=leafMask k true:=by decide

theorem reflected_entry (k : Fin 4) (w : Word) (mem : w∈raw k) :
    (reflected w).ears∈masks k (reflected w).body ∧ (reflected w).body.length=8 ∧
    (reflected w).body.sum=w.body.sum ∧ reflected (reflected w)=w:=
  of_decide_eq_true (List.all_eq_true.mp (check_mirror k) w mem)

theorem direct_entry (k : Fin 4) (w : Word) (mem : w∈raw k) (ok : eligible k w) : w∈words 9 k:=by
  obtain ⟨b,bd,wm⟩:=List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨b,bd,List.mem_filter.mpr ⟨wm,decide_eq_true ok⟩⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (V : Roles M.diagram (p:=p) (x:=x)) (i : Fin P.size) (B : Band M P V 8 i)
local notation "W" => word M P V i B

theorem kinds : ∃(k : Fin 4) (r : Bool),allocation k r=[V.l,V.q,V.r] ∧ leafMask k r=B.leafMask := by
  have shape:=V.triple
  have choice:=B.leafKind
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨l,q,r⟩|⟨l,q,r⟩|⟨l,q,r⟩|⟨l,q,r⟩
  · have mask : B.leafMask=0:=by omega
    exact ⟨0,false,by simp [allocation,role,l,q,r],mask.symm⟩
  · have mask : B.leafMask=0:=by omega
    exact ⟨1,false,by simp [allocation,role,l,q,r],mask.symm⟩
  · have mask : B.leafMask=0:=by omega
    exact ⟨1,true,by simp [allocation,role,l,q,r],mask.symm⟩
  · rcases (show B.leafMask=0 ∨ B.leafMask=1 ∨ B.leafMask=2 by omega) with m|m|m
    · exact ⟨2,false,by simp [allocation,role,l,q,r],m.symm⟩
    · exact ⟨3,false,by simp [allocation,role,l,q,r],m.symm⟩
    · exact ⟨3,true,by simp [allocation,role,l,q,r],m.symm⟩

theorem preword (k : Fin 4) (r : Bool) (kind : allocation k r=[V.l,V.q,V.r])
    (ears : ((word M P V i B).ears)∈masks k ((word M P V i B).body)) : W∈raw k := by
  have sum:=congrArg List.sum kind
  cases r <;> simp [allocation] at sum
  all_goals
    have small : ∀a∈((word M P V i B).body),a≤4:=by
      intro a am;obtain ⟨j,eq⟩:=List.mem_ofFn.mp am;exact eq ▸ B.widths j
    have count:=B.total
    have bound : 17-(role k).sum=((word M P V i B).body.sum):=by change _=(List.ofFn B.width).sum;omega
    exact List.mem_flatMap.mpr ⟨((word M P V i B).body),by rw [bound];simpa [word] using DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.digit_mem ((word M P V i B).body) small,
      List.mem_map.mpr ⟨((word M P V i B).ears),ears,rfl⟩⟩

/-- The common ring kernel excludes every permitted exterior width and ear schedule,
regardless of its original orientation or its lexicographic representative. -/
theorem excluded (hb : M.diagram.B=17) (hk : P.size=9) (S : Classification.OriginalShape.Shape M P)
    (three : (deepSites M.diagram.center).card=3) (k : Fin 4) (r : Bool)
    (kind : allocation k r=[V.l,V.q,V.r]) (mark : leafMask k r=B.leafMask)
    (ears : ((word M P V i B).ears)∈masks k ((word M P V i B).body)) : False := by
  have here:=preword M P V i B k r kind ears
  obtain ⟨re,rl,rs,inv⟩:=reflected_entry k W here
  have reverseMem : reflected W∈raw k:=by
    have size : ((word M P V i B).body.sum)=17-(role k).sum:=by
      have l:=congrArg List.sum kind
      have nums:=B.total
      cases r <;> simp [allocation] at l <;> change (List.ofFn B.width).sum=_ <;> omega
    have valid : ∀j∈(reflected W).body,j≤4:=by
      intro j hj
      change j∈(List.ofFn B.width).reverse at hj
      obtain ⟨a,e⟩:=List.mem_ofFn.mp (List.mem_reverse.mp hj)
      exact e ▸ B.widths a
    have d:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.digit_mem (reflected W).body valid
    rw [rl,rs,size] at d
    exact List.mem_flatMap.mpr ⟨_,d,List.mem_map.mpr ⟨_,re,rfl⟩⟩
  let normal:=k.val≠0 ∧ k.val≠2
  have forward (knd : allocation k false=[V.l,V.q,V.r]) (mk : leafMask k false=B.leafMask)
      (order : eligible k W) : False:=
    DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineForward.ring M P V i B hb hk S three k knd mk ears order
  have flipped (knd : allocation k true=[V.l,V.q,V.r]) (mk : leafMask k true=B.leafMask)
      (order : eligible k (reflected W)) : False:=
    DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.ring M P V i hb B hk S three k (reflected W) (direct_entry k _ reverseMem order) knd mk inv
  by_cases all : normal
  · cases r
    · exact forward kind mark (Or.inl all)
    · exact flipped kind mark (Or.inl all)
  have pairs:=symmetric k all
  have a : allocation k false=[V.l,V.q,V.r]:=by cases r <;> first | exact kind | exact pairs.1.trans kind
  have b : leafMask k false=B.leafMask:=by cases r <;> first | exact mark | exact pairs.2.trans mark
  rcases le_total (ordinal W) (ordinal (reflected W)) with pos|rev
  · exact forward a b (Or.inr pos)
  · exact flipped (pairs.1.symm.trans a) (pairs.2.symm.trans b) (Or.inr (by rwa [inv]))

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRingExit
