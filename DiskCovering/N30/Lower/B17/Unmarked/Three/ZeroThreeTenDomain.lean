module

public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFees

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFees
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

structure Entry where
  v : List Nat
  axis : Motion 10
  options : List Quote

def Entry.word (p : Entry) := original p.v p.axis
def entry (v : List Nat) (s : Motion 10) : Entry:=⟨v,s,quotes (original v s) v⟩
def options := DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront.residual.flatMap (fun v=>(rotations 10).map (entry v))

theorem has_axis (x : Motion 10) : x∈rotations 10:=by
  obtain ⟨i,b⟩:=x
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  cases b <;> simp

def degrees (m : Fin 1976) := (List.ofFn fun i : Fin 13=>Ten.ZeroTenDegree.incidence (Whole.Ten.TenLowMount.source m) i).toArray
def edges (m : Fin 1976) := (List.finRange 10).flatMap fun i=>
  ((List.finRange 10).filter (fun j=>decide (Ten.ZeroTenDegree.occurs (Whole.Ten.TenLowMount.source m)
    (Rings.RingRows.shellLabel i) (Rings.RingRows.shellLabel j)))).map ((i,·))
def quick (d : Array Nat) (ed : List (Fin 10×Fin 10)) (w : Code 10) : Bool:=
  let degree:=fun j : Fin 13=>d[j.val]?.getD 0+(if j.val<10 then advance w (j.val:Fin 10)+1 else 0)
  decide ((∀j : Fin 10,4≤degree (Rings.RingRows.shellLabel j)) ∧ (∃i : Fin 13,degree i≤5) ∧
    ∀q∈ed,¬(degree (Rings.RingRows.shellLabel q.1)=4 ∧ degree (Rings.RingRows.shellLabel q.2)=4))

theorem valid {m : Fin 1976} {w : Code 10} (h : Ten.ZeroTenDegree.valid m w) :
    quick (degrees m) (edges m) w=true:=by
  have eq (j : Fin 13) : (degrees m)[j.val]?.getD 0=Ten.ZeroTenDegree.incidence (Whole.Ten.TenLowMount.source m) j:=by
    fin_cases j <;> rfl
  have deq (j : Fin 13) : (degrees m)[j.val]?.getD 0+(if j.val<10 then advance w (j.val:Fin 10)+1 else 0)=Ten.ZeroTenDegree.degree m w j:=by
    rw [eq,Ten.ZeroTenDegree.degree]
  unfold quick
  apply decide_eq_true
  simp only [deq]
  refine ⟨h.1,h.2.1,?_⟩
  rintro ⟨a,b⟩ mem
  obtain ⟨i,_,source⟩:=List.mem_flatMap.mp mem
  obtain ⟨j,ok,same⟩:=List.mem_map.mp source
  cases same
  exact h.2.2 a b (of_decide_eq_true (List.mem_filter.mp ok).2)

def survives (d : Array Nat) (ed : List (Fin 10×Fin 10)) (fs : Cells) (b j : ℚ) (e : Entry) :=
  !(e.options.any (use fs b j)) && quick d ed e.word

def remaining (m : Fin 1976) : List Entry :=
  let t:=Ten.ZeroTenMulti.fee m
  if 368/100≤t.2 then [] else
    options.filter (survives (degrees m) (edges m) (ten m) t.1 t.2)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem physical (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) :
    ∃e∈remaining m,e.word=w:=by
  let motion:=Whole.Ten.TenLowMount.motion f
  let N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk threeCount K
  by_cases high:368/100≤(Ten.ZeroTenMulti.fee m).2
  · exact False.elim (DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit.excluded M P hk motion N (ten_atlas m) (by decide) hm hb whole S none high)
  have un:w.ear=Option.none:=by have h:=K.word.flag;cases mark:w.ear <;> simp_all
  let s:=firstThree w
  let v:=rep w
  let e:=entry v s
  have mem:v∈DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront.residual:=DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFront.physical M P hk hb hm whole S none K.low motion K.word
    (Ten.ZeroTenBalanced.three M P hk threeCount hm hb whole S none K)
  have orig:e.word=w:=undo w un s
  have included:e∈options:=List.mem_flatMap.mpr ⟨v,mem,List.mem_map.mpr ⟨s,has_axis s,rfl⟩⟩
  have prices:e.options.any (use (ten m) (Ten.ZeroTenMulti.fee m).1 (Ten.ZeroTenMulti.fee m).2)=false:=by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨q,mq,used⟩:=List.any_eq_true.mp hit
    change q∈quotes e.word v at mq
    rw [orig] at mq
    have no:=DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenFees.physical M P hk threeCount hm hb whole S none K v q mq
    rw [used] at no;exact Bool.noConfusion no
  refine ⟨e,?_,orig⟩
  rw [remaining,ite_eq_right high]
  apply List.mem_filter.mpr
  exact ⟨included,by simp [survives,prices,orig,valid (Ten.ZeroTenDegree.physical M P hk threeCount hm hb whole K none)]⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeTenDomain
