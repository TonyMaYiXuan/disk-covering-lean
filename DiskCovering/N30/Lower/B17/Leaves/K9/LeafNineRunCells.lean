module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (i : Fin P.size) (away : P.vertex i≠p)
local notation "k" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.length M P A i
local notation "S" => slot M P A i away
local notation "T" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i

def pos (j : Fin (k+1)) := S j-S 0
def cut (t : ℕ) : Prop := ∃ j : Fin k,pos M P A i away j.castSucc=t ∧ S j.succ=S j.castSucc+2

def mask := (if cut M P A i away 0 then 1 else 0)+(if cut M P A i away 1 then 2 else 0)+
  (if cut M P A i away 2 then 4 else 0)+(if cut M P A i away 3 then 8 else 0)

theorem bit (t : ℕ) (lt : t<4) : (mask M P A i away).testBit t=true ↔ cut M P A i away t := by
  interval_cases t <;> unfold mask <;> split_ifs <;> simp_all <;> decide

def root := support M P (previous P i)
def atOwner (t : ℕ) := O D (path D (root M P i) t)

private theorem pos_mono : StrictMono (pos M P A i away) := by
  intro a b lt
  have a0:=(increasing M P A i away).monotone (Fin.zero_le a)
  have diff:=increasing M P A i away lt
  unfold pos;omega

private theorem paid_or_ear (j : Fin k) :
    let t:=pos M P A i away j.castSucc
    let O:=atOwner M P i
    let s:=P.vertex i
    (S j.succ=S j.castSucc+1 ∧ Nonempty (Cell D (O t) (O (t+1)) s)) ∨
    (S j.succ=S j.castSucc+2 ∧ Nonempty (Cell D (O t) (O (t+1)) (O (t+2))) ∧
      Nonempty (Cell D (O t) (O (t+2)) s)) := by
  let t:=pos M P A i away j.castSucc
  let u:=owner M P A i away j.castSucc
  let v:=owner M P A i away j.succ
  let s:=P.vertex i
  let f:=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨j.val+1,by have q:=j.isLt;unfold DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.length at q;omega⟩
  have a0:=(increasing M P A i away).monotone (Fin.zero_le j.castSucc)
  have atU : path D (root M P i) t=u:=order M P A i away j.castSucc
  have atV:=order M P A i away j.succ
  change path D (root M P i) (S j.succ-S 0)=v at atV
  have left : atOwner M P i t=O D u:=congrArg M.diagram.boundary.owner atU
  have labels : f.val={s,O D u,O D v}:=(DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.atom M P A i _ (label M P A i away j.castSucc)
    (label M P A i away j.succ)).1
  have inside:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  rcases slots M P A i away j with ⟨plus,ord⟩|⟨plus,ear⟩
  · have v1 : path D (root M P i) (t+1)=v:=by
      rw [show t+1=S j.succ-S 0 by dsimp [t,pos];omega];exact atV
    have advance : N D u=v:=by rw [path_step,atU] at v1;exact v1
    have right : atOwner M P i (t+1)=O D v:=congrArg M.diagram.boundary.owner v1
    have edge:=Classification.BoundaryFacePrices.directed D u
    have advance' : M.diagram.boundary.next u=v:=advance
    rw [ord,advance'] at edge
    exact Or.inl ⟨plus,⟨⟨f,by rw [left,right,labels];ext z;simp [s,or_assoc,or_comm],
      by rw [left,right];exact edge⟩⟩⟩
  · have v2 : path D (root M P i) (t+2)=v:=by
      rw [show t+2=S j.succ-S 0 by dsimp [t,pos];omega];exact atV
    have one : path D (root M P i) (t+1)=N D u:=by rw [path_step,atU]
    have two : N D (N D u)=v:=by rw [show t+2=(t+1)+1 by omega,path_step,one] at v2;exact v2
    have named : f.val={O D u,O D (N D (N D u)),s}:=by
      rw [two,labels];ext z;simp [or_comm,or_assoc]
    have paid:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan.marked D inside named A.boundary
    have right : atOwner M P i (t+2)=O D (N D (N D u)):=by rw [two];exact congrArg M.diagram.boundary.owner v2
    refine Or.inr ⟨plus,?_⟩
    rw [left,right,show atOwner M P i (t+1)=O D (N D u) from congrArg M.diagram.boundary.owner one]
    exact paid

theorem mask_bound : mask M P A i away<16:=by unfold mask;split_ifs <;> decide

theorem marked_position (t : Fin 4) (on : (mask M P A i away).testBit t.val=true) :
    t.val+2≤span M P A i away ∧ ∃f : M.diagram.Face,Ear D f (path D (root M P i) t.val) := by
  obtain ⟨j,start,gap⟩:=(bit M P A i away t.val t.isLt).mp on
  have seq:=increasing M P A i away
  have fst:=seq.monotone (Fin.zero_le j.castSucc)
  have last:=seq.monotone (Fin.le_last j.succ)
  have atU:=order M P A i away j.castSucc
  change path D (root M P i) (pos M P A i away j.castSucc)=_ at atU
  rw [start] at atU
  constructor
  · unfold span;unfold pos at start;omega
  · rcases slots M P A i away j with ⟨single,_⟩|⟨_,actual⟩
    · omega
    · exact ⟨_,atU.symm ▸ actual⟩

theorem receiver : ∃C : Bridge D (root M P i) (path D (root M P i) (span M P A i away)),C.middle=P.vertex i := by
  have a:=leg M P A i away 0
  have b:=leg M P A i away (Fin.last k)
  rw [first] at a
  rw [last,←(original M P A i away).2] at b
  exact ⟨⟨P.vertex i,originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1,a.symm,b⟩,rfl⟩

/-- Every boundary edge in the finite run is either a plain SOO, the pure first edge of an ear,
or its actual mixed companion. The formulas also allow a zero-width star. -/
theorem fan (t : ℕ) (lt : t<span M P A i away) :
    let O:=atOwner M P i
    let s:=P.vertex i
    if (mask M P A i away).testBit t then Nonempty (Cell D (O t) (O (t+1)) (O (t+2)))
    else if 0<t ∧ (mask M P A i away).testBit (t-1) then Nonempty (Cell D (O (t-1)) (O (t+1)) s)
    else Nonempty (Cell D (O t) (O (t+1)) s) := by
  let V:=pos M P A i away
  let n:=span M P A i away
  have n4:=cap M P A i away
  have p0 : V 0=0:=Nat.sub_self _
  have pn : V (Fin.last k)=n:=rfl
  have mono : StrictMono V:=pos_mono M P A i away
  have inc:=increasing M P A i away
  have lt4 : t<4:=by omega
  have range : ∀t<n,∃j : Fin k,V j.castSucc≤t ∧ t<V j.succ:=by
    intro a h;exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard.between V (by rw [p0];omega) (by rwa [pn])
  obtain ⟨j,left,right⟩:=range t lt
  have unique {l : Fin k} (lo : V l.castSucc≤t) (hi : t<V l.succ) : l=j:=by
    apply Fin.ext
    by_contra neq
    rcases lt_or_gt_of_ne neq with less|more
    · have low : l.succ≤j.castSucc:=by change l.val+1≤j.val;omega
      have edge:=mono.monotone low;omega
    · have low : j.succ≤l.castSucc:=by change j.val+1≤l.val;omega
      have edge:=mono.monotone low;omega
  have origin:=inc.monotone (Fin.zero_le j.castSucc)
  have span1 {l : Fin k} {m : ℕ} (x : S l.succ=S l.castSucc+m) : V l.succ=V l.castSucc+m:=by
    have floor:=inc.monotone (Fin.zero_le l.castSucc);dsimp [V,pos];omega
  rcases paid_or_ear M P A i away j with ⟨step,single⟩|⟨step,pure,mixed⟩
  · have delta:=span1 step
    have base : V j.castSucc=t:=by omega
    have notNow : ¬cut M P A i away t:=by
      rintro ⟨l,a,two⟩
      change V l.castSucc=t at a
      have same:=unique a.le (by rw [←a,span1 two];omega)
      subst l;omega
    have notPrev : ¬(0<t ∧ (mask M P A i away).testBit (t-1)):=by
      rintro ⟨gt,prev⟩
      obtain ⟨l,a,two⟩:=(bit M P A i away _ (by omega)).mp prev
      change V l.castSucc=t-1 at a
      have shift:=span1 two
      have same:=unique (l:=l) (by omega) (by omega)
      subst l;omega
    have zero : (mask M P A i away).testBit t=false:=Bool.eq_false_iff.mpr (fun b=>notNow ((bit M P A i away t lt4).mp b))
    dsimp only
    rw [zero]
    simp only [Bool.false_eq_true,ite_false]
    rw [ite_eq_right notPrev,←base]
    exact single
  · have delta:=span1 step
    rcases (show t=V j.castSucc ∨ t=V j.castSucc+1 by omega) with atFirst|second
    · have yes:=(bit M P A i away t lt4).mpr ⟨j,atFirst.symm,step⟩
      dsimp only
      rw [ite_eq_left yes,atFirst]
      exact pure
    · have prev : 0<t ∧ (mask M P A i away).testBit (t-1)=true:=by
        refine ⟨by omega,(bit M P A i away _ (by omega)).mpr ⟨j,?_,step⟩⟩
        change V j.castSucc=t-1;omega
      have zero : (mask M P A i away).testBit t=false:=by
        apply Bool.eq_false_iff.mpr;intro now
        obtain ⟨l,a,two⟩:=(bit M P A i away t lt4).mp now
        change V l.castSucc=t at a
        have same:=unique a.le (by rw [←a,span1 two];omega)
        subst l;omega
      dsimp only
      rw [zero]
      simp only [Bool.false_eq_true,ite_false]
      rw [ite_eq_left prev,show t-1=V j.castSucc by omega,show t+1=V j.castSucc+2 by omega]
      exact mixed

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRunCells
