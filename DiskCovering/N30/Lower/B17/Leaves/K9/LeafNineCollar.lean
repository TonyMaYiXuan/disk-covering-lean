module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts
public import DiskCovering.N30.Lower.B15.PositiveCells.BandOffsets
public import DiskCovering.N30.Lower.B15.PositiveCells.BandPhases
public import DiskCovering.N30.Lower.B15.Annulus.Rows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (V : Roles M.diagram (p:=p) (x:=x))

private theorem path_add (s : Fin M.diagram.B) (a b : ℕ) : path D (path D s a) b=path D s (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

abbrev advance (q : Fin P.size) (j : ℕ) := B15.PositiveCells.ShellFan.shifted M P q.val false j

def countWidth {k : ℕ} (width : Fin k→ℕ) (j : ℕ) := B15.Annulus.countBefore (List.ofFn width) j

private theorem sum_step {k : ℕ} (w : Fin k→ℕ) {j : ℕ} (hj : j<k) :
    countWidth w (j+1)=countWidth w j+w ⟨j,hj⟩ := by
  have h:=B15.PositiveCells.ShellFan.count_succ (List.ofFn w) (j:=j) (by simpa using hj)
  rw [List.getElem_ofFn] at h
  exact h

private theorem letter {k : ℕ} (w : Fin k→ℕ) {j a : ℕ} (hj : j≤k) (ha : a<countWidth w j) :
    ∃v : Fin k,v.val<j ∧ countWidth w v.val≤a ∧ a<countWidth w v.val+w v := by
  induction j with
  | zero=>simp [countWidth,B15.Annulus.countBefore] at ha
  | succ j ih=>
    have small : j<k:=by omega
    rw [sum_step w small] at ha
    by_cases prev : a<countWidth w j
    · obtain ⟨v,vj,lo,hi⟩:=ih (by omega) prev
      exact ⟨v,by omega,lo,hi⟩
    · exact ⟨⟨j,small⟩,by simp,by dsimp at *;omega,ha⟩

include A in
/-- Rotate the original ordered shell cycle to the actual parent once. The run after the
pendant begins at the outermost outgoing parent port and ends on the first incoming port.
Its length is the complement of the parent/pendant interval in the original 17-cycle. -/
theorem original {k : ℕ} (size : P.size=k+1) (q : Fin P.size) (pq : P.vertex q=p) :
    ∃w : Fin k→ℕ,(∀j,w j≤4) ∧ V.l+V.q+V.r+(List.ofFn w).sum=17 ∧
    ∀j : Fin k,∃ne : P.vertex (advance M P q (j.val+1))≠p,
      w j=span M P A (advance M P q (j.val+1)) ne ∧
      (support M P (advance M P q j.val))=path D V.a (V.l+V.q+V.r+countWidth w j.val) := by
  let atRim:=advance M P q
  let m:=V.l+V.q+V.r
  have m3 : m≤3:=V.small
  have m2 : 2≤m:=by have h:=V.leafSpan;dsimp [m];omega
  have start : atRim 0=q:=by
    apply Fin.ext;change (0+q.val)%P.size=q.val;simp [Nat.mod_eq_of_lt q.isLt]
  have next (j : ℕ) : atRim (j+1)=finRotate P.size (atRim j):=B15.PositiveCells.ShellFan.shifted_step M P q.val false j
  have prior (j : ℕ) : previous P (atRim (j+1))=atRim j:=by rw [next,previous,Equiv.symm_apply_apply]
  have back : atRim (k+1)=q:=by
    rw [←size];simpa only [Nat.zero_add] using (B15.PositiveCells.ShellFan.shifted_period M P q.val false 0).trans start
  have last : atRim k=previous P q:=by rw [←prior k,back]
  have fresh (j : Fin k) : P.vertex (atRim (j.val+1))≠p:=by
    intro e
    have same:=(P.vertex.injective (e.trans pq.symm)).trans start.symm
    have jlt:=j.isLt
    have n:=B15.PositiveCells.ShellFan.shifted_inj M P q.val false (u:=j.val+1) (v:=0) (by omega) (by omega) same
    omega
  let w:=fun j : Fin k=>span M P A (atRim (j.val+1)) (fresh j)
  obtain ⟨left,right⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePorts.endpoints M P A V q pq
  have phase (j : ℕ) (bound : j≤k) : support M P (atRim j)=path D V.a (m+countWidth w j):=by
    induction j with
    | zero=>simpa [countWidth,B15.Annulus.countBefore,start,m] using right
    | succ j ih=>
      have small : j<k:=by omega
      let v : Fin k:=⟨j,small⟩
      have h:=(DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun.original M P A (atRim (j+1)) (fresh v)).2
      change path D (support M P (previous P (atRim (j+1)))) (w v)=support M P (atRim (j+1)) at h
      rw [prior,ih (by omega),path_add] at h
      rw [sum_step w small,←Nat.add_assoc]
      exact h.symm
  have returned:=phase k le_rfl
  rw [last,left] at returned
  have periodic : (V.a.val+(m+countWidth w k))%17=V.a.val:=by
    have hv:=congrArg Fin.val returned.symm
    have hb:=A.boundary
    simpa only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] using hv
  obtain ⟨g,gq,guard⟩:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard.unit D A.leaf V
  let pos:=V.l+g
  have under : pos<m:=by dsimp [pos,m];omega
  have short : m+countWidth w k≤17+pos:=by
    by_contra! far
    have cut : 17+pos-m<countWidth w k:=by omega
    obtain ⟨j,_,low,high⟩:=letter w le_rfl cut
    let t:=17+pos-m-countWidth w j.val
    have below : t<w j:=by dsimp [t];omega
    have absent:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineGuard.omit M P A (atRim (j.val+1)) (fresh j) t below
    rw [prior,phase _ j.isLt.le,path_add] at absent
    have e : m+countWidth w j.val+t=17+pos:=by dsimp [t];omega
    have cycle : path D V.a (17+pos)=path D V.a pos:=by
      apply Fin.ext;have hb:=A.boundary;simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb];omega
    rw [e,cycle] at absent
    exact absent guard
  have sum : m+countWidth w k=17:=by
    have vb : V.a.val<17:=A.boundary ▸ V.a.isLt
    dsimp only [pos,m] at *;omega
  refine ⟨w,fun j=>cap M P A _ (fresh j),?_,fun j=>⟨fresh j,rfl,phase _ j.isLt.le⟩⟩
  simpa [countWidth,B15.Annulus.countBefore,List.take_of_length_le (by simp : (List.ofFn w).length≤k)] using sum

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCollar
