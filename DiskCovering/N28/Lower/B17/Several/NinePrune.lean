module

public import DiskCovering.N28.Lower.B17.Several.NineGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length_sq sqNorm sqNorm_nonneg)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open K10.TenGrid (Triangle Parameter P Contains radiusAt center)
open K10.TenOrientation (Triple corners)
open DiskCovering.N28.Lower.B17.Several.NineChart (sh)
open scoped Classical BigOperators

def mass {K : Type*} [Ring K] (t : Triple) (a b : K):K:=
  (if t.1.val<9 then 1-a-b else 0)+(if t.2.1.val<9 then a else 0)+(if t.2.2.val<9 then b else 0)
def minimum (t : Triple) (T : Triangle):ℚ:=
  min (mass t T.a.1 T.a.2) (min (mass t T.b.1 T.b.2) (mass t T.c.1 T.c.2))
def prune (t : Triple) (p : List (Fin 4)):Bool:=
  decide (upperRadiusQ^2<minimum t (mesh p)*(1-3*upperRadiusQ)^2)

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A) (F : Origin M)

private theorem interpolate {t : Triple} {T : Triangle} {u v : ℝ} (hit : Contains T u v):
    (minimum t T:ℝ)≤mass t u v:=by
  obtain ⟨w,pos,sum,x,y⟩:=hit
  let ps:Fin 3→Parameter:=![T.a,T.b,T.c]
  have floor (i:Fin 3) : (minimum t T:ℝ)≤mass t (P (ps i)).1 (P (ps i)).2:=by
    have c:minimum t T≤mass t (ps i).1 (ps i).2:=by
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    by_cases l:t.1.val<9 <;> by_cases m:t.2.1.val<9 <;> by_cases r:t.2.2.val<9 <;>
      simp only [mass,l,m,r,ite_true,ite_false] at c ⊢ <;> exact_mod_cast c
  have lb:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (floor i) (pos i))
  rw [←Finset.sum_mul,sum,one_mul] at lb
  have identity: (∑i,w i*mass t (P (ps i)).1 (P (ps i)).2)=mass t u v:=by
    simp [Fin.sum_univ_succ,P] at x y sum
    rw [←x,←y]
    by_cases l:t.1.val<9 <;> by_cases m:t.2.1.val<9 <;> by_cases r:t.2.2.val<9 <;>
      simp [Fin.sum_univ_succ,mass,l,m,r,ps] <;> linarith only [sum]
  exact lb.trans_eq identity

theorem keep (hn : NormalizedCover d upperRadius) (p : List (Fin 4))
    (hit : Contains (mesh p) (F.weights 1) (F.weights 2)) : prune F.triangle p=false:=by
  let t:=F.triangle
  let c:ℝ:=(1-3*upperRadius)^2
  have weightedLower (i:Fin 3) : F.weights i*(if (select t i).val<9 then c else 0)≤
      F.weights i*sqNorm (d (M.T.node (select t i))):=by
    apply mul_le_mul_of_nonneg_left _ (F.nonneg i)
    split
    next h=>
      let j:Fin 9:=⟨(select t i).val,h⟩
      have eq:select t i=sh j:=Fin.ext (Nat.mod_eq_of_lt (select t i).isLt).symm
      rw [eq,M.rim,←length_sq]
      apply pow_le_pow_left₀ (by norm_num [upperRadius,upperRadiusQ])
      exact shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem (M.S.map j))).2
    next=>exact sqNorm_nonneg _
  have bound:=(Finset.sum_le_sum (s:=Finset.univ) (fun i _=>weightedLower i)).trans F.energy
  have sum:=F.one
  simp [Fin.sum_univ_succ] at sum
  have w0 : F.weights 0=1-F.weights 1-F.weights 2:=by linarith only [sum]
  have changeMass : (∑i,F.weights i*(if (select t i).val<9 then c else 0))=mass t (F.weights 1) (F.weights 2)*c:=by
    by_cases l:t.1.val<9 <;> by_cases m:t.2.1.val<9 <;> by_cases r:t.2.2.val<9 <;>
      simp [Fin.sum_univ_succ,select,mass,w0,l,m,r] <;> ring
  rw [changeMass] at bound
  have lower:=mul_le_mul_of_nonneg_right (interpolate (t:=t) hit) (sq_nonneg (1-3*upperRadius))
  apply Bool.eq_false_iff.mpr
  intro impossible
  have bad := of_decide_eq_true (show decide (upperRadiusQ^2<minimum t (mesh p)*(1-3*upperRadiusQ)^2)=true from impossible)
  have hard:upperRadius^2<(minimum t (mesh p):ℝ)*(1-3*upperRadius)^2:=by unfold upperRadius;exact_mod_cast bad
  exact (not_lt_of_ge (lower.trans bound)) hard
end
end DiskCovering.N28.Lower.B17.Several.Nine
