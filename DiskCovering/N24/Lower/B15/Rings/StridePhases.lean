module

public import DiskCovering.N24.Lower.B15.Rings.StridePorts

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.StrideGeometry
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length vsmul)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Circle DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.Wheel.PolarChordDistance Minimality.B13OwnerArea
open scoped Classical BigOperators
noncomputable section

def capUnits (n : ℕ) : ℤ := min 2260001 (788880*(n:ℤ))
def rootUnits {K : ℕ} (n : Fin K→ℕ) (h : Fin K) (j : ℕ) : ℤ :=
  (∑ k∈Finset.univ.filter (fun k : Fin K=>k.val<j),capUnits (n k))-
    (if h.val<j then (∑ t,capUnits (n t))-10000000 else 0)

theorem cap_units (n : ℕ) : capUnits n=10000000*(cap n:ℝ) := by
  change ((min 2260001 (788880*(n:ℤ)):ℤ):ℝ)=_
  rw [Int.cast_min,Int.cast_mul,Int.cast_natCast]
  simp only [cap,arcMax,Circle.GuardAngles.cap,Rat.cast_div,Rat.cast_ofNat]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤10000000)]
  apply congrArg₂ min <;> push_cast <;> ring

theorem root_units {K : ℕ} (n : Fin K→ℕ) (h : Fin K) (j : ℕ) :
    (rootUnits n h j:ℝ)=10000000*vertex (fun i=>cap (n i)) h j := by
  simp only [rootUnits,Int.cast_sub,Int.cast_sum,Int.cast_ite,Int.cast_zero,vertex,phasePrefix,excess]
  simp_rw [cap_units,←Finset.mul_sum]
  split_ifs <;> push_cast <;> ring

theorem prefix_succ {K : ℕ} (g : Fin K→ℝ) (i : Fin K) :
    phasePrefix g (i.val+1)=phasePrefix g i.val+g i := by
  let S:=Finset.univ.filter (fun k : Fin K=>k.val < i.val)
  have eq : Finset.univ.filter (fun k : Fin K=>k.val < i.val + 1)=insert i S := by
    ext k;simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff];omega
  change (∑ j∈Finset.univ.filter _,g j)=(∑ j∈S,g j)+g i
  rw [eq,Finset.sum_insert (by simp [S]),add_comm]

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (a : Action) {K : ℕ} (P : Ports (width D C H a) K)

theorem polar_frame (hu : D.rho≤comparisonRadius) (pos : 0<K) (G : Physical D C H a P) :
    ∃ theta : ℝ,∀ j : Fin K,
      let u:=p D (anchor D C H a P j)
      Circle.SixGuardRadius.clip u=polarPoint (Circle.SixGuardRadius.normRadius u)
        (theta+(if flip a then -1 else 1)*(2*Real.pi)*phasePrefix (gain D C H a P) j.val) := by
  let : NeZero K:=⟨Nat.ne_of_gt pos⟩
  let pt (i : Fin K):=p D (anchor D C H a P i)
  let g:=gain D C H a P
  let z:ℝ:=if flip a then -1 else 1
  have hp (i) : 0<length (pt i) := (range_of_owner D hu _).1
  obtain ⟨b,_,rep⟩:=DiskCovering.Geometry.Radial.DiskRadialShadow.polar_turn (hp 0)
  let theta:=2*Real.pi*b
  have base : pt 0=polarPoint (length (pt 0)) theta := by
    simpa only [theta,polarPoint,boundaryPoint,vsmul] using rep
  have angles (i : Fin K) : value (pt i) (pt (finRotate K i))=z*(2*Real.pi)*g i := by
    have t:=G.realized i
    change value (pt i) (pt (finRotate K i))/(2*Real.pi)=z*g i at t
    have seed:=(div_eq_iff (by positivity : 2*Real.pi≠0)).mp t
    rw [seed];ring
  have lift (j : Fin K) : pt j=polarPoint (length (pt j)) (theta+z*(2*Real.pi)*phasePrefix g j.val) := by
    cases K with
    | zero=>omega
    | succ k=>
      induction j using Fin.induction with
      | zero=>simpa [phasePrefix] using base
      | succ i ih=>
        have next : finRotate (k+1) i.castSucc=i.succ:=Fin.ext (by
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact Nat.mod_eq_of_lt i.succ.isLt)
        have b:=second_endpoint_phase (q:=pt i.succ) (hp i.castSucc) ih
        have δ:=angles i.castSucc;rw [next] at δ;rw [δ] at b
        have step:=prefix_succ g i.castSucc
        change phasePrefix g i.succ.val=phasePrefix g i.castSucc.val+g i.castSucc at step
        rw [step]
        convert b using 2
        ring
  exact ⟨theta,fun j=>Circle.SixGuardRadius.polar _ (lift j)⟩

end
end DiskCovering.N24.Lower.B15.Rings.StrideGeometry
