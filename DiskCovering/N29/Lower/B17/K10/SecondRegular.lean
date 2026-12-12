module

public import DiskCovering.N29.Lower.B17.K10.SecondSeparation
public import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (PerturbationCurve blend circumcenter cross dot length length_nonneg sqDist_pos sqNorm vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open scoped BigOperators Classical
noncomputable section

theorem radius_product {a b c z : Point} (eq : sqDist z a=sqDist z b ∧ sqDist z a=sqDist z c) :
    4*orient a b c^2*sqDist z a=sqDist a b*sqDist b c*sqDist c a := by
  let u:=vsub b a;let v:=vsub c a;let w:=vsub z a
  have sub (p q : Point) : sqNorm (vsub p q)=sqDist p q:=by rfl
  have ub : 2*dot w u=sqNorm u:=by
    dsimp [dot,w,u,vsub,sqNorm];have k:=eq.1;dsimp [sqDist] at k;nlinarith only [k]
  have vc : 2*dot w v=sqNorm v:=by
    dsimp [dot,w,v,vsub,sqNorm];have k:=eq.2;dsimp [sqDist] at k;nlinarith only [k]
  have algebra : 4*cross u v^2*sqNorm w=sqNorm v*(2*dot w u)^2+sqNorm u*(2*dot w v)^2-2*dot u v*(2*dot w u)*(2*dot w v) := by
    dsimp [cross,dot,sqNorm];ring
  rw [ub,vc] at algebra
  calc
    4*orient a b c^2*sqDist z a=4*cross u v^2*sqNorm w := by rw [sub];rfl
    _=_:=algebra
    _=_:=by dsimp [sqNorm,dot,sqDist,u,v,vsub];ring

def reserved {n : Nat} (x : Fin n→Point) : Finset ℝ :=
  Finset.univ.image fun t : Fin n×Fin n×Fin n=>length (circumcenter (x t.1) (x t.2.1) (x t.2.2))

theorem unique_pair {n : Nat} {x : Fin n→Point} (inject : Function.Injective x) {z : Point}
    (regular : length z∉reserved x) {i j k : Fin n} (ij : i≠j)
    (tie : sqDist z (x i)=sqDist z (x j) ∧ sqDist z (x i)=sqDist z (x k)) : k=i ∨ k=j := by
  by_contra! bad
  have nz {a b : Fin n} (ne : a≠b) : sqDist (x a) (x b)≠0:=fun h=>ne (by by_contra hn;exact (sqDist_pos (inject.ne hn)).ne' h)
  have area : orient (x i) (x j) (x k)≠0:=by
    intro h
    have price:=radius_product tie
    rw [h] at price
    exact (mul_ne_zero (mul_ne_zero (nz ij) (nz bad.2.symm)) (nz bad.1)) (by simpa using price.symm)
  have same:=Geometry.Basic.PerturbationCurve.equidistant_center_unique area tie (Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ area)
  apply regular
  rw [same]
  exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {F : Frame D S} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem sites_injective (M : CappedMinimum 29 n r d) : Function.Injective (rho d) := by
  intro i j h
  apply M.distinct;apply Prod.ext
  · have z:=congrArg Prod.fst h
    exact mul_left_cancel₀ (by norm_num : B17Unit22.DeepCircle.Q≠0) z
  · have z:=congrArg Prod.snd h
    exact mul_left_cancel₀ (by norm_num : B17Unit22.DeepCircle.Q≠0) z

structure AtRadius (R : Realized F C) (s : ℝ) where
  point : Fin R.row.walk.length→Point
  inject : Function.Injective point
  length_eq : ∀ i,length (point i)=s
  cut : ∀ i,let e:=R.row.walk.get i
    ∃ t∈Set.Ioc (0:ℝ) 1,point i=blend t (F.center (realizedFace C e.outer)) (F.center (coreFace C e.inner)) ∧
      sqDist (point i) (circleSites C e.a)=sqDist (point i) (circleSites C e.b) ∧
      ∀ j∈[shellPoint C e.a,shellPoint C e.b],nearest d j (point i) ∧ sqDist (point i) (rho d j)≤(B17Unit22.DeepCircle.Q*r)^2

theorem approximate (R : Realized F C) (M : CappedMinimum 29 n r d) {lower : ℝ} (h : lower<B17Unit22.SecondFrontier.boundary) :
    ∃ s∈Set.Ioo lower B17Unit22.SecondFrontier.boundary,s∉reserved (rho d) ∧ Nonempty (AtRadius R s) := by
  let J:=Fin R.row.walk.length
  let e:=fun i : J=>R.row.walk.get i
  let u:=fun i : J=>F.center (coreFace C (e i).inner)
  let v:=fun i : J=>F.center (realizedFace C (e i).outer)
  have present : (Finset.univ : Finset J).Nonempty:=⟨⟨0,by have := R.size.1; omega⟩,by simp⟩
  let H:=Finset.univ.sup' present (fun i=>length (u i))
  have hi : H<B17Unit22.SecondFrontier.boundary:=(Finset.sup'_lt_iff present).mpr (fun i _=>(R.contact (e i) (List.get_mem ..)).1)
  obtain ⟨s,mem,free⟩:=(Set.Ioo_infinite (max_lt h hi)).exists_notMem_finset (reserved (rho d))
  have cutAt (i : J) : ∃ t∈Set.Ioc (0:ℝ) 1,let z:=blend t (v i) (u i)
      length z=s ∧ sqDist z (circleSites C (e i).a)=sqDist z (circleSites C (e i).b) ∧
      ∀ j∈[shellPoint C (e i).a,shellPoint C (e i).b],nearest d j z ∧ sqDist z (rho d j)≤(B17Unit22.DeepCircle.Q*r)^2 := by
    obtain ⟨_,out,ends⟩:=R.contact (e i) (List.get_mem ..)
    have inside : length (u i)<s:=
      (Finset.le_sup' (fun i=>length (u i)) (Finset.mem_univ i)).trans_lt ((le_max_right _ H).trans_lt mem.1)
    obtain ⟨t,tm,rad,bis,bud⟩:=B17Unit22.SecondFrontier.segment (r:=B17Unit22.DeepCircle.Q*r) ((length_nonneg _).trans inside.le) inside.le (mem.2.le.trans out)
      (shellPoint C (e i).a) (shellPoint C (e i).b)
      (fun j hj=>F.nearest_paid _ j (ends j hj).1) (fun j hj=>F.nearest_paid _ j (ends j hj).2)
    have positive : 0<t:=by
      apply lt_of_le_of_ne tm.1;intro z
      have cl : length (u i)=s:=by simpa [←z,blend] using rad
      exact inside.ne cl
    exact ⟨t,⟨positive,tm.2⟩,rad,bis,bud⟩
  choose t tmem cost using cutAt
  let X:=fun i=>blend (t i) (v i) (u i)
  have labelInj : Function.Injective (shellPoint C):=(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C).injective.comp (by decide : Function.Injective Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex)
  have inject : Function.Injective X:=by
    intro i j eq
    have unique (a b : J) (same : X a=X b) (k : RimIndex) (hit : k∈({(e b).a,(e b).b}:Finset RimIndex)) :
        k∈({(e a).a,(e a).b}:Finset RimIndex):=by
      have ha:=((cost a).2.2 (shellPoint C (e a).a) (by simp)).1
      have inside : shellPoint C k∈[shellPoint C (e b).a,shellPoint C (e b).b]:=by
        rcases (by simpa using hit : k=(e b).a ∨ k=(e b).b) with h|h <;> simp [h]
      have hK : nearest d (shellPoint C k) (X a):=by rw [same];exact ((cost b).2.2 _ inside).1
      have reg : length (X a)∉reserved (rho d):=by rw [(cost a).1];exact free
      have dist : shellPoint C (e a).a≠shellPoint C (e a).b:=labelInj.ne (R.distinct _ (List.get_mem ..))
      have sameDist:=le_antisymm (ha (shellPoint C k)) (hK (shellPoint C (e a).a))
      rcases unique_pair (sites_injective M) reg dist ⟨(cost a).2.1,sameDist⟩ with h|h <;> simp [labelInj h]
    exact R.pairId i j (Finset.Subset.antisymm (by intro k hk;exact unique j i eq.symm k hk) (by intro k hk;exact unique i j eq k hk))
  exact ⟨s,⟨(le_max_left _ H).trans_lt mem.1,mem.2⟩,free,
    ⟨⟨X,inject,fun i=>(cost i).1,fun i=>⟨t i,tmem i,rfl,(cost i).2⟩⟩⟩⟩
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas
