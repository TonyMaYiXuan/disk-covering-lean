module

public import DiskCovering.N28.Lower.B17.K10.Carrier
public import DiskCovering.N28.Lower.B17.Several.NineModel

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length_sq sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open B16.LowDegree.UnmarkedRing Classification.AnnularReading
open K10.TenOrientation (Triple)
open DiskCovering.N28.Lower.B17.Several.NineChart (Node sh)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)

structure Origin (M : Model A) where
  triangle : Triple
  member : triangle∈M.body.faces
  near : Node
  deep : 9≤near.val
  atFace : near∈K10.TenOrientation.corners triangle
  close : sqNorm (d (M.T.node near))≤upperRadius^2
  weights : Fin 3→ℝ
  nonneg : ∀ i,0≤weights i
  one : ∑ i,weights i=1
  fst : ∑ i,weights i*(d (M.T.node (select triangle i))).1=0
  snd : ∑ i,weights i*(d (M.T.node (select triangle i))).2=0
  energy : ∑ i,weights i*sqNorm (d (M.T.node (select triangle i)))≤upperRadius^2

theorem origin (Q : originalBlock A.root=interiorSites d) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) : Nonempty (Origin M):=by
  let P:=K10.TenCarrier.prepared A hp
  obtain ⟨f,⟨H⟩,inner⟩:=Geometry.CentralPatch.AffineCarrier.origin_inner_face P (hu.trans (by norm_num [upperRadius,upperRadiusQ]))
  obtain ⟨t,ht,eq⟩:=original M f (fun i hi=>Q.symm ▸ mem_interiorSites.mpr (inner i hi))
  let pos (i:Fin 3):=M.T.node (select t i)
  have verts : f.val = {pos 0, pos 1, pos 2} := by
    rw [←eq]
    simp [pos,select,K10.TenOrientation.corners,Classification.OneDeepPatch.Chart.push]
    rfl
  have hits (i:Fin 3):∃j:Fin 3,pos i=f.labels j:=by
    have mem : pos i ∈ f.val := by
      rw [verts]
      fin_cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases (f.mem_iff_labels _).mp mem with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  choose v reading using hits
  have inj:Function.Injective v:=by
    intro i j e
    exact (schema M).2 t ht (M.T.node.injective ((reading i).trans ((congrArg f.labels e).trans (reading j).symm)))
  let E:=Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩
  let w:=fun i=>H.weight (E i)
  have wt : ∑i,w i=1:=(E.sum_comp H.weight).trans H.sum_one
  have positive : ∀ i,0≤w i:=fun i=>H.nonnegative (E i)
  have read (i):f.labels (E i)=pos i:=(reading i).symm
  have rep (g : Point→ℝ) : (∑i,w i*g (d (pos i)))=∑i,H.weight i*g (d (f.labels i)):=by
    simpa only [read] using E.sum_comp (fun i=>H.weight i*g (d (f.labels i)))
  have ene : (∑i,w i*sqNorm (d (pos i)))≤upperRadius^2:=by
    rw [rep]
    have h:=H.own_witness_energy
    have small:=Geometry.Basic.ActualFaceSupport.faceSquareRadius_le P f
    have sq:=pow_le_pow_left₀ A.diagram.normalized.covering.1 hu.le 2
    have same: (∑i,H.weight i*sqNorm (d (f.labels i)))=H.energy:=by
      change _=∑i,H.weight i*sqDist (0,0) (d (f.labels i))
      simp [sqNorm,sqDist]
    have nonneg : 0 ≤ sqDist (0,0) (P.faceWitness f) := Geometry.Radial.RadialCapCore.sqDist_nonneg ..
    rw [same, h]
    linarith only [small, sq, nonneg]
  have near : ∃i,sqNorm (d (pos i))≤upperRadius^2:=by
    by_contra! off
    have some:∃i,0<w i:=by
      by_contra! none
      have sum:=Finset.sum_nonpos (s:=Finset.univ) (fun i _=>none i)
      linarith only [wt,sum]
    obtain ⟨j,hj⟩:=some
    have lt:=Finset.sum_lt_sum (s:=Finset.univ)
      (fun i _=>mul_le_mul_of_nonneg_left (off i).le (positive i)) ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (off j) hj⟩
    rw [←Finset.sum_mul,wt,one_mul] at lt
    exact (not_lt_of_ge ene) lt
  obtain ⟨j,close⟩:=near
  let z:=select t j
  have deep : 9≤z.val:=by
    by_contra! hi
    let i:Fin 9:=⟨z.val,hi⟩
    have zi : z=sh i:=Fin.ext (Nat.mod_eq_of_lt z.isLt).symm
    change sqNorm (d (M.T.node z))≤_ at close
    rw [zi,M.rim] at close
    have lo:=shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem (M.S.map i))).2
    have raise:=pow_le_pow_left₀ (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ]) lo 2
    rw [length_sq] at raise
    have u : upperRadius^2<(1-3*upperRadius)^2:=by norm_num [upperRadius,upperRadiusQ]
    linarith only [close,raise,u]
  exact ⟨⟨t,ht,z,deep,by fin_cases j <;>simp [z,select,K10.TenOrientation.corners],close,w,positive,wt,
    (rep Prod.fst).trans H.x_coordinate,(rep Prod.snd).trans H.y_coordinate,ene⟩⟩

def bary (t : Triple) (p : Point):Point:=
  ((1-p.1-p.2)*(d (M.T.node t.1)).1+p.1*(d (M.T.node t.2.1)).1+p.2*(d (M.T.node t.2.2)).1,
   (1-p.1-p.2)*(d (M.T.node t.1)).2+p.1*(d (M.T.node t.2.1)).2+p.2*(d (M.T.node t.2.2)).2)

end
end DiskCovering.N28.Lower.B17.Several.Nine
