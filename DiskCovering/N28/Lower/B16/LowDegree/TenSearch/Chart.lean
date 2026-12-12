module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Router

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.LocalPort DiskCovering.N28.Lower.B16.LowDegree.WideCore

def shell (i : Fin 10) : Vertex:=i.castLE (by decide)
def deep (j : Fin 2) : Vertex:=⟨10+j.val,by have:=j.isLt; omega⟩
def renamed (flip : Bool) : Equiv.Perm Vertex:=if flip then Equiv.swap 10 11 else Equiv.refl _
def relabel (flip : Bool) (X : Finset Face) := X.image (Finset.map (renamed flip).toEmbedding)

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {rev : Bool} (S : Reading 10 A.rim.size rev)

structure FrameSites {rev : Bool} (S : Reading 10 A.rim.size rev) where
  T : Chart A 12
  onShell : ∀ i,T.node (shell i)=DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i
  inDeep : ∀ i : Vertex,10 ≤ i.val → T.node i∈deepSites d

theorem pair_count (h16 : C.count=16) (h10 : A.rim.size=10) (Q : originalBlock A.root=interiorSites d) :
    (deepSites d).card=2 ∧ (originalBlock A.root).card=12 := by
  have c:=DiskCovering.N28.Lower.B16.DeepCount.count_patch A
  have b:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16,←Q] at b
  omega

def chart (h16 : C.count=16) (h10 : A.rim.size=10) (Q : originalBlock A.root=interiorSites d) : FrameSites S := by
  obtain ⟨two,twelve⟩:=pair_count (A:=A) h16 h10 Q
  let D:=(deepSites d).orderEmbOfFin two
  let v (i : Vertex) := if h : i.val<10 then DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val,h⟩ else D ⟨i.val-10,by have:=i.isLt; omega⟩
  have dmem (j : Fin 2) : D j∈deepSites d:=Finset.orderEmbOfFin_mem _ _ j
  have sep (i : Fin 10) (j : Fin 2) : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i≠D j:=fun e=>(Finset.mem_sdiff.mp (dmem j)).2
    (e ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map i))).2)
  have inj : Function.Injective v := by
    intro i j e
    by_cases h : i.val<10 <;> by_cases g : j.val<10
    · have eq : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val, h⟩ = DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨j.val, g⟩ := by
        simpa only [v, dite_eq_left h, dite_eq_left g] using e
      exact Fin.ext (congrArg (fun i : Fin 10 => i.val) (S.map.injective (A.rim.vertex.injective eq)))
    · exact False.elim (sep ⟨i.val, h⟩ ⟨j.val-10, by omega⟩ (by
        simpa only [v, dite_eq_left h, dite_eq_right g] using e))
    · exact False.elim (sep ⟨j.val, g⟩ ⟨i.val-10, by omega⟩ (by
        simpa only [v, dite_eq_right h, dite_eq_left g] using e.symm))
    · have de : D ⟨i.val-10, by omega⟩ = D ⟨j.val-10, by omega⟩ := by
        simpa only [v, dite_eq_right h, dite_eq_right g] using e
      have eq := congrArg Fin.val (D.injective de)
      change i.val-10=j.val-10 at eq
      apply Fin.ext; omega
  let e : Vertex ↪ Fin 28:=⟨v,inj⟩
  have on (i : Fin 10) : e (shell i)=DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i:=by simp [e,v,shell,i.isLt]
  have indeep (i : Vertex) (hi : 10 ≤ i.val) : e i ∈ deepSites d := by
    change (if h : i.val < 10 then DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val,h⟩
      else D ⟨i.val-10, by omega⟩) ∈ deepSites d
    rw [dite_eq_right (not_lt.mpr hi)]
    exact dmem _
  refine ⟨⟨e,Finset.eq_of_subset_of_card_le ?_ ?_⟩,on,indeep⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hu
    by_cases hi : i.val<10
    · exact (on ⟨i.val,hi⟩).symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (S.map ⟨i.val,hi⟩))).1
    · exact A.deep (indeep i (by omega))
  · simp [twelve]

variable {S} (L : FrameSites S)
def swap (flip : Bool) : FrameSites S := by
  let e:=(renamed flip).toEmbedding.trans L.T.node
  have ident (i : Vertex) : renamed flip (renamed flip i)=i:=by cases flip <;> simp [renamed]
  have sh (i : Fin 10) : renamed flip (shell i)=shell i := by
    have ne (t : Vertex) (ha : 10≤t.val) : shell i≠t := fun eq=>by have vv:=congrArg Fin.val eq; have hi:=i.isLt; change i.val=t.val at vv; omega
    cases flip <;> simp [renamed,Equiv.swap_apply_def,ne 10 (by decide),ne 11 (by decide)]
  refine ⟨⟨e, ?_⟩, ?_, ?_⟩
  · rw [←L.T.image]
    ext x
    constructor <;> intro hx <;> obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hx
    · exact Finset.mem_map.mpr ⟨renamed flip i,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_map.mpr ⟨renamed flip i,Finset.mem_univ _,congrArg L.T.node (ident i)⟩
  · intro i
    change L.T.node (renamed flip (shell i)) = _
    rw [sh]
    exact L.onShell i
  · intro i hi
    change L.T.node (renamed flip i) ∈ deepSites d
    apply L.inDeep
    cases flip
    · exact hi
    · simp only [renamed,ite_true,Equiv.swap_apply_def]
      split_ifs <;> first | decide | exact hi

theorem swapped_patch (flip : Bool) : (swap L flip).T.patch=relabel flip L.T.patch := by
  let p:=renamed flip
  have rev (i : Vertex) : p (p i)=i:=by cases flip <;> simp [p,renamed]
  let moved (t : Face):=t.map p.toEmbedding
  have undo (t : Face) : moved (moved t)=t := by
    ext i
    constructor
    · rintro hm
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hm
      obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hj
      exact (rev a).symm ▸ ha
    · intro hm
      exact Finset.mem_map.mpr ⟨p i,Finset.mem_map.mpr ⟨i,hm,rfl⟩,rev i⟩
  have push (t : Face) : (swap L flip).T.push t=L.T.push (moved t):=by
    simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.push,swap,moved,Finset.map_map]
    rfl
  have eq (f : Face) : f∈(swap L flip).T.patch ↔ moved f∈L.T.patch := by
    simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.patch,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,push,moved,Finset.card_map]
  ext f
  constructor
  · intro h; exact Finset.mem_image.mpr ⟨moved f,(eq f).mp h,undo f⟩
  · intro h; obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h; exact (eq _).mpr (by rwa [undo])

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch
