module

public import DiskCovering.N26.Lower.Minimality.NineFans
public import DiskCovering.N26.Lower.B15.Physical.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.PhysicalFans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N26.Lower.Minimality.OwnerCuts
open DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)

/-- Absolute original circular owner labels are 0 through 14. The following
labels are the original rim in its proved positive order. -/
def place (j : ℕ) : Fin D.m := if j<15 then owner D hb ⟨j%15,by omega⟩ else
  A.rim.vertex ⟨(j-15)%A.rim.size,Nat.mod_lt _ (by have := A.seven; omega)⟩

theorem place_owner (j : Fin 15) : place D A hb j.val=owner D hb j := by
  simp [place,j.isLt,Nat.mod_eq_of_lt j.isLt]

theorem place_shell (i : Fin A.rim.size) : place D A hb (15+i.val)=A.rim.vertex i := by
  simp [place,Nat.mod_eq_of_lt i.isLt]

theorem place_injective {j k : ℕ} (jl : j<15+A.rim.size) (kl : k<15+A.rim.size)
    (eq : place D A hb j=place D A hb k) : j=k := by
  by_cases jo : j<15 <;> by_cases ko : k<15
  · have je := place_owner D A hb ⟨j,jo⟩
    have ke := place_owner D A hb ⟨k,ko⟩
    exact congrArg Fin.val ((owner_injective D hb) (je.symm.trans (eq.trans ke)))
  · let s : Fin A.rim.size := ⟨k-15,by omega⟩
    have ke : place D A hb k=A.rim.vertex s := by simpa [s,show 15+(k-15)=k by omega] using place_shell D A hb s
    have map := (place_owner D A hb ⟨j,jo⟩).symm.trans (eq.trans ke)
    exact (mem_interiorSites.mp (DiskCovering.N26.Lower.Minimality.EightOrder.site_interior D A s) (map ▸ D.boundary.owner_boundary _)).elim
  · let s : Fin A.rim.size := ⟨j-15,by omega⟩
    have je : place D A hb j=A.rim.vertex s := by simpa [s,show 15+(j-15)=j by omega] using place_shell D A hb s
    have map := (place_owner D A hb ⟨k,ko⟩).symm.trans (eq.symm.trans je)
    exact (mem_interiorSites.mp (DiskCovering.N26.Lower.Minimality.EightOrder.site_interior D A s) (map ▸ D.boundary.owner_boundary _)).elim
  · simp only [place,ite_eq_right jo,ite_eq_right ko,A.rim.vertex.injective.eq_iff] at eq
    have v:=congrArg Fin.val eq
    simp only [Nat.mod_eq_of_lt (show j-15<A.rim.size by omega),Nat.mod_eq_of_lt (show k-15<A.rim.size by omega)] at v
    omega

variable (full : originalBlock A.root=interiorSites D.center)

def join (i : Fin A.rim.size) : Face := ⟨(DiskCovering.N26.Lower.Minimality.EightOrder.mark D hb A i).val,
  15+(finRotate A.rim.size i).val,15+i.val⟩
def ordinary (i : Fin A.rim.size) (j : Fin (A.advance i)) : Face :=
  ⟨(DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i j.castSucc).val,(DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i j.succ).val,15+i.val⟩
def cap (i : Fin A.rim.size) (j : Fin (A.advance i)) : Face :=
  let a := DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i j.castSucc
  ⟨a.val,(finRotate 15 a).val,(finRotate 15 (finRotate 15 a)).val⟩

def rows : List Face :=
  (List.finRange A.rim.size).flatMap fun i =>
    join D A hb i :: (List.finRange (A.advance i)).flatMap fun j =>
      ordinary D A hb full i j :: (if DiskCovering.N26.Lower.Minimality.NineFans.width D A hb full i j=2 then [cap D A hb full i j] else [])

def trueRow (site : ℕ → Fin D.m) (t : Face) : Prop := TrueFace D (site t.a) (site t.b) (site t.c)

theorem row_sound (hR : R≤workingUpper) {t : Face} (ht : t∈rows D A hb full) :
    trueRow D (place D A hb) t := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp ht
  rcases List.mem_cons.mp mem with rfl|f
  · let s := A.rim.support i
    let u := A.rim.vertex i
    let v := A.rim.vertex (finRotate A.rim.size i)
    have init : TrueFace D v u s := ⟨A.rim.outsideFace i,
      (A.rim.outside_vertices i).trans (by ext x; simp [s,u,v,or_comm,or_assoc,or_left_comm]),A.rim.outside_edge i⟩
    simpa only [trueRow,join,place_owner,place_shell,DiskCovering.N26.Lower.Minimality.EightOrder.mark_site] using (init.rotate D).rotate D
  · obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp f
    rcases List.mem_cons.mp mem with rfl|ear
    · obtain ⟨shape,dir⟩ := DiskCovering.N26.Lower.Minimality.NineFans.row D A hb full i j
      simp only [trueRow,ordinary,place_owner,place_shell]
      exact ⟨_,shape.trans (by ext x; simp [or_assoc,or_comm]),dir⟩
    · split at ear <;> rename_i cond
      · have eq := List.mem_singleton.mp ear
        subst t
        simp only [trueRow,cap,place_owner,owner,DiskCovering.N26.Lower.Minimality.OwnerCuts.next D hb]
        have back : (finCongr hb.symm) (DiskCovering.N26.Lower.Minimality.NineFans.ownerAt D A hb full i j.castSucc)=A.ownerAt full i j.castSucc :=
          (finCongr hb).symm_apply_apply _
        rw [back]
        obtain ⟨f,hf,dir⟩ := DiskCovering.N26.Lower.Minimality.NineFans.ear D A hb full hR i j cond
        exact ⟨f,hf,dir⟩
      · exact (List.not_mem_nil ear).elim

/-- Cyclic reorderings of a positive original triangular face. -/
def equivalent (t u : Face) : Bool :=
  decide (t=u ∨ ⟨t.b,t.c,t.a⟩=u ∨ ⟨t.c,t.a,t.b⟩=u)

theorem equivalent_sound (s : ℕ → Fin D.m) (t u : Face) (eq : equivalent t u=true)
    (hu : trueRow D s u) : trueRow D s t := by
  rcases of_decide_eq_true eq with e|e|e
  · simpa only [e] using hu
  · subst u; exact (hu.rotate D).rotate D
  · subst u; exact hu.rotate D

/-- The symbolic faces contain the entire oriented OII, OOI and true
ear portion of the full original annulus. -/
def covered (source : List Face) (t : Face) : Bool := source.any fun u => equivalent t u

theorem covered_sound (hR : R≤workingUpper) {t : Face} (ok : covered (rows D A hb full) t=true) :
    trueRow D (place D A hb) t := by
  obtain ⟨u,hu,e⟩ := List.any_eq_true.mp ok
  exact equivalent_sound D _ t u e (row_sound D A hb full hR hu)

end
end DiskCovering.N26.Lower.Minimality.PhysicalFans
