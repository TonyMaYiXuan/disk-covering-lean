module

public import DiskCovering.N29.Lower.B15.Four.RepairRoles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (inside outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (index)
open Index.Domain.Witness B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem angles_three (i : Fin 16) (g : Fin 14→ℝ) {a b c : Fin 14} (eq : face i={a,b,c})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (66/100)*(∑ z∈chargedCorners i,g z)=(w a:ℝ)*g a/100+(w b:ℝ)*g b/100+(w c:ℝ)*g c/100:=by
  by_cases pa : priced a=true <;> by_cases pb : priced b=true <;> by_cases pc : priced c=true <;>
    simp [chargedCorners,Finset.sum_filter,eq,w,pa,pb,pc,ab,ac,bc] <;> ring

theorem zero_pay (B : Index.Domain.Witness.Supplemental 119 D Q)
    (A : Autonomous d mark r D.labels Q) {T : Orientation D.labels} (i : Fin 16) :
    pay T ((face i).image B.site)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d ((face i).image B.site):=by
  have cover : disk.image (fun f=>f.image B.site)=central D Q:=row.symm ▸ B.faces
  have member : (face i).image B.site∈central D Q:=cover ▸ Finset.mem_image_of_mem _
    (Finset.mem_image_of_mem face (Finset.mem_univ i))
  have no : Disjoint ((face i).image B.site) (positiveOwners d):=Finset.disjoint_left.mpr
    (fun j hj=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp member).2 hj))
  simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp no]

theorem central_angle (B : Index.Domain.Witness.Supplemental 119 D Q)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (i : Fin 16) (notZero : (chargedCorners i).card≠0) :
    let f:=(face i).image B.site
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(66/100)*(∑ z∈chargedCorners i,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (B.site z))≤
      (if (chargedCorners i).card=1 then (2081/1000:ℝ) else 2763/1000):=by
  let F:=(face i).image B.site
  have cover : disk.image (fun f=>f.image B.site)=central D Q:=row.symm ▸ B.faces
  have member : F∈central D Q:=cover ▸ Finset.mem_image_of_mem _
    (Finset.mem_image_of_mem face (Finset.mem_univ i))
  have fm : F∈D.labels.1:=(Finset.mem_filter.mp member).1
  obtain ⟨a,b,c,eq,ab,ac,bc,wa,wb,wc⟩:=sorted i
  have hh (z) (h : z∈face i) : B.site z∈F:=Finset.mem_image_of_mem _ h
  have am := hh a (by rw [eq];simp)
  have bm := hh b (by rw [eq];simp)
  have cm := hh c (by rw [eq];simp)
  have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at hu;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [hu]
  have ar : DiskCovering.N29.Lower.Classification.OriginalScaled.value (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) T d F=DiskCovering.N29.Lower.Classification.OriginalArea.area T d F:=by
    rw [scaled_area T pos fm am bm cm (B.site.injective.ne ab) (B.site.injective.ne ac) (B.site.injective.ne bc)]
    have entire:=pos_three fm am bm cm (B.site.injective.ne ab) (B.site.injective.ne ac) (B.site.injective.ne bc)
    rw [←entire,area_three T pos (entire.symm ▸ fm)]; rfl
  have fees:=angles_three i (fun z=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F (B.site z)) eq ab ac bc
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d F+_≤_
  rw [fees]
  rw [ite_eq_right notZero] at wc
  have counts:= (index i).2.2.2.1
  by_cases one : (chargedCorners i).card=1
  · have ntwo : (chargedCorners i).card≠2:=by omega
    rw [ite_eq_right ntwo] at wb
    have h:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical one_grid qp unit M T pos fm am bm cm
      (B.site.injective.ne ab) (B.site.injective.ne ac) (B.site.injective.ne bc)
    rw [ar] at h
    norm_num [simplexCaps,Vector.get] at h
    rw [wa,wb,wc,ite_eq_left one]
    norm_num
    linarith only [h]
  · have two : (chargedCorners i).card=2:=by omega
    rw [ite_eq_left two] at wb
    have h:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical two_grid qp unit M T pos fm am bm cm
      (B.site.injective.ne ab) (B.site.injective.ne ac) (B.site.injective.ne bc)
    rw [ar] at h
    norm_num [simplexCaps,Vector.get] at h
    rw [wa,wb,wc,ite_eq_right one]
    norm_num
    linarith only [h]

theorem pay_face (B : Index.Domain.Witness.Supplemental 119 D Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size) (i : Fin 16) :
    let f:=(face i).image B.site
    pay T f+(∑ h∈slots P f,pay T (outerFace P h))+
      66/100*(∑ z∈chargedCorners i,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (B.site z))≤(roof i:ℝ):=by
  let f:=(face i).image B.site
  have cover : disk.image (fun f=>f.image B.site)=central D Q:=row.symm ▸ B.faces
  have member : f∈central D Q:=cover ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem face (Finset.mem_univ i))
  have count : (slots P f).card≤nb i:=slot_bound P cycle B.site cover _
  have cR : ((slots P f).card:ℝ)≤(nb i:ℝ):=by exact_mod_cast count
  change pay T f+_+_≤_
  by_cases none : (chargedCorners i).card=0
  · have h:=cluster_cost P A M hu T pos cycle f member
    simp only [Finset.card_eq_zero.mp none,Finset.sum_empty,mul_zero,add_zero]
    simp only [roof,ite_eq_left none,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.clusterUnit] at h
    linarith only [h,cR]
  have nz := Finset.card_pos.mp (Nat.pos_of_ne_zero none)
  have small:= (index i).2.2.2.2.1 nz
  have core:=central_angle B M hu T pos i none
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+_≤_ at core
  rw [zero_pay B A]
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(∑ h∈slots P f,pay T (outerFace P h))+
    66/100*(∑ z∈chargedCorners i,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (B.site z))≤_
  by_cases empty : (slots P f).card=0
  · simp only [Finset.card_eq_zero.mp empty,Finset.sum_empty,add_zero]
    by_cases one : nb i=1
    · have cnt : (chargedCorners i).card=1:=by have:=(index i).2.2.2.2.2 one;omega
      simp [roof,one,cnt] at core ⊢
      linarith only [core]
    · by_cases countOne : (chargedCorners i).card=1
      · simpa [roof,none,one,countOne] using core
      · simpa [roof,none,one,countOne] using core
  · have one : nb i=1:=by omega
    have cnt : (chargedCorners i).card=1:=by have:=(index i).2.2.2.2.2 one;omega
    obtain ⟨z,zid⟩:=Finset.card_eq_one.mp cnt
    obtain ⟨h,hid⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
    have zc : z∈chargedCorners i:=zid.symm ▸ Finset.mem_singleton_self _
    obtain ⟨zf,pr⟩:=Finset.mem_filter.mp zc
    obtain ⟨j,hj⟩:=positive_deep _ pr
    have deep : B.site z∈deepSet D Q:=hj ▸ B.deep j
    have rid : P.inside h=f:=(Finset.mem_filter.mp (hid.symm ▸ Finset.mem_singleton_self h : h∈slots P f)).2
    have outside (k : Fin P.size) : B.site z≠P.vertices k:=by
      intro eq
      apply (Finset.mem_sdiff.mp deep).2
      rw [eq]
      change P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [←P.vertex_set]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have m : B.site z∈P.inside h := by
      rw [rid]
      exact Finset.mem_image_of_mem B.site zf
    have paid:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Paired119.actual P A M hu T pos cycle h m (outside h) (outside _)
    rw [rid] at paid
    rw [zid,hid,Finset.sum_singleton,Finset.sum_singleton]
    have capRoof : (roof i:ℝ)=249/100 := by norm_num [roof,none,one]
    rw [capRoof]
    linarith only [paid]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair
