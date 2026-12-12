module

public import DiskCovering.N18.Lower.Classification.CapFanOwnerOrder
public import DiskCovering.N18.Lower.Classification.CapFanFacePartition
public import DiskCovering.N18.Lower.Classification.CapFanRowAlgebra

@[expose] public section

/-! Physical identities for a cap and for the two mixed face types under
one rotation/reflection of the complete original owner ring. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

def ownerAt (start : Fin P.boundary.count) (reverse : Bool) (p : Nat) : Vertex P :=
  P.boundary.owner (P.ownerIndex (ownerPosition P start reverse p))

def orientedCapFaceSets (start : Fin P.boundary.count) (reverse : Bool)
    (p : Nat) (c : DiskCovering.N18.Lower.Classification.Census.Cap) : Finset (Finset (Vertex P)) :=
  (DiskCovering.N18.Lower.Classification.Census.tableSets c.faces).image (fun f => f.image (fun j => ownerAt P start reverse (p+j)))

theorem DecoratedRootCap.oriented_literal_faces {f : BBIFace P}
    (L : RawInnerLabeling P) (C : DecoratedRootCap P f)
    (start : Fin P.boundary.count) (reverse : Bool) (p : Nat)
    (hfirst : C.first=P.ownerIndex (ownerPosition P start reverse
      (if reverse then p+DiskCovering.N18.Lower.Classification.Census.capWeight C.cap else p))) :
    (Finset.univ.filter (fun g : Face P => C.coeff g≠0)).image Subtype.val=
      orientedCapFaceSets P start reverse p (DiskCovering.N18.Lower.Classification.Census.orientCap reverse C.cap) := by
  rw [C.literal_faces]
  have he : P.boundary.count-11≤2 := by
    have hB := L.boundary_branches P
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
    omega
  cases reverse
  · change capActualFaces P (C.first.val : ℤ) C.cap=
      (DiskCovering.N18.Lower.Classification.Census.tableSets C.cap.faces).image _
    apply Finset.image_congr
    intro fs hfs
    apply Finset.image_congr
    intro j hj
    have hi : P.ownerIndex (C.first.val : ℤ)=
        P.ownerIndex (ownerPosition P start false p) := by simpa using hfirst
    have hj' := ownerIndex_add_of_eq P hi (j : ℤ)
    simpa only [ownerAt,ownerPosition_add,Bool.false_eq_true,ite_false] using
      congrArg P.boundary.owner hj'
  · symm
    apply DiskCovering.N18.Lower.Classification.Census.reverse_cap_actual_faces he C.admissible
      (fun j => P.boundary.owner (P.ownerIndex ((C.first.val : ℤ)+(j : ℤ))))
      (fun j => ownerAt P start true (p+j))
    intro j hj
    have hi : P.ownerIndex (C.first.val : ℤ)=
        P.ownerIndex (ownerPosition P start true (p+DiskCovering.N18.Lower.Classification.Census.capWeight C.cap)) := by
      simpa using hfirst
    have hj' := ownerIndex_add_of_eq P hi (j : ℤ)
    have hindex : ownerPosition P start true (p+(DiskCovering.N18.Lower.Classification.Census.capWeight C.cap-j))=
        ownerPosition P start true (p+DiskCovering.N18.Lower.Classification.Census.capWeight C.cap)+(j : ℤ) := by
      simp only [ownerPosition,ite_true,Nat.cast_add,Nat.cast_sub hj]
      ring
    simpa only [ownerAt,hindex] using (congrArg P.boundary.owner hj').symm

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem incoming_support_vertices (i : Fin L.branch.k) :
    (L.circleSupport P ((finRotate L.branch.k).symm i)).val.val=
      {P.boundary.owner ((actualMixedFan P L i).ownerPath P ⟨0,by omega⟩),
        L.circle.vertex ((finRotate L.branch.k).symm i),L.circle.vertex i} := by
  rw [L.circleSupport_vertices P]
  simp only [Equiv.apply_symm_apply,DiskCovering.N18.Lower.Classification.ActualDisk.ActualMixedFan.ownerPath_first]
  ext v
  simp [or_assoc,or_comm,or_left_comm]

theorem siteLabel_owner_code (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (j : Fin L.branch.B) :
    ((L.siteLabel O).symm (P.boundary.owner (O j))).val=j.val := by
  rw [← L.siteLabel_owner O j,Equiv.symm_apply_apply]

theorem siteLabel_circle_code (O : Fin L.branch.B ≃ Fin P.boundary.count)
    (i : Fin L.branch.k) :
    ((L.siteLabel O).symm (L.circle.vertex i)).val=L.branch.B+i.val := by
  let j : Fin (L.branch.k+L.branch.deep) := ⟨i.val,by omega⟩
  have h := L.siteLabel_inner O j
  rw [L.circle_label i] at h
  rw [← h,Equiv.symm_apply_apply]

theorem ownerAt_code (start : Fin P.boundary.count) (reverse : Bool) (p : Nat) :
    ((L.siteLabel (L.capOwnerOrder P start reverse)).symm (ownerAt P start reverse p)).val=
      p%L.branch.B := by
  let i : Fin L.branch.B := ⟨p%L.branch.B,Nat.mod_lt _
    (by rw [← L.boundary_count]; exact P.boundary.count_pos)⟩
  have hi := L.capOwnerOrder_position P start reverse p
  have ho : ownerAt P start reverse p=P.boundary.owner (L.capOwnerOrder P start reverse i) := by
    rw [hi]
    rfl
  rw [ho,L.siteLabel_owner_code]

theorem orientedCapFaceSets_code (start : Fin P.boundary.count) (reverse : Bool)
    (p : Nat) (c : DiskCovering.N18.Lower.Classification.Census.Cap) :
    (orientedCapFaceSets P start reverse p c).image
        (fun f => f.image (fun v =>
          ((L.siteLabel (L.capOwnerOrder P start reverse)).symm v).val))=
      (DiskCovering.N18.Lower.Classification.Census.tableSets c.faces).image (fun f => f.image (fun j => (p+j)%L.branch.B)) := by
  rw [orientedCapFaceSets,Finset.image_image]
  apply Finset.image_congr
  intro f hf
  change (f.image (fun j => ownerAt P start reverse (p+j))).image
      (fun v => ((L.siteLabel (L.capOwnerOrder P start reverse)).symm v).val) =
    f.image (fun j => (p+j)%L.branch.B)
  rw [Finset.image_image]
  apply Finset.image_congr
  intro j hj
  exact L.ownerAt_code P start reverse (p+j)

theorem previous_circle_val (i : Fin L.branch.k) :
    ((finRotate L.branch.k).symm i).val=(i.val+L.branch.k-1)%L.branch.k := by
  let j := (finRotate L.branch.k).symm i
  change j.val=(i.val+L.branch.k-1)%L.branch.k
  have hstep : (j.val+1)%L.branch.k=i.val := by
    have h := congrArg Fin.val ((finRotate L.branch.k).apply_symm_apply i)
    simpa only [finRotate_val,j] using h
  have hj := j.isLt
  have hk := L.circle_length_ge_five P
  by_cases hsmall : j.val+1<L.branch.k
  · rw [Nat.mod_eq_of_lt hsmall] at hstep
    have he : i.val+L.branch.k-1=j.val+L.branch.k := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  · have he : j.val+1=L.branch.k := by omega
    rw [he,Nat.mod_self] at hstep
    have hi0 : i.val=0 := hstep.symm
    rw [hi0,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    omega

/-- One literal fan attachment agrees with all of its actual mixed faces
and all complete cap fillings.  The hypotheses are just the owner-prefix
identities established by the real closed root walk. -/
theorem physical_fan_code (i : Fin L.branch.k)
    (start : Fin P.boundary.count) (reverse : Bool) (p : Nat) (fan : DiskCovering.N18.Lower.Classification.Census.Fan)
    (hfan : fan=List.ofFn (fun j : Fin ((actualMixedFan P L i).bbi P).length =>
      DiskCovering.N18.Lower.Classification.Census.orientCap reverse (actualDecoratedRootCap P L
        ⟨(actualMixedFan P L i).bbiFace P j,
          (actualMixedFan P L i).bbiFace_BBI P j⟩).cap))
    (howners : ∀ j : Fin (((actualMixedFan P L i).bbi P).length+1),
      (actualMixedFan P L i).ownerPath P j=
        P.ownerIndex (ownerPosition P start reverse (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val)))
    (hfirst : ∀ j : Fin ((actualMixedFan P L i).bbi P).length,
      (actualDecoratedRootCap P L
        ⟨(actualMixedFan P L i).bbiFace P j,
          (actualMixedFan P L i).bbiFace_BBI P j⟩).first=
      P.ownerIndex (ownerPosition P start reverse
        (if reverse then p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val+
          DiskCovering.N18.Lower.Classification.Census.capWeight (actualDecoratedRootCap P L
            ⟨(actualMixedFan P L i).bbiFace P j,
              (actualMixedFan P L i).bbiFace_BBI P j⟩).cap
        else p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val))) :
    (physicalFanFaces P L i).image (fun f => f.image (fun v =>
      ((L.siteLabel (L.capOwnerOrder P start reverse)).symm v).val))=
      DiskCovering.N18.Lower.Classification.Census.tableSets (DiskCovering.N18.Lower.Classification.Census.fanAttachment L.branch.B L.branch.k i.val p fan) := by
  let A := actualMixedFan P L i
  let code : Vertex P→Nat := fun v =>
    ((L.siteLabel (L.capOwnerOrder P start reverse)).symm v).val
  let root (j : Fin (A.bbi P).length) : BBIFace P :=
    ⟨A.bbiFace P j,A.bbiFace_BBI P j⟩
  let cap (j : Fin (A.bbi P).length) := actualDecoratedRootCap P L (root j)
  have hcircle (q : Fin L.branch.k) : code (L.circle.vertex q)=L.branch.B+q.val :=
    L.siteLabel_circle_code P (L.capOwnerOrder P start reverse) q
  have hlen : fan.length=(A.bbi P).length := by
    have h := congrArg List.length hfan
    simpa only [List.length_ofFn,A] using h
  have hget (j : Fin (A.bbi P).length) :
      fan.get ⟨j.val,by omega⟩=DiskCovering.N18.Lower.Classification.Census.orientCap reverse (cap j).cap := by
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq hfan]
    simp [cap,root,A]
  have howner (j : Fin ((A.bbi P).length+1)) :
      code (P.boundary.owner (A.ownerPath P j))=
        (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val)%L.branch.B := by
    rw [howners]
    exact L.ownerAt_code P start reverse _
  have hBII :
      ((L.circleSupport P ((finRotate L.branch.k).symm i)).val.val).image code=
        {p%L.branch.B,L.branch.B+((i.val+L.branch.k-1)%L.branch.k),L.branch.B+i.val} := by
    rw [L.incoming_support_vertices P]
    have hz := howner (⟨0,by omega⟩ : Fin ((A.bbi P).length+1))
    have hz' : code (P.boundary.owner ((actualMixedFan P L i).ownerPath P ⟨0,by omega⟩)) =
        p%L.branch.B := by
      simpa only [A,Fin.val_zero,DiskCovering.N18.Lower.Classification.Census.capPrefix_zero,Nat.add_zero] using hz
    simp only [Finset.image_insert,Finset.image_singleton,hz',hcircle,L.previous_circle_val P]
  have hcap (j : Fin (A.bbi P).length) :
      (insert (root j).val.val.val (physicalCapFaces P L (root j))).image
        (fun f => f.image code)=
      DiskCovering.N18.Lower.Classification.Census.tableSets (DiskCovering.N18.Lower.Classification.Census.capAttachment L.branch.B
        (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val) (L.branch.B+i.val)
        (DiskCovering.N18.Lower.Classification.Census.orientCap reverse (cap j).cap)) := by
    rw [Finset.image_insert,DiskCovering.N18.Lower.Classification.Census.tableSets_capAttachment]
    have hBBI : (root j).val.val.val.image code=
        {(p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val)%L.branch.B,
          (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val+DiskCovering.N18.Lower.Classification.Census.capWeight (cap j).cap)%L.branch.B,
          L.branch.B+i.val} := by
      rw [A.bbiFace_vertices P]
      simp only [Finset.image_insert,Finset.image_singleton,howner,
        hcircle,Fin.val_castSucc,Fin.val_succ]
      have hs := DiskCovering.N18.Lower.Classification.Census.capPrefix_step fan (⟨j.val,by omega⟩ : Fin fan.length)
      rw [hget,DiskCovering.N18.Lower.Classification.Census.orientCap_weight] at hs
      rw [hs]
      ext v
      simp [Nat.add_assoc,or_comm,or_left_comm]
    rw [hBBI,DiskCovering.N18.Lower.Classification.Census.orientCap_weight]
    have hphysical := (cap j).oriented_literal_faces P L start reverse
      (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val) (by simpa only [Nat.add_assoc] using hfirst j)
    change insert _ ((physicalCapFaces P L (root j)).image _) = _
    have hpc : physicalCapFaces P L (root j)=
        orientedCapFaceSets P start reverse (p+DiskCovering.N18.Lower.Classification.Census.capPrefix fan j.val)
          (DiskCovering.N18.Lower.Classification.Census.orientCap reverse (cap j).cap) := hphysical
    rw [hpc,L.orientedCapFaceSets_code P]
    simp only [Finset.singleton_union]
  have hhead : DiskCovering.N18.Lower.Classification.Census.tableSets
      [[p%L.branch.B,L.branch.B+((i.val+L.branch.k-1)%L.branch.k),L.branch.B+i.val]]=
      {{p%L.branch.B,L.branch.B+((i.val+L.branch.k-1)%L.branch.k),L.branch.B+i.val}} := by
    simp [DiskCovering.N18.Lower.Classification.Census.tableSets]
  rw [physicalFanFaces,Finset.image_union,Finset.image_singleton,hBII,
    DiskCovering.N18.Lower.Classification.Census.fanAttachment,DiskCovering.N18.Lower.Classification.Census.tableSets_append,DiskCovering.N18.Lower.Classification.Census.tableSets_attachFan]
  rw [hhead]
  congr 1
  ext fs
  simp only [Finset.mem_image,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨s,⟨j,hs⟩,he⟩
    refine ⟨⟨j.val,by rw [hlen]; exact j.isLt⟩,?_⟩
    rw [hget,← hcap j]
    exact Finset.mem_image.mpr ⟨s,hs,he⟩
  · rintro ⟨j,hj⟩
    let q : Fin (A.bbi P).length := ⟨j.val,by rw [← hlen]; exact j.isLt⟩
    rw [hget q,← hcap q] at hj
    obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hj
    exact ⟨s,⟨q,hs⟩,he⟩

end RawInnerLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
