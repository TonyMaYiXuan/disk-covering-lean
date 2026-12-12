module

public import DiskCovering.N24.Lower.B14.LeafChart

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafChart
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
variable {T : DiskCovering.N24.Lower.B14.AnnularPacket.Ticket} {P : Placement D C} (ch : Chart T P) (hk : C.rim.size=8)
  (r : Fin 8) (sig : ℕ) (a : Fin D.m) (s : Fin C.rim.size)
  (site : Fin 24 ↪ Fin D.m)

private theorem predecessor (j : Fin 8) :
    previous C.rim (j.cast hk.symm)=(⟨(j.val+7)%8,by omega⟩ : Fin 8).cast hk.symm := by
  apply (finRotate _).injective
  rw [next_previous]
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change j.val=(((j.val+7)%8)+1)%C.rim.size
  rw [hk]; have := j.isLt; omega

include ch in
/-- Transport each rim, ordinary, leaf, and bridge triangle through one
owner/rim frame. Reflection reverses the two parts of the root fan together. -/
theorem original (cut : P.S (r.cast hk.symm)=s)
    (wid : ∀ j : Fin 8,widthAt r.val sig j.val=span D C (P.S (j.cast hk.symm)))
    (rs : fan sig r.val=(star D C s).length-5) (sz : fan sig 9=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center a).card-2)
    (own : ∀ i : Fin 14,site (ownerId i)=D.boundary.owner (P.O i))
    (shell : ∀ j : Fin 8,site (siteLabel (14+j.val))=C.rim.vertex (P.S (j.cast hk.symm)))
    (leaf : site 23=a) (root : RootFaces D C a s) (regular : RegularFaces D C s)
    (no : ∀ v,¬Ear D v) :
    ∃ left≤fan sig r.val,∀ j : Fin 8,∀ t∈strip r.val sig left j.val,HasOriginalFace D site t := by
  obtain ⟨front,lim,roo,bridge1,bridge2⟩ := root
  let rr := fan sig r.val
  let ll := fan sig 9
  let left := if P.rev then rr-front else front
  have fl : front≤rr := by simpa only [rr,rs] using lim
  have bound : left≤rr := by cases h : P.rev <;> simp [left,h,fl]
  refine ⟨left,bound,?_⟩
  intro j
  let v := P.S (j.cast hk.symm)
  let w := widthAt r.val sig j.val
  let slot (h : ℕ) := (prefixAt r.val sig j.val+h)%14
  let V (h : ℕ) := D.boundary.owner (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C v h)
  have small (h : ℕ) : slot h<14 := Nat.mod_lt _ (by decide)
  have slotId (h : ℕ) (hw : h≤w) : site (siteLabel (slot h))=V (DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev w h) := by
    have id : siteLabel (slot h)=ownerId (ringLabel (prefixAt r.val sig j.val+h)) :=
      Fin.ext (Nat.mod_eq_of_lt ((small h).trans (by decide)))
    rw [id,own,word_positions D C ch hk wid j h hw]
  let prev : Fin 8 := ⟨(j.val+7)%8,by omega⟩
  have cur := shell j
  have pre := shell prev
  have n := P.shell_next (prev.cast hk.symm)
  have next : finRotate C.rim.size (prev.cast hk.symm)=j.cast hk.symm := by
    rw [←predecessor hk j,next_previous]
  rw [next] at n
  have j24 : 14+j.val<24 := by have:=j.isLt; omega
  have prev24 : 14+prev.val<24 := by have:=prev.isLt; omega
  have spanEq : w=span D C v := wid j
  have core : HasOriginalFace D site (tri (slot 0) (14+prev.val) (14+j.val)) := by
    have sta := slotId 0 (Nat.zero_le _)
    cases hr : P.rev
    · simp only [hr,Bool.false_eq_true,ite_false] at n
      have pr : P.S (prev.cast hk.symm)=previous C.rim v :=
        (finRotate _).injective (n.trans (next_previous _ _).symm)
      apply coded site (by have:=small 0;omega) prev24 j24 (C.rim.outsideFace (P.S (prev.cast hk.symm)))
      rw [sta,pre,cur,C.rim.outside_vertices,n]
      simp only [DiskCovering.N24.Lower.B14.NoAttachment.orient,hr,Bool.false_eq_true,ite_false,V,DiskCovering.N24.Lower.B14.NoAttachment.vertex_zero,←pr,guard_label]
      ext x; simp [or_comm,or_left_comm,or_assoc]
    · simp only [hr,ite_true] at n
      apply coded site (by have:=small 0;omega) prev24 j24 (C.rim.outsideFace v)
      rw [sta,pre,cur,C.rim.outside_vertices,n]
      simp only [DiskCovering.N24.Lower.B14.NoAttachment.orient,hr,ite_true,Nat.sub_zero,spanEq,V,DiskCovering.N24.Lower.B14.NoAttachment.vertex_span,guard_label]
      ext x; simp only [v,Finset.mem_insert,Finset.mem_singleton]; tauto
  have edge (h : ℕ) (hw : h<w) :
      HasOriginalFace D site (tri (if j.val=r.val ∧ left≤h ∧ h<left+ll then 23 else 14+j.val)
        (slot h) (slot (h+1))) := by
    let p := if P.rev then w-(h+1) else h
    have ph : p<w := by cases hr : P.rev <;> simp [p,hr] <;> omega
    let first := if j.val=r.val ∧ left≤h ∧ h<left+ll then 23 else 14+j.val
    have fh : first<24 := by dsimp [first]; split <;> omega
    obtain ⟨f,original⟩ : ∃ f : D.Face,f.val={site (siteLabel first),V p,V (p+1)} := by
      by_cases jr : j=r
      · subst j
        have ve : v=s := cut
        have width : w=rr+ll := by simp [w,widthAt,rr,ll]
        have mid : (left≤h ∧ h<left+ll) ↔ (front≤p ∧ p<front+ll) := by
          cases hr : P.rev
          · simp [left,p,hr]
          · simp [left,p,hr]; omega
        have actual := roo p (by simpa only [←ve,←spanEq] using ph)
        obtain ⟨f,eq⟩ := actual
        refine ⟨f,?_⟩
        change f.val={if front≤p ∧ p<front+((DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center a).card-2)
          then a else C.rim.vertex s,D.boundary.owner (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C s p),
          D.boundary.owner (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C s (p+1))} at eq
        rw [←sz] at eq
        by_cases use : left≤h ∧ h<left+ll
        · rw [ite_eq_left (mid.mp use)] at eq
          have ident : first=23 := ite_eq_left ⟨rfl,use⟩
          simpa only [ident,show siteLabel 23=23 from rfl,leaf,V,ve] using eq
        · rw [ite_eq_right (fun h=>use (mid.mpr h))] at eq
          have ident : first=14+r.val := ite_eq_right (fun h=>use h.2)
          rw [ident,shell]
          change f.val = {C.rim.vertex v,V p,V (p+1)}
          simpa only [V,ve] using eq
      · have off : v≠s := by
          intro e
          apply jr
          apply Fin.ext
          have vals := congrArg (fun k : Fin C.rim.size => k.val) (P.S.injective (e.trans cut.symm))
          exact vals
        obtain ⟨f,eq⟩ := (regular v off p (spanEq ▸ ph)).2 (no _) (fun t _=>no t)
        have id : first=14+j.val := ite_eq_right (fun h=>jr (Fin.ext h.1))
        exact ⟨f,by simpa only [id,shell,V] using eq⟩
    apply coded site fh (by have:=small h;omega) (by have:=small (h+1);omega) f
    rw [slotId h hw.le,slotId (h+1) (by omega)]
    cases hr : P.rev
    · simpa only [first,p,DiskCovering.N24.Lower.B14.NoAttachment.orient,hr,Bool.false_eq_true,ite_false] using original
    · have eq : w-h=(w-(h+1))+1 := by omega
      simp only [p,DiskCovering.N24.Lower.B14.NoAttachment.orient,hr,ite_true,eq] at original ⊢
      rw [original]
      ext u
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  have bridge (jr : j.val=r.val) (h : ℕ) (he : h=left ∨ h=left+ll) :
      HasOriginalFace D site (tri (slot h) (14+j.val) 23) := by
    have ident : j=r := Fin.ext jr
    subst j
    have ve : v=s := cut
    have width : w=rr+ll := by simp [w,widthAt,rr,ll]
    have smallH : h≤w := by rcases he with e|e <;> omega
    have pos : DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev w h=front ∨ DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev w h=front+ll := by
      cases hr : P.rev
      · simp only [DiskCovering.N24.Lower.B14.NoAttachment.orient,Bool.false_eq_true,ite_false]
        simpa only [left,hr,Bool.false_eq_true,ite_false] using he
      · have leftEq : left = rr-front := by simp only [left,hr,ite_true]
        change w-h=front ∨ w-h=front+ll
        rcases he with e|e <;> omega
    have bridgeFace (i : ℕ) (hi : DiskCovering.N24.Lower.B14.NoAttachment.orient P.rev w h = i)
        (f : D.Face)
        (shape : f.val = {a,C.rim.vertex s,D.boundary.owner (DiskCovering.N24.Lower.B14.NoAttachment.vertex D C s i)}) :
        HasOriginalFace D site (tri (slot h) (14+r.val) 23) := by
      apply coded site (by have := small h;omega) j24 (by decide) f
      rw [slotId h smallH,hi,shell,show siteLabel 23=23 from rfl,leaf,shape]
      change _ = {V i,C.rim.vertex v,a}
      simp only [V,ve]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rcases pos with first|last
    · obtain ⟨f,F⟩ := bridge1
      exact bridgeFace front first f F
    · obtain ⟨f,F⟩ := bridge2
      apply bridgeFace (front+ll) last f
      simpa only [ll,sz,DiskCovering.N24.Lower.B14.NoAttachment.vertex] using F
  intro t mem
  obtain head|tail := List.mem_cons.mp mem
  · exact head ▸ core
  obtain edges|bs := List.mem_append.mp tail
  · obtain ⟨h,hl,rfl⟩ := List.mem_map.mp edges
    exact edge h (List.mem_range.mp hl)
  · by_cases eq : j.val=r.val
    · rw [ite_eq_left eq] at bs
      rcases List.mem_cons.mp bs with h|rest
      · exact h ▸ bridge eq left (Or.inl rfl)
      · exact (List.mem_singleton.mp rest) ▸ bridge eq (left+ll) (Or.inr rfl)
    · rw [ite_eq_right eq] at bs
      exact False.elim (List.not_mem_nil bs)

end
end DiskCovering.N24.Lower.B14.LeafChart
