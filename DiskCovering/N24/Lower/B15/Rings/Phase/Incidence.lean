module

public import DiskCovering.N24.Lower.B15.Rings.Phase.Network
public import DiskCovering.N24.Lower.B15.Rings.Angles

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork B14.PlacedStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi

def edgesCheck (fs : List ℕ) (e : Edge) :=
  let a:=e.a.val
  let j:=e.b.val
  decide (24≤a ∧ j<24) &&
  (if 55≤a then decide (j=a-55 ∨ j=(a-55+1)%15)
   else (fs[a-24]?).any (fun f=>decide (faceCode (first f) (middle f) (last f)=f ∧
       (label24 j=first f ∨ label24 j=middle f ∨ label24 j=last f))))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs)

def raw (v : V) : Point :=
  if v.val<24 then D.center (P.site (label24 v.val))
  else if 55≤v.val then D.boundary.switch (seam P (label15 (v.val-55)))
  else (((fs[v.val-24]?).bind (host P)).map D.witness).getD (0,0)

theorem physical_rod (e : Edge) (ok : edgesCheck fs e=true) :
    sqDist (raw P e.a) (raw P e.b)≤D.rho^2 := by
  obtain ⟨left,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨head,tail⟩:=of_decide_eq_true left
  simp only [raw,show ¬e.a.val<24 by omega,tail,ite_false,ite_true]
  by_cases outside : 55≤e.a.val
  · simp only [ite_eq_left outside] at rest ⊢
    let k : Fin 15:=⟨e.a.val-55,by have:=e.a.isLt;omega⟩
    have vk : label15 (e.a.val-55)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [vk]
    have owners:=seam_owners P k
    have near:=D.boundary.switch_cells (seam P k)
    have matchSite (i : Fin 15) (eq : e.b.val=i.val) :
        label24 e.b.val=i.castLE (by decide) := Fin.ext (by
      change e.b.val % 24 = i.val
      rw [Nat.mod_eq_of_lt tail, eq])
    rcases of_decide_eq_true rest with h|h
    · rw [matchSite k h]
      rcases owners with o|o
      · rw [o.1];exact cell_distance_le D.covering near.1
      · rw [o.2];exact cell_distance_le D.covering near.2
    · rw [matchSite (k+1) (by simpa [k,Fin.val_add] using h)]
      rcases owners with o|o
      · rw [o.2];exact cell_distance_le D.covering near.2
      · rw [o.1];exact cell_distance_le D.covering near.1
  · simp only [ite_eq_right outside] at rest ⊢
    cases h : fs[e.a.val-24]? with
    | none => simp [h] at rest
    | some f =>
      obtain ⟨form,corner⟩:=of_decide_eq_true (show decide _=true from by simpa [h] using rest)
      have fm : f∈fs:=List.mem_of_getElem? h
      have inFace : ∃ t : D.Face,P.site (first f)∈t.val ∧ P.site (middle f)∈t.val ∧ P.site (last f)∈t.val :=
        P.faces _ _ _ (form.symm ▸ fm)
      let t:=Classical.choose inFace
      have inc:=Classical.choose_spec inFace
      simp only [Option.bind_some,host,dite_eq_left inFace,Option.map_some,Option.getD_some]
      apply D.witness_rods t
      rcases corner with eq|eq|eq <;> rw [eq] <;> tauto

theorem upper (n : Net) (rn : PhaseNetwork.check n=true) (heads : n.rods.all (edgesCheck fs)=true) :
    boundaryEnergy n (fun k=>DiskCovering.N24.Lower.B15.Rings.angle P k.val)≤D.rho^2 := by
  apply PhaseNetwork.sound n rn (sq_nonneg _) _ (fun v=>view P.reversed (raw P v))
  · intro i
    have present : ¬ 55 + i.val < 24 := by omega
    have outside : 55 ≤ 55 + i.val := by omega
    change view P.reversed (raw P (port i)) = boundaryPoint (angle P i.val)
    simpa only [raw, port, present, ite_false, outside, ite_true, Nat.add_sub_cancel_left]
      using angle_at P i.val
  · intro k
    rw [view_dist]
    exact physical_rod P _ (Array.all_eq_true.mp heads k.val k.isLt)

end
end DiskCovering.N24.Lower.B15.Rings.Phase
