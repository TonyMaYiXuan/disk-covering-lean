module

public import DiskCovering.N26.Lower.B16.FanPrices.Original

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Residual.FanTopology DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi
open Ring.Residual.B16Ring B16Caps.Fans Caps.Residual.B16Caps.Fans DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles

def renameAt (k shell owner x : Nat) :=
  if x<16 then (x+owner)%16 else if x<16+k then 16+(x-16+shell)%k else x

def relabel (f : Nat → Nat) (q : Face) : Face := ⟨f q.a,f q.b,f q.c⟩

def placed (w : List Nat) (shell : Nat) (fs : Faces) :=
  fs.map (relabel (renameAt w.length shell (B15.Macro.Residual.B15Macro.advanceBefore w shell)))

def atlas := catalog.toArray

def paidAt (w : List Nat) (c : Nat) (r : List (List Nat)) (ix shell : Nat) :=
  atlas[ix]?.any fun fs => layoutMatches (placed w shell fs) c r

noncomputable section
private theorem inverse_chart {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (k s p : Nat)
    {fs : Faces} (T : Chart D (fs.map (relabel (renameAt k s p)))) : Nonempty (Chart D fs) := by
  let u : Fin 16 := ⟨p%16,by omega⟩
  let shift : Fin 16 ≃ Fin 16 := Equiv.ofBijective (rotateAt u) (rotateAt_bijective u)
  let forward : Fin fs.length → Fin (fs.map (relabel (renameAt k s p))).length :=
    Fin.cast (by simp)
  let f := renameAt k s p
  have rot (i : Fin 16) : (shift i).val=(i.val+p)%16 := by
    change ((finRotate 16)^[i.val] u).val=_
    rw [finRotate_iterate_val]
    change (p%16+i.val)%16=_
    rw [Nat.mod_add_mod,Nat.add_comm]
  refine ⟨⟨T.reverse,shift.trans T.arc,?_,T.site ∘ f,?_,T.face ∘ forward,
    T.distinct.comp (Fin.cast_injective _),?_⟩⟩
  · have cyc := T.cyclic
    cases eq : T.reverse <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true,Equiv.trans_apply] at cyc ⊢ <;>
      intro i <;> rw [show shift (finRotate 16 i)=finRotate 16 (shift i) from rotateAt_next u i] <;> exact cyc _
  · intro i
    change T.site (f i.val)=D.boundary.owner (T.arc (shift i))
    rw [←T.owner,rot]
    simp [f,renameAt,i.isLt]
  · intro j
    simpa only [forward,Fin.getElem_fin,List.getElem_map,Fin.val_cast,Function.comp_apply,
      orientedTriangle,darts,relabel,f] using T.oriented (forward j)

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)
  (cut : Fin A.rim.size) (cap : R≤workingUpper)

include hm hb full cap in
theorem absentAt (ten : (originalBlock A.root).card=10) (size : A.rim.size=8 ∨ A.rim.size=9)
    (ix shell : Nat) : paidAt (word D A hb cut) (centralCode D A hb cut) (fan D hb A full cut) ix shell≠true := by
  intro h
  cases q : atlas[ix]? with
  | none => simp [paidAt,q] at h
  | some fs =>
    have hit : layoutMatches (placed (word D A hb cut) shell fs) (centralCode D A hb cut)
        (fan D hb A full cut)=true := by simpa [paidAt,q] using h
    obtain ⟨T⟩ := chart_of_match D A hm hb full cut cap ten size hit
    obtain ⟨original⟩ := inverse_chart _ _ _ T
    exact paid (List.mem_of_getElem? (by simpa only [atlas,List.getElem?_toArray] using q)) original hm hb cap

end
end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
