module

public import DiskCovering.N30.Lower.Classification.OwnerChord.Quadrilateral
public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs
meta import DiskCovering.N30.Lower.Classification.OwnerChord.Quadrilateral
meta import DiskCovering.N30.Lower.Classification.EighteenFan.OuterPairs

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev I := Fin 18
abbrev rotate (base : Fin D.B) (a : I) := path D base a.val
abbrev vertex (i : Fin D.B) (k : ℕ) := O D (path D i k)

theorem rotate_inj (hb : D.B=18) (i : Fin D.B) : Function.Injective (rotate D i) := by
  intro a b h
  exact Fin.ext (path_injOn D i (k:=18) hb.ge (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) h)

theorem rotate_onto (hb : D.B=18) (i j : Fin D.B) : ∃ a : I,rotate D i a=j:=by
  have lo : delta D i j<D.B:=(j-i).isLt
  exact ⟨⟨delta D i j,by omega⟩,path_delta D i j⟩

theorem shift (hb : D.B=18) (i : Fin D.B) (a : I) (k : ℕ) :
    path D (rotate D i a) k=rotate D i (a+Fin.ofNat 18 k) := by
  apply Fin.ext
  simp only [rotate,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Fin.val_ofNat,hb]
  omega

def closeI (a b : I) := ∃ t : Fin 4,0<t.val ∧
  (a+Fin.ofNat 18 t.val=b ∨ b+Fin.ofNat 18 t.val=a)
private instance (a b : I) : Decidable (closeI a b):=by unfold closeI;infer_instance

def tri (s : I) (k t : ℕ) : Finset I:={s,s+Fin.ofNat 18 t,s+Fin.ofNat 18 k}

/-- First owner fixed at zero. Only the other two residues require checking. -/
private theorem window0 : ∀ a b : I,0≠a → 0≠b → a≠b → closeI 0 a → closeI 0 b → closeI a b →
    ∃ s : I,∃ k : Fin 2,∃ t : Fin 2,t.val+1<k.val+2 ∧ ({0,a,b}:Finset I)=tri s (k.val+2) (t.val+1) := by
  native_decide

structure Window (f : D.Face) (s : Fin D.B) (k t : ℕ) : Prop where
  lower : 2≤k
  upper : k≤3
  inside : 0<t ∧ t<k
  labels : f.val={vertex D s 0,vertex D s t,vertex D s k}

theorem window (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {f : D.Face} (pure : IsOwnerFace D f) :
    ∃ s k t,Window D f s k t := by
  let lab:=fun j : Fin 3=>f.labels j
  have mem (j : Fin 3) : lab j∈f.val:=f.labels_mem j
  obtain ⟨i,eqi⟩:=(D.boundary.owner_range _).mp (pure (mem 0))
  obtain ⟨j,eqj⟩:=(D.boundary.owner_range _).mp (pure (mem 1))
  obtain ⟨l,eql⟩:=(D.boundary.owner_range _).mp (pure (mem 2))
  obtain ⟨a,eqA⟩:=rotate_onto D hb i j
  obtain ⟨b,eqB⟩:=rotate_onto D hb i l
  let V:=fun z : I=>O D (rotate D i z)
  have q0 : V 0=lab 0:=eqi
  have qa : V a=lab 1:=(congrArg (O D) eqA).trans eqj
  have qb : V b=lab 2:=(congrArg (O D) eqB).trans eql
  have d01 : V 0≠V a:=by rw [q0,qa];exact f.labels.injective.ne (by decide : (0:Fin 3)≠1)
  have d02 : V 0≠V b:=by rw [q0,qb];exact f.labels.injective.ne (by decide : (0:Fin 3)≠2)
  have d12 : V a≠V b:=by rw [qa,qb];exact f.labels.injective.ne (by decide : (1:Fin 3)≠2)
  have h0 : V 0∈f.val:=q0.symm ▸ mem 0
  have ha : V a∈f.val:=qa.symm ▸ mem 1
  have hb' : V b∈f.val:=qb.symm ▸ mem 2
  have near {u v : I} (d : V u≠V v) (hu : V u∈f.val) (hv : V v∈f.val) : closeI u v:=by
    obtain ⟨k,low,high,dir⟩:=Classification.OwnerChord.span_three D hb hn hU (original_pair D d hu hv)
    refine ⟨⟨k,by omega⟩,low,?_⟩
    rcases dir with e|e
    · exact Or.inl (rotate_inj D hb i ((shift D hb i u k).symm.trans e))
    · exact Or.inr (rotate_inj D hb i ((shift D hb i v k).symm.trans e))
  obtain ⟨s,k,t,ht,form⟩:=window0 a b (fun e=>d01 (congrArg V e)) (fun e=>d02 (congrArg V e))
    (fun e=>d12 (congrArg V e)) (near d01 h0 ha) (near d02 h0 hb') (near d12 ha hb')
  refine ⟨rotate D i s,k.val+2,t.val+1,by
    refine ⟨by omega,by have :=k.isLt;omega,⟨by omega,ht⟩,?_⟩
    have map:=congrArg (Finset.image V) form
    simp only [tri,Finset.image_insert,Finset.image_singleton] at map
    rw [face_vertices_of_three D.normalizedCover f d01 d02 d12 h0 ha hb']
    change ({V 0,V a,V b}:Finset _)={V s,O D (path D (rotate D i s) (t.val+1)),O D (path D (rotate D i s) (k.val+2))}
    rw [shift D hb i s (t.val+1),shift D hb i s (k.val+2)]
    exact map⟩

theorem edge {f : D.Face} {i : Fin D.B} {k t : ℕ} (hb : D.B=18) (W : Window D f i k t) :
    VoronoiAdjacent D.center (O D i) (vertex D i k) := by
  have ne : O D i≠vertex D i k:=by
    intro e
    have hi:=W.upper;have lo:=W.lower
    have z : path D i 0=path D i k:=D.boundary.owner_injective e
    exact (by omega : 0≠k) (path_injOn D i (k:=4) (by omega) (by decide) (Finset.mem_range.mpr (by omega)) z)
  exact original_pair D ne (show O D i∈f.val by rw [W.labels];exact Finset.mem_insert_self _ _)
    (by rw [W.labels];simp)

end
end DiskCovering.N30.Lower.B18.OriginalEars
