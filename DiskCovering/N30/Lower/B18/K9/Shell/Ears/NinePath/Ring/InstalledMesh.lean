module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.SiteChart

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram} {A : TwoCuts M.diagram span}
variable {C : Slots M P whole A} {hk : P.size=9} (K : CoreChart C hk)

def labels (t : Mesh.Tri):Finset (Fin M.diagram.m):={source K t.a,source K t.b,source K t.c}

private theorem shell_in (i : Fin 9) : shellSite (C:=C) (hk:=hk) i∈Q M.diagram:=
  whole ▸ (Finset.mem_inter.mp (P.vertex_mem _)).1

theorem deep_in (i : Fin 3) : K.deep i∈deepSites M.diagram.center:=by
  obtain ⟨f,indices,all⟩:=K.inner
  rw [←all,indices];fin_cases i <;> simp

theorem source_injective (hb : M.diagram.B=18) :
    Function.Injective (fun t : Fin 30=>source K t.val):=by
  let D:=M.diagram
  have same {i j : ℕ} (hi : i<18) (hj : j<18) (eq : path D C.owner i=path D C.owner j) : i=j:=by
    have lim:=C.owner.isLt
    have e:=congrArg Fin.val eq
    simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,D,hb] at e
    omega
  have notShell (s : Fin 9) (v : Fin 3) : shellSite (C:=C) (hk:=hk) s≠K.deep v:=by
    intro e
    exact (Finset.mem_sdiff.mp (deep_in K v)).2 (e ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)
  have notOuter (i j : ℕ) (h : 18≤j) : O D (path D C.owner i)≠source K j:=by
    rw [source,ite_eq_right (not_lt.mpr h)]
    split
    · exact fun e=>out D _ (e.symm ▸ shell_in _)
    · exact fun e=>out D _ (e.symm ▸ (Finset.mem_sdiff.mp (deep_in K _)).1)
  intro u v e
  apply Fin.ext
  change source K u.val=source K v.val at e
  by_cases ao : u.val<18
  · rw [source,ite_eq_left ao] at e
    by_cases bo : v.val<18
    · rw [source,ite_eq_left bo] at e;exact same ao bo (D.boundary.owner_injective e)
    · exact (notOuter _ _ (not_lt.mp bo) e).elim
  by_cases bo : v.val<18
  · have es:=e.symm;rw [source,ite_eq_left bo] at es;exact (notOuter _ _ (not_lt.mp ao) es).elim
  simp only [source,ite_eq_right ao,ite_eq_right bo] at e
  by_cases ashell : u.val<27
  · rw [ite_eq_left ashell] at e
    by_cases bshell : v.val<27
    · rw [ite_eq_left bshell] at e
      have z:=congrArg Fin.val (Classification.TwoFanTours.index_injective hk C.shell (P.vertex.injective e))
      change (u.val-18)%9=(v.val-18)%9 at z
      omega
    · rw [ite_eq_right bshell] at e;exact (notShell _ _ e).elim
  rw [ite_eq_right ashell] at e
  by_cases bshell : v.val<27
  · rw [ite_eq_left bshell] at e;exact (notShell _ _ e.symm).elim
  rw [ite_eq_right bshell] at e
  have z:=congrArg Fin.val (K.distinct e)
  change (u.val-27)%3=(v.val-27)%3 at z
  have ul:=u.isLt;have vl:=v.isLt
  omega

theorem source_eq_of_lt (hb : M.diagram.B=18) {u v : ℕ} (hu : u<30) (hv : v<30)
    (e : source K u=source K v) : u=v:=by
  have inject:=source_injective K hb
  exact congrArg Fin.val (@inject ⟨u,hu⟩ ⟨v,hv⟩ e)

private theorem alive {f : M.diagram.Face} {x : Fin M.diagram.m} (xq : x∈Q M.diagram) (xf : x∈f.val) :
    f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram:=by
  apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro h
  have none:=(Finset.mem_filter.mp h).2
  have yes:=Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨xf,xq⟩⟩
  omega

theorem installed_mesh (hb : M.diagram.B=18) (two : ears M.diagram=2) :
    ∀ t∈Mesh.all K.g K.p,∃f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining M.diagram,f.val=labels K t:=by
  let D:=M.diagram
  have rimBlock (k : ℕ) : ∀t∈Mesh.shell K.g K.p k,∃f∈DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained.remaining D,f.val=labels K t:=by
    let i:=Mesh.slot k;let a:=Classification.TwoFanTours.index hk C.shell i;let n:=Mesh.w K.g i
    have widthEq : width M P whole a=n:=width_at K i
    have next:=Classification.TwoFanTours.index_next hk C.shell i
    have fin (j : ℕ) (jok : j≤n) := serial_at K hb two k j jok
    have endAt:=fin n le_rfl
    have rEnd : source K (Mesh.rim K.g k n)=P.support a:=by
      rw [←endAt]
      have raw : site M P whole a ⟨n,by have :=length_three M P whole a;unfold width at widthEq;omega⟩ = index M P a:=by
        have h0:=last_serial M P whole a
        have hfin : (⟨n,by have :=length_three M P whole a;unfold width at widthEq;omega⟩ : Fin ((star M P whole a).length-2))=
          ⟨width M P whole a,by have :=length_three M P whole a;unfold width;omega⟩:=Fin.ext widthEq.symm
        rw [hfin]; exact h0
      exact (congrArg (O D) raw).trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P a)
    have leftQ:=shell_in (C:=C) (hk:=hk) i
    intro tr inside
    simp only [Mesh.shell,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with (⟨j,jx,rfl⟩|primary|insideDeep)|atJunction
    · let p : Fin (width M P whole a):=⟨j,widthEq.symm ▸ jx⟩
      let f:=atom M P whole a p
      have hfrom:=fin j (Nat.le_of_lt jx)
      have hto:=fin (j+1) (by dsimp only [n,i]; omega)
      have val:=(atom_incidence M P whole a p).1
      change f.val={P.vertex a,O D (Classification.EighteenFan.OuterPairs.left M P whole a p),O D (Classification.EighteenFan.OuterPairs.right M P whole a p)} at val
      refine ⟨f,alive leftQ (by rw [val];exact Finset.mem_insert_self _ _),?_⟩
      simp only [labels,shell_source]
      change f.val={source K (Mesh.rim K.g k j),source K (Mesh.rim K.g k (j+1)),P.vertex a}
      rw [←hfrom,←hto,val];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    · subst tr
      let f:=P.outsideFace a
      refine ⟨f,alive leftQ (by rw [show f.val=_ from P.outside_vertices a];simp [shellSite,a]),?_⟩
      simp only [labels,shell_source,shellSite]
      dsimp only [n,i] at rEnd next
      rw [rEnd,next]
      change f.val={P.support a,P.vertex a,P.vertex (finRotate P.size a)}
      rw [P.outside_vertices];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    · subst tr
      let f:=P.insideFace a
      refine ⟨f,alive leftQ (by rw [show f.val=_ from K.rim i];simp [shellSite,Classification.TwoFanTours.vertex]),?_⟩
      simpa only [labels,shell_source,deep_source,shellSite,Classification.TwoFanTours.vertex] using K.rim i
    · by_cases h : junction K.p i
      · rw [ite_eq_left h] at atJunction
        obtain rfl:=List.mem_singleton.mp atJunction
        obtain ⟨f,val⟩:=K.junctions i h
        refine ⟨f,alive leftQ (by rw [val];simp [shellSite,Classification.TwoFanTours.vertex]),?_⟩
        simpa only [labels,shell_source,deep_source,shellSite,Classification.TwoFanTours.vertex] using val
      · rw [ite_eq_right h] at atJunction;exact (List.not_mem_nil atJunction).elim
  intro t occurs
  rcases List.mem_append.mp occurs with indexed|final
  · obtain ⟨k,_,hit⟩:=List.mem_flatMap.mp indexed
    exact rimBlock k _ hit
  · obtain rfl:=List.mem_singleton.mp final
    obtain ⟨f,val,full⟩:=K.inner
    have inside:=(Finset.mem_sdiff.mp (deep_in K 0)).1
    exact ⟨f,alive inside (by rw [val];simp),by
      change f.val={source K (Mesh.d 0),source K (Mesh.d 1),source K (Mesh.d 2)}
      simpa only [deep_source] using val⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
