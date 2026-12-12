module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block008
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block009
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block010
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block011
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block012
public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.Block013
public import DiskCovering.N25.Lower.B15.K9.Exterior.Catalog

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification

def coreRoutes : List {rows : List Family // rows.all Family.check = true} := [
  ⟨CoreRoutes.NineExterior.Block000.rows, CoreRoutes.NineExterior.Block000.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block001.rows, CoreRoutes.NineExterior.Block001.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block002.rows, CoreRoutes.NineExterior.Block002.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block003.rows, CoreRoutes.NineExterior.Block003.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block004.rows, CoreRoutes.NineExterior.Block004.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block005.rows, CoreRoutes.NineExterior.Block005.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block006.rows, CoreRoutes.NineExterior.Block006.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block007.rows, CoreRoutes.NineExterior.Block007.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block008.rows, CoreRoutes.NineExterior.Block008.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block009.rows, CoreRoutes.NineExterior.Block009.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block010.rows, CoreRoutes.NineExterior.Block010.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block011.rows, CoreRoutes.NineExterior.Block011.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block012.rows, CoreRoutes.NineExterior.Block012.actual_check⟩,
  ⟨CoreRoutes.NineExterior.Block013.rows, CoreRoutes.NineExterior.Block013.actual_check⟩]

def CoreHit (r : Route) : Prop := ∃ rows ∈ coreRoutes, ∃ f ∈ rows.val, f.route=r

def ListedFamily (r : Route) (k : Fin 147) : Prop :=
  ∃ rows ∈ coreRoutes, ∃ f ∈ rows.val, f.route=r ∧ k∈f.targets

theorem ListedFamily.sound {r : Route} {k : Fin 147} (hit : ListedFamily r k) :
    CoreHit r ∧ r.fitsCore (model k)=true := by
  obtain ⟨rows,listed,f,hf,rfl,hk⟩ := hit
  have h := List.all_eq_true.mp rows.property f hf
  exact ⟨⟨rows,listed,f,hf,rfl⟩,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k hk⟩

/-- Every retained central pair or triangle uses one actual face of the
original patch. A single branch remains valid for every filling containing
these pairs and triangles and for every allowed placement of an exterior ear. -/
theorem impossible_on_core_word {ρ : ℝ} {C : Prepared25 ρ} {r : Route}
    (listed : CoreHit r) (T : SparseOriginal C r.word) (K : CoreLabels T)
    (fits : r.fitsCore K.faces = true) : False := by
  obtain ⟨rows,_,f,hf,rfl⟩ := listed
  have hr := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows.property f hf)).1
  obtain ⟨m,frame⟩ := f.route.exists_aligned T T.count
  exact original_impossible ⟨f.route.source,f.route.realize hr T m frame (fun f =>
      K.available _ (List.all_eq_true.mp fits f (List.mem_finRange f)))⟩

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
