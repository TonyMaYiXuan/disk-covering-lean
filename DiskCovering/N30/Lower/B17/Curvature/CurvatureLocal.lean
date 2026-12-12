module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal
open DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners FullStars.FullStarRates FullStars.FullStarTriangle DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenGraph Whole.Eleven.ElevenWord FullStars.FullStarLookup
open scoped Classical BigOperators

def agrees (m:Fin 1038) (t:Tile) (v w:Code):Prop:=
  ∀i:Fin 13,FullStars.FullStarCoreLedger.lift i∈t→FullStars.FullStarModel.key m v i=FullStars.FullStarModel.key m w i

private theorem decode_lift : ∀a:Site,∀i:Fin 13,deepOrShell a=some i→a=FullStars.FullStarCoreLedger.lift i:=by
  decide +kernel

theorem vertex {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w) (a:Site) (ha:a∈t)
    (f:FullStars.FullStarPolygon.Key→ℤ) (o:ℤ):atVertex m v a f o=atVertex m w a f o:=by
  cases q:deepOrShell a with
  | none=>simp only [atVertex,q]
  | some i=>
    have h:=same i (decode_lift a i q ▸ ha)
    simp only [atVertex,q,h]

theorem fees {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w) (a:Site) (ha:a∈t):
    angle rate m v a=angle rate m w a ∧ edgeFee rate m v t a=edgeFee rate m w t a:=by
  refine ⟨vertex same a ha _ _,?_⟩
  have z:rate.interface=0:=rfl
  simp only [edgeFee,z,ite_self,sub_zero,side,vertex same a ha]

theorem shape {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w):
    weight rate m v t=weight rate m w t:=by
  unfold weight
  congr 1
  exact Finset.sum_congr rfl fun a ha=>vertex same a ha _ _

theorem row {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w) (c:Corners):
    offer rate m v t c=offer rate m w t c:=by
  obtain ⟨x,y,z⟩:=c
  by_cases valid:t={x,y,z}
  · have hx:x∈t:=valid ▸ (by simp)
    have hy:y∈t:=valid ▸ (by simp)
    have hz:z∈t:=valid ▸ (by simp)
    have F:=fun a h=>fees same a h
    have Q:query rate m v t x y z=query rate m w t x y z:=by
      simp only [query,shape same,(F x hx).1,(F x hx).2,(F y hy).1,(F y hy).2,(F z hz).1,(F z hz).2]
    have T (q:FullStars.Faces.FullFaceGrid.Price):binds rate m v x y z q↔binds rate m w x y z q:=by
      simp only [binds,←valid,shape same,(F x hx).1,(F x hx).2,(F y hy).1,(F y hy).2,(F z hz).1,(F z hz).2]
    simp only [offer,Q,fun q=>propext (T q)]
  · have off (u:Code):offer rate m u t (x,y,z)=none:=by
      unfold offer
      cases q:index[query rate m u t x y z]? with
      | none=>simp [q]
      | some i=>
        cases h:numbers[i]? with
        | none=>simp [q,h]
        | some a=>simp [q,valid]
    rw [off,off]

theorem amount {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w):
    FullStars.FullStarLookup.price rate m v t=FullStars.FullStarLookup.price rate m w t:=by
  unfold FullStars.FullStarLookup.price
  rw [funext (row same)]

theorem cap {m:Fin 1038} {t:Tile} {v w:Code} (same:agrees m t v w):
    DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.ceiling m v t=DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.ceiling m w t:=by
  unfold DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.ceiling
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i h;rw [same i h]
  · rfl

end DiskCovering.N30.Lower.B17.Curvature.CurvatureLocal
