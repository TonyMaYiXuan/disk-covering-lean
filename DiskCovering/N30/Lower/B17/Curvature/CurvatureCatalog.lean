module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureCatalog
set_option maxHeartbeats 0
set_option maxRecDepth 60000

/-- Each block recomputes its sixteen actual central triangulations. Only the
three local widths of a triangle are varied before invoking the common tariff. -/
def block (s:Fin 42):Bool:=(List.range 16).all fun k=>
  if h:s.val*16+k<664 then DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles.checked ⟨s.val*16+k,h⟩ else true

private theorem c0:block 0=true:=by native_decide
private theorem c1:block 1=true:=by native_decide
private theorem c2:block 2=true:=by native_decide
private theorem c3:block 3=true:=by native_decide
private theorem c4:block 4=true:=by native_decide
private theorem c5:block 5=true:=by native_decide
private theorem c6:block 6=true:=by native_decide
private theorem c7:block 7=true:=by native_decide
private theorem c8:block 8=true:=by native_decide
private theorem c9:block 9=true:=by native_decide
private theorem c10:block 10=true:=by native_decide
private theorem c11:block 11=true:=by native_decide
private theorem c12:block 12=true:=by native_decide
private theorem c13:block 13=true:=by native_decide
private theorem c14:block 14=true:=by native_decide
private theorem c15:block 15=true:=by native_decide
private theorem c16:block 16=true:=by native_decide
private theorem c17:block 17=true:=by native_decide
private theorem c18:block 18=true:=by native_decide
private theorem c19:block 19=true:=by native_decide
private theorem c20:block 20=true:=by native_decide
private theorem c21:block 21=true:=by native_decide
private theorem c22:block 22=true:=by native_decide
private theorem c23:block 23=true:=by native_decide
private theorem c24:block 24=true:=by native_decide
private theorem c25:block 25=true:=by native_decide
private theorem c26:block 26=true:=by native_decide
private theorem c27:block 27=true:=by native_decide
private theorem c28:block 28=true:=by native_decide
private theorem c29:block 29=true:=by native_decide
private theorem c30:block 30=true:=by native_decide
private theorem c31:block 31=true:=by native_decide
private theorem c32:block 32=true:=by native_decide
private theorem c33:block 33=true:=by native_decide
private theorem c34:block 34=true:=by native_decide
private theorem c35:block 35=true:=by native_decide
private theorem c36:block 36=true:=by native_decide
private theorem c37:block 37=true:=by native_decide
private theorem c38:block 38=true:=by native_decide
private theorem c39:block 39=true:=by native_decide
private theorem c40:block 40=true:=by native_decide
private theorem c41:block 41=true:=by native_decide

private theorem blocks (s:Fin 42):block s=true:=by
  fin_cases s
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41

theorem checked (m:Fin 664):DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles.checked m=true:=by
  let s:Fin 42:=⟨m.val/16,by have:=m.isLt;omega⟩
  have k:m.val%16∈List.range 16:=List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h:=List.all_eq_true.mp (blocks s) _ k
  have member:s.val*16+m.val%16=m.val:=by dsimp [s];omega
  simpa only [member,dite_eq_left m.isLt,Fin.eta] using h

end DiskCovering.N30.Lower.B17.Curvature.CurvatureCatalog
