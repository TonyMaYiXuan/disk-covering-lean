module

public import DiskCovering.N30.Lower.B15.Endpoint.Angles

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells

/-- Two endpoint arcs alone cannot pay for a path of four or more rods.
The proof compares the sine projections at the actual half-angle. -/
theorem empty_window {q θ v : ℝ} (q1 : 1<q) (pos : 0<θ) (v0 : 0≤v)
    (top : θ+v≤Real.pi/2) (pay : θ≤2*B15.Endpoint.beta q v)
    (proj : 2*Real.sin (θ+v)≤q*Real.sin θ) : False := by
  let a:=θ/2
  have aa : a+a=θ:=by dsimp [a];ring
  have positive : 0<a:=by dsimp [a];linarith only [pos]
  have domain : a∈Set.Ioo (-(Real.pi/2)) (Real.pi/2):=by
    constructor <;> linarith only [positive,aa,top,v0,Real.pi_pos]
  have ca:=Real.cos_pos_of_mem_Ioo domain
  have d : 0<q-Real.cos v:=by linarith only [Real.cos_le_one v,q1]
  have half : a≤B15.Endpoint.beta q v:=by linarith only [aa,pay]
  have tan:=Real.strictMonoOn_tan.monotoneOn domain (Real.arctan_mem_Ioo (Real.sin v/(q-Real.cos v))) half
  change Real.tan a≤Real.tan (Real.arctan (Real.sin v/(q-Real.cos v))) at tan
  rw [Real.tan_arctan,Real.tan_eq_sin_div_cos] at tan
  have sep : q*Real.sin a≤Real.sin (a+v):=by
    have h:=(div_le_div_iff₀ ca d).mp tan
    rw [Real.sin_add]
    nlinarith only [h]
  have active:=Real.sin_pos_of_pos_of_lt_pi positive (by linarith only [domain.2,Real.pi_pos])
  have forward:=Real.cos_pos_of_mem_Ioo (show a+v∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith only [positive,aa,top,v0,Real.pi_pos])
  have lift:=mul_le_mul_of_nonneg_right sep ca.le
  rw [show θ+v=(a+v)+a by linarith only [aa],Real.sin_add (a+v) a,←aa,Real.sin_add a a] at proj
  nlinarith only [lift,proj,mul_pos forward active]

end DiskCovering.N30.Lower.B16.LongCells
