module

public import DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.TerminalBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
def table (j : Fin 221) :=
  if j.val<8 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block000.table (j.val-0) else
  if j.val<16 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block001.table (j.val-8) else
  if j.val<24 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block002.table (j.val-16) else
  if j.val<32 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block003.table (j.val-24) else
  if j.val<40 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block004.table (j.val-32) else
  if j.val<48 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block005.table (j.val-40) else
  if j.val<56 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block006.table (j.val-48) else
  if j.val<64 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block007.table (j.val-56) else
  if j.val<72 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block008.table (j.val-64) else
  if j.val<80 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block009.table (j.val-72) else
  if j.val<88 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block010.table (j.val-80) else
  if j.val<96 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block011.table (j.val-88) else
  if j.val<104 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block012.table (j.val-96) else
  if j.val<112 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block013.table (j.val-104) else
  if j.val<120 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block014.table (j.val-112) else
  if j.val<128 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block015.table (j.val-120) else
  if j.val<136 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block016.table (j.val-128) else
  if j.val<144 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block017.table (j.val-136) else
  if j.val<152 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block018.table (j.val-144) else
  if j.val<160 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block019.table (j.val-152) else
  if j.val<168 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block020.table (j.val-160) else
  if j.val<176 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block021.table (j.val-168) else
  if j.val<184 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block022.table (j.val-176) else
  if j.val<192 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block023.table (j.val-184) else
  if j.val<200 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block024.table (j.val-192) else
  if j.val<208 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block025.table (j.val-200) else
  if j.val<216 then TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block026.table (j.val-208) else
  TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block027.table (j.val-216)

theorem routed (j : Fin 221) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (r : Bool) (a : S) :
    exactCase (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.menu j) (table j) s r a := by
  have bound:=j.isLt
  unfold table
  by_cases h0 : j.val<8
  · rw [ite_eq_left h0]
    let k : Fin 8 := ⟨j.val-0,by omega⟩
    have eq : (⟨0+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-0=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block000.checked k s r a
  rw [ite_eq_right h0]
  by_cases h1 : j.val<16
  · rw [ite_eq_left h1]
    let k : Fin 8 := ⟨j.val-8,by omega⟩
    have eq : (⟨8+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-8=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block001.checked k s r a
  rw [ite_eq_right h1]
  by_cases h2 : j.val<24
  · rw [ite_eq_left h2]
    let k : Fin 8 := ⟨j.val-16,by omega⟩
    have eq : (⟨16+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-16=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block002.checked k s r a
  rw [ite_eq_right h2]
  by_cases h3 : j.val<32
  · rw [ite_eq_left h3]
    let k : Fin 8 := ⟨j.val-24,by omega⟩
    have eq : (⟨24+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-24=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block003.checked k s r a
  rw [ite_eq_right h3]
  by_cases h4 : j.val<40
  · rw [ite_eq_left h4]
    let k : Fin 8 := ⟨j.val-32,by omega⟩
    have eq : (⟨32+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-32=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block004.checked k s r a
  rw [ite_eq_right h4]
  by_cases h5 : j.val<48
  · rw [ite_eq_left h5]
    let k : Fin 8 := ⟨j.val-40,by omega⟩
    have eq : (⟨40+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-40=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block005.checked k s r a
  rw [ite_eq_right h5]
  by_cases h6 : j.val<56
  · rw [ite_eq_left h6]
    let k : Fin 8 := ⟨j.val-48,by omega⟩
    have eq : (⟨48+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-48=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block006.checked k s r a
  rw [ite_eq_right h6]
  by_cases h7 : j.val<64
  · rw [ite_eq_left h7]
    let k : Fin 8 := ⟨j.val-56,by omega⟩
    have eq : (⟨56+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-56=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block007.checked k s r a
  rw [ite_eq_right h7]
  by_cases h8 : j.val<72
  · rw [ite_eq_left h8]
    let k : Fin 8 := ⟨j.val-64,by omega⟩
    have eq : (⟨64+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-64=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block008.checked k s r a
  rw [ite_eq_right h8]
  by_cases h9 : j.val<80
  · rw [ite_eq_left h9]
    let k : Fin 8 := ⟨j.val-72,by omega⟩
    have eq : (⟨72+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-72=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block009.checked k s r a
  rw [ite_eq_right h9]
  by_cases h10 : j.val<88
  · rw [ite_eq_left h10]
    let k : Fin 8 := ⟨j.val-80,by omega⟩
    have eq : (⟨80+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-80=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block010.checked k s r a
  rw [ite_eq_right h10]
  by_cases h11 : j.val<96
  · rw [ite_eq_left h11]
    let k : Fin 8 := ⟨j.val-88,by omega⟩
    have eq : (⟨88+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-88=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block011.checked k s r a
  rw [ite_eq_right h11]
  by_cases h12 : j.val<104
  · rw [ite_eq_left h12]
    let k : Fin 8 := ⟨j.val-96,by omega⟩
    have eq : (⟨96+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-96=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block012.checked k s r a
  rw [ite_eq_right h12]
  by_cases h13 : j.val<112
  · rw [ite_eq_left h13]
    let k : Fin 8 := ⟨j.val-104,by omega⟩
    have eq : (⟨104+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-104=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block013.checked k s r a
  rw [ite_eq_right h13]
  by_cases h14 : j.val<120
  · rw [ite_eq_left h14]
    let k : Fin 8 := ⟨j.val-112,by omega⟩
    have eq : (⟨112+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-112=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block014.checked k s r a
  rw [ite_eq_right h14]
  by_cases h15 : j.val<128
  · rw [ite_eq_left h15]
    let k : Fin 8 := ⟨j.val-120,by omega⟩
    have eq : (⟨120+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-120=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block015.checked k s r a
  rw [ite_eq_right h15]
  by_cases h16 : j.val<136
  · rw [ite_eq_left h16]
    let k : Fin 8 := ⟨j.val-128,by omega⟩
    have eq : (⟨128+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-128=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block016.checked k s r a
  rw [ite_eq_right h16]
  by_cases h17 : j.val<144
  · rw [ite_eq_left h17]
    let k : Fin 8 := ⟨j.val-136,by omega⟩
    have eq : (⟨136+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-136=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block017.checked k s r a
  rw [ite_eq_right h17]
  by_cases h18 : j.val<152
  · rw [ite_eq_left h18]
    let k : Fin 8 := ⟨j.val-144,by omega⟩
    have eq : (⟨144+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-144=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block018.checked k s r a
  rw [ite_eq_right h18]
  by_cases h19 : j.val<160
  · rw [ite_eq_left h19]
    let k : Fin 8 := ⟨j.val-152,by omega⟩
    have eq : (⟨152+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-152=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block019.checked k s r a
  rw [ite_eq_right h19]
  by_cases h20 : j.val<168
  · rw [ite_eq_left h20]
    let k : Fin 8 := ⟨j.val-160,by omega⟩
    have eq : (⟨160+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-160=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block020.checked k s r a
  rw [ite_eq_right h20]
  by_cases h21 : j.val<176
  · rw [ite_eq_left h21]
    let k : Fin 8 := ⟨j.val-168,by omega⟩
    have eq : (⟨168+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-168=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block021.checked k s r a
  rw [ite_eq_right h21]
  by_cases h22 : j.val<184
  · rw [ite_eq_left h22]
    let k : Fin 8 := ⟨j.val-176,by omega⟩
    have eq : (⟨176+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-176=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block022.checked k s r a
  rw [ite_eq_right h22]
  by_cases h23 : j.val<192
  · rw [ite_eq_left h23]
    let k : Fin 8 := ⟨j.val-184,by omega⟩
    have eq : (⟨184+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-184=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block023.checked k s r a
  rw [ite_eq_right h23]
  by_cases h24 : j.val<200
  · rw [ite_eq_left h24]
    let k : Fin 8 := ⟨j.val-192,by omega⟩
    have eq : (⟨192+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-192=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block024.checked k s r a
  rw [ite_eq_right h24]
  by_cases h25 : j.val<208
  · rw [ite_eq_left h25]
    let k : Fin 8 := ⟨j.val-200,by omega⟩
    have eq : (⟨200+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-200=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block025.checked k s r a
  rw [ite_eq_right h25]
  by_cases h26 : j.val<216
  · rw [ite_eq_left h26]
    let k : Fin 8 := ⟨j.val-208,by omega⟩
    have eq : (⟨208+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
    rw [show j.val-208=k.val from rfl,←eq]
    exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block026.checked k s r a
  rw [ite_eq_right h26]
  let k : Fin 5 := ⟨j.val-216,by omega⟩
  have eq : (⟨216+k.val,by dsimp [k];omega⟩:Fin 221)=j := Fin.ext (by dsimp [k];omega)
  rw [show j.val-216=k.val from rfl,←eq]
  exact TerminalBlocks.Classification.SixteenRingCore.Eleven.Annular.Terminal.Block027.checked k s r a

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
