module

public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block000
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block001
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block002
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block003
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block004
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block005
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block006
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block007
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block008
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block009
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block010
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block011
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block012
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block013
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block014
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block015
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block016
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block017
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block018
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block019
public import DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed.Block020

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed

theorem exists_family {u : ℝ} (hu : 0≤u ∧ u≤4200) :
    ∃ F : Priced 16 12 false, F.span.Mem u ∧ F.otherPrice≤F.shellPrice := by
  by_cases h0 : u≤100
  · exact ⟨Block000.result00, (by
      norm_num [TenDisk.Span.Mem, Block000.result00, Block000.band00]
      exact ⟨hu.1, h0⟩), Block000.ordered00⟩
  by_cases h1 : u≤200
  · exact ⟨Block000.result01, (by
      norm_num [TenDisk.Span.Mem, Block000.result01, Block000.band01]
      exact ⟨le_of_lt (lt_of_not_ge h0), h1⟩), Block000.ordered01⟩
  by_cases h2 : u≤300
  · exact ⟨Block001.result00, (by
      norm_num [TenDisk.Span.Mem, Block001.result00, Block001.band00]
      exact ⟨le_of_lt (lt_of_not_ge h1), h2⟩), Block001.ordered00⟩
  by_cases h3 : u≤400
  · exact ⟨Block001.result01, (by
      norm_num [TenDisk.Span.Mem, Block001.result01, Block001.band01]
      exact ⟨le_of_lt (lt_of_not_ge h2), h3⟩), Block001.ordered01⟩
  by_cases h4 : u≤500
  · exact ⟨Block002.result00, (by
      norm_num [TenDisk.Span.Mem, Block002.result00, Block002.band00]
      exact ⟨le_of_lt (lt_of_not_ge h3), h4⟩), Block002.ordered00⟩
  by_cases h5 : u≤600
  · exact ⟨Block002.result01, (by
      norm_num [TenDisk.Span.Mem, Block002.result01, Block002.band01]
      exact ⟨le_of_lt (lt_of_not_ge h4), h5⟩), Block002.ordered01⟩
  by_cases h6 : u≤700
  · exact ⟨Block003.result00, (by
      norm_num [TenDisk.Span.Mem, Block003.result00, Block003.band00]
      exact ⟨le_of_lt (lt_of_not_ge h5), h6⟩), Block003.ordered00⟩
  by_cases h7 : u≤800
  · exact ⟨Block003.result01, (by
      norm_num [TenDisk.Span.Mem, Block003.result01, Block003.band01]
      exact ⟨le_of_lt (lt_of_not_ge h6), h7⟩), Block003.ordered01⟩
  by_cases h8 : u≤900
  · exact ⟨Block004.result00, (by
      norm_num [TenDisk.Span.Mem, Block004.result00, Block004.band00]
      exact ⟨le_of_lt (lt_of_not_ge h7), h8⟩), Block004.ordered00⟩
  by_cases h9 : u≤1000
  · exact ⟨Block004.result01, (by
      norm_num [TenDisk.Span.Mem, Block004.result01, Block004.band01]
      exact ⟨le_of_lt (lt_of_not_ge h8), h9⟩), Block004.ordered01⟩
  by_cases h10 : u≤1100
  · exact ⟨Block005.result00, (by
      norm_num [TenDisk.Span.Mem, Block005.result00, Block005.band00]
      exact ⟨le_of_lt (lt_of_not_ge h9), h10⟩), Block005.ordered00⟩
  by_cases h11 : u≤1200
  · exact ⟨Block005.result01, (by
      norm_num [TenDisk.Span.Mem, Block005.result01, Block005.band01]
      exact ⟨le_of_lt (lt_of_not_ge h10), h11⟩), Block005.ordered01⟩
  by_cases h12 : u≤1300
  · exact ⟨Block006.result00, (by
      norm_num [TenDisk.Span.Mem, Block006.result00, Block006.band00]
      exact ⟨le_of_lt (lt_of_not_ge h11), h12⟩), Block006.ordered00⟩
  by_cases h13 : u≤1400
  · exact ⟨Block006.result01, (by
      norm_num [TenDisk.Span.Mem, Block006.result01, Block006.band01]
      exact ⟨le_of_lt (lt_of_not_ge h12), h13⟩), Block006.ordered01⟩
  by_cases h14 : u≤1500
  · exact ⟨Block007.result00, (by
      norm_num [TenDisk.Span.Mem, Block007.result00, Block007.band00]
      exact ⟨le_of_lt (lt_of_not_ge h13), h14⟩), Block007.ordered00⟩
  by_cases h15 : u≤1600
  · exact ⟨Block007.result01, (by
      norm_num [TenDisk.Span.Mem, Block007.result01, Block007.band01]
      exact ⟨le_of_lt (lt_of_not_ge h14), h15⟩), Block007.ordered01⟩
  by_cases h16 : u≤1700
  · exact ⟨Block008.result00, (by
      norm_num [TenDisk.Span.Mem, Block008.result00, Block008.band00]
      exact ⟨le_of_lt (lt_of_not_ge h15), h16⟩), Block008.ordered00⟩
  by_cases h17 : u≤1800
  · exact ⟨Block008.result01, (by
      norm_num [TenDisk.Span.Mem, Block008.result01, Block008.band01]
      exact ⟨le_of_lt (lt_of_not_ge h16), h17⟩), Block008.ordered01⟩
  by_cases h18 : u≤1900
  · exact ⟨Block009.result00, (by
      norm_num [TenDisk.Span.Mem, Block009.result00, Block009.band00]
      exact ⟨le_of_lt (lt_of_not_ge h17), h18⟩), Block009.ordered00⟩
  by_cases h19 : u≤2000
  · exact ⟨Block009.result01, (by
      norm_num [TenDisk.Span.Mem, Block009.result01, Block009.band01]
      exact ⟨le_of_lt (lt_of_not_ge h18), h19⟩), Block009.ordered01⟩
  by_cases h20 : u≤2100
  · exact ⟨Block010.result00, (by
      norm_num [TenDisk.Span.Mem, Block010.result00, Block010.band00]
      exact ⟨le_of_lt (lt_of_not_ge h19), h20⟩), Block010.ordered00⟩
  by_cases h21 : u≤2200
  · exact ⟨Block010.result01, (by
      norm_num [TenDisk.Span.Mem, Block010.result01, Block010.band01]
      exact ⟨le_of_lt (lt_of_not_ge h20), h21⟩), Block010.ordered01⟩
  by_cases h22 : u≤2300
  · exact ⟨Block011.result00, (by
      norm_num [TenDisk.Span.Mem, Block011.result00, Block011.band00]
      exact ⟨le_of_lt (lt_of_not_ge h21), h22⟩), Block011.ordered00⟩
  by_cases h23 : u≤2400
  · exact ⟨Block011.result01, (by
      norm_num [TenDisk.Span.Mem, Block011.result01, Block011.band01]
      exact ⟨le_of_lt (lt_of_not_ge h22), h23⟩), Block011.ordered01⟩
  by_cases h24 : u≤2500
  · exact ⟨Block012.result00, (by
      norm_num [TenDisk.Span.Mem, Block012.result00, Block012.band00]
      exact ⟨le_of_lt (lt_of_not_ge h23), h24⟩), Block012.ordered00⟩
  by_cases h25 : u≤2600
  · exact ⟨Block012.result01, (by
      norm_num [TenDisk.Span.Mem, Block012.result01, Block012.band01]
      exact ⟨le_of_lt (lt_of_not_ge h24), h25⟩), Block012.ordered01⟩
  by_cases h26 : u≤2700
  · exact ⟨Block013.result00, (by
      norm_num [TenDisk.Span.Mem, Block013.result00, Block013.band00]
      exact ⟨le_of_lt (lt_of_not_ge h25), h26⟩), Block013.ordered00⟩
  by_cases h27 : u≤2800
  · exact ⟨Block013.result01, (by
      norm_num [TenDisk.Span.Mem, Block013.result01, Block013.band01]
      exact ⟨le_of_lt (lt_of_not_ge h26), h27⟩), Block013.ordered01⟩
  by_cases h28 : u≤2900
  · exact ⟨Block014.result00, (by
      norm_num [TenDisk.Span.Mem, Block014.result00, Block014.band00]
      exact ⟨le_of_lt (lt_of_not_ge h27), h28⟩), Block014.ordered00⟩
  by_cases h29 : u≤3000
  · exact ⟨Block014.result01, (by
      norm_num [TenDisk.Span.Mem, Block014.result01, Block014.band01]
      exact ⟨le_of_lt (lt_of_not_ge h28), h29⟩), Block014.ordered01⟩
  by_cases h30 : u≤3100
  · exact ⟨Block015.result00, (by
      norm_num [TenDisk.Span.Mem, Block015.result00, Block015.band00]
      exact ⟨le_of_lt (lt_of_not_ge h29), h30⟩), Block015.ordered00⟩
  by_cases h31 : u≤3200
  · exact ⟨Block015.result01, (by
      norm_num [TenDisk.Span.Mem, Block015.result01, Block015.band01]
      exact ⟨le_of_lt (lt_of_not_ge h30), h31⟩), Block015.ordered01⟩
  by_cases h32 : u≤3300
  · exact ⟨Block016.result00, (by
      norm_num [TenDisk.Span.Mem, Block016.result00, Block016.band00]
      exact ⟨le_of_lt (lt_of_not_ge h31), h32⟩), Block016.ordered00⟩
  by_cases h33 : u≤3400
  · exact ⟨Block016.result01, (by
      norm_num [TenDisk.Span.Mem, Block016.result01, Block016.band01]
      exact ⟨le_of_lt (lt_of_not_ge h32), h33⟩), Block016.ordered01⟩
  by_cases h34 : u≤3500
  · exact ⟨Block017.result00, (by
      norm_num [TenDisk.Span.Mem, Block017.result00, Block017.band00]
      exact ⟨le_of_lt (lt_of_not_ge h33), h34⟩), Block017.ordered00⟩
  by_cases h35 : u≤3600
  · exact ⟨Block017.result01, (by
      norm_num [TenDisk.Span.Mem, Block017.result01, Block017.band01]
      exact ⟨le_of_lt (lt_of_not_ge h34), h35⟩), Block017.ordered01⟩
  by_cases h36 : u≤3700
  · exact ⟨Block018.result00, (by
      norm_num [TenDisk.Span.Mem, Block018.result00, Block018.band00]
      exact ⟨le_of_lt (lt_of_not_ge h35), h36⟩), Block018.ordered00⟩
  by_cases h37 : u≤3800
  · exact ⟨Block018.result01, (by
      norm_num [TenDisk.Span.Mem, Block018.result01, Block018.band01]
      exact ⟨le_of_lt (lt_of_not_ge h36), h37⟩), Block018.ordered01⟩
  by_cases h38 : u≤3900
  · exact ⟨Block019.result00, (by
      norm_num [TenDisk.Span.Mem, Block019.result00, Block019.band00]
      exact ⟨le_of_lt (lt_of_not_ge h37), h38⟩), Block019.ordered00⟩
  by_cases h39 : u≤4000
  · exact ⟨Block019.result01, (by
      norm_num [TenDisk.Span.Mem, Block019.result01, Block019.band01]
      exact ⟨le_of_lt (lt_of_not_ge h38), h39⟩), Block019.ordered01⟩
  by_cases h40 : u≤4100
  · exact ⟨Block020.result00, (by
      norm_num [TenDisk.Span.Mem, Block020.result00, Block020.band00]
      exact ⟨le_of_lt (lt_of_not_ge h39), h40⟩), Block020.ordered00⟩
  exact ⟨Block020.result01, (by
    norm_num [TenDisk.Span.Mem, Block020.result01, Block020.band01]
    exact ⟨le_of_lt (lt_of_not_ge h40), hu.2⟩), Block020.ordered01⟩

end DiskCovering.N30.Lower.Classification.TwoFanAttached.Closed
