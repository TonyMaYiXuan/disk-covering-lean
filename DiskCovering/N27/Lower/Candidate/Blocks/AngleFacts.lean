module

public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck000
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck000
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck011
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck011
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck023
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck023
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck035
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck035
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck046
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck046
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck058
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck058
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck070
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck070
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck081
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck081
public import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck093
meta import DiskCovering.N27.Lower.Candidate.Blocks.AngleCheck093
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck00
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck00
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck01
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck01
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck02
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck02
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck03
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck03
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck04
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck04
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck05
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck05
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck06
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck06
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck07
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck07
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck08
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck08
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck09
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck09
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck10
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck10
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck11
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck11
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck12
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck12
public import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck13
meta import DiskCovering.N27.Lower.Candidate.Blocks.GramCheck13

@[expose] public section

namespace DiskCovering.N27.Candidate.MinorantData

open scoped BigOperators

theorem pair_valid (e : Fin 105) : (pairs e).Valid := by
  fin_cases e
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15
  · exact p16
  · exact p17
  · exact p18
  · exact p19
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact p24
  · exact p25
  · exact p26
  · exact p27
  · exact p28
  · exact p29
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p34
  · exact p35
  · exact p36
  · exact p37
  · exact p38
  · exact p39
  · exact p40
  · exact p41
  · exact p42
  · exact p43
  · exact p44
  · exact p45
  · exact p46
  · exact p47
  · exact p48
  · exact p49
  · exact p50
  · exact p51
  · exact p52
  · exact p53
  · exact p54
  · exact p55
  · exact p56
  · exact p57
  · exact p58
  · exact p59
  · exact p60
  · exact p61
  · exact p62
  · exact p63
  · exact p64
  · exact p65
  · exact p66
  · exact p67
  · exact p68
  · exact p69
  · exact p70
  · exact p71
  · exact p72
  · exact p73
  · exact p74
  · exact p75
  · exact p76
  · exact p77
  · exact p78
  · exact p79
  · exact p80
  · exact p81
  · exact p82
  · exact p83
  · exact p84
  · exact p85
  · exact p86
  · exact p87
  · exact p88
  · exact p89
  · exact p90
  · exact p91
  · exact p92
  · exact p93
  · exact p94
  · exact p95
  · exact p96
  · exact p97
  · exact p98
  · exact p99
  · exact p100
  · exact p101
  · exact p102
  · exact p103
  · exact p104

theorem actual_check : FullAngle.check pairs gram = true := by
  unfold FullAngle.check
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true pair_valid, ?_⟩
  unfold GramDomination.check
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · apply decide_eq_true
    intro i j
    fin_cases i
    · exact gram0 j
    · exact gram1 j
    · exact gram2 j
    · exact gram3 j
    · exact gram4 j
    · exact gram5 j
    · exact gram6 j
    · exact gram7 j
    · exact gram8 j
    · exact gram9 j
    · exact gram10 j
    · exact gram11 j
    · exact gram12 j
    · exact gram13 j
  · native_decide

theorem actual_trig_check : FullAngle.checkTrig pairs = true := by
  unfold FullAngle.checkTrig
  apply decide_eq_true
  intro e
  change TrigAt (pairs e)
  fin_cases e
  · exact tr0
  · exact tr1
  · exact tr2
  · exact tr3
  · exact tr4
  · exact tr5
  · exact tr6
  · exact tr7
  · exact tr8
  · exact tr9
  · exact tr10
  · exact tr11
  · exact tr12
  · exact tr13
  · exact tr14
  · exact tr15
  · exact tr16
  · exact tr17
  · exact tr18
  · exact tr19
  · exact tr20
  · exact tr21
  · exact tr22
  · exact tr23
  · exact tr24
  · exact tr25
  · exact tr26
  · exact tr27
  · exact tr28
  · exact tr29
  · exact tr30
  · exact tr31
  · exact tr32
  · exact tr33
  · exact tr34
  · exact tr35
  · exact tr36
  · exact tr37
  · exact tr38
  · exact tr39
  · exact tr40
  · exact tr41
  · exact tr42
  · exact tr43
  · exact tr44
  · exact tr45
  · exact tr46
  · exact tr47
  · exact tr48
  · exact tr49
  · exact tr50
  · exact tr51
  · exact tr52
  · exact tr53
  · exact tr54
  · exact tr55
  · exact tr56
  · exact tr57
  · exact tr58
  · exact tr59
  · exact tr60
  · exact tr61
  · exact tr62
  · exact tr63
  · exact tr64
  · exact tr65
  · exact tr66
  · exact tr67
  · exact tr68
  · exact tr69
  · exact tr70
  · exact tr71
  · exact tr72
  · exact tr73
  · exact tr74
  · exact tr75
  · exact tr76
  · exact tr77
  · exact tr78
  · exact tr79
  · exact tr80
  · exact tr81
  · exact tr82
  · exact tr83
  · exact tr84
  · exact tr85
  · exact tr86
  · exact tr87
  · exact tr88
  · exact tr89
  · exact tr90
  · exact tr91
  · exact tr92
  · exact tr93
  · exact tr94
  · exact tr95
  · exact tr96
  · exact tr97
  · exact tr98
  · exact tr99
  · exact tr100
  · exact tr101
  · exact tr102
  · exact tr103
  · exact tr104

end DiskCovering.N27.Candidate.MinorantData
