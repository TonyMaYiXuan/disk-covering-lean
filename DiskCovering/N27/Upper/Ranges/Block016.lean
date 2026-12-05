module

public import DiskCovering.N27.Upper.Ranges.Block015
meta import DiskCovering.N27.Upper.Ranges.Block015
public import DiskCovering.N27.Upper.RangeData.Block016
meta import DiskCovering.N27.Upper.RangeData.Block016

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block016

def rows : Array IntervalCheckRow.Row := #[
  .add b201 b880 b2048,
  .mul b1999 b1998 b2049,
  .mul b2048 b1997 b2050,
  .neg b2050 b2051,
  .add b2049 b2051 b2052,
  .add b172 b878 b2053,
  .add b175 b880 b2054,
  .mul b1999 b2054 b2055,
  .mul b2048 b2053 b2056,
  .neg b2056 b2057,
  .add b2055 b2057 b2058,
  .add b172 b1304 b2059,
  .add b175 b1306 b2060,
  .mul b1821 b2060 b2061,
  .mul b1822 b2059 b2062,
  .neg b2062 b2063,
  .add b2061 b2063 b2064,
  .add b172 b1880 b2065,
  .add b175 b1882 b2066,
  .mul b1991 b2066 b2067,
  .mul b1992 b2065 b2068,
  .neg b2068 b2069,
  .add b2067 b2069 b2070,
  .mul b2011 b1992 b2071,
  .mul b2012 b1991 b2072,
  .neg b2072 b2073,
  .add b2071 b2073 b2074,
  .mul b2011 b2066 b2075,
  .mul b2012 b2065 b2076,
  .neg b2076 b2077,
  .add b2075 b2077 b2078,
  .add b166 b804 b2079,
  .add b169 b806 b2080,
  .add b172 b804 b2081,
  .add b175 b806 b2082,
  .mul b2079 b2082 b2083,
  .mul b2080 b2081 b2084,
  .neg b2084 b2085,
  .add b2083 b2085 b2086,
  .mul b916 b2048 b2087,
  .mul b917 b1999 b2088,
  .neg b2088 b2089,
  .add b2087 b2089 b2090,
  .mul b916 b2054 b2091,
  .mul b917 b2053 b2092,
  .neg b2092 b2093,
  .add b2091 b2093 b2094,
  .add b172 b1417 b2095,
  .add b175 b1419 b2096,
  .mul b1556 b2096 b2097,
  .mul b1557 b2095 b2098,
  .neg b2098 b2099,
  .add b2097 b2099 b2100,
  .mul b1741 b1822 b2101,
  .mul b1896 b1821 b2102,
  .neg b2102 b2103,
  .add b2101 b2103 b2104,
  .mul b1741 b2060 b2105,
  .mul b1896 b2059 b2106,
  .neg b2106 b2107,
  .add b2105 b2107 b2108,
  .neg b185 b2109,
  .add b207 b2109 b2110,
  .add b172 b1805 b2111,
  .add b175 b2109 b2112,
  .mul b1815 b2112 b2113,
  .mul b2110 b2111 b2114,
  .neg b2114 b2115,
  .add b2113 b2115 b2116,
  .add b250 b1304 b2117,
  .add b292 b1306 b2118,
  .mul b2117 b1866 b2119,
  .mul b2118 b1735 b2120,
  .neg b2120 b2121,
  .add b2119 b2121 b2122,
  .add b124 b1304 b2123,
  .add b141 b1306 b2124,
  .mul b2117 b2124 b2125,
  .mul b2118 b2123 b2126,
  .neg b2126 b2127,
  .add b2125 b2127 b2128,
  .add b124 b1131 b2129,
  .add b141 b1133 b2130,
  .mul b1141 b2130 b2131,
  .mul b1142 b2129 b2132,
  .neg b2132 b2133,
  .add b2131 b2133 b2134,
  .add b124 b1151 b2135,
  .add b141 b1153 b2136,
  .mul b1223 b2136 b2137,
  .mul b1224 b2135 b2138,
  .neg b2138 b2139,
  .add b2137 b2139 b2140,
  .mul b1747 b1224 b2141,
  .mul b1901 b1223 b2142,
  .neg b2142 b2143,
  .add b2141 b2143 b2144,
  .mul b1747 b2136 b2145,
  .mul b1901 b2135 b2146,
  .neg b2146 b2147,
  .add b2145 b2147 b2148,
  .add b201 b2109 b2149,
  .add b124 b1805 b2150,
  .add b141 b2109 b2151,
  .mul b1806 b2151 b2152,
  .mul b2149 b2150 b2153,
  .neg b2153 b2154,
  .add b2152 b2154 b2155,
  .add b290 b1306 b2156,
  .mul b1658 b2118 b2157,
  .mul b2156 b2117 b2158,
  .neg b2158 b2159,
  .add b2157 b2159 b2160,
  .add b156 b1304 b2161,
  .add b160 b1306 b2162,
  .mul b1658 b2162 b2163,
  .mul b2156 b2161 b2164,
  .neg b2164 b2165,
  .add b2163 b2165 b2166,
  .add b156 b1111 b2167,
  .add b160 b1113 b2168,
  .mul b1121 b2168 b2169,
  .mul b1122 b2167 b2170,
  .neg b2170 b2171,
  .add b2169 b2171 b2172,
  .add b156 b1131 b2173,
  .add b160 b1133 b2174,
  .mul b1213 b2174 b2175]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block016

theorem range2048 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2048 (u2048 z) :=
  Interval.add (Block016.row_sound (0 : Fin 128)) (range201 z hz) (range880 z hz)

theorem range2049 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2049 (u2049 z) :=
  Interval.mul (Block016.row_sound (1 : Fin 128)) (range1999 z hz) (range1998 z hz)

theorem range2050 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2050 (u2050 z) :=
  Interval.mul (Block016.row_sound (2 : Fin 128)) (range2048 z hz) (range1997 z hz)

theorem range2051 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2051 (u2051 z) :=
  Interval.neg (Block016.row_sound (3 : Fin 128)) (range2050 z hz)

theorem range2052 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2052 (u2052 z) :=
  Interval.add (Block016.row_sound (4 : Fin 128)) (range2049 z hz) (range2051 z hz)

theorem range2053 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2053 (u2053 z) :=
  Interval.add (Block016.row_sound (5 : Fin 128)) (range172 z hz) (range878 z hz)

theorem range2054 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2054 (u2054 z) :=
  Interval.add (Block016.row_sound (6 : Fin 128)) (range175 z hz) (range880 z hz)

theorem range2055 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2055 (u2055 z) :=
  Interval.mul (Block016.row_sound (7 : Fin 128)) (range1999 z hz) (range2054 z hz)

theorem range2056 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2056 (u2056 z) :=
  Interval.mul (Block016.row_sound (8 : Fin 128)) (range2048 z hz) (range2053 z hz)

theorem range2057 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2057 (u2057 z) :=
  Interval.neg (Block016.row_sound (9 : Fin 128)) (range2056 z hz)

theorem range2058 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2058 (u2058 z) :=
  Interval.add (Block016.row_sound (10 : Fin 128)) (range2055 z hz) (range2057 z hz)

theorem range2059 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2059 (u2059 z) :=
  Interval.add (Block016.row_sound (11 : Fin 128)) (range172 z hz) (range1304 z hz)

theorem range2060 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2060 (u2060 z) :=
  Interval.add (Block016.row_sound (12 : Fin 128)) (range175 z hz) (range1306 z hz)

theorem range2061 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2061 (u2061 z) :=
  Interval.mul (Block016.row_sound (13 : Fin 128)) (range1821 z hz) (range2060 z hz)

theorem range2062 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2062 (u2062 z) :=
  Interval.mul (Block016.row_sound (14 : Fin 128)) (range1822 z hz) (range2059 z hz)

theorem range2063 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2063 (u2063 z) :=
  Interval.neg (Block016.row_sound (15 : Fin 128)) (range2062 z hz)

theorem range2064 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2064 (u2064 z) :=
  Interval.add (Block016.row_sound (16 : Fin 128)) (range2061 z hz) (range2063 z hz)

theorem range2065 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2065 (u2065 z) :=
  Interval.add (Block016.row_sound (17 : Fin 128)) (range172 z hz) (range1880 z hz)

theorem range2066 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2066 (u2066 z) :=
  Interval.add (Block016.row_sound (18 : Fin 128)) (range175 z hz) (range1882 z hz)

theorem range2067 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2067 (u2067 z) :=
  Interval.mul (Block016.row_sound (19 : Fin 128)) (range1991 z hz) (range2066 z hz)

theorem range2068 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2068 (u2068 z) :=
  Interval.mul (Block016.row_sound (20 : Fin 128)) (range1992 z hz) (range2065 z hz)

theorem range2069 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2069 (u2069 z) :=
  Interval.neg (Block016.row_sound (21 : Fin 128)) (range2068 z hz)

theorem range2070 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2070 (u2070 z) :=
  Interval.add (Block016.row_sound (22 : Fin 128)) (range2067 z hz) (range2069 z hz)

theorem range2071 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2071 (u2071 z) :=
  Interval.mul (Block016.row_sound (23 : Fin 128)) (range2011 z hz) (range1992 z hz)

theorem range2072 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2072 (u2072 z) :=
  Interval.mul (Block016.row_sound (24 : Fin 128)) (range2012 z hz) (range1991 z hz)

theorem range2073 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2073 (u2073 z) :=
  Interval.neg (Block016.row_sound (25 : Fin 128)) (range2072 z hz)

theorem range2074 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2074 (u2074 z) :=
  Interval.add (Block016.row_sound (26 : Fin 128)) (range2071 z hz) (range2073 z hz)

theorem range2075 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2075 (u2075 z) :=
  Interval.mul (Block016.row_sound (27 : Fin 128)) (range2011 z hz) (range2066 z hz)

theorem range2076 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2076 (u2076 z) :=
  Interval.mul (Block016.row_sound (28 : Fin 128)) (range2012 z hz) (range2065 z hz)

theorem range2077 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2077 (u2077 z) :=
  Interval.neg (Block016.row_sound (29 : Fin 128)) (range2076 z hz)

theorem range2078 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2078 (u2078 z) :=
  Interval.add (Block016.row_sound (30 : Fin 128)) (range2075 z hz) (range2077 z hz)

theorem range2079 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2079 (u2079 z) :=
  Interval.add (Block016.row_sound (31 : Fin 128)) (range166 z hz) (range804 z hz)

theorem range2080 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2080 (u2080 z) :=
  Interval.add (Block016.row_sound (32 : Fin 128)) (range169 z hz) (range806 z hz)

theorem range2081 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2081 (u2081 z) :=
  Interval.add (Block016.row_sound (33 : Fin 128)) (range172 z hz) (range804 z hz)

theorem range2082 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2082 (u2082 z) :=
  Interval.add (Block016.row_sound (34 : Fin 128)) (range175 z hz) (range806 z hz)

theorem range2083 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2083 (u2083 z) :=
  Interval.mul (Block016.row_sound (35 : Fin 128)) (range2079 z hz) (range2082 z hz)

theorem range2084 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2084 (u2084 z) :=
  Interval.mul (Block016.row_sound (36 : Fin 128)) (range2080 z hz) (range2081 z hz)

theorem range2085 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2085 (u2085 z) :=
  Interval.neg (Block016.row_sound (37 : Fin 128)) (range2084 z hz)

theorem range2086 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2086 (u2086 z) :=
  Interval.add (Block016.row_sound (38 : Fin 128)) (range2083 z hz) (range2085 z hz)

theorem range2087 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2087 (u2087 z) :=
  Interval.mul (Block016.row_sound (39 : Fin 128)) (range916 z hz) (range2048 z hz)

theorem range2088 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2088 (u2088 z) :=
  Interval.mul (Block016.row_sound (40 : Fin 128)) (range917 z hz) (range1999 z hz)

theorem range2089 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2089 (u2089 z) :=
  Interval.neg (Block016.row_sound (41 : Fin 128)) (range2088 z hz)

theorem range2090 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2090 (u2090 z) :=
  Interval.add (Block016.row_sound (42 : Fin 128)) (range2087 z hz) (range2089 z hz)

theorem range2091 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2091 (u2091 z) :=
  Interval.mul (Block016.row_sound (43 : Fin 128)) (range916 z hz) (range2054 z hz)

theorem range2092 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2092 (u2092 z) :=
  Interval.mul (Block016.row_sound (44 : Fin 128)) (range917 z hz) (range2053 z hz)

theorem range2093 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2093 (u2093 z) :=
  Interval.neg (Block016.row_sound (45 : Fin 128)) (range2092 z hz)

theorem range2094 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2094 (u2094 z) :=
  Interval.add (Block016.row_sound (46 : Fin 128)) (range2091 z hz) (range2093 z hz)

theorem range2095 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2095 (u2095 z) :=
  Interval.add (Block016.row_sound (47 : Fin 128)) (range172 z hz) (range1417 z hz)

theorem range2096 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2096 (u2096 z) :=
  Interval.add (Block016.row_sound (48 : Fin 128)) (range175 z hz) (range1419 z hz)

theorem range2097 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2097 (u2097 z) :=
  Interval.mul (Block016.row_sound (49 : Fin 128)) (range1556 z hz) (range2096 z hz)

theorem range2098 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2098 (u2098 z) :=
  Interval.mul (Block016.row_sound (50 : Fin 128)) (range1557 z hz) (range2095 z hz)

theorem range2099 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2099 (u2099 z) :=
  Interval.neg (Block016.row_sound (51 : Fin 128)) (range2098 z hz)

theorem range2100 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2100 (u2100 z) :=
  Interval.add (Block016.row_sound (52 : Fin 128)) (range2097 z hz) (range2099 z hz)

theorem range2101 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2101 (u2101 z) :=
  Interval.mul (Block016.row_sound (53 : Fin 128)) (range1741 z hz) (range1822 z hz)

theorem range2102 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2102 (u2102 z) :=
  Interval.mul (Block016.row_sound (54 : Fin 128)) (range1896 z hz) (range1821 z hz)

theorem range2103 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2103 (u2103 z) :=
  Interval.neg (Block016.row_sound (55 : Fin 128)) (range2102 z hz)

theorem range2104 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2104 (u2104 z) :=
  Interval.add (Block016.row_sound (56 : Fin 128)) (range2101 z hz) (range2103 z hz)

theorem range2105 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2105 (u2105 z) :=
  Interval.mul (Block016.row_sound (57 : Fin 128)) (range1741 z hz) (range2060 z hz)

theorem range2106 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2106 (u2106 z) :=
  Interval.mul (Block016.row_sound (58 : Fin 128)) (range1896 z hz) (range2059 z hz)

theorem range2107 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2107 (u2107 z) :=
  Interval.neg (Block016.row_sound (59 : Fin 128)) (range2106 z hz)

theorem range2108 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2108 (u2108 z) :=
  Interval.add (Block016.row_sound (60 : Fin 128)) (range2105 z hz) (range2107 z hz)

theorem range2109 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2109 (u2109 z) :=
  Interval.neg (Block016.row_sound (61 : Fin 128)) (range185 z hz)

theorem range2110 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2110 (u2110 z) :=
  Interval.add (Block016.row_sound (62 : Fin 128)) (range207 z hz) (range2109 z hz)

theorem range2111 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2111 (u2111 z) :=
  Interval.add (Block016.row_sound (63 : Fin 128)) (range172 z hz) (range1805 z hz)

theorem range2112 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2112 (u2112 z) :=
  Interval.add (Block016.row_sound (64 : Fin 128)) (range175 z hz) (range2109 z hz)

theorem range2113 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2113 (u2113 z) :=
  Interval.mul (Block016.row_sound (65 : Fin 128)) (range1815 z hz) (range2112 z hz)

theorem range2114 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2114 (u2114 z) :=
  Interval.mul (Block016.row_sound (66 : Fin 128)) (range2110 z hz) (range2111 z hz)

theorem range2115 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2115 (u2115 z) :=
  Interval.neg (Block016.row_sound (67 : Fin 128)) (range2114 z hz)

theorem range2116 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2116 (u2116 z) :=
  Interval.add (Block016.row_sound (68 : Fin 128)) (range2113 z hz) (range2115 z hz)

theorem range2117 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2117 (u2117 z) :=
  Interval.add (Block016.row_sound (69 : Fin 128)) (range250 z hz) (range1304 z hz)

theorem range2118 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2118 (u2118 z) :=
  Interval.add (Block016.row_sound (70 : Fin 128)) (range292 z hz) (range1306 z hz)

theorem range2119 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2119 (u2119 z) :=
  Interval.mul (Block016.row_sound (71 : Fin 128)) (range2117 z hz) (range1866 z hz)

theorem range2120 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2120 (u2120 z) :=
  Interval.mul (Block016.row_sound (72 : Fin 128)) (range2118 z hz) (range1735 z hz)

theorem range2121 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2121 (u2121 z) :=
  Interval.neg (Block016.row_sound (73 : Fin 128)) (range2120 z hz)

theorem range2122 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2122 (u2122 z) :=
  Interval.add (Block016.row_sound (74 : Fin 128)) (range2119 z hz) (range2121 z hz)

theorem range2123 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2123 (u2123 z) :=
  Interval.add (Block016.row_sound (75 : Fin 128)) (range124 z hz) (range1304 z hz)

theorem range2124 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2124 (u2124 z) :=
  Interval.add (Block016.row_sound (76 : Fin 128)) (range141 z hz) (range1306 z hz)

theorem range2125 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2125 (u2125 z) :=
  Interval.mul (Block016.row_sound (77 : Fin 128)) (range2117 z hz) (range2124 z hz)

theorem range2126 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2126 (u2126 z) :=
  Interval.mul (Block016.row_sound (78 : Fin 128)) (range2118 z hz) (range2123 z hz)

theorem range2127 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2127 (u2127 z) :=
  Interval.neg (Block016.row_sound (79 : Fin 128)) (range2126 z hz)

theorem range2128 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2128 (u2128 z) :=
  Interval.add (Block016.row_sound (80 : Fin 128)) (range2125 z hz) (range2127 z hz)

theorem range2129 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2129 (u2129 z) :=
  Interval.add (Block016.row_sound (81 : Fin 128)) (range124 z hz) (range1131 z hz)

theorem range2130 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2130 (u2130 z) :=
  Interval.add (Block016.row_sound (82 : Fin 128)) (range141 z hz) (range1133 z hz)

theorem range2131 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2131 (u2131 z) :=
  Interval.mul (Block016.row_sound (83 : Fin 128)) (range1141 z hz) (range2130 z hz)

theorem range2132 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2132 (u2132 z) :=
  Interval.mul (Block016.row_sound (84 : Fin 128)) (range1142 z hz) (range2129 z hz)

theorem range2133 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2133 (u2133 z) :=
  Interval.neg (Block016.row_sound (85 : Fin 128)) (range2132 z hz)

theorem range2134 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2134 (u2134 z) :=
  Interval.add (Block016.row_sound (86 : Fin 128)) (range2131 z hz) (range2133 z hz)

theorem range2135 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2135 (u2135 z) :=
  Interval.add (Block016.row_sound (87 : Fin 128)) (range124 z hz) (range1151 z hz)

theorem range2136 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2136 (u2136 z) :=
  Interval.add (Block016.row_sound (88 : Fin 128)) (range141 z hz) (range1153 z hz)

theorem range2137 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2137 (u2137 z) :=
  Interval.mul (Block016.row_sound (89 : Fin 128)) (range1223 z hz) (range2136 z hz)

theorem range2138 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2138 (u2138 z) :=
  Interval.mul (Block016.row_sound (90 : Fin 128)) (range1224 z hz) (range2135 z hz)

theorem range2139 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2139 (u2139 z) :=
  Interval.neg (Block016.row_sound (91 : Fin 128)) (range2138 z hz)

theorem range2140 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2140 (u2140 z) :=
  Interval.add (Block016.row_sound (92 : Fin 128)) (range2137 z hz) (range2139 z hz)

theorem range2141 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2141 (u2141 z) :=
  Interval.mul (Block016.row_sound (93 : Fin 128)) (range1747 z hz) (range1224 z hz)

theorem range2142 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2142 (u2142 z) :=
  Interval.mul (Block016.row_sound (94 : Fin 128)) (range1901 z hz) (range1223 z hz)

theorem range2143 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2143 (u2143 z) :=
  Interval.neg (Block016.row_sound (95 : Fin 128)) (range2142 z hz)

theorem range2144 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2144 (u2144 z) :=
  Interval.add (Block016.row_sound (96 : Fin 128)) (range2141 z hz) (range2143 z hz)

theorem range2145 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2145 (u2145 z) :=
  Interval.mul (Block016.row_sound (97 : Fin 128)) (range1747 z hz) (range2136 z hz)

theorem range2146 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2146 (u2146 z) :=
  Interval.mul (Block016.row_sound (98 : Fin 128)) (range1901 z hz) (range2135 z hz)

theorem range2147 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2147 (u2147 z) :=
  Interval.neg (Block016.row_sound (99 : Fin 128)) (range2146 z hz)

theorem range2148 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2148 (u2148 z) :=
  Interval.add (Block016.row_sound (100 : Fin 128)) (range2145 z hz) (range2147 z hz)

theorem range2149 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2149 (u2149 z) :=
  Interval.add (Block016.row_sound (101 : Fin 128)) (range201 z hz) (range2109 z hz)

theorem range2150 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2150 (u2150 z) :=
  Interval.add (Block016.row_sound (102 : Fin 128)) (range124 z hz) (range1805 z hz)

theorem range2151 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2151 (u2151 z) :=
  Interval.add (Block016.row_sound (103 : Fin 128)) (range141 z hz) (range2109 z hz)

theorem range2152 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2152 (u2152 z) :=
  Interval.mul (Block016.row_sound (104 : Fin 128)) (range1806 z hz) (range2151 z hz)

theorem range2153 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2153 (u2153 z) :=
  Interval.mul (Block016.row_sound (105 : Fin 128)) (range2149 z hz) (range2150 z hz)

theorem range2154 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2154 (u2154 z) :=
  Interval.neg (Block016.row_sound (106 : Fin 128)) (range2153 z hz)

theorem range2155 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2155 (u2155 z) :=
  Interval.add (Block016.row_sound (107 : Fin 128)) (range2152 z hz) (range2154 z hz)

theorem range2156 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2156 (u2156 z) :=
  Interval.add (Block016.row_sound (108 : Fin 128)) (range290 z hz) (range1306 z hz)

theorem range2157 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2157 (u2157 z) :=
  Interval.mul (Block016.row_sound (109 : Fin 128)) (range1658 z hz) (range2118 z hz)

theorem range2158 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2158 (u2158 z) :=
  Interval.mul (Block016.row_sound (110 : Fin 128)) (range2156 z hz) (range2117 z hz)

theorem range2159 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2159 (u2159 z) :=
  Interval.neg (Block016.row_sound (111 : Fin 128)) (range2158 z hz)

theorem range2160 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2160 (u2160 z) :=
  Interval.add (Block016.row_sound (112 : Fin 128)) (range2157 z hz) (range2159 z hz)

theorem range2161 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2161 (u2161 z) :=
  Interval.add (Block016.row_sound (113 : Fin 128)) (range156 z hz) (range1304 z hz)

theorem range2162 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2162 (u2162 z) :=
  Interval.add (Block016.row_sound (114 : Fin 128)) (range160 z hz) (range1306 z hz)

theorem range2163 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2163 (u2163 z) :=
  Interval.mul (Block016.row_sound (115 : Fin 128)) (range1658 z hz) (range2162 z hz)

theorem range2164 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2164 (u2164 z) :=
  Interval.mul (Block016.row_sound (116 : Fin 128)) (range2156 z hz) (range2161 z hz)

theorem range2165 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2165 (u2165 z) :=
  Interval.neg (Block016.row_sound (117 : Fin 128)) (range2164 z hz)

theorem range2166 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2166 (u2166 z) :=
  Interval.add (Block016.row_sound (118 : Fin 128)) (range2163 z hz) (range2165 z hz)

theorem range2167 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2167 (u2167 z) :=
  Interval.add (Block016.row_sound (119 : Fin 128)) (range156 z hz) (range1111 z hz)

theorem range2168 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2168 (u2168 z) :=
  Interval.add (Block016.row_sound (120 : Fin 128)) (range160 z hz) (range1113 z hz)

theorem range2169 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2169 (u2169 z) :=
  Interval.mul (Block016.row_sound (121 : Fin 128)) (range1121 z hz) (range2168 z hz)

theorem range2170 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2170 (u2170 z) :=
  Interval.mul (Block016.row_sound (122 : Fin 128)) (range1122 z hz) (range2167 z hz)

theorem range2171 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2171 (u2171 z) :=
  Interval.neg (Block016.row_sound (123 : Fin 128)) (range2170 z hz)

theorem range2172 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2172 (u2172 z) :=
  Interval.add (Block016.row_sound (124 : Fin 128)) (range2169 z hz) (range2171 z hz)

theorem range2173 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2173 (u2173 z) :=
  Interval.add (Block016.row_sound (125 : Fin 128)) (range156 z hz) (range1131 z hz)

theorem range2174 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2174 (u2174 z) :=
  Interval.add (Block016.row_sound (126 : Fin 128)) (range160 z hz) (range1133 z hz)

theorem range2175 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2175 (u2175 z) :=
  Interval.mul (Block016.row_sound (127 : Fin 128)) (range1213 z hz) (range2174 z hz)

end DiskCovering.N27.Upper.Circuit
