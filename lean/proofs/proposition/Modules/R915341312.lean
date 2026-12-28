import Patches
namespace Micic.Center
theorem ok915341312p0 : doneAt 915341312 24576 5 3682304 := by
  have h : cert 915341312 480 860 24576 52318 148 5 3682304 [1193125, 1343503, 1484455, 1912393, 2306575, 2466775, 3528895] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18199,17940,16269,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18078,18045,16297,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18606,17031,16795,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18381,17496,16589,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18591,17530,16341,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18351,17694,16445,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18579,17306,16665,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok915341312p1 : doneAt 915341313 24576 8 3682304 := by
  have h : cert 915341313 480 860 24576 52319 147 8 3682304 [89537, 121565, 145017, 1082030, 1475966, 1530132, 1581797, 1617845, 1706252, 1896545, 1972637, 2106290, 2474645, 2611325, 2950862, 2983985, 3049925, 3169352, 3468312] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18573,17547,16207,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18579,17511,16241,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18575,17329,16441,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18574,17061,16776,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18499,17130,16812,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18629,16960,16844,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18711,17275,16431,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18897,16963,16545,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18502,17193,16758,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18699,16969,16779,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18507,17463,16487,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18354,17559,16564,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18603,17363,16515,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18239,18129,16101,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18477,17082,16972,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18593,17403,16515,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18903,17223,16355,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18483,17122,16938,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18392,17593,16568,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win915341312 : region 915341312 922705920 :=
  patched (base:=620756992) (k:=915341312) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok915341312p0 ok915341312p1
end Micic.Center
