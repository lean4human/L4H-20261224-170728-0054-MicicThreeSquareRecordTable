import Patches
namespace Micic.Center
theorem ok871153664p0 : doneAt 871153664 24576 5 3682304 := by
  have h : cert 871153664 480 860 24576 51036 151 5 3682304 [1069177, 1203247, 1467019, 1701877, 2620537, 3184597] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18012,16965,16157,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17925,17078,16143,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18099,16710,16349,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18096,16909,16161,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17983,17100,16143,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18355,16863,16008,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok871153664p1 : doneAt 871153665 24576 8 3682304 := by
  have h : cert 871153665 480 860 24576 51035 152 8 3682304 [451409, 624044, 968464, 1319849, 1456349, 1539749, 1735109, 1899329, 1954209, 2126636, 2332061, 2366789, 2486849, 2615825, 2726621, 2791241, 3386774] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18465,16447,16143,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17634,17614,15849,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17560,17528,16047,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18369,16491,16261,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17627,17625,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18255,16973,15903,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18097,17307,15735,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17763,17625,15773,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18043,17135,15997,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18372,16643,16152,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18187,16923,16083,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18427,16767,15975,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18273,17015,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18161,17013,16035,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18069,17089,16065,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18321,16491,16405,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17766,17461,16044,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win871153664 : region 871153664 878518272 :=
  patched (base:=620756992) (k:=871153664) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok871153664p0 ok871153664p1
end Micic.Center
