import Patches
namespace Micic.Center
theorem ok878518272p0 : doneAt 878518272 24576 5 3682304 := by
  have h : cert 878518272 480 860 24576 51252 151 5 3682304 [620753, 743609, 1496913, 1640193, 2426445, 2709863, 3079133] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18144,17049,16121,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18148,16605,16581,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18140,16663,16577,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17765,17477,16148,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17725,17719,15976,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17835,17513,16098,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18063,17560,15813,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok878518272p1 : doneAt 878518273 24576 8 3682304 := by
  have h : cert 878518273 480 860 24576 51251 151 8 3682304 [357, 125317, 353730, 658417, 758292, 875025, 926812, 971805, 1356057, 1357817, 1795342, 1981302, 2190477, 2241345, 2303265, 2955330, 3205305, 3228240] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18057,17103,16123,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18079,17179,16025,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17648,17598,16065,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18137,17147,16027,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17708,17667,15948,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17755,17667,15903,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18034,17065,16246,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18397,16665,16257,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18087,17373,15883,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17721,17705,15929,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17894,17365,16136,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17970,17376,16051,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18159,17155,16089,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18141,17259,16001,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18361,17019,16011,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18174,16999,16284,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17809,17739,15909,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17922,17387,16170,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win878518272 : region 878518272 885882880 :=
  patched (base:=620756992) (k:=878518272) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok878518272p0 ok878518272p1
end Micic.Center
