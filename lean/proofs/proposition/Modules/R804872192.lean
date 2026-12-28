import Patches
namespace Micic.Center
theorem ok804872192p0 : doneAt 804872192 24576 5 3682304 := by
  have h : cert 804872192 480 860 24576 49050 157 5 3682304 [1167733, 2109613, 2721505, 3466645, 3622783] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17688,15867,15575,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17460,15973,15783,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17223,16548,15487,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17484,16065,15749,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17418,16247,15645,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok804872192p1 : doneAt 804872193 24576 8 3682304 := by
  have h : cert 804872193 480 860 24576 49049 158 8 3682304 [293090, 591305, 1020005, 1197425, 1308125, 1412900, 1499177, 1664117, 1734777, 2032412, 2387885, 2726597, 3245957, 3518477, 3593117] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17268,16407,15430,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17447,16287,15375,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17543,16323,15255,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17445,16347,15353,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17101,16959,15081,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17547,16072,15540,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17427,16487,15243,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17493,16427,15243,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17465,16351,15361,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17562,15822,15817,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17537,16413,15255,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17403,16453,15387,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17607,16257,15397,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17485,16431,15369,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17181,16929,15175,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win804872192 : region 804872192 812236800 :=
  patched (base:=620756992) (k:=804872192) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok804872192p0 ok804872192p1
end Micic.Center
