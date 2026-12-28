import Patches
namespace Micic.Center
theorem ok657580032p0 : doneAt 657580032 24576 5 3682304 := by
  have h : cert 657580032 480 860 24576 44316 174 5 3682304 [96863] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15663,14858,13845,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok657580032p1 : doneAt 657580033 24576 8 3682304 := by
  have h : cert 657580033 480 860 24576 44317 174 8 3682304 [455985, 1310277, 1645497, 2067837, 2500297, 2595372, 2891325, 3162337, 3665217] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15789,14919,13661,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16143,14197,14073,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16023,14247,14183,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15687,15253,13527,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15941,14761,13805,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15676,15075,13776,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15879,14841,13819,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15847,14923,13787,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16051,14745,13779,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win657580032 : region 657580032 664944640 :=
  patched (base:=620756992) (k:=657580032) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok657580032p0 ok657580032p1
end Micic.Center
