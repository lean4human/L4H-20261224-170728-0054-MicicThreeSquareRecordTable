import Patches
namespace Micic.Center
theorem ok856424448p0 : doneAt 856424448 24576 5 3682304 := by
  have h : cert 856424448 480 860 24576 50602 152 5 3682304 [2454935, 2982887] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17583,17398,15795,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17958,16503,16357,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok856424448p1 : doneAt 856424449 24576 8 3682304 := by
  have h : cert 856424449 480 860 24576 50601 153 8 3682304 [253029, 398097, 568437, 741654, 976977, 1076682, 1904844, 2717649, 2847189, 3208449, 3517224, 3623217] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17931,16915,15789,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17559,17461,15621,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17511,17449,15699,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17702,17013,15972,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18237,16525,15897,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18076,16641,15966,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18054,16375,16314,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18143,16377,16263,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17961,17241,15565,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18229,16365,16209,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17946,16941,15950,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18011,17001,15819,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win856424448 : region 856424448 863789056 :=
  patched (base:=620756992) (k:=856424448) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok856424448p0 ok856424448p1
end Micic.Center
