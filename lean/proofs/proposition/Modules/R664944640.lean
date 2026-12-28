import Patches
namespace Micic.Center
theorem ok664944640p0 : doneAt 664944640 24576 5 3682304 := by
  have h : cert 664944640 480 860 24576 44566 173 5 3682304 [883611] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15601,15255,13806,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok664944640p1 : doneAt 664944641 24576 8 3682304 := by
  have h : cert 664944641 480 860 24576 44565 173 8 3682304 [825778, 922018, 2935381, 3483433] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15804,15015,13834,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15834,14895,13936,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16005,14837,13947,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15985,14901,13941,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win664944640 : region 664944640 672309248 :=
  patched (base:=620756992) (k:=664944640) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok664944640p0 ok664944640p1
end Micic.Center
