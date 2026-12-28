import Patches
namespace Micic.Center
theorem ok650215424p0 : doneAt 650215424 24576 5 3682304 := by
  have h : cert 650215424 480 860 24576 44066 175 5 3682304 [482827, 2822107, 3609607] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15435,15002,13707,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15830,14247,14223,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15569,15006,13779,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok650215424p1 : doneAt 650215425 24576 8 3682304 := by
  have h : cert 650215425 480 860 24576 44067 175 8 3682304 [1448786, 2605706, 3081893] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨15516,14970,13721,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨15777,14482,14028,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16049,14163,14079,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win650215424 : region 650215424 657580032 :=
  patched (base:=620756992) (k:=650215424) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok650215424p0 ok650215424p1
end Micic.Center
