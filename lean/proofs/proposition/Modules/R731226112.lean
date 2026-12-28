import Patches
namespace Micic.Center
theorem ok731226112p0 : doneAt 731226112 24576 5 3682304 := by
  have h : cert 731226112 480 860 24576 46742 165 5 3682304 [446373, 2064165, 2726665] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16263,16133,14400,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16668,15147,15103,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16736,15311,14905,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok731226112p1 : doneAt 731226113 24576 8 3682304 := by
  have h : cert 731226113 480 860 24576 46743 165 8 3682304 [36697, 60457, 1085377, 1839337, 2809957] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16293,16137,14333,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16611,15791,14355,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16839,15395,14589,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16927,14973,14973,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16335,16179,14431,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win731226112 : region 731226112 738590720 :=
  patched (base:=620756992) (k:=731226112) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok731226112p0 ok731226112p1
end Micic.Center
