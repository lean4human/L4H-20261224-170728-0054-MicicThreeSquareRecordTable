import Patches
namespace Micic.Center
theorem ok782778368p0 : doneAt 782778368 24576 5 3682304 := by
  have h : cert 782778368 480 860 24576 48368 160 5 3682304 [712985, 1349197, 2777045] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨16949,16324,15181,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17196,15889,15405,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17296,15749,15529,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok782778368p1 : doneAt 782778369 24576 8 3682304 := by
  have h : cert 782778369 480 860 24576 48369 160 8 3682304 [26837, 278642, 285557, 696842, 740192, 840962, 1659752, 1880477, 2542292, 3300212] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨17295,16257,14813,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨16764,16506,15161,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17307,16085,15003,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17160,15913,15378,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17169,16004,15276,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17127,16258,15060,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17434,15594,15459,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17261,16059,15189,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17198,16218,15135,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17187,15732,15700,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win782778368 : region 782778368 790142976 :=
  patched (base:=620756992) (k:=782778368) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok782778368p0 ok782778368p1
end Micic.Center
