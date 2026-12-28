import Patches
namespace Micic.Center
theorem ok885882880p0 : doneAt 885882880 24576 5 3682304 := by
  have h : cert 885882880 480 860 24576 51468 150 5 3682304 [20851, 839109, 1390719, 1499961, 1531419, 2152821, 2165041, 2272137, 2948421] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18157,17062,16283,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18015,17312,16227,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18027,17258,16305,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18288,16893,16403,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17781,17611,16206,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18405,16884,16321,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18137,17308,16177,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18189,17112,16333,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18159,17304,16205,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem ok885882880p1 : doneAt 885882881 24576 8 3682304 := by
  have h : cert 885882881 480 860 24576 51467 150 8 3682304 [976213, 1019761, 1366942, 2123248, 2198941, 2413753, 2444821, 2644846, 2716693, 2735638, 2743021, 3104473, 3546256, 3604973, 3679633] = true := by decide +kernel
  apply solveAt h (by decide)
  refine List.forall_mem_cons.mpr ⟨⟨18363,16983,16193,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18185,17223,16143,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17838,17664,16075,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18207,17108,16308,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18247,17475,15873,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18293,17307,16017,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17919,17721,15989,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18211,16926,16524,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18213,17213,16227,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18032,17523,16098,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17871,17831,15939,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18341,17139,16185,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨17940,17577,16192,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18409,17165,16111,by unfold micicTriple; decide,by decide⟩,?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨18345,17219,16131,by unfold micicTriple; decide,by decide⟩,?_⟩
  simp
theorem win885882880 : region 885882880 893247488 :=
  patched (base:=620756992) (k:=885882880) (len:=3682304)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok885882880p0 ok885882880p1
end Micic.Center
