import FastRange
namespace Micic.Center
theorem ok38797312p0 : check 38797312 320 640 6144 10586 228 5 920576 = true := by decide +kernel
theorem ok38797312p1 : check 38797313 320 640 6144 10585 229 8 920576 = true := by decide +kernel
theorem win38797312 : region 38797312 40638464 :=
  spanOK (base:=38797312) (k:=38797312) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok38797312p0 ok38797312p1
end Micic.Center
