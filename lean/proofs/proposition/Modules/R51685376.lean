import FastRange
namespace Micic.Center
theorem ok51685376p0 : check 51685376 320 640 6144 12276 199 5 920576 = true := by decide +kernel
theorem ok51685376p1 : check 51685377 320 640 6144 12277 198 8 920576 = true := by decide +kernel
theorem win51685376 : region 51685376 53526528 :=
  spanOK (base:=38797312) (k:=51685376) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok51685376p0 ok51685376p1
end Micic.Center
