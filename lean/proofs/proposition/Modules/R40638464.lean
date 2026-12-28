import FastRange
namespace Micic.Center
theorem ok40638464p0 : check 40638464 320 640 6144 10842 224 5 920576 = true := by decide +kernel
theorem ok40638464p1 : check 40638465 320 640 6144 10843 223 8 920576 = true := by decide +kernel
theorem win40638464 : region 40638464 42479616 :=
  spanOK (base:=38797312) (k:=40638464) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok40638464p0 ok40638464p1
end Micic.Center
