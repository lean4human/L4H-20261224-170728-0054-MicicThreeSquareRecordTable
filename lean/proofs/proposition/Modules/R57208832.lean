import FastRange
namespace Micic.Center
theorem ok57208832p0 : check 57208832 320 640 6144 12934 188 5 920576 = true := by decide +kernel
theorem ok57208832p1 : check 57208833 320 640 6144 12933 189 8 920576 = true := by decide +kernel
theorem win57208832 : region 57208832 59049984 :=
  spanOK (base:=38797312) (k:=57208832) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok57208832p0 ok57208832p1
end Micic.Center
