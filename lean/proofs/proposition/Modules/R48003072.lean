import FastRange
namespace Micic.Center
theorem ok48003072p0 : check 48003072 320 640 6144 11818 206 5 920576 = true := by decide +kernel
theorem ok48003072p1 : check 48003073 320 640 6144 11817 206 8 920576 = true := by decide +kernel
theorem win48003072 : region 48003072 49844224 :=
  spanOK (base:=38797312) (k:=48003072) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok48003072p0 ok48003072p1
end Micic.Center
