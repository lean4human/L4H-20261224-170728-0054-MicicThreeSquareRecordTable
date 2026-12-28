import FastRange
namespace Micic.Center
theorem ok49844224p0 : check 49844224 320 640 6144 12050 202 5 920576 = true := by decide +kernel
theorem ok49844224p1 : check 49844225 320 640 6144 12049 202 8 920576 = true := by decide +kernel
theorem win49844224 : region 49844224 51685376 :=
  spanOK (base:=38797312) (k:=49844224) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok49844224p0 ok49844224p1
end Micic.Center
