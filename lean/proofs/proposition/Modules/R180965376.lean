import FastRange
namespace Micic.Center
theorem ok180965376p0 : check 180965376 448 896 12288 23116 210 5 1841152 = true := by decide +kernel
theorem ok180965376p1 : check 180965377 448 896 12288 23117 210 8 1841152 = true := by decide +kernel
theorem win180965376 : region 180965376 184647680 :=
  spanOK (base:=155189248) (k:=180965376) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok180965376p0 ok180965376p1
end Micic.Center
