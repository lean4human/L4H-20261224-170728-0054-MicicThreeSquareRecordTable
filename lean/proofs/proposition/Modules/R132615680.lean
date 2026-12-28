import FastRange
namespace Micic.Center
theorem ok132615680p0 : check 132615680 400 800 8704 19774 206 5 1596160 = true := by decide +kernel
theorem ok132615680p1 : check 132615681 400 800 8704 19775 205 8 1596160 = true := by decide +kernel
theorem win132615680 : region 132615680 135808000 :=
  spanOK (base:=116654080) (k:=132615680) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok132615680p0 ok132615680p1
end Micic.Center
