import FastRange
namespace Micic.Center
theorem ok135808000p0 : check 135808000 400 800 8704 20016 104 5 253440 = true := by decide +kernel
theorem ok135808000p1 : check 135808001 400 800 8704 20015 104 8 253440 = true := by decide +kernel
theorem win135808000 : region 135808000 136314880 :=
  spanOK (base:=116654080) (k:=135808000) (len:=253440)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok135808000p0 ok135808000p1
end Micic.Center
