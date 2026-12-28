import FastRange
namespace Micic.Center
theorem ok86478848p0 : check 86478848 384 768 8192 15912 210 5 1210624 = true := by decide +kernel
theorem ok86478848p1 : check 86478849 384 768 8192 15911 210 8 1210624 = true := by decide +kernel
theorem win86478848 : region 86478848 88900096 :=
  spanOK (base:=67108864) (k:=86478848) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok86478848p0 ok86478848p1
end Micic.Center
