import FastRange
namespace Micic.Center
theorem ok91321344p0 : check 91321344 384 768 8192 16362 204 5 1210624 = true := by decide +kernel
theorem ok91321344p1 : check 91321345 384 768 8192 16361 205 8 1210624 = true := by decide +kernel
theorem win91321344 : region 91321344 93742592 :=
  spanOK (base:=67108864) (k:=91321344) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok91321344p0 ok91321344p1
end Micic.Center
