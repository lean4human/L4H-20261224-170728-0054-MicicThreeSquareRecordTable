import FastRange
namespace Micic.Center
theorem ok93742592p0 : check 93742592 384 768 8192 16582 202 5 1210624 = true := by decide +kernel
theorem ok93742592p1 : check 93742593 384 768 8192 16583 202 8 1210624 = true := by decide +kernel
theorem win93742592 : region 93742592 96163840 :=
  spanOK (base:=67108864) (k:=93742592) (len:=1210624)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok93742592p0 ok93742592p1
end Micic.Center
