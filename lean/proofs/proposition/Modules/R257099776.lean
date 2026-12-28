import FastRange
namespace Micic.Center
theorem ok257099776p0 : check 257099776 464 928 14336 27606 208 5 2305024 = true := by decide +kernel
theorem ok257099776p1 : check 257099777 464 928 14336 27607 207 8 2305024 = true := by decide +kernel
theorem win257099776 : region 257099776 261709824 :=
  spanOK (base:=243269632) (k:=257099776) (len:=2305024)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok257099776p0 ok257099776p1
end Micic.Center
