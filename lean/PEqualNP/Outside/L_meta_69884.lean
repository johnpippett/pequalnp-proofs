import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69884

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_69884

theorem PEqualNP.Outside.L_meta_69884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8624291 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69884.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69884.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
