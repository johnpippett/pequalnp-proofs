import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69772

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [4, 7]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_69772

theorem PEqualNP.Outside.L_meta_69772 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7441440 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69772.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69772.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
