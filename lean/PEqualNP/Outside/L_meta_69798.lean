import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69798

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_69798

theorem PEqualNP.Outside.L_meta_69798 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507042 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69798.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69798.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
