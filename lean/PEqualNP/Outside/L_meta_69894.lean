import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69894

open PEqualNP.CircuitLowerBounds

def C : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_69894

theorem PEqualNP.Outside.L_meta_69894 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8625379 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69894.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69894.C], by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
