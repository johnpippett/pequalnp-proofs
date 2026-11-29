import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72048

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [2, 5]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [9, 6]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.and, [22, 21]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.not, [24]⟩, ⟨GateOp.or, [25, 23]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608871 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72048

theorem PEqualNP.Outside.L_meta_72048 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608871 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72048.witness, PEqualNP.Outside.L_meta_72048.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72048.witness_represents⟩
