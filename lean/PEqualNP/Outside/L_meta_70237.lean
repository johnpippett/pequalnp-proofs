import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70237

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [5, 15]⟩, ⟨GateOp.or, [13, 7]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.and, [20, 19]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836609 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70237

theorem PEqualNP.Outside.L_meta_70237 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836609 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70237.witness, PEqualNP.Outside.L_meta_70237.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70237.witness_represents⟩
