import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75148

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074407 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75148

theorem PEqualNP.Outside.L_meta_75148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074407 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75148.witness, PEqualNP.Outside.L_meta_75148.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75148.witness_represents⟩
