import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74899

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [14, 0]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.and, [3, 0]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.not, [21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74899

theorem PEqualNP.Outside.L_meta_74899 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74899.witness, PEqualNP.Outside.L_meta_74899.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74899.witness_represents⟩
