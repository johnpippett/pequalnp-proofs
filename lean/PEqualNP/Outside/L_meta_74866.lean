import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74866

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [8, 15]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.and, [27, 26]⟩], 28⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28107503 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74866

theorem PEqualNP.Outside.L_meta_74866 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28107503 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74866.witness, PEqualNP.Outside.L_meta_74866.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74866.witness_represents⟩
